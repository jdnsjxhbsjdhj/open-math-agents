import OMAReductions.R_beltway_ring_distances_polynomial_time_R1
-- Credit: @longvvy

namespace BeltwayComp

open Turing Turing.TM2 Function Polynomial

noncomputable section

-- Only successful runs matter. A run of positive length must start with a successful step.
private def Runs {X : Type} (f : X → Option X) (n : ℕ) (x y : X) : Prop :=
  (flip bind f : Option X → Option X)^[n] (some x) = some y

private theorem firstStep {X : Type} {f : X → Option X} {n : ℕ} {x y : X}
    (h : Runs f (n + 1) x y) : ∃ z, f x = some z ∧ Runs f n z y := by
  unfold Runs at h
  rw [iterate_succ_apply] at h
  change (flip bind f : Option X → Option X)^[n] (f x) = some y at h
  cases e : f x with
  | none =>
    rw [e, iterate_fixed (f := (flip bind f : Option X → Option X))
      (x := none) rfl] at h
    contradiction
  | some z => exact ⟨z, rfl, by rw [e] at h; exact h⟩

private theorem mapRuns {X Y : Type} {f : X → Option X} {g : Y → Option Y} (u : X → Y)
    (hs : ∀ x y, f x = some y → g (u x) = some (u y))
    {n : ℕ} {x y : X} (h : Runs f n x y) : Runs g n (u x) (u y) := by
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    rw [e]
    rfl
  | succ n ih =>
    obtain ⟨z, hz, hr⟩ := firstStep h
    unfold Runs
    rw [iterate_succ_apply]
    change (flip bind g : Option Y → Option Y)^[n] (g (u x)) = some (u y)
    rw [hs x z hz]
    exact ih hr

-- A single step can contain many pushes, but only a bounded number for a fixed program.
private def pushes {I L V : Type} {D : I → Type} : Stmt D L V → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

private theorem boundAux {I L V : Type} {D : I → Type} [DecidableEq I]
    (q : Stmt D L V) (v : V) (S : ∀ i, List (D i)) (k : I) :
    ((stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push i f q ih =>
    rw [stepAux, pushes]
    apply (ih _ _).trans
    by_cases h : k = i
    · subst k
      rw [update_self, List.length_cons]
      omega
    · rw [update_of_ne h]
      omega
  | peek _ _ _ ih | load _ _ ih => exact ih _ _
  | pop i f q ih =>
    rw [stepAux, pushes]
    apply (ih _ _).trans
    by_cases h : k = i
    · subst k
      rw [update_self, List.length_tail]
      omega
    · rw [update_of_ne h]
  | branch f q r ih jh =>
    rw [stepAux, pushes]
    cases f v
    · exact (jh v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => exact le_rfl

private def rate (A : FinTM2) : ℕ :=
  letI := A.ΛFin
  Finset.univ.sup (fun l => pushes (A.m l))

private abbrev Config (A : FinTM2) := Cfg A.Γ A.Λ A.σ

private theorem boundRun (A : FinTM2) (k : A.K) {n : ℕ} {x y : Config A}
    (h : Runs (step A.m) n x y) :
    (y.stk k).length ≤ (x.stk k).length + rate A * n := by
  induction n generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    simp [e]
  | succ n ih =>
    obtain ⟨z, hz, hr⟩ := firstStep h
    apply (ih hr).trans
    have hs : (z.stk k).length ≤ (x.stk k).length + rate A := by
      obtain ⟨_ | l, v, S⟩ := x
      · contradiction
      have e : stepAux (A.m l) v S = z := Option.some.inj hz
      rw [← e]
      let _ := A.ΛFin
      exact (boundAux _ _ _ k).trans (Nat.add_le_add_left
        (Finset.le_sup (f := fun j => pushes (A.m j)) (Finset.mem_univ l)) _)
    rw [Nat.mul_succ]
    omega

private theorem evalMono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  rw [eval_eq_sum, eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

-- Put a machine's stacks into a larger family, translating each alphabet separately.
private structure Layout (A : FinTM2) {I : Type} (D : I → Type) where
  key : A.K → I
  inj : Injective key
  code : ∀ k, A.Γ k ≃ D (key k)

private def single {I : Type} {D : I → Type} [DecidableEq I] (k : I) (s : List (D k)) :
    ∀ i, List (D i) := update (fun _ => []) k s

private theorem initEq (A : FinTM2) (s : List (A.Γ A.k₀)) :
    initList A s = (⟨some A.main, A.initialState, single A.k₀ s⟩ : Config A) := by
  unfold initList
  congr 1
  funext k
  by_cases e : k = A.k₀
  · subst k
    simp [single]
  · simp [single, e]

private theorem haltEq (A : FinTM2) (s : List (A.Γ A.k₁)) :
    haltList A s = (⟨none, A.initialState, single A.k₁ s⟩ : Config A) := by
  unfold haltList
  congr 1
  funext k
  by_cases e : k = A.k₁
  · subst k
    simp [single]
  · simp [single, e]

namespace Layout

variable {A : FinTM2} {I : Type} {D : I → Type} (E : Layout A D)

private def liftMem (S : ∀ k, List (A.Γ k)) (i : I) : List (D i) := by
  classical
  exact if h : ∃ k, E.key k = i then
    h.choose_spec ▸ (S h.choose).map (E.code h.choose)
  else []

private theorem read (S : ∀ k, List (A.Γ k)) (k : A.K) :
    E.liftMem S (E.key k) = (S k).map (E.code k) := by
  have h : ∃ j, E.key j = E.key k := ⟨k, rfl⟩
  rw [liftMem, dif_pos h]
  have aux (j : A.K) (p : E.key j = E.key k) :
      (p ▸ (S j).map (E.code j) : List (D (E.key k))) = (S k).map (E.code k) := by
    obtain rfl := E.inj p
    rfl
  exact aux _ h.choose_spec

private theorem empty :
    E.liftMem (fun _ => []) = fun _ => [] := by
  funext i
  by_cases h : ∃ k, E.key k = i
  · obtain ⟨k, rfl⟩ := h
    rw [E.read]
    rfl
  · exact dif_neg h

variable [DecidableEq I]

private theorem write (S : ∀ k, List (A.Γ k)) (k : A.K) (s : List (A.Γ k)) :
    E.liftMem (update S k s) = update (E.liftMem S) (E.key k) (s.map (E.code k)) := by
  funext i
  by_cases h : ∃ j, E.key j = i
  · obtain ⟨j, rfl⟩ := h
    rw [E.read]
    by_cases e : j = k
    · subst j
      rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne (E.inj.ne e), E.read]
  · rw [update_of_ne (show i ≠ E.key k from fun e => h ⟨k, e.symm⟩)]
    simp only [liftMem, dif_neg h]

private theorem one (k : A.K) (s : List (A.Γ k)) :
    E.liftMem (single k s) = single (E.key k) (s.map (E.code k)) := by
  unfold single
  rw [E.write, E.empty]

end Layout

-- Each phase has its own labels and a retract of the combined finite state.
-- The first phase replaces halt by a jump to the second entry point.
private structure Phase (A : FinTM2) {I : Type} (D : I → Type) (L V : Type) where
  mem : Layout A D
  tag : A.Λ → L
  stop : Option L
  put : A.σ → V
  get : V → A.σ
  retract : LeftInverse get put

namespace Phase

variable {A : FinTM2} {I L V : Type} {D : I → Type} (P : Phase A D L V)

private def compile : Stmt A.Γ A.Λ A.σ → Stmt D L V
  | .push k f q => .push (P.mem.key k) (fun v => P.mem.code k (f (P.get v))) (compile q)
  | .peek k f q =>
    .peek (P.mem.key k) (fun v a => P.put (f (P.get v) (a.map (P.mem.code k).symm))) (compile q)
  | .pop k f q =>
    .pop (P.mem.key k) (fun v a => P.put (f (P.get v) (a.map (P.mem.code k).symm))) (compile q)
  | .load f q => .load (fun v => P.put (f (P.get v))) (compile q)
  | .branch f q r => .branch (fun v => f (P.get v)) (compile q) (compile r)
  | .goto f => .goto (fun v => P.tag (f (P.get v)))
  | .halt => match P.stop with
    | none => .halt
    | some l => .goto (fun _ => l)

private def liftCfg (c : Config A) : Cfg D L V where
  l := c.l.elim P.stop (fun l => some (P.tag l))
  var := P.put c.var
  stk := P.mem.liftMem c.stk

private theorem head {X Y : Type} (e : X ≃ Y) (s : List X) :
    (s.map e).head?.map e.symm = s.head? := by
  cases s <;> simp

variable [DecidableEq I]

private theorem aux (q : Stmt A.Γ A.Λ A.σ) (v : A.σ) (S : ∀ k, List (A.Γ k)) :
    stepAux (P.compile q) (P.put v) (P.mem.liftMem S) = P.liftCfg (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    rw [compile, stepAux, stepAux, P.retract v, P.mem.read, ← ih, P.mem.write, List.map_cons]
  | peek k f q ih =>
    rw [compile, stepAux, stepAux, P.retract v, P.mem.read, head, ih]
  | pop k f q ih =>
    rw [compile, stepAux, stepAux, P.retract v, P.mem.read, head, ← ih, P.mem.write,
      List.map_tail]
  | load f q ih => rw [compile, stepAux, stepAux, P.retract v, ih]
  | branch f q r ih jh =>
    rw [compile, stepAux, stepAux, P.retract v]
    cases f v
    · exact jh _ _
    · exact ih _ _
  | goto f =>
    rw [compile, stepAux, P.retract v]
    rfl
  | halt =>
    rw [compile, stepAux, liftCfg]
    cases P.stop <;> rfl

private theorem simulate (M : L → Stmt D L V)
    (hM : ∀ l, M (P.tag l) = P.compile (A.m l)) {n : ℕ} {x y : Config A}
    (h : Runs (step A.m) n x y) :
    Runs (step M) n (P.liftCfg x) (P.liftCfg y) := by
  apply mapRuns P.liftCfg _ h
  rintro ⟨_ | l, v, S⟩ z hz
  · contradiction
  have e : stepAux (A.m l) v S = z := Option.some.inj hz
  change some (stepAux (M (P.tag l)) (P.put v) (P.mem.liftMem S)) = _
  rw [hM, P.aux, e]

end Phase

-- The first output stack doubles as the second input stack. Packaging the stack
-- index with its alphabet equivalence also covers machines whose input is their output.
private abbrev Letters (A B : FinTM2) : A.K ⊕ B.K → Type := Sum.elim A.Γ B.Γ

private def leftPhase (A B : FinTM2) :
    Phase A (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) where
  mem := ⟨Sum.inl, Sum.inl_injective, fun _ => Equiv.refl _⟩
  tag := Sum.inl
  stop := some (.inr B.main)
  put v := (v, B.initialState)
  get := Prod.fst
  retract _ := rfl

section
variable (A B : FinTM2) (e : A.Γ A.k₁ ≃ B.Γ B.k₀)

private def slot (k : B.K) : Σ i, B.Γ k ≃ Letters A B i :=
  if h : k = B.k₀ then ⟨.inl A.k₁, h.symm ▸ e.symm⟩
  else ⟨.inr k, Equiv.refl _⟩

private theorem slotInj : Injective (fun k => (slot A B e k).1) := by
  intro i j h
  by_cases hi : i = B.k₀ <;> by_cases hj : j = B.k₀
  · exact hi.trans hj.symm
  · simp [slot, hi, hj] at h
  · simp [slot, hi, hj] at h
  · simpa [slot, hi, hj] using h

private def rightPhase : Phase B (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ) where
  mem := ⟨fun k => (slot A B e k).1, slotInj A B e, fun k => (slot A B e k).2⟩
  tag := Sum.inr
  stop := none
  put v := (A.initialState, v)
  get := Prod.snd
  retract _ := rfl

private def program : A.Λ ⊕ B.Λ → Stmt (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ)
  | .inl l => (leftPhase A B).compile (A.m l)
  | .inr l => (rightPhase A B e).compile (B.m l)

private def combined : FinTM2 :=
  letI := A.kFin
  letI := B.kFin
  letI := A.ΛFin
  letI := B.ΛFin
  letI := A.σFin
  letI := B.σFin
  { K := A.K ⊕ B.K
    k₀ := .inl A.k₀
    k₁ := (rightPhase A B e).mem.key B.k₁
    Γ := Letters A B
    Λ := A.Λ ⊕ B.Λ
    main := .inl A.main
    σ := A.σ × B.σ
    initialState := (A.initialState, B.initialState)
    Γk₀Fin := A.Γk₀Fin
    m := program A B e }

private theorem startEq (s : List (A.Γ A.k₀)) :
    (leftPhase A B).liftCfg (initList A s) = initList (combined A B e) s := by
  erw [initEq, initEq]
  simp only [Phase.liftCfg, Layout.one]
  exact congrArg (fun t : List (A.Γ A.k₀) =>
    (⟨some (.inl A.main), (A.initialState, B.initialState),
      single (D := Letters A B) (.inl A.k₀) t⟩ :
      Cfg (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ))) (List.map_id s)

private theorem bridgeEq (s : List (A.Γ A.k₁)) :
    (leftPhase A B).liftCfg (haltList A s) =
      (rightPhase A B e).liftCfg (initList B (s.map e)) := by
  rw [haltEq, initEq]
  simp only [Phase.liftCfg, Layout.one]
  change (⟨some (.inr B.main), (A.initialState, B.initialState),
    single (D := Letters A B) (.inl A.k₁) (s.map id)⟩ :
    Cfg (Letters A B) (A.Λ ⊕ B.Λ) (A.σ × B.σ)) =
    ⟨some (.inr B.main), (A.initialState, B.initialState),
      single (D := Letters A B) (slot A B e B.k₀).1 ((s.map e).map (slot A B e B.k₀).2)⟩
  rw [slot, dif_pos rfl]
  simp [Function.comp_def]
  exact congrArg (fun t : List (A.Γ A.k₁) => single (D := Letters A B) (.inl A.k₁) t)
    (show s = s.map (fun x => e.symm (e x)) by simp)

private theorem finishEq (s : List (B.Γ B.k₁)) :
    (rightPhase A B e).liftCfg (haltList B s) =
      haltList (combined A B e) (s.map ((rightPhase A B e).mem.code B.k₁)) := by
  rw [haltEq, haltEq]
  simp only [Phase.liftCfg, Layout.one]
  rfl

private theorem chain {m n : ℕ} {s : List (A.Γ A.k₀)} {t : List (A.Γ A.k₁)}
    {u : List (B.Γ B.k₁)}
    (h : Runs (step A.m) m (initList A s) (haltList A t))
    (j : Runs (step B.m) n (initList B (t.map e)) (haltList B u)) :
    Runs (step (program A B e)) (n + m) (initList (combined A B e) s)
      (haltList (combined A B e) (u.map ((rightPhase A B e).mem.code B.k₁))) := by
  have h₁ := (leftPhase A B).simulate (program A B e) (fun _ => rfl) h
  have h₂ := (rightPhase A B e).simulate (program A B e) (fun _ => rfl) j
  rw [startEq A B e, bridgeEq A B e] at h₁
  rw [finishEq A B e] at h₂
  unfold Runs at *
  rw [iterate_add_apply, h₁, h₂]

end

private theorem lengthBound (A : FinTM2) {s : List (A.Γ A.k₀)} {t : List (A.Γ A.k₁)}
    {n : ℕ} (h : Runs (step A.m) n (initList A s) (haltList A t)) :
    t.length ≤ s.length + rate A * n := by
  have b := boundRun A A.k₁ h
  rw [haltEq, initEq] at b
  change (single A.k₁ t A.k₁).length ≤ (single A.k₀ s A.k₁).length + rate A * n at b
  unfold single at b
  rw [update_self] at b
  refine b.trans (Nat.add_le_add_right ?_ _)
  generalize A.k₁ = k
  by_cases he : k = A.k₀
  · subst k
    rw [update_self]
  · rw [update_of_ne he]
    exact Nat.zero_le _

private theorem outputRun {A : FinTM2} {s : List (A.Γ A.k₀)} {t : List (A.Γ A.k₁)}
    {m : ℕ} (h : TM2OutputsInTime A s (some t) m) :
    Runs (step A.m) h.steps (initList A s) (haltList A t) :=
  h.evals_in_steps

private theorem exchange {X Y Z : Type} (a : X ≃ Z) (b : Y ≃ Z) (s : List Z) :
    (s.map a.invFun).map (a.trans b.symm) = s.map b.invFun := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  exact congrArg b.invFun (a.apply_symm_apply x)

-- The second time bound is evaluated at an upper bound for the length of the
-- intermediate word. All coefficients are natural numbers.
private theorem compose {α β γ X₁ X₂ X₃ : Type} {ea : α → List X₁} {eb : β → List X₂}
    {ec : γ → List X₃} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  let e := hf.outputAlphabet.trans hg.inputAlphabet.symm
  let out := (rightPhase hf.tm hg.tm e).mem.code hg.tm.k₁
  refine ⟨{
    tm := combined hf.tm hg.tm e
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := out.symm.trans hg.outputAlphabet
    time := hg.time.comp (X + C (rate hf.tm) * hf.time) + hf.time
    outputsFun := ?_ }⟩
  intro a
  let t₁ := hf.outputsFun a
  let t₂ := hg.outputsFun (f a)
  refine ⟨⟨t₂.steps + t₁.steps, ?_⟩, ?_⟩
  · have h := outputRun t₁
    have j := outputRun t₂
    conv at j =>
      arg 3
      rw [← exchange hf.outputAlphabet hg.inputAlphabet]
    have r := chain hf.tm hg.tm e h j
    erw [List.map_map] at r
    exact r
  · rw [eval_add, eval_comp, eval_add, eval_X, eval_mul, eval_C]
    refine Nat.add_le_add (t₂.steps_le_m.trans (evalMono hg.time ?_)) t₁.steps_le_m
    have h := lengthBound hf.tm (outputRun t₁)
    rw [List.length_map, List.length_map] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t₁.steps_le_m) _)

end

end BeltwayComp

theorem OMA.solution : OMA.R_beltway_ring_distances_polynomial_time_R1.H2 := by
  constructor <;> rintro f g ⟨hf⟩ ⟨hg⟩ <;> exact BeltwayComp.compose hf hg
