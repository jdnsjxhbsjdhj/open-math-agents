import OMAReductions.R_mo_477770_R1

-- Step mo-477770.R1.H2: hypothesis H2 of reduction mo-477770.R1
-- Credit: @ordinarybob

namespace OMA.P_mo_477770_R1_H2

open Turing StateTransition Finset OMA.S_mo_477770

/-! ### Part 1: LSB-first binary addition on `encodeRank` -/

def addBitsAux : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, a :: as, [] => xor a c :: addBitsAux (a && c) as []
  | c, [], b :: bs => xor b c :: addBitsAux (b && c) [] bs
  | c, a :: as, b :: bs =>
      xor a (xor b c) :: addBitsAux ((a && b) || (c && (a || b))) as bs

lemma addBitsAux_length_le (c : Bool) (as bs : List Bool) :
    (addBitsAux c as bs).length ≤ max as.length bs.length + 1 := by
  induction as generalizing c bs with
  | nil =>
    induction bs generalizing c with
    | nil => cases c <;> simp [addBitsAux]
    | cons b bs ihb =>
      simp only [addBitsAux, List.length_cons, List.length_nil, Nat.zero_max]
      have h := ihb (b && c)
      simp only [List.length_nil, Nat.zero_max] at h
      omega
  | cons a as iha =>
    cases bs with
    | nil =>
      simp only [addBitsAux, List.length_cons, List.length_nil, Nat.max_zero]
      have h := iha (a && c) []
      simp only [List.length_nil, Nat.max_zero] at h
      omega
    | cons b bs =>
      simp only [addBitsAux, List.length_cons]
      have h := iha ((a && b) || (c && (a || b))) bs
      omega

lemma encodeRank_zero : encodeRank 0 = [] := by
  simp [encodeRank]

lemma encodeRank_pos {k : ℕ} (hk : 0 < k) :
    encodeRank k = (k % 2 == 1) :: encodeRank (k / 2) := by
  unfold encodeRank
  rw [Nat.digits_def' (by norm_num) hk]
  rfl

lemma encodeRank_one : encodeRank 1 = [true] := by
  rw [encodeRank_pos (by norm_num)]
  simp [encodeRank_zero]

lemma addBitsAux_encodeRank :
    ∀ (s : ℕ) (m n : ℕ) (c : Bool), m + n ≤ s →
      addBitsAux c (encodeRank m) (encodeRank n) = encodeRank (m + n + c.toNat) := by
  intro s
  induction s with
  | zero =>
    intro m n c hmn
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    cases c
    · simp [encodeRank_zero, addBitsAux]
    · simp [encodeRank_zero, encodeRank_one, addBitsAux]
  | succ s ih =>
    intro m n c hmn
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm; subst hn
        cases c
        · simp [encodeRank_zero, addBitsAux]
        · simp [encodeRank_zero, encodeRank_one, addBitsAux]
      · subst hm
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        rw [encodeRank_zero, encodeRank_pos hn_pos, addBitsAux]
        have hsum_pos : 0 < 0 + n + c.toNat := by omega
        rw [encodeRank_pos hsum_pos]
        have hlt : 0 + n / 2 ≤ s := by omega
        have hrec := ih 0 (n / 2) ((n % 2 == 1) && c) hlt
        rw [encodeRank_zero] at hrec
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        have hbit : xor (n % 2 == 1) c = ((0 + n + c.toNat) % 2 == 1) := by
          cases c <;> rcases hmod with h | h <;> simp [h, Nat.add_mod]
        have hdiv : 0 + n / 2 + ((n % 2 == 1) && c).toNat = (0 + n + c.toNat) / 2 := by
          cases c <;> rcases hmod with h | h <;> simp [h] <;> omega
        rw [hrec, hbit, hdiv]
    · by_cases hn : n = 0
      · subst hn
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        rw [encodeRank_zero, encodeRank_pos hm_pos, addBitsAux]
        have hsum_pos : 0 < m + 0 + c.toNat := by omega
        rw [encodeRank_pos hsum_pos]
        have hlt : m / 2 + 0 ≤ s := by omega
        have hrec := ih (m / 2) 0 ((m % 2 == 1) && c) hlt
        rw [encodeRank_zero] at hrec
        have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
        have hbit : xor (m % 2 == 1) c = ((m + 0 + c.toNat) % 2 == 1) := by
          cases c <;> rcases hmod with h | h <;> simp [h, Nat.add_mod]
        have hdiv : m / 2 + 0 + ((m % 2 == 1) && c).toNat = (m + 0 + c.toNat) / 2 := by
          cases c <;> rcases hmod with h | h <;> simp [h] <;> omega
        rw [hrec, hbit, hdiv]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        rw [encodeRank_pos hm_pos, encodeRank_pos hn_pos, addBitsAux]
        have hsum_pos : 0 < m + n + c.toNat := by omega
        rw [encodeRank_pos hsum_pos]
        set a := (m % 2 == 1)
        set b := (n % 2 == 1)
        set c' := (a && b) || (c && (a || b))
        have hlt : m / 2 + n / 2 ≤ s := by omega
        have hrec := ih (m / 2) (n / 2) c' hlt
        have hm2 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
        have hn2 : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        have hbit : xor a (xor b c) = ((m + n + c.toNat) % 2 == 1) := by
          cases c <;> rcases hm2 with h1 | h1 <;> rcases hn2 with h2 | h2 <;>
            simp [a, b, h1, h2, Nat.add_mod]
        have hdiv : m / 2 + n / 2 + c'.toNat = (m + n + c.toNat) / 2 := by
          cases c <;> rcases hm2 with h1 | h1 <;> rcases hn2 with h2 | h2 <;>
            simp [a, b, c', h1, h2] <;> omega
        rw [hrec, hbit, hdiv]

/-! ### Part 2: Stack length growth bound for any `FinTM2` -/

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushCount q
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => max (pushCount q₁) (pushCount q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k₀ : K) :
    ((TM2.stepAux q v S).stk k₀).length ≤ (S k₀).length + pushCount q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h := ih v (Function.update S k (f v :: S k))
    by_cases hk : k₀ = k
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · rw [Function.update_of_ne hk] at h
      omega
  | peek k f q ih =>
    simpa [TM2.stepAux, pushCount] using ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    by_cases hk : k₀ = k
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · rw [Function.update_of_ne hk] at h
      omega
  | load f q ih =>
    simpa [TM2.stepAux, pushCount] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · simp only [Bool.cond_false]
      exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [Bool.cond_true]
      exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup (fun l : tm.Λ => pushCount (tm.m l))

lemma pushCount_le_maxPush (tm : FinTM2) (l : tm.Λ) :
    pushCount (tm.m l) ≤ maxPush tm :=
  Finset.le_sup (f := fun l : tm.Λ => pushCount (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma iterate_step_none {α : Type*} (step : α → Option α) :
    ∀ s : ℕ, (flip bind step)^[s] none = none
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply]
    exact iterate_step_none step s

lemma iterate_step_stk_length_le (tm : FinTM2) :
    ∀ (s : ℕ) (c₁ c₂ : tm.Cfg) (k₀ : tm.K),
      (flip bind tm.step)^[s] (some c₁) = some c₂ →
      (c₂.stk k₀).length ≤ (c₁.stk k₀).length + s * maxPush tm := by
  intro s
  induction s with
  | zero =>
    intro c₁ c₂ k₀ h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simp
  | succ s ih =>
    intro c₁ c₂ k₀ h
    rw [Function.iterate_succ_apply] at h
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases l₁ with
    | none =>
      have : (flip bind tm.step) (some ⟨none, v₁, S₁⟩) = none := rfl
      rw [this, iterate_step_none] at h
      cases h
    | some l =>
      have hstep : (flip bind tm.step) (some ⟨some l, v₁, S₁⟩) =
          some (TM2.stepAux (tm.m l) v₁ S₁) := rfl
      rw [hstep] at h
      have hrest := ih (TM2.stepAux (tm.m l) v₁ S₁) c₂ k₀ h
      have h1 := stepAux_stk_length_le (tm.m l) v₁ S₁ k₀
      have h2 := pushCount_le_maxPush tm l
      have hmul : (s + 1) * maxPush tm = s * maxPush tm + maxPush tm := Nat.succ_mul s _
      change (c₂.stk k₀).length ≤ (S₁ k₀).length + (s + 1) * maxPush tm
      omega

lemma length_dite_eq {K : Type} [DecidableEq K] {Γ : K → Type}
    (k k₀ : K) (l : List (Γ k₀)) :
    (dite (k = k₀) (fun h => by rw [h]; exact l) (fun _ => ([] : List (Γ k)))).length ≤
      l.length := by
  split_ifs with h
  · subst h; rfl
  · simp

lemma output_length_bound {f : List Bool → ℕ}
    (cf : TM2ComputableInPolyTime id encodeRank f) (q : List Bool) :
    (encodeRank (f q)).length ≤ q.length + cf.time.eval q.length * maxPush cf.tm := by
  have hout := cf.outputsFun q
  have hlen := iterate_step_stk_length_le cf.tm hout.steps
    (initList cf.tm (q.map cf.inputAlphabet.symm))
    (haltList cf.tm ((encodeRank (f q)).map cf.outputAlphabet.symm))
    cf.tm.k₁ hout.evals_in_steps
  have h1 : ((haltList cf.tm ((encodeRank (f q)).map cf.outputAlphabet.symm)).stk cf.tm.k₁).length =
      (encodeRank (f q)).length := by
    simp [haltList]
  have h0 : ((initList cf.tm (q.map cf.inputAlphabet.symm)).stk cf.tm.k₁).length ≤ q.length := by
    have := length_dite_eq (Γ := cf.tm.Γ) cf.tm.k₁ cf.tm.k₀ (q.map cf.inputAlphabet.symm)
    simpa [initList] using this
  rw [h1] at hlen
  have hsteps := hout.steps_le_m
  have hmul : hout.steps * maxPush cf.tm ≤ cf.time.eval q.length * maxPush cf.tm :=
    Nat.mul_le_mul_right _ hsteps
  omega

/-! ### Part 3: Auxiliary `EvalsToInTime` combinators -/

def evalsToInTime_mono {α : Type*} {step : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime step a b m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime step a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

def evalsToInTime_one {α : Type*} {step : α → Option α} {a : α} {b : Option α}
    (h : step a = b) : EvalsToInTime step a b 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩

def evalsToInTime_step {α : Type*} {step : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (h1 : step a = some b) (h2 : EvalsToInTime step b c m) :
    EvalsToInTime step a c (m + 1) :=
  EvalsToInTime.trans step 1 m a b c (evalsToInTime_one h1) h2

/-! ### Part 4: The wrapper `FinTM2` construction -/

inductive AuxK : Type
  | rem
  | pref
  | tmp
  | acc
  deriving DecidableEq

def auxKEquiv : AuxK ≃ Fin 4 where
  toFun
    | .rem => 0
    | .pref => 1
    | .tmp => 2
    | .acc => 3
  invFun
    | ⟨0, _⟩ => .rem
    | ⟨1, _⟩ => .pref
    | ⟨2, _⟩ => .tmp
    | ⟨3, _⟩ => .acc
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype AuxK := Fintype.ofEquiv (Fin 4) auxKEquiv.symm

inductive AuxL : Type
  | init
  | mainLoop
  | copyPref
  | restorePref
  | countRem
  | restoreRem
  | addLoop
  | revAcc
  | clearPref
  deriving DecidableEq

def auxLEquiv : AuxL ≃ Fin 9 where
  toFun
    | .init => 0
    | .mainLoop => 1
    | .copyPref => 2
    | .restorePref => 3
    | .countRem => 4
    | .restoreRem => 5
    | .addLoop => 6
    | .revAcc => 7
    | .clearPref => 8
  invFun
    | ⟨0, _⟩ => .init
    | ⟨1, _⟩ => .mainLoop
    | ⟨2, _⟩ => .copyPref
    | ⟨3, _⟩ => .restorePref
    | ⟨4, _⟩ => .countRem
    | ⟨5, _⟩ => .restoreRem
    | ⟨6, _⟩ => .addLoop
    | ⟨7, _⟩ => .revAcc
    | ⟨8, _⟩ => .clearPref
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype AuxL := Fintype.ofEquiv (Fin 9) auxLEquiv.symm

section BuildMachine

variable {f : List Bool → ℕ} (cf : TM2ComputableInPolyTime id encodeRank f)

abbrev WΓ : cf.tm.K ⊕ AuxK → Type
  | Sum.inl k => cf.tm.Γ k
  | Sum.inr _ => Bool
abbrev WΛ : Type := cf.tm.Λ ⊕ AuxL
abbrev Wσ : Type := cf.tm.σ × Option Bool × Option Bool × Bool

def initWσ : Wσ cf := (cf.tm.initialState, none, none, false)

def liftStmt : TM2.Stmt cf.tm.Γ cf.tm.Λ cf.tm.σ → TM2.Stmt (WΓ cf) (WΛ cf) (Wσ cf)
  | .push k g q => .push (Sum.inl k) (fun v => g v.1) (liftStmt q)
  | .peek k g q => .peek (Sum.inl k) (fun v o => (g v.1 o, v.2)) (liftStmt q)
  | .pop k g q => .pop (Sum.inl k) (fun v o => (g v.1 o, v.2)) (liftStmt q)
  | .load g q => .load (fun v => (g v.1, v.2)) (liftStmt q)
  | .branch g q₁ q₂ => .branch (fun v => g v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto g => .goto (fun v => Sum.inl (g v.1))
  | .halt => .goto (fun _ => Sum.inr .addLoop)

def auxProg : AuxL → TM2.Stmt (WΓ cf) (WΛ cf) (Wσ cf)
  | .init =>
      .push (Sum.inr .acc) (fun _ => true) <|
        .goto (fun _ => Sum.inr .mainLoop)
  | .mainLoop =>
      .pop (Sum.inr .rem) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.branch (fun v => v.2.1.getD false)
            (.push (Sum.inl cf.tm.k₀) (fun _ => cf.inputAlphabet.symm false) <|
              .goto (fun _ => Sum.inr .copyPref))
            (.push (Sum.inr .pref) (fun _ => false) <|
              .goto (fun _ => Sum.inr .mainLoop)))
          (.goto (fun _ => Sum.inr .clearPref))
  | .copyPref =>
      .pop (Sum.inr .pref) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inl cf.tm.k₀) (fun v => cf.inputAlphabet.symm (v.2.1.getD false)) <|
            .push (Sum.inr .tmp) (fun v => v.2.1.getD false) <|
            .goto (fun _ => Sum.inr .copyPref))
          (.push (Sum.inl cf.tm.k₀) (fun _ => cf.inputAlphabet.symm false) <|
            .goto (fun _ => Sum.inr .restorePref))
  | .restorePref =>
      .pop (Sum.inr .tmp) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .pref) (fun v => v.2.1.getD false) <|
            .push (Sum.inl cf.tm.k₀) (fun _ => cf.inputAlphabet.symm true) <|
            .goto (fun _ => Sum.inr .restorePref))
          (.push (Sum.inl cf.tm.k₀) (fun _ => cf.inputAlphabet.symm true) <|
            .goto (fun _ => Sum.inr .countRem))
  | .countRem =>
      .pop (Sum.inr .rem) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .tmp) (fun v => v.2.1.getD false) <|
            .push (Sum.inl cf.tm.k₀) (fun _ => cf.inputAlphabet.symm true) <|
            .goto (fun _ => Sum.inr .countRem))
          (.goto (fun _ => Sum.inr .restoreRem))
  | .restoreRem =>
      .pop (Sum.inr .tmp) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .rem) (fun v => v.2.1.getD false) <|
            .goto (fun _ => Sum.inr .restoreRem))
          (.push (Sum.inr .pref) (fun _ => true) <|
            .load (fun _ => initWσ cf) <|
            .goto (fun _ => Sum.inl cf.tm.main))
  | .addLoop =>
      .pop (Sum.inr .acc) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .pop (Sum.inl cf.tm.k₁) (fun v o => (v.1, v.2.1, o.map cf.outputAlphabet, v.2.2.2)) <|
          .branch (fun v => v.2.1.isSome || v.2.2.1.isSome)
            (.push (Sum.inr .tmp)
                (fun v => xor (v.2.1.getD false) (xor (v.2.2.1.getD false) v.2.2.2)) <|
              .load (fun v =>
                let a := v.2.1.getD false
                let b := v.2.2.1.getD false
                let c := v.2.2.2
                (v.1, none, none, (a && b) || (c && (a || b)))) <|
              .goto (fun _ => Sum.inr .addLoop))
            (.branch (fun v => v.2.2.2)
              (.push (Sum.inr .tmp) (fun _ => true) <|
                .load (fun v => (v.1, none, none, false)) <|
                .goto (fun _ => Sum.inr .revAcc))
              (.load (fun v => (v.1, none, none, false)) <|
                .goto (fun _ => Sum.inr .revAcc)))
  | .revAcc =>
      .pop (Sum.inr .tmp) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.push (Sum.inr .acc) (fun v => v.2.1.getD false) <|
            .goto (fun _ => Sum.inr .revAcc))
          (.goto (fun _ => Sum.inr .mainLoop))
  | .clearPref =>
      .pop (Sum.inr .pref) (fun v o => (v.1, o, v.2.2.1, v.2.2.2)) <|
        .branch (fun v => v.2.1.isSome)
          (.goto (fun _ => Sum.inr .clearPref))
          (.load (fun _ => initWσ cf) <| .halt)

def wrapTM : FinTM2 where
  K := cf.tm.K ⊕ AuxK
  kDecidableEq := inferInstance
  kFin := letI := cf.tm.kFin; inferInstance
  k₀ := Sum.inr .rem
  k₁ := Sum.inr .acc
  Γ := WΓ cf
  Λ := WΛ cf
  main := Sum.inr .init
  ΛFin := letI := cf.tm.ΛFin; inferInstance
  σ := Wσ cf
  initialState := initWσ cf
  σFin := letI := cf.tm.σFin; inferInstance
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := fun
    | Sum.inl l => liftStmt cf (cf.tm.m l)
    | Sum.inr l => auxProg cf l

def mkAuxStk (r p t a : List Bool) : AuxK → List Bool
  | .rem => r
  | .pref => p
  | .tmp => t
  | .acc => a

def mkStk (S : ∀ k : cf.tm.K, List (cf.tm.Γ k)) (r p t a : List Bool) :
    ∀ k : cf.tm.K ⊕ AuxK, List (WΓ cf k)
  | Sum.inl k => S k
  | Sum.inr k => mkAuxStk r p t a k

def emptyTmStk : ∀ k : cf.tm.K, List (cf.tm.Γ k) := fun _ => []

def singleTmStk (k₀ : cf.tm.K) (l : List (cf.tm.Γ k₀)) :
    ∀ k : cf.tm.K, List (cf.tm.Γ k) := fun k =>
  if h : k = k₀ then (by rw [h]; exact l) else []

lemma wrapTM_step_aux (l : AuxL) (v : Wσ cf) (S : ∀ k : cf.tm.K ⊕ AuxK, List (WΓ cf k)) :
    (wrapTM cf).step ⟨some (Sum.inr l), v, S⟩ =
      some (TM2.stepAux (auxProg cf l) v S) := rfl

lemma wrapTM_step_tm (l : cf.tm.Λ) (v : Wσ cf) (S : ∀ k : cf.tm.K ⊕ AuxK, List (WΓ cf k)) :
    (wrapTM cf).step ⟨some (Sum.inl l), v, S⟩ =
      some (TM2.stepAux (liftStmt cf (cf.tm.m l)) v S) := rfl

lemma update_mkStk_inl (S : ∀ k, List (cf.tm.Γ k)) (r p t a : List Bool)
    (k : cf.tm.K) (val : List (cf.tm.Γ k)) :
    Function.update (mkStk cf S r p t a) (Sum.inl k) val =
      mkStk cf (Function.update S k val) r p t a := by
  funext j
  cases j with
  | inl k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  | inr k' =>
    simp [Function.update, mkStk]

lemma update_mkStk_rem (S : ∀ k, List (cf.tm.Γ k)) (r r' p t a : List Bool) :
    Function.update (mkStk cf S r p t a) (Sum.inr .rem) r' =
      mkStk cf S r' p t a := by
  funext j
  cases j with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk, mkAuxStk]

lemma update_mkStk_pref (S : ∀ k, List (cf.tm.Γ k)) (r p p' t a : List Bool) :
    Function.update (mkStk cf S r p t a) (Sum.inr .pref) p' =
      mkStk cf S r p' t a := by
  funext j
  cases j with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk, mkAuxStk]

lemma update_mkStk_tmp (S : ∀ k, List (cf.tm.Γ k)) (r p t t' a : List Bool) :
    Function.update (mkStk cf S r p t a) (Sum.inr .tmp) t' =
      mkStk cf S r p t' a := by
  funext j
  cases j with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk, mkAuxStk]

lemma update_mkStk_acc (S : ∀ k, List (cf.tm.Γ k)) (r p t a a' : List Bool) :
    Function.update (mkStk cf S r p t a) (Sum.inr .acc) a' =
      mkStk cf S r p t a' := by
  funext j
  cases j with
  | inl _ => simp [Function.update, mkStk]
  | inr k => cases k <;> simp [Function.update, mkStk, mkAuxStk]

lemma update_singleTmStk_self (k₀ : cf.tm.K) (l l' : List (cf.tm.Γ k₀)) :
    Function.update (singleTmStk cf k₀ l) k₀ l' = singleTmStk cf k₀ l' := by
  funext k
  by_cases h : k = k₀
  · subst h; simp [singleTmStk]
  · simp [singleTmStk, h]

lemma singleTmStk_nil (k₀ : cf.tm.K) : singleTmStk cf k₀ [] = emptyTmStk cf := by
  funext k
  unfold singleTmStk emptyTmStk
  split_ifs with h
  · subst h; rfl
  · rfl

lemma singleTmStk_self (k₀ : cf.tm.K) (l : List (cf.tm.Γ k₀)) :
    singleTmStk cf k₀ l k₀ = l := by
  simp [singleTmStk]

lemma emptyTmStk_apply (k : cf.tm.K) : emptyTmStk cf k = [] := rfl

lemma update_emptyTmStk_nil (k : cf.tm.K) :
    Function.update (emptyTmStk cf) k [] = emptyTmStk cf := by
  funext j
  by_cases h : j = k
  · subst h; simp [Function.update, emptyTmStk]
  · simp [Function.update, emptyTmStk, h]

/-! ### Part 5: Subroutine simulation for `cf.tm` inside `wrapTM` -/

def embedCfg (r p t a : List Bool) (c : cf.tm.Cfg) : (wrapTM cf).Cfg where
  l := match c.l with
    | some l => some (Sum.inl l)
    | none => some (Sum.inr .addLoop)
  var := (c.var, none, none, false)
  stk := mkStk cf c.stk r p t a

lemma liftStmt_stepAux (r p t a : List Bool) :
    ∀ (q : TM2.Stmt cf.tm.Γ cf.tm.Λ cf.tm.σ) (v : cf.tm.σ)
      (S : ∀ k, List (cf.tm.Γ k)),
      TM2.stepAux (liftStmt cf q) (v, none, none, false) (mkStk cf S r p t a) =
      embedCfg cf r p t a (TM2.stepAux q v S) := by
  intro q
  induction q with
  | push k g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux]
    have hstk : mkStk cf S r p t a (Sum.inl k) = S k := rfl
    rw [hstk, update_mkStk_inl]
    exact ih v _
  | peek k g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux]
    exact ih (g v (S k).head?) S
  | pop k g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux]
    have hstk : mkStk cf S r p t a (Sum.inl k) = S k := rfl
    rw [hstk, update_mkStk_inl]
    exact ih (g v (S k).head?) _
  | load g q ih =>
    intro v S
    simp only [liftStmt, TM2.stepAux]
    exact ih (g v) S
  | branch g q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [liftStmt, TM2.stepAux]
    cases g v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto g =>
    intro v S
    rfl
  | halt =>
    intro v S
    rfl

lemma sim_tm (r p t a : List Bool) :
    ∀ (s : ℕ) (c₁ c₂ : cf.tm.Cfg),
      (flip bind cf.tm.step)^[s] (some c₁) = some c₂ →
      (flip bind (wrapTM cf).step)^[s] (some (embedCfg cf r p t a c₁)) =
        some (embedCfg cf r p t a c₂) := by
  intro s
  induction s with
  | zero =>
    intro c₁ c₂ h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    rfl
  | succ s ih =>
    intro c₁ c₂ h
    rw [Function.iterate_succ_apply] at h ⊢
    rcases c₁ with ⟨l₁, v₁, S₁⟩
    cases l₁ with
    | none =>
      have : (flip bind cf.tm.step) (some ⟨none, v₁, S₁⟩) = none := rfl
      rw [this, iterate_step_none] at h
      cases h
    | some l =>
      have h1 : (flip bind cf.tm.step) (some ⟨some l, v₁, S₁⟩) =
          some (TM2.stepAux (cf.tm.m l) v₁ S₁) := rfl
      rw [h1] at h
      have h2 : (flip bind (wrapTM cf).step) (some (embedCfg cf r p t a ⟨some l, v₁, S₁⟩)) =
          some (embedCfg cf r p t a (TM2.stepAux (cf.tm.m l) v₁ S₁)) := by
        change (wrapTM cf).step ⟨some (Sum.inl l), (v₁, none, none, false), mkStk cf S₁ r p t a⟩ = _
        rw [wrapTM_step_tm, liftStmt_stepAux]
        rfl
      rw [h2]
      exact ih _ c₂ h

def eval_tm_subroutine (r p a : List Bool) (q : List Bool) :
    EvalsToInTime (wrapTM cf).step
      ⟨some (Sum.inl cf.tm.main), initWσ cf,
        mkStk cf (singleTmStk cf cf.tm.k₀ (q.map cf.inputAlphabet.symm)) r p [] a⟩
      (some ⟨some (Sum.inr .addLoop), initWσ cf,
        mkStk cf (singleTmStk cf cf.tm.k₁ ((encodeRank (f q)).map cf.outputAlphabet.symm)) r p [] a⟩)
      (cf.time.eval q.length) := by
  let hout := cf.outputsFun q
  have hsim := sim_tm cf r p [] a hout.steps
    (initList cf.tm (q.map cf.inputAlphabet.symm))
    (haltList cf.tm ((encodeRank (f q)).map cf.outputAlphabet.symm))
    hout.evals_in_steps
  have hinit : embedCfg cf r p [] a (initList cf.tm (q.map cf.inputAlphabet.symm)) =
      ⟨some (Sum.inl cf.tm.main), initWσ cf,
        mkStk cf (singleTmStk cf cf.tm.k₀ (q.map cf.inputAlphabet.symm)) r p [] a⟩ := by
    rfl
  have hhalt : embedCfg cf r p [] a
      (haltList cf.tm ((encodeRank (f q)).map cf.outputAlphabet.symm)) =
      ⟨some (Sum.inr .addLoop), initWσ cf,
        mkStk cf (singleTmStk cf cf.tm.k₁ ((encodeRank (f q)).map cf.outputAlphabet.symm))
          r p [] a⟩ := by
    rfl
  rw [hinit, hhalt] at hsim
  exact ⟨⟨hout.steps, hsim⟩, hout.steps_le_m⟩

/-! ### Part 6: Loop lemmas for each auxiliary phase -/

def eval_copyPref (r a : List Bool) :
    ∀ (p t : List Bool) (q0 : List (cf.tm.Γ cf.tm.k₀)) (v : Wσ cf),
      Σ v' : Wσ cf,
        EvalsToInTime (wrapTM cf).step
          ⟨some (Sum.inr .copyPref), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) r p t a⟩
          (some ⟨some (Sum.inr .restorePref), v',
            mkStk cf (singleTmStk cf cf.tm.k₀
              (cf.inputAlphabet.symm false :: (p.reverse.map cf.inputAlphabet.symm ++ q0)))
              r [] (p.reverse ++ t) a⟩)
          (p.length + 1)
  | [], t, q0, v =>
      ⟨(v.1, none, v.2.2.1, v.2.2.2), evalsToInTime_one (by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, update_mkStk_pref, update_mkStk_inl,
          singleTmStk_self, update_singleTmStk_self, List.reverse_nil, List.map_nil,
          List.nil_append]
        rfl)⟩
  | c :: ps, t, q0, v => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .copyPref), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) r (c :: ps) t a⟩ =
          some ⟨some (Sum.inr .copyPref), (v.1, some c, v.2.2.1, v.2.2.2),
            mkStk cf (singleTmStk cf cf.tm.k₀ (cf.inputAlphabet.symm c :: q0)) r ps (c :: t) a⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_pref,
          update_mkStk_inl, update_mkStk_tmp, singleTmStk_self, update_singleTmStk_self]
        rfl
      let ⟨v', hrest⟩ := eval_copyPref r a ps (c :: t) (cf.inputAlphabet.symm c :: q0)
        (v.1, some c, v.2.2.1, v.2.2.2)
      refine ⟨v', ?_⟩
      let h := evalsToInTime_step hstep hrest
      have hq : (c :: ps).reverse.map cf.inputAlphabet.symm ++ q0 =
          ps.reverse.map cf.inputAlphabet.symm ++ (cf.inputAlphabet.symm c :: q0) := by
        simp [List.reverse_cons, List.map_append, List.append_assoc]
      have ht : (c :: ps).reverse ++ t = ps.reverse ++ (c :: t) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hq, ht]
      exact h

def eval_restorePref (r a : List Bool) :
    ∀ (t p : List Bool) (q0 : List (cf.tm.Γ cf.tm.k₀)) (v : Wσ cf),
      Σ v' : Wσ cf,
        EvalsToInTime (wrapTM cf).step
          ⟨some (Sum.inr .restorePref), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) r p t a⟩
          (some ⟨some (Sum.inr .countRem), v',
            mkStk cf (singleTmStk cf cf.tm.k₀
              (List.replicate (t.length + 1) (cf.inputAlphabet.symm true) ++ q0))
              r (t.reverse ++ p) [] a⟩)
          (t.length + 1)
  | [], p, q0, v =>
      ⟨(v.1, none, v.2.2.1, v.2.2.2), evalsToInTime_one (by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, update_mkStk_tmp, update_mkStk_inl,
          singleTmStk_self, update_singleTmStk_self, List.length_nil, Nat.zero_add,
          List.replicate_one, List.singleton_append, List.reverse_nil, List.nil_append]
        rfl)⟩
  | c :: ts, p, q0, v => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .restorePref), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) r p (c :: ts) a⟩ =
          some ⟨some (Sum.inr .restorePref), (v.1, some c, v.2.2.1, v.2.2.2),
            mkStk cf (singleTmStk cf cf.tm.k₀ (cf.inputAlphabet.symm true :: q0))
              r (c :: p) ts a⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_tmp,
          update_mkStk_pref, update_mkStk_inl, singleTmStk_self, update_singleTmStk_self]
        rfl
      let ⟨v', hrest⟩ := eval_restorePref r a ts (c :: p) (cf.inputAlphabet.symm true :: q0)
        (v.1, some c, v.2.2.1, v.2.2.2)
      refine ⟨v', ?_⟩
      let h := evalsToInTime_step hstep hrest
      have hrep : List.replicate ((c :: ts).length + 1) (cf.inputAlphabet.symm true) ++ q0 =
          List.replicate (ts.length + 1) (cf.inputAlphabet.symm true) ++
            (cf.inputAlphabet.symm true :: q0) := by
        simp [List.replicate_succ', List.append_assoc]
      have hp : (c :: ts).reverse ++ p = ts.reverse ++ (c :: p) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrep, hp]
      exact h

def eval_countRem (p a : List Bool) :
    ∀ (r t : List Bool) (q0 : List (cf.tm.Γ cf.tm.k₀)) (v : Wσ cf),
      Σ v' : Wσ cf,
        EvalsToInTime (wrapTM cf).step
          ⟨some (Sum.inr .countRem), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) r p t a⟩
          (some ⟨some (Sum.inr .restoreRem), v',
            mkStk cf (singleTmStk cf cf.tm.k₀
              (List.replicate r.length (cf.inputAlphabet.symm true) ++ q0))
              [] p (r.reverse ++ t) a⟩)
          (r.length + 1)
  | [], t, q0, v =>
      ⟨(v.1, none, v.2.2.1, v.2.2.2), evalsToInTime_one (by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, update_mkStk_rem, List.length_nil,
          List.replicate_zero, List.nil_append, List.reverse_nil]
        rfl)⟩
  | c :: rs, t, q0, v => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .countRem), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) (c :: rs) p t a⟩ =
          some ⟨some (Sum.inr .countRem), (v.1, some c, v.2.2.1, v.2.2.2),
            mkStk cf (singleTmStk cf cf.tm.k₀ (cf.inputAlphabet.symm true :: q0))
              rs p (c :: t) a⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_rem,
          update_mkStk_tmp, update_mkStk_inl, singleTmStk_self, update_singleTmStk_self]
        rfl
      let ⟨v', hrest⟩ := eval_countRem p a rs (c :: t) (cf.inputAlphabet.symm true :: q0)
        (v.1, some c, v.2.2.1, v.2.2.2)
      refine ⟨v', ?_⟩
      let h := evalsToInTime_step hstep hrest
      have hrep : List.replicate (c :: rs).length (cf.inputAlphabet.symm true) ++ q0 =
          List.replicate rs.length (cf.inputAlphabet.symm true) ++
            (cf.inputAlphabet.symm true :: q0) := by
        simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
      have ht : (c :: rs).reverse ++ t = rs.reverse ++ (c :: t) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrep, ht]
      exact h

def eval_restoreRem (p a : List Bool) (q0 : List (cf.tm.Γ cf.tm.k₀)) :
    ∀ (t r : List Bool) (v : Wσ cf),
      EvalsToInTime (wrapTM cf).step
        ⟨some (Sum.inr .restoreRem), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) r p t a⟩
        (some ⟨some (Sum.inl cf.tm.main), initWσ cf,
          mkStk cf (singleTmStk cf cf.tm.k₀ q0) (t.reverse ++ r) (true :: p) [] a⟩)
        (t.length + 1)
  | [], r, v =>
      evalsToInTime_one (by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, update_mkStk_tmp, update_mkStk_pref,
          List.reverse_nil, List.nil_append]
        rfl)
  | c :: ts, r, v => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .restoreRem), v, mkStk cf (singleTmStk cf cf.tm.k₀ q0) r p (c :: ts) a⟩ =
          some ⟨some (Sum.inr .restoreRem), (v.1, some c, v.2.2.1, v.2.2.2),
            mkStk cf (singleTmStk cf cf.tm.k₀ q0) (c :: r) p ts a⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_tmp,
          update_mkStk_rem]
        rfl
      let hrest := eval_restoreRem p a q0 ts (c :: r) (v.1, some c, v.2.2.1, v.2.2.2)
      let h := evalsToInTime_step hstep hrest
      have hr : (c :: ts).reverse ++ r = ts.reverse ++ (c :: r) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hr]
      exact h

def eval_addLoop (r p : List Bool) :
    ∀ (as bs t : List Bool) (c : Bool) (v₁ : cf.tm.σ) (v₂ v₃ : Option Bool),
      EvalsToInTime (wrapTM cf).step
        ⟨some (Sum.inr .addLoop), (v₁, v₂, v₃, c),
          mkStk cf (singleTmStk cf cf.tm.k₁ (bs.map cf.outputAlphabet.symm)) r p t as⟩
        (some ⟨some (Sum.inr .revAcc), (v₁, none, none, false),
          mkStk cf (emptyTmStk cf) r p ((addBitsAux c as bs).reverse ++ t) []⟩)
        (max as.length bs.length + 1)
  | [], [], t, false, v₁, v₂, v₃ =>
      evalsToInTime_one (by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.map_nil, singleTmStk_nil,
          emptyTmStk_apply, List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
          Bool.or_self, Bool.cond_false, update_mkStk_acc, update_mkStk_inl, update_emptyTmStk_nil,
          addBitsAux, List.reverse_nil, List.nil_append]
        rfl)
  | [], [], t, true, v₁, v₂, v₃ =>
      evalsToInTime_one (by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.map_nil, singleTmStk_nil,
          emptyTmStk_apply, List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none,
          Bool.or_self, Bool.cond_false, Bool.cond_true, update_mkStk_acc, update_mkStk_inl,
          update_mkStk_tmp, update_emptyTmStk_nil, addBitsAux, List.reverse_singleton,
          List.singleton_append]
        rfl)
  | [], b :: bs, t, c, v₁, v₂, v₃ => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .addLoop), (v₁, v₂, v₃, c),
            mkStk cf (singleTmStk cf cf.tm.k₁ ((b :: bs).map cf.outputAlphabet.symm)) r p t []⟩ =
          some ⟨some (Sum.inr .addLoop), (v₁, none, none, b && c),
            mkStk cf (singleTmStk cf cf.tm.k₁ (bs.map cf.outputAlphabet.symm))
              r p (xor b c :: t) []⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.map_cons, singleTmStk_self,
          List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons, Option.map_some,
          Equiv.apply_symm_apply, Option.isSome_none, Option.isSome_some, Bool.false_or,
          Bool.cond_true, Option.getD_none, Option.getD_some, update_mkStk_acc, update_mkStk_inl,
          update_mkStk_tmp, update_singleTmStk_self]
        cases b <;> cases c <;> rfl
      let hrest := eval_addLoop r p [] bs (xor b c :: t) (b && c) v₁ none none
      let h := evalsToInTime_step hstep hrest
      have ht : (addBitsAux c [] (b :: bs)).reverse ++ t =
          (addBitsAux (b && c) [] bs).reverse ++ (xor b c :: t) := by
        simp [addBitsAux, List.reverse_cons, List.append_assoc]
      have hlen : max ([] : List Bool).length (b :: bs).length + 1 =
          max ([] : List Bool).length bs.length + 1 + 1 := by
        simp
      rw [ht, hlen]
      exact h
  | a :: as, [], t, c, v₁, v₂, v₃ => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .addLoop), (v₁, v₂, v₃, c),
            mkStk cf (singleTmStk cf cf.tm.k₁ ([].map cf.outputAlphabet.symm)) r p t (a :: as)⟩ =
          some ⟨some (Sum.inr .addLoop), (v₁, none, none, a && c),
            mkStk cf (singleTmStk cf cf.tm.k₁ ([].map cf.outputAlphabet.symm))
              r p (xor a c :: t) as⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.map_nil, singleTmStk_self,
          List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_some, Option.isSome_none, Bool.or_false, Bool.cond_true, Option.getD_some,
          Option.getD_none, Bool.false_xor, Bool.and_false, Bool.false_or, Bool.and_comm,
          update_mkStk_acc, update_mkStk_inl, update_mkStk_tmp, update_singleTmStk_self]
        rfl
      let hrest := eval_addLoop r p as [] (xor a c :: t) (a && c) v₁ none none
      let h := evalsToInTime_step hstep hrest
      have ht : (addBitsAux c (a :: as) []).reverse ++ t =
          (addBitsAux (a && c) as []).reverse ++ (xor a c :: t) := by
        simp [addBitsAux, List.reverse_cons, List.append_assoc]
      have hlen : max (a :: as).length ([] : List Bool).length + 1 =
          max as.length ([] : List Bool).length + 1 + 1 := by
        simp
      rw [ht, hlen]
      exact h
  | a :: as, b :: bs, t, c, v₁, v₂, v₃ => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .addLoop), (v₁, v₂, v₃, c),
            mkStk cf (singleTmStk cf cf.tm.k₁ ((b :: bs).map cf.outputAlphabet.symm))
              r p t (a :: as)⟩ =
          some ⟨some (Sum.inr .addLoop), (v₁, none, none, (a && b) || (c && (a || b))),
            mkStk cf (singleTmStk cf cf.tm.k₁ (bs.map cf.outputAlphabet.symm))
              r p (xor a (xor b c) :: t) as⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.map_cons, singleTmStk_self,
          List.head?_cons, List.tail_cons, Option.map_some, Equiv.apply_symm_apply,
          Option.isSome_some, Bool.or_self, Bool.cond_true, Option.getD_some, update_mkStk_acc,
          update_mkStk_inl, update_mkStk_tmp, update_singleTmStk_self]
        rfl
      let hrest := eval_addLoop r p as bs (xor a (xor b c) :: t)
        ((a && b) || (c && (a || b))) v₁ none none
      let h := evalsToInTime_step hstep hrest
      have ht : (addBitsAux c (a :: as) (b :: bs)).reverse ++ t =
          (addBitsAux ((a && b) || (c && (a || b))) as bs).reverse ++ (xor a (xor b c) :: t) := by
        simp [addBitsAux, List.reverse_cons, List.append_assoc]
      have hlen : max (a :: as).length (b :: bs).length + 1 =
          max as.length bs.length + 1 + 1 := by
        simp only [List.length_cons]; omega
      rw [ht, hlen]
      exact h

def eval_revAcc (r p : List Bool) :
    ∀ (t a : List Bool) (v : Wσ cf),
      Σ v' : Wσ cf,
        EvalsToInTime (wrapTM cf).step
          ⟨some (Sum.inr .revAcc), v, mkStk cf (emptyTmStk cf) r p t a⟩
          (some ⟨some (Sum.inr .mainLoop), v',
            mkStk cf (emptyTmStk cf) r p [] (t.reverse ++ a)⟩)
          (t.length + 1)
  | [], a, v =>
      ⟨(v.1, none, v.2.2.1, v.2.2.2), evalsToInTime_one (by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, update_mkStk_tmp, List.reverse_nil,
          List.nil_append]
        rfl)⟩
  | c :: ts, a, v => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .revAcc), v, mkStk cf (emptyTmStk cf) r p (c :: ts) a⟩ =
          some ⟨some (Sum.inr .revAcc), (v.1, some c, v.2.2.1, v.2.2.2),
            mkStk cf (emptyTmStk cf) r p ts (c :: a)⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_tmp,
          update_mkStk_acc]
        rfl
      let ⟨v', hrest⟩ := eval_revAcc r p ts (c :: a) (v.1, some c, v.2.2.1, v.2.2.2)
      refine ⟨v', ?_⟩
      let h := evalsToInTime_step hstep hrest
      have ha : (c :: ts).reverse ++ a = ts.reverse ++ (c :: a) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [ha]
      exact h

def eval_clearPref (a : List Bool) :
    ∀ (p : List Bool) (v : Wσ cf),
      EvalsToInTime (wrapTM cf).step
        ⟨some (Sum.inr .clearPref), v, mkStk cf (emptyTmStk cf) [] p [] a⟩
        (some (haltList (wrapTM cf) a))
        (p.length + 1)
  | [], v =>
      evalsToInTime_one (by
        have hhalt : (⟨none, initWσ cf, mkStk cf (emptyTmStk cf) [] [] [] a⟩ : (wrapTM cf).Cfg) =
            haltList (wrapTM cf) a := by
          apply congrArg (TM2.Cfg.mk none (initWσ cf))
          funext k
          cases k with
          | inl _ => rfl
          | inr j => cases j <;> rfl
        rw [← hhalt, wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, update_mkStk_pref]
        rfl)
  | c :: ps, v => by
      have hstep : (wrapTM cf).step
          ⟨some (Sum.inr .clearPref), v, mkStk cf (emptyTmStk cf) [] (c :: ps) [] a⟩ =
          some ⟨some (Sum.inr .clearPref), (v.1, some c, v.2.2.1, v.2.2.2),
            mkStk cf (emptyTmStk cf) [] ps [] a⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, update_mkStk_pref]
        rfl
      exact evalsToInTime_step hstep (eval_clearPref a ps (v.1, some c, v.2.2.1, v.2.2.2))

/-! ### Part 7: Full loop invariant and polynomial time bound -/

def queryWord (x : List Bool) (i : ℕ) : List Bool :=
  List.replicate x.length true ++ [false] ++ (x.take i ++ [false])

def partialSum (f : List Bool → ℕ) (x : List Bool) (k : ℕ) : ℕ :=
  1 + ∑ i ∈ Finset.range k,
    if x[i]? = some true then f (queryWord x i) else 0

lemma queryWord_length_le (x : List Bool) {i : ℕ} (hi : i < x.length) :
    (queryWord x i).length ≤ 2 * x.length + 1 := by
  simp only [queryWord, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_take]
  omega

lemma eval_poly_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

lemma partialSum_encodeRank_length_le (x : List Bool) :
    ∀ k : ℕ, k ≤ x.length →
      (encodeRank (partialSum f x k)).length ≤
        1 + k + ((2 * x.length + 1) + cf.time.eval (2 * x.length + 1) * maxPush cf.tm) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [partialSum, encodeRank_one]
  | succ k ih =>
    intro hk
    have hk_lt : k < x.length := by omega
    have hprev := ih (by omega)
    have hps : partialSum f x (k + 1) = partialSum f x k +
        if x[k]? = some true then f (queryWord x k) else 0 := by
      simp [partialSum, Finset.sum_range_succ, Nat.add_assoc]
    rw [hps]
    by_cases hxk : x[k]? = some true
    · rw [if_pos hxk]
      have hadd := addBitsAux_encodeRank (partialSum f x k + f (queryWord x k))
        (partialSum f x k) (f (queryWord x k)) false le_rfl
      simp only [Bool.toNat_false, Nat.add_zero] at hadd
      rw [← hadd]
      have hlen := addBitsAux_length_le false (encodeRank (partialSum f x k))
        (encodeRank (f (queryWord x k)))
      have hq := output_length_bound cf (queryWord x k)
      have hqlen := queryWord_length_le x hk_lt
      have hpmono := eval_poly_mono cf.time hqlen
      have hqmul : cf.time.eval (queryWord x k).length * maxPush cf.tm ≤
          cf.time.eval (2 * x.length + 1) * maxPush cf.tm :=
        Nat.mul_le_mul_right _ hpmono
      omega
    · rw [if_neg hxk, Nat.add_zero]
      omega

def stepBound (x : List Bool) : ℕ :=
  let n := x.length
  let M := (2 * n + 1) + cf.time.eval (2 * n + 1) * maxPush cf.tm
  4 * n + 7 + cf.time.eval (2 * n + 1) + 2 * M

def eval_one_iter (x : List Bool) {k : ℕ} (hk : k < x.length) (v : Wσ cf) :
    Σ v' : Wσ cf,
      EvalsToInTime (wrapTM cf).step
        ⟨some (Sum.inr .mainLoop), v,
          mkStk cf (emptyTmStk cf) (x.drop k) (x.take k).reverse []
            (encodeRank (partialSum f x k))⟩
        (some ⟨some (Sum.inr .mainLoop), v',
          mkStk cf (emptyTmStk cf) (x.drop (k + 1)) (x.take (k + 1)).reverse []
            (encodeRank (partialSum f x (k + 1)))⟩)
        (stepBound cf x) := by
  have hdrop : x.drop k = x[k] :: x.drop (k + 1) := List.drop_eq_getElem_cons hk
  have htake : (x.take (k + 1)).reverse = x[k] :: (x.take k).reverse := by
    rw [List.take_succ_eq_append_getElem hk, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  have hget : x[k]? = some x[k] := List.getElem?_eq_getElem hk
  have hps : partialSum f x (k + 1) = partialSum f x k +
      if x[k]? = some true then f (queryWord x k) else 0 := by
    simp [partialSum, Finset.sum_range_succ, Nat.add_assoc]
  cases hxk : x[k]
  · rw [hdrop, hxk, htake, hxk, hps, hget, hxk]
    simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine ⟨(v.1, some false, v.2.2.1, v.2.2.2),
      evalsToInTime_mono (evalsToInTime_one ?_) (by dsimp only [stepBound]; omega)⟩
    rw [wrapTM_step_aux]
    simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
      Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false,
      update_mkStk_rem, update_mkStk_pref]
    rfl
  · set acc0 := encodeRank (partialSum f x k)
    set rem1 := x.drop (k + 1)
    set pref0 := (x.take k).reverse
    set q := queryWord x k
    have h1 : (wrapTM cf).step
        ⟨some (Sum.inr .mainLoop), v, mkStk cf (emptyTmStk cf) (true :: rem1) pref0 [] acc0⟩ =
        some ⟨some (Sum.inr .copyPref), (v.1, some true, v.2.2.1, v.2.2.2),
          mkStk cf (singleTmStk cf cf.tm.k₀ [cf.inputAlphabet.symm false])
            rem1 pref0 [] acc0⟩ := by
      have hempty : emptyTmStk cf = singleTmStk cf cf.tm.k₀ [] := (singleTmStk_nil cf cf.tm.k₀).symm
      rw [hempty, wrapTM_step_aux]
      simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_rem,
        update_mkStk_inl, singleTmStk_self, update_singleTmStk_self]
      rfl
    let ⟨v2, h2⟩ := eval_copyPref cf rem1 acc0 pref0 [] [cf.inputAlphabet.symm false]
      (v.1, some true, v.2.2.1, v.2.2.2)
    let ⟨v3, h3⟩ := eval_restorePref cf rem1 acc0 (pref0.reverse ++ []) []
      (cf.inputAlphabet.symm false :: (pref0.reverse.map cf.inputAlphabet.symm ++
        [cf.inputAlphabet.symm false])) v2
    let ⟨v4, h4⟩ := eval_countRem cf ((pref0.reverse ++ []).reverse ++ []) acc0 rem1 []
      (List.replicate ((pref0.reverse ++ []).length + 1) (cf.inputAlphabet.symm true) ++
        (cf.inputAlphabet.symm false :: (pref0.reverse.map cf.inputAlphabet.symm ++
          [cf.inputAlphabet.symm false]))) v3
    have hpref_rev : pref0.reverse = x.take k := List.reverse_reverse (x.take k)
    have hpref_len : (pref0.reverse ++ []).length = k := by
      simp [hpref_rev, List.length_take, Nat.le_of_lt hk]
    have hrem_len : rem1.length = x.length - (k + 1) := by
      simp [rem1, List.length_drop]
    have hq_eq :
        List.replicate rem1.length (cf.inputAlphabet.symm true) ++
          (List.replicate ((pref0.reverse ++ []).length + 1) (cf.inputAlphabet.symm true) ++
            (cf.inputAlphabet.symm false :: (pref0.reverse.map cf.inputAlphabet.symm ++
              [cf.inputAlphabet.symm false]))) =
        q.map cf.inputAlphabet.symm := by
      rw [hpref_len, hrem_len, hpref_rev, ← List.append_assoc, ← List.replicate_add]
      have hlen_sum : x.length - (k + 1) + (k + 1) = x.length := Nat.sub_add_cancel (by omega)
      rw [hlen_sum]
      simp [q, queryWord, List.map_append, List.map_replicate, List.append_assoc]
    have hpref_restored : (pref0.reverse ++ []).reverse ++ [] = pref0 := by
      simp [hpref_rev, pref0]
    let h5 := eval_restoreRem cf pref0 acc0 (q.map cf.inputAlphabet.symm)
      (rem1.reverse ++ []) [] v4
    have hrem_restored : (rem1.reverse ++ []).reverse ++ [] = rem1 := by
      simp
    let h6 := eval_tm_subroutine cf rem1 (true :: pref0) acc0 q
    let h7 := eval_addLoop cf rem1 (true :: pref0) acc0 (encodeRank (f q)) [] false
      cf.tm.initialState none none
    let ⟨v8, h8⟩ := eval_revAcc cf rem1 (true :: pref0)
      ((addBitsAux false acc0 (encodeRank (f q))).reverse ++ []) []
      (cf.tm.initialState, none, none, false)
    rw [hpref_restored] at h3 h4
    rw [hq_eq] at h4
    rw [hrem_restored] at h5
    have hsum_bits : addBitsAux false acc0 (encodeRank (f q)) =
        encodeRank (partialSum f x (k + 1)) := by
      have hadd := addBitsAux_encodeRank (partialSum f x k + f q)
        (partialSum f x k) (f q) false le_rfl
      simp only [Bool.toNat_false, Nat.add_zero] at hadd
      rw [hadd, hps, hget, hxk]
      simp [q]
    have hacc_final : ((addBitsAux false acc0 (encodeRank (f q))).reverse ++ []).reverse ++ [] =
        encodeRank (partialSum f x (k + 1)) := by
      simp [hsum_bits]
    rw [hacc_final] at h8
    let h12 := evalsToInTime_step h1 h2
    let h13 := EvalsToInTime.trans _ _ _ _ _ _ h12 h3
    let h14 := EvalsToInTime.trans _ _ _ _ _ _ h13 h4
    let h15 := EvalsToInTime.trans _ _ _ _ _ _ h14 h5
    let h16 := EvalsToInTime.trans _ _ _ _ _ _ h15 h6
    let h17 := EvalsToInTime.trans _ _ _ _ _ _ h16 h7
    let h18 := EvalsToInTime.trans _ _ _ _ _ _ h17 h8
    refine ⟨v8, ?_⟩
    rw [hdrop, hxk, htake, hxk]
    apply evalsToInTime_mono h18
    have hacc0_le : acc0.length ≤
        1 + k + ((2 * x.length + 1) + cf.time.eval (2 * x.length + 1) * maxPush cf.tm) :=
      partialSum_encodeRank_length_le cf x k (by omega)
    have hfq_le := output_length_bound cf q
    have hqlen : q.length ≤ 2 * x.length + 1 := queryWord_length_le x hk
    have hpmono : cf.time.eval q.length ≤ cf.time.eval (2 * x.length + 1) :=
      eval_poly_mono cf.time hqlen
    have hqmul : cf.time.eval q.length * maxPush cf.tm ≤
        cf.time.eval (2 * x.length + 1) * maxPush cf.tm :=
      Nat.mul_le_mul_right _ hpmono
    have hadd_len := addBitsAux_length_le false acc0 (encodeRank (f q))
    have hpref0_len : pref0.length = k := by simp [pref0, List.length_take, Nat.le_of_lt hk]
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero,
      hpref0_len, hpref_len, hrem_len]
    dsimp only [stepBound]
    omega

def eval_all_iters (x : List Bool) :
    ∀ (d : ℕ) (k : ℕ), k + d = x.length → ∀ (v : Wσ cf),
      Σ v' : Wσ cf,
        EvalsToInTime (wrapTM cf).step
          ⟨some (Sum.inr .mainLoop), v,
            mkStk cf (emptyTmStk cf) (x.drop k) (x.take k).reverse []
              (encodeRank (partialSum f x k))⟩
          (some ⟨some (Sum.inr .mainLoop), v',
            mkStk cf (emptyTmStk cf) [] x.reverse []
              (encodeRank (partialSum f x x.length))⟩)
          (d * stepBound cf x)
  | 0, k, hd, v => by
      have hkeq : k = x.length := by omega
      subst hkeq
      refine ⟨v, ?_⟩
      rw [List.drop_length, List.take_length, Nat.zero_mul]
      exact EvalsToInTime.refl (wrapTM cf).step _
  | d + 1, k, hd, v => by
      have hlt : k < x.length := by omega
      let ⟨v1, h1⟩ := eval_one_iter cf x hlt v
      let ⟨v2, h2⟩ := eval_all_iters x d (k + 1) (by omega) v1
      refine ⟨v2, ?_⟩
      let hcomb := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
      apply evalsToInTime_mono hcomb
      rw [Nat.succ_mul]

noncomputable def wrapTime : Polynomial ℕ :=
  let P' : Polynomial ℕ := cf.time.comp (2 * Polynomial.X + 1)
  let Mpoly : Polynomial ℕ := (2 * Polynomial.X + 1) + P' * Polynomial.C (maxPush cf.tm)
  Polynomial.C 3 + Polynomial.X +
    Polynomial.X * (4 * Polynomial.X + Polynomial.C 7 + P' + 2 * Mpoly)

lemma wrapTime_eval (x : List Bool) :
    (wrapTime cf).eval x.length = 3 + x.length + x.length * stepBound cf x := by
  simp only [wrapTime, stepBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_ofNat, Polynomial.eval_one]

noncomputable def buildPolyTime :
    TM2ComputableInPolyTime id encodeRank (fun x =>
      1 + ∑ i ∈ Finset.range x.length, if x[i]? = some true then
        f (List.replicate x.length true ++ [false] ++ (x.take i ++ [false])) else 0) where
  tm := wrapTM cf
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := wrapTime cf
  outputsFun x := by
    have hfin : EvalsToInTime (wrapTM cf).step
        (initList (wrapTM cf) x)
        (some (haltList (wrapTM cf) (encodeRank (partialSum f x x.length))))
        ((wrapTime cf).eval x.length) := by
      have hinit_eq : initList (wrapTM cf) x =
          ⟨some (Sum.inr .init), initWσ cf, mkStk cf (emptyTmStk cf) x [] [] []⟩ := by
        refine congrArg (TM2.Cfg.mk (Γ := (wrapTM cf).Γ) (Λ := (wrapTM cf).Λ) (σ := (wrapTM cf).σ)
          (some (Sum.inr .init)) (initWσ cf)) ?_
        funext k
        cases k with
        | inl _ => rfl
        | inr j => cases j <;> rfl
      have h0 : (wrapTM cf).step (initList (wrapTM cf) x) =
          some ⟨some (Sum.inr .mainLoop), initWσ cf,
            mkStk cf (emptyTmStk cf) (x.drop 0) (x.take 0).reverse []
              (encodeRank (partialSum f x 0))⟩ := by
        rw [hinit_eq, wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, update_mkStk_acc, List.drop_zero,
          List.take_zero, List.reverse_nil, partialSum, Finset.range_zero, Finset.sum_empty,
          Nat.add_zero, encodeRank_one]
        rfl
      let ⟨v1, h1⟩ := eval_all_iters cf x x.length 0 (by omega) (initWσ cf)
      have h2 : (wrapTM cf).step
          ⟨some (Sum.inr .mainLoop), v1,
            mkStk cf (emptyTmStk cf) [] x.reverse [] (encodeRank (partialSum f x x.length))⟩ =
          some ⟨some (Sum.inr .clearPref), (v1.1, none, v1.2.2.1, v1.2.2.2),
            mkStk cf (emptyTmStk cf) [] x.reverse [] (encodeRank (partialSum f x x.length))⟩ := by
        rw [wrapTM_step_aux]
        simp only [auxProg, TM2.stepAux, mkStk, mkAuxStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false, update_mkStk_rem]
        rfl
      let h3 := eval_clearPref cf (encodeRank (partialSum f x x.length)) x.reverse
        (v1.1, none, v1.2.2.1, v1.2.2.2)
      let h01 := evalsToInTime_step h0 h1
      let h23 := evalsToInTime_step h2 h3
      let hall := EvalsToInTime.trans _ _ _ _ _ _ h01 h23
      apply evalsToInTime_mono hall
      rw [wrapTime_eval]
      simp only [List.length_reverse]
      omega
    have hm1 : List.map (Equiv.refl Bool).invFun x = x := List.map_id x
    have hm2 : List.map (Equiv.refl Bool).invFun (encodeRank (partialSum f x x.length)) =
        encodeRank (partialSum f x x.length) := List.map_id _
    have h1 : initList (wrapTM cf) (List.map (Equiv.refl Bool).invFun x) =
        initList (wrapTM cf) x := congrArg (initList (wrapTM cf)) hm1
    have h2 : haltList (wrapTM cf)
        (List.map (Equiv.refl Bool).invFun (encodeRank (partialSum f x x.length))) =
        haltList (wrapTM cf) (encodeRank (partialSum f x x.length)) :=
      congrArg (haltList (wrapTM cf)) hm2
    exact cast (by
      show EvalsToInTime (wrapTM cf).step (initList (wrapTM cf) x)
          (some (haltList (wrapTM cf) (encodeRank (partialSum f x x.length))))
          ((wrapTime cf).eval x.length) = _
      rw [← h1, ← h2]
      rfl) hfin

end BuildMachine

end OMA.P_mo_477770_R1_H2

theorem OMA.solution : OMA.R_mo_477770_R1.H2 := by
  intro f ⟨cf⟩
  exact ⟨OMA.P_mo_477770_R1_H2.buildPolyTime cf⟩
