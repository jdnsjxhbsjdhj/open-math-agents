import OMAStatements.S_erasing_pattern_language_equivalence
import Mathlib

/-!
# Disproof of decidability of erasing pattern language equivalence

Reference: `hexagon:2612.06808v1` (Peter Graham, *Equivalence of erasing pattern languages is
undecidable over a binary alphabet*, December 2026), adapted to a 5-counter machine simulating
Mathlib's universal `Turing.PartrecToTM2` machine directly (so no external halting axiom is
needed). This is an original self-contained Lean 4 proof.
-/

namespace ErasingPatternDisproof

open OMA.S_erasing_pattern_language_equivalence

/-! ### Part 0: Deterministic step-indexed reachability -/

def StepsN {σ : Type*} (f : σ → Option σ) : ℕ → σ → σ → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, f x = some z ∧ StepsN f n z y

lemma StepsN.zero {σ : Type*} {f : σ → Option σ} {x y : σ} (h : x = y) : StepsN f 0 x y := h

lemma StepsN.single {σ : Type*} {f : σ → Option σ} {x y : σ} (h : f x = some y) :
    StepsN f 1 x y := ⟨y, h, rfl⟩

lemma StepsN.head {σ : Type*} {f : σ → Option σ} {n : ℕ} {x y z : σ}
    (h₁ : f x = some y) (h₂ : StepsN f n y z) : StepsN f (n + 1) x z := ⟨y, h₁, h₂⟩

lemma stepsN_trans {σ : Type*} {f : σ → Option σ} {m n : ℕ} {x y z : σ}
    (h₁ : StepsN f m x y) (h₂ : StepsN f n y z) : StepsN f (m + n) x z := by
  induction m generalizing x with
  | zero => subst h₁; simpa using h₂
  | succ m ih =>
    obtain ⟨w, hw, hwy⟩ := h₁
    have hsum : m + 1 + n = (m + n) + 1 := by omega
    rw [hsum]
    exact ⟨w, hw, ih hwy⟩

lemma stepsN_det {σ : Type*} {f : σ → Option σ} {m n : ℕ} {x y z : σ}
    (h₁ : StepsN f m x y) (h₂ : StepsN f n x z) :
    (m ≤ n ∧ StepsN f (n - m) y z) ∨ (n ≤ m ∧ StepsN f (m - n) z y) := by
  induction m generalizing n x with
  | zero => subst h₁; left; exact ⟨Nat.zero_le _, h₂⟩
  | succ m ih =>
    cases n with
    | zero => subst h₂; right; exact ⟨Nat.zero_le _, h₁⟩
    | succ n =>
      obtain ⟨w₁, hw₁, h₁'⟩ := h₁
      obtain ⟨w₂, hw₂, h₂'⟩ := h₂
      have heq : w₁ = w₂ := Option.some.inj (hw₁.symm.trans hw₂)
      subst heq
      rcases ih h₁' h₂' with ⟨hle, hr⟩ | ⟨hle, hr⟩
      · left; exact ⟨Nat.succ_le_succ hle, by simpa using hr⟩
      · right; exact ⟨Nat.succ_le_succ hle, by simpa using hr⟩

lemma stepsN_of_none_le {σ : Type*} {f : σ → Option σ} {m n : ℕ} {x y z : σ}
    (h₁ : StepsN f m x y) (h₂ : StepsN f n x z) (hz : f z = none) :
    m ≤ n ∧ StepsN f (n - m) y z := by
  rcases stepsN_det h₁ h₂ with h | ⟨hle, hr⟩
  · exact h
  · cases hdiff : m - n with
    | zero =>
      have heq : m = n := by omega
      subst heq
      rw [hdiff] at hr
      have hyz : z = y := hr
      subst hyz
      exact ⟨le_rfl, by rw [Nat.sub_self]; rfl⟩
    | succ d =>
      rw [hdiff] at hr
      obtain ⟨w, hw, _⟩ := hr
      rw [hz] at hw; cases hw

lemma reaches_iff_exists_stepsN {σ : Type*} (f : σ → Option σ) (x y : σ) :
    StateTransition.Reaches f x y ↔ ∃ n, StepsN f n x y := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, stepsN_trans hn (StepsN.single hbc)⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero => subst hn; exact Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨z, hz, hzy⟩ := hn
      exact Relation.ReflTransGen.head hz (ih z hzy)

lemma eval_dom_iff_stepsN {σ : Type*} (f : σ → Option σ) (x : σ) :
    (StateTransition.eval f x).Dom ↔ ∃ n y, StepsN f n x y ∧ f y = none := by
  constructor
  · intro hdom
    have ⟨hr, hy⟩ := StateTransition.mem_eval.1 (Part.get_mem hdom)
    obtain ⟨n, hn⟩ := (reaches_iff_exists_stepsN f x _).1 hr
    exact ⟨n, _, hn, hy⟩
  · rintro ⟨n, y, hr, hy⟩
    have hre : StateTransition.Reaches f x y := (reaches_iff_exists_stepsN f x y).2 ⟨n, hr⟩
    exact Part.dom_iff_mem.2 ⟨y, StateTransition.mem_eval.2 ⟨hre, hy⟩⟩

/-! ### Part 1: Five-counter machines and 3-slot block compilation -/

namespace CM

abbrev Cnt := Fin 5

inductive Instr where
  | inc (j : Cnt)
  | dec (j : Cnt) (tgt : ℕ)
  deriving DecidableEq

structure Cfg where
  q : ℕ
  c : Cnt → ℕ

def step (M : List Instr) (x : Cfg) : Option Cfg :=
  match M[x.q]? with
  | none => none
  | some (Instr.inc j) => some ⟨x.q + 1, Function.update x.c j (x.c j + 1)⟩
  | some (Instr.dec j tgt) =>
    if x.c j = 0 then some ⟨x.q + 1, x.c⟩
    else some ⟨tgt, Function.update x.c j (x.c j - 1)⟩

def Halts (M : List Instr) (x : Cfg) : Prop :=
  (StateTransition.eval (step M) x).Dom

lemma step_eq_none_iff (M : List Instr) (x : Cfg) :
    step M x = none ↔ M.length ≤ x.q := by
  unfold step
  cases h : M[x.q]? with
  | none =>
    simp only [true_iff]
    exact List.getElem?_eq_none_iff.1 h
  | some ins =>
    have hlt : x.q < M.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
      cases h
    cases ins with
    | inc j => simp; omega
    | dec j tgt =>
      by_cases hz : x.c j = 0 <;> simp [hz] <;> omega

inductive SInstr (L : Type) where
  | inc (j : Cnt) (next : L)
  | dec (j : Cnt) (z nz : L)
  | halt

def sstep {L : Type} (P : L → SInstr L) :
    Option L × (Cnt → ℕ) → Option (Option L × (Cnt → ℕ))
  | (none, _) => none
  | (some l, c) =>
    match P l with
    | SInstr.inc j next => some (some next, Function.update c j (c j + 1))
    | SInstr.dec j z nz =>
      if c j = 0 then some (some z, c)
      else some (some nz, Function.update c j (c j - 1))
    | SInstr.halt => some (none, c)

def emitBlock {L : Type} (idx : L → ℕ) (haltPos : ℕ) : SInstr L → List Instr
  | SInstr.inc j next => [Instr.inc j, Instr.inc 4, Instr.dec 4 (3 * idx next)]
  | SInstr.dec j z nz => [Instr.dec j (3 * idx nz), Instr.inc 4, Instr.dec 4 (3 * idx z)]
  | SInstr.halt => [Instr.inc 4, Instr.dec 4 haltPos, Instr.inc 4]

def compile {L : Type} (ls : List L) (idx : L → ℕ) (P : L → SInstr L) : List Instr :=
  ls.flatMap fun l => emitBlock idx (3 * ls.length) (P l)

lemma emitBlock_length {L : Type} (idx : L → ℕ) (hp : ℕ) (s : SInstr L) :
    (emitBlock idx hp s).length = 3 := by
  cases s <;> rfl

lemma compile_length {L : Type} (ls : List L) (idx : L → ℕ) (P : L → SInstr L) :
    (compile ls idx P).length = 3 * ls.length := by
  have aux (hp : ℕ) (xs : List L) : (xs.flatMap fun l => emitBlock idx hp (P l)).length = 3 * xs.length := by
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, emitBlock_length, ih, List.length_cons]
      omega
  exact aux (3 * ls.length) ls

lemma compile_get_gen {L : Type} (ls : List L) (idx : L → ℕ) (hp : ℕ) (P : L → SInstr L)
    (i : ℕ) (hi : i < ls.length) (j : ℕ) (hj : j < 3) :
    (ls.flatMap fun l => emitBlock idx hp (P l))[3 * i + j]? =
      (emitBlock idx hp (P ls[i]))[j]? := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.flatMap_cons]
    have hlen : (emitBlock idx hp (P a)).length = 3 := emitBlock_length _ _ _
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i' =>
      have hi' : i' < t.length := Nat.lt_of_succ_lt_succ hi
      have hidx : 3 * (i' + 1) + j - 3 = 3 * i' + j := by omega
      rw [List.getElem?_append_right (by omega), hlen, hidx]
      simp only [List.getElem_cons_succ]
      exact ih i' hi'

lemma update_self_cancel {c : Cnt → ℕ} (j : Cnt) :
    Function.update (Function.update c j (c j + 1)) j (c j + 1 - 1) = c := by
  funext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

lemma compile_sim_step {L : Type} (ls : List L) (idx : L → ℕ) (P : L → SInstr L)
    (l : L) (hli : idx l < ls.length) (hleq : ls[idx l]'hli = l)
    (c : Cnt → ℕ) (b : Option L × (Cnt → ℕ))
    (hb : sstep P (some l, c) = some b) :
    ∃ d, 0 < d ∧ StepsN (step (compile ls idx P)) d
      ⟨3 * idx l, c⟩ ⟨match b.1 with | none => 3 * ls.length | some l' => 3 * idx l', b.2⟩ := by
  set M := compile ls idx P
  have getB (j : ℕ) (hj : j < 3) :
      M[3 * idx l + j]? = (emitBlock idx (3 * ls.length) (P l))[j]? := by
    have := compile_get_gen ls idx (3 * ls.length) P (idx l) hli j hj
    simpa [M, compile, hleq] using this
  simp only [sstep] at hb
  cases hP : P l with
  | inc j next =>
    rw [hP] at hb
    cases hb
    have h0 : M[3 * idx l]? = some (Instr.inc j) := by
      simpa [hP, emitBlock] using getB 0 (by omega)
    have h1 : M[3 * idx l + 1]? = some (Instr.inc 4) := by
      simpa [hP, emitBlock] using getB 1 (by omega)
    have h2 : M[3 * idx l + 2]? = some (Instr.dec 4 (3 * idx next)) := by
      simpa [hP, emitBlock] using getB 2 (by omega)
    let c1 := Function.update c j (c j + 1)
    let c2 := Function.update c1 4 (c1 4 + 1)
    have s0 : step M ⟨3 * idx l, c⟩ = some ⟨3 * idx l + 1, c1⟩ := by simp [step, h0, c1]
    have s1 : step M ⟨3 * idx l + 1, c1⟩ = some ⟨3 * idx l + 1 + 1, c2⟩ := by simp [step, h1, c2]
    have s2 : step M ⟨3 * idx l + 1 + 1, c2⟩ = some ⟨3 * idx next, c1⟩ := by
      have hidx : 3 * idx l + 1 + 1 = 3 * idx l + 2 := by omega
      rw [hidx]; simp [step, h2, c2]
    exact ⟨3, by omega, StepsN.head s0 (StepsN.head s1 (StepsN.single s2))⟩
  | dec j z nz =>
    rw [hP] at hb
    have h0 : M[3 * idx l]? = some (Instr.dec j (3 * idx nz)) := by
      simpa [hP, emitBlock] using getB 0 (by omega)
    by_cases hz : c j = 0
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have h1 : M[3 * idx l + 1]? = some (Instr.inc 4) := by
        simpa [hP, emitBlock] using getB 1 (by omega)
      have h2 : M[3 * idx l + 2]? = some (Instr.dec 4 (3 * idx z)) := by
        simpa [hP, emitBlock] using getB 2 (by omega)
      let c2 := Function.update c 4 (c 4 + 1)
      have s0 : step M ⟨3 * idx l, c⟩ = some ⟨3 * idx l + 1, c⟩ := by simp [step, h0, hz]
      have s1 : step M ⟨3 * idx l + 1, c⟩ = some ⟨3 * idx l + 1 + 1, c2⟩ := by simp [step, h1, c2]
      have s2 : step M ⟨3 * idx l + 1 + 1, c2⟩ = some ⟨3 * idx z, c⟩ := by
        have hidx : 3 * idx l + 1 + 1 = 3 * idx l + 2 := by omega
        rw [hidx]; simp [step, h2, c2]
      exact ⟨3, by omega, StepsN.head s0 (StepsN.head s1 (StepsN.single s2))⟩
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have s0 : step M ⟨3 * idx l, c⟩ = some ⟨3 * idx nz, Function.update c j (c j - 1)⟩ := by
        simp [step, h0, hz]
      exact ⟨1, by omega, StepsN.single s0⟩
  | halt =>
    rw [hP] at hb
    cases hb
    have h0 : M[3 * idx l]? = some (Instr.inc 4) := by
      simpa [hP, emitBlock] using getB 0 (by omega)
    have h1 : M[3 * idx l + 1]? = some (Instr.dec 4 (3 * ls.length)) := by
      simpa [hP, emitBlock] using getB 1 (by omega)
    let c1 := Function.update c 4 (c 4 + 1)
    have s0 : step M ⟨3 * idx l, c⟩ = some ⟨3 * idx l + 1, c1⟩ := by simp [step, h0, c1]
    have s1 : step M ⟨3 * idx l + 1, c1⟩ = some ⟨3 * ls.length, c⟩ := by
      simp [step, h1, c1]
    exact ⟨2, by omega, StepsN.head s0 (StepsN.single s1)⟩

lemma compile_halts_iff_valid {L : Type} (ls : List L) (idx : L → ℕ) (P : L → SInstr L)
    (V : L → Prop)
    (hidx : ∀ l : L, V l → ∃ h : idx l < ls.length, ls[idx l]'h = l)
    (hclosed : ∀ l c l' c', V l → sstep P (some l, c) = some (some l', c') → V l')
    (l0 : L) (hl0 : V l0) (c0 : Cnt → ℕ) :
    Halts (compile ls idx P) ⟨3 * idx l0, c0⟩ ↔
      (StateTransition.eval (sstep P) (some l0, c0)).Dom := by
  set M := compile ls idx P
  let enc : Option L × (Cnt → ℕ) → Cfg := fun s =>
    ⟨match s.1 with | none => 3 * ls.length | some l => 3 * idx l, s.2⟩
  let Vopt : Option L → Prop := fun ol => match ol with | none => True | some l => V l
  rw [Halts, eval_dom_iff_stepsN, eval_dom_iff_stepsN]
  constructor
  · rintro ⟨n, y, hr, hy⟩
    have aux : ∀ n s, Vopt s.1 → StepsN (step M) n (enc s) y →
        ∃ k t, StepsN (sstep P) k s t ∧ sstep P t = none := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hV hs
        cases s with
        | mk ol c =>
          cases ol with
          | none => exact ⟨0, (none, c), rfl, rfl⟩
          | some l =>
            obtain ⟨hli, hleq⟩ := hidx l hV
            have hsne : sstep P (some l, c) ≠ none := by
              simp only [sstep]
              cases P l with
              | inc j next => simp
              | dec j z nz => by_cases hz : c j = 0 <;> simp [hz]
              | halt => simp
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hsne
            have hVb : Vopt b.1 := by
              cases hb1 : b.1 with
              | none => trivial
              | some l' =>
                exact hclosed l c l' b.2 hV (by rwa [← hb1])
            obtain ⟨d, hdpos, hsd⟩ := compile_sim_step ls idx P l hli hleq c b hb
            obtain ⟨hdle, hrest⟩ := stepsN_of_none_le hsd hs hy
            obtain ⟨k, t, hkt, ht⟩ := ih (n - d) (by omega) b hVb hrest
            exact ⟨k + 1, t, StepsN.head hb hkt, ht⟩
    exact aux n (some l0, c0) hl0 hr
  · rintro ⟨k, t, hr, ht⟩
    have aux : ∀ k s, Vopt s.1 → StepsN (sstep P) k s t →
        ∃ n, StepsN (step M) n (enc s) (enc t) := by
      intro k
      induction k with
      | zero =>
        intro s _ hs; subst hs; exact ⟨0, rfl⟩
      | succ k ih =>
        intro s hV hs
        obtain ⟨b, hb, hbt⟩ := hs
        cases s with
        | mk ol c =>
          cases ol with
          | none => simp [sstep] at hb
          | some l =>
            obtain ⟨hli, hleq⟩ := hidx l hV
            have hVb : Vopt b.1 := by
              cases hb1 : b.1 with
              | none => trivial
              | some l' => exact hclosed l c l' b.2 hV (by rwa [← hb1])
            obtain ⟨d, _, hsd⟩ := compile_sim_step ls idx P l hli hleq c b hb
            obtain ⟨n, hn⟩ := ih b hVb hbt
            exact ⟨d + n, stepsN_trans hsd hn⟩
    obtain ⟨n, hn⟩ := aux k (some l0, c0) hl0 hr
    refine ⟨n, enc t, hn, ?_⟩
    cases t with
    | mk ol c =>
      cases ol with
      | none => rw [step_eq_none_iff]; simp [enc, M, compile_length]
      | some l =>
        simp only [sstep] at ht
        cases hP : P l with
        | inc j next => rw [hP] at ht; simp at ht
        | dec j z nz => rw [hP] at ht; by_cases hz : c j = 0 <;> simp [hz] at ht
        | halt => rw [hP] at ht; simp at ht

end CM

/-! ### Part 2: Universal 5-counter machine via `Turing.PartrecToTM2` -/

namespace UnivCM

open Turing Turing.PartrecToTM2

def gIdx : Γ' → Fin 4
  | .consₗ => 0
  | .cons => 1
  | .bit0 => 2
  | .bit1 => 3

def kIdx : K' → Fin 4
  | .main => 0
  | .rev => 1
  | .aux => 2
  | .stack => 3

def kOfFin : Fin 4 → K'
  | 0 => .main
  | 1 => .rev
  | 2 => .aux
  | 3 => .stack

@[simp] lemma kOfFin_kIdx (k : K') : kOfFin (kIdx k) = k := by cases k <;> rfl
@[simp] lemma kIdx_kOfFin (i : Fin 4) : kIdx (kOfFin i) = i := by fin_cases i <;> rfl

def kToCnt (k : Fin 4) : CM.Cnt := ⟨k.val, by omega⟩

lemma kToCnt_ne_4 (k : Fin 4) : kToCnt k ≠ 4 := by
  intro h; have := congrArg Fin.val h; simp [kToCnt] at this; omega

def enc5 : List Γ' → ℕ
  | [] => 0
  | g :: gs => 5 * enc5 gs + (gIdx g).val + 1

def encStacks (S : K' → List Γ') : CM.Cnt → ℕ
  | ⟨0, _⟩ => enc5 (S .main)
  | ⟨1, _⟩ => enc5 (S .rev)
  | ⟨2, _⟩ => enc5 (S .aux)
  | ⟨3, _⟩ => enc5 (S .stack)
  | ⟨4, _⟩ => 0

@[simp] lemma encStacks_4 (S : K' → List Γ') : encStacks S 4 = 0 := rfl

lemma encStacks_kToCnt (S : K' → List Γ') (k : K') :
    encStacks S (kToCnt (kIdx k)) = enc5 (S k) := by
  cases k <;> rfl

lemma encStacks_update (S : K' → List Γ') (k : K') (l : List Γ') :
    Function.update (encStacks S) (kToCnt (kIdx k)) (enc5 l) =
      encStacks (Function.update S k l) := by
  funext j
  cases k <;> fin_cases j <;> simp [encStacks, kToCnt, kIdx, Function.update]

def remToOpt : Fin 5 → Option Γ'
  | 0 => none
  | 1 => some .consₗ
  | 2 => some .cons
  | 3 => some .bit0
  | 4 => some .bit1

lemma enc5_mod5 (l : List Γ') :
    remToOpt ⟨enc5 l % 5, Nat.mod_lt _ (by omega)⟩ = l.head? := by
  cases l with
  | nil => simp [enc5, remToOpt]
  | cons g gs =>
    have h0 : (5 * enc5 gs + 0 + 1) % 5 = 1 := by omega
    have h1 : (5 * enc5 gs + 1 + 1) % 5 = 2 := by omega
    have h2 : (5 * enc5 gs + 2 + 1) % 5 = 3 := by omega
    have h3 : (5 * enc5 gs + 3 + 1) % 5 = 4 := by omega
    cases g <;> simp [enc5, gIdx, h0, h1, h2, h3, remToOpt]

lemma enc5_div5 (l : List Γ') : enc5 l / 5 = enc5 l.tail := by
  cases l with
  | nil => simp [enc5]
  | cons g gs =>
    have := (gIdx g).isLt
    simp only [enc5, List.tail_cons]; omega

def univFn (e : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code e).eval 0

lemma univFn_partrec : Nat.Partrec univFn := by
  have h : Partrec (fun e : ℕ => Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0) :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)
  exact Partrec.nat_iff.1 h

lemma exists_univ_code :
    ∃ cU : Turing.ToPartrec.Code, ∀ e : ℕ, (cU.eval [e]).Dom ↔ (univFn e).Dom := by
  have hp : Partrec (fun v : List.Vector ℕ 1 => univFn v.head) :=
    (Partrec.nat_iff.2 univFn_partrec).comp Primrec.vector_head.to_comp
  have hp' : Nat.Partrec' (fun v : List.Vector ℕ 1 => univFn v.head) :=
    Nat.Partrec'.of_part hp
  obtain ⟨cU, hcU⟩ := Turing.ToPartrec.Code.exists_code hp'
  refine ⟨cU, fun e => ?_⟩
  have h := hcU ⟨[e], rfl⟩
  change cU.eval [e] = pure <$> univFn e at h
  rw [h]
  simp [Part.map_eq_map]

noncomputable def cU : Turing.ToPartrec.Code := Classical.choose exists_univ_code

lemma cU_dom_iff (e : ℕ) : (cU.eval [e]).Dom ↔ (univFn e).Dom :=
  Classical.choose_spec exists_univ_code e

noncomputable def suppFin : Finset Λ' := Turing.PartrecToTM2.codeSupp cU Cont'.halt
noncomputable def suppList : List Λ' := suppFin.toList

lemma supp_init_mem : trNormal cU Cont'.halt ∈ suppFin :=
  (tr_supports cU Cont'.halt).1

lemma supp_closed {l : Λ'} (hl : l ∈ suppFin) :
    TM2.SupportsStmt suppFin (tr l) :=
  (tr_supports cU Cont'.halt).2 l hl

noncomputable def findIdx (l : Λ') : ℕ := suppList.idxOf l

lemma findIdx_lt {l : Λ'} (hl : l ∈ suppFin) : findIdx l < suppList.length := by
  unfold findIdx
  exact List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 hl)

lemma suppList_findIdx {l : Λ'} (hl : l ∈ suppFin) : suppList[findIdx l]'(findIdx_lt hl) = l := by
  unfold findIdx
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 hl))

def allPaths : TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ') → List (List Bool)
  | .push _ _ q => [] :: (allPaths q).map (false :: ·)
  | .peek _ _ q => [] :: (allPaths q).map (false :: ·)
  | .pop _ _ q => [] :: (allPaths q).map (false :: ·)
  | .load _ q => [] :: (allPaths q).map (false :: ·)
  | .branch _ q₁ q₂ => [] :: ((allPaths q₁).map (false :: ·) ++ (allPaths q₂).map (true :: ·))
  | .goto _ => [[]]
  | .halt => [[]]

def stmtAt : TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ') → List Bool →
    Option (TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ'))
  | s, [] => some s
  | .push _ _ q, false :: p => stmtAt q p
  | .peek _ _ q, false :: p => stmtAt q p
  | .pop _ _ q, false :: p => stmtAt q p
  | .load _ q, false :: p => stmtAt q p
  | .branch _ q₁ _, false :: p => stmtAt q₁ p
  | .branch _ _ q₂, true :: p => stmtAt q₂ p
  | _, _ => none

lemma stmtAt_nil (s : TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')) : stmtAt s [] = some s := by
  cases s <;> rfl

lemma stmtAt_append_step {s : Stmt'} {p : List Bool} :
    (∀ k f q, stmtAt s p = some (.push k f q) → stmtAt s (p ++ [false]) = some q) ∧
    (∀ k f q, stmtAt s p = some (.peek k f q) → stmtAt s (p ++ [false]) = some q) ∧
    (∀ k f q, stmtAt s p = some (.pop k f q) → stmtAt s (p ++ [false]) = some q) ∧
    (∀ f q, stmtAt s p = some (.load f q) → stmtAt s (p ++ [false]) = some q) ∧
    (∀ f q₁ q₂, stmtAt s p = some (.branch f q₁ q₂) →
      stmtAt s (p ++ [false]) = some q₁ ∧ stmtAt s (p ++ [true]) = some q₂) := by
  induction s generalizing p with
  | push k' f' q' ih =>
    cases p with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k f q h; cases h; change stmtAt q' [] = some q'; exact stmtAt_nil q'
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ _ h; cases h
    | cons b p' =>
      cases b
      · simpa [stmtAt] using ih (p := p')
      · simp [stmtAt]
  | peek k' f' q' ih =>
    cases p with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro k f q h; cases h; change stmtAt q' [] = some q'; exact stmtAt_nil q'
      · intro _ _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ _ h; cases h
    | cons b p' =>
      cases b
      · simpa [stmtAt] using ih (p := p')
      · simp [stmtAt]
  | pop k' f' q' ih =>
    cases p with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro k f q h; cases h; change stmtAt q' [] = some q'; exact stmtAt_nil q'
      · intro _ _ h; cases h
      · intro _ _ _ h; cases h
    | cons b p' =>
      cases b
      · simpa [stmtAt] using ih (p := p')
      · simp [stmtAt]
  | load f' q' ih =>
    cases p with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro f q h; cases h; change stmtAt q' [] = some q'; exact stmtAt_nil q'
      · intro _ _ _ h; cases h
    | cons b p' =>
      cases b
      · simpa [stmtAt] using ih (p := p')
      · simp [stmtAt]
  | branch f' q₁' q₂' ih₁ ih₂ =>
    cases p with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro _ _ _ h; cases h
      · intro _ _ h; cases h
      · intro f q₁ q₂ h; cases h; exact ⟨stmtAt_nil q₁', stmtAt_nil q₂'⟩
    | cons b p' =>
      cases b
      · simpa [stmtAt] using ih₁ (p := p')
      · simpa [stmtAt] using ih₂ (p := p')
  | goto _ =>
    cases p with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro; intros; first | cases ‹some _ = some _› | (rename_i h; rw [stmtAt_nil] at h; cases h))
    | cons b p' => cases b <;> simp [stmtAt]
  | halt =>
    cases p with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro; intros; first | cases ‹some _ = some _› | (rename_i h; rw [stmtAt_nil] at h; cases h))
    | cons b p' => cases b <;> simp [stmtAt]

lemma mem_allPaths_of_stmtAt {s q : Stmt'} {p : List Bool} (h : stmtAt s p = some q) :
    p ∈ allPaths s := by
  induction s generalizing p with
  | push _ _ s ih =>
    cases p with
    | nil => simp [allPaths]
    | cons b p' =>
      cases b
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih h))
      · simp [stmtAt] at h
  | peek _ _ s ih =>
    cases p with
    | nil => simp [allPaths]
    | cons b p' =>
      cases b
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih h))
      · simp [stmtAt] at h
  | pop _ _ s ih =>
    cases p with
    | nil => simp [allPaths]
    | cons b p' =>
      cases b
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih h))
      · simp [stmtAt] at h
  | load _ s ih =>
    cases p with
    | nil => simp [allPaths]
    | cons b p' =>
      cases b
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih h))
      · simp [stmtAt] at h
  | branch _ s₁ s₂ ih₁ ih₂ =>
    cases p with
    | nil => simp [allPaths]
    | cons b p' =>
      cases b
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (ih₁ h)))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (ih₂ h)))
  | goto _ =>
    cases p with
    | nil => simp [allPaths]
    | cons b p' => cases b <;> simp [stmtAt] at h
  | halt =>
    cases p with
    | nil => simp [allPaths]
    | cons b p' => cases b <;> simp [stmtAt] at h

lemma supports_of_stmtAt {S : Finset Λ'} {s q : TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')} {p : List Bool}
    (hs : TM2.SupportsStmt S s) (h : stmtAt s p = some q) :
    TM2.SupportsStmt S q := by
  induction s generalizing p with
  | push _ _ s ih =>
    cases p with
    | nil => rw [stmtAt_nil] at h; cases h; exact hs
    | cons b p' => cases b <;> [exact ih hs h; simp [stmtAt] at h]
  | peek _ _ s ih =>
    cases p with
    | nil => rw [stmtAt_nil] at h; cases h; exact hs
    | cons b p' => cases b <;> [exact ih hs h; simp [stmtAt] at h]
  | pop _ _ s ih =>
    cases p with
    | nil => rw [stmtAt_nil] at h; cases h; exact hs
    | cons b p' => cases b <;> [exact ih hs h; simp [stmtAt] at h]
  | load _ s ih =>
    cases p with
    | nil => rw [stmtAt_nil] at h; cases h; exact hs
    | cons b p' => cases b <;> [exact ih hs h; simp [stmtAt] at h]
  | branch _ s₁ s₂ ih₁ ih₂ =>
    cases p with
    | nil => rw [stmtAt_nil] at h; cases h; exact hs
    | cons b p' => cases b <;> [exact ih₁ hs.1 h; exact ih₂ hs.2 h]
  | goto _ =>
    cases p with
    | nil => rw [stmtAt_nil] at h; cases h; exact hs
    | cons b p' => cases b <;> simp [stmtAt] at h
  | halt =>
    cases p with
    | nil => rw [stmtAt_nil] at h; cases h; exact hs
    | cons b p' => cases b <;> simp [stmtAt] at h

inductive Phase where
  | run
  | moveTo4 (k : Fin 4) (d : Fin 4)
  | moveTo4Inc (k : Fin 4) (d : Fin 4)
  | moveBack (k : Fin 4) (nv : Option Γ')
  | moveBackInc (k : Fin 4) (nv : Option Γ')
  | rmul (k : Fin 4) (rem : Fin 5) (nv : Option Γ')
  | rmulInc (k : Fin 4) (rem : Fin 5) (nv : Option Γ') (t : Fin 5)
  | addRem (k : Fin 4) (rem : Fin 5) (nv : Option Γ')
  | divStep (k : Fin 4) (isPop : Bool) (t : Fin 5)
  | divInc4 (k : Fin 4) (isPop : Bool)
  deriving DecidableEq

abbrev Lab := ℕ × Option Γ' × List Bool × Phase

def allVars : List (Option Γ') :=
  [none, some .consₗ, some .cons, some .bit0, some .bit1]

lemma mem_allVars (v : Option Γ') : v ∈ allVars := by
  cases v with
  | none => simp [allVars]
  | some g => cases g <;> simp [allVars]

def allFin4 : List (Fin 4) := [0, 1, 2, 3]
def allFin5 : List (Fin 5) := [0, 1, 2, 3, 4]
def allBool : List Bool := [false, true]

lemma mem_allFin4 (x : Fin 4) : x ∈ allFin4 := by fin_cases x <;> simp [allFin4]
lemma mem_allFin5 (x : Fin 5) : x ∈ allFin5 := by fin_cases x <;> simp [allFin5]
lemma mem_allBool (x : Bool) : x ∈ allBool := by cases x <;> simp [allBool]

def allPhases : List Phase :=
  [.run] ++
  (allFin4.flatMap fun k => allFin4.map (Phase.moveTo4 k)) ++
  (allFin4.flatMap fun k => allFin4.map (Phase.moveTo4Inc k)) ++
  (allFin4.flatMap fun k => allVars.map (Phase.moveBack k)) ++
  (allFin4.flatMap fun k => allVars.map (Phase.moveBackInc k)) ++
  (allFin4.flatMap fun k => allFin5.flatMap fun r => allVars.map (Phase.rmul k r)) ++
  (allFin4.flatMap fun k => allFin5.flatMap fun r => allVars.flatMap fun nv =>
    allFin5.map (Phase.rmulInc k r nv)) ++
  (allFin4.flatMap fun k => allFin5.flatMap fun r => allVars.map (Phase.addRem k r)) ++
  (allFin4.flatMap fun k => allBool.flatMap fun b => allFin5.map (Phase.divStep k b)) ++
  (allFin4.flatMap fun k => allBool.map (Phase.divInc4 k))

lemma mem_allPhases (ph : Phase) : ph ∈ allPhases := by
  cases ph <;> simp [allPhases, mem_allFin4, mem_allFin5, mem_allVars, mem_allBool]

noncomputable def getStmt (si : ℕ) (p : List Bool) : Option Stmt' :=
  match suppList[si]? with
  | none => none
  | some l => stmtAt (tr l) p

def jump {L : Type} (tgt : L) : CM.SInstr L := CM.SInstr.dec 4 tgt tgt

noncomputable def prog (L : Lab) : CM.SInstr Lab :=
  let (si, v, p, ph) := L
  match ph with
  | .run =>
    match getStmt si p with
    | some (.push k f _) => jump (si, v, p, .moveTo4 (kIdx k) (gIdx (f v)))
    | some (.pop k _ _) => jump (si, v, p, .divStep (kIdx k) true 0)
    | some (.peek k _ _) => jump (si, v, p, .divStep (kIdx k) false 0)
    | some (.load f _) => jump (si, f v, p ++ [false], .run)
    | some (.branch f _ _) => jump (si, v, p ++ [if f v then false else true], .run)
    | some (.goto f) => jump (findIdx (f v), v, [], .run)
    | some .halt => .halt
    | none => .halt
  | .moveTo4 k d =>
    .dec (kToCnt k) (si, v, p, .rmul k ⟨d.val + 1, by omega⟩ v) (si, v, p, .moveTo4Inc k d)
  | .moveTo4Inc k d => .inc 4 (si, v, p, .moveTo4 k d)
  | .moveBack k nv =>
    .dec 4 (si, nv, p ++ [false], .run) (si, v, p, .moveBackInc k nv)
  | .moveBackInc k nv => .inc (kToCnt k) (si, v, p, .moveBack k nv)
  | .rmul k rem nv =>
    .dec 4 (si, v, p, .addRem k rem nv) (si, v, p, .rmulInc k rem nv 0)
  | .rmulInc k rem nv t =>
    if h : t.val < 4 then
      .inc (kToCnt k) (si, v, p, .rmulInc k rem nv ⟨t.val + 1, by omega⟩)
    else
      .inc (kToCnt k) (si, v, p, .rmul k rem nv)
  | .addRem k rem nv =>
    if rem.val = 0 then jump (si, nv, p ++ [false], .run)
    else .inc (kToCnt k) (si, v, p, .addRem k ⟨rem.val - 1, by omega⟩ nv)
  | .divStep k isPop t =>
    let nv := match getStmt si p with
      | some (.pop _ f _) => f v (remToOpt t)
      | some (.peek _ f _) => f v (remToOpt t)
      | _ => v
    let zTgt := if isPop then (si, v, p, .moveBack k nv) else (si, v, p, .rmul k t nv)
    let nzTgt := if h : t.val < 4 then (si, v, p, .divStep k isPop ⟨t.val + 1, by omega⟩)
      else (si, v, p, .divInc4 k isPop)
    .dec (kToCnt k) zTgt nzTgt
  | .divInc4 k isPop => .inc 4 (si, v, p, .divStep k isPop 0)

lemma sstep_addRem {si v p} {k : Fin 4} {rem : Fin 5} {nv : Option Γ'} {c : CM.Cnt → ℕ}
    (hc4 : c 4 = 0) :
    ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
      (some (si, v, p, .addRem k rem nv), c)
      (some (si, nv, p ++ [false], .run),
        Function.update c (kToCnt k) (c (kToCnt k) + rem.val)) := by
  obtain ⟨r, hr⟩ := rem
  induction r generalizing c with
  | zero =>
    refine ⟨1, by omega, StepsN.single ?_⟩
    simp [CM.sstep, prog, jump, hc4]
  | succ r ih =>
    let c1 := Function.update c (kToCnt k) (c (kToCnt k) + 1)
    have h1 : CM.sstep prog (some (si, v, p, .addRem k ⟨r + 1, hr⟩ nv), c) =
        some (some (si, v, p, .addRem k ⟨r, by omega⟩ nv), c1) := by
      simp [CM.sstep, prog, c1]
    have hc4' : c1 4 = 0 := by
      dsimp only [c1]
      rw [Function.update_of_ne (Ne.symm (kToCnt_ne_4 k)), hc4]
    obtain ⟨n, _, hn⟩ := ih (c := c1) (hr := by omega) hc4'
    have hupd : Function.update c1 (kToCnt k) (c1 (kToCnt k) + r) =
        Function.update c (kToCnt k) (c (kToCnt k) + (r + 1)) := by
      funext j
      by_cases h : j = kToCnt k
      · subst h; simp [c1]; omega
      · simp [c1, h]
    rw [hupd] at hn
    exact ⟨n + 1, by omega, StepsN.head h1 hn⟩

lemma sstep_rmul {si v p} {k : Fin 4} {rem : Fin 5} {nv : Option Γ'} {c : CM.Cnt → ℕ} :
    ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
      (some (si, v, p, .rmul k rem nv), c)
      (some (si, nv, p ++ [false], .run),
        Function.update (Function.update c 4 0) (kToCnt k)
          (c (kToCnt k) + 5 * c 4 + rem.val)) := by
  generalize hb : c 4 = b
  induction b generalizing c with
  | zero =>
    have h0 : CM.sstep prog (some (si, v, p, .rmul k rem nv), c) =
        some (some (si, v, p, .addRem k rem nv), c) := by
      simp [CM.sstep, prog, hb]
    obtain ⟨n, _, hn⟩ := sstep_addRem (si := si) (v := v) (p := p) (k := k) (rem := rem) (nv := nv) hb
    have hupd : Function.update c (kToCnt k) (c (kToCnt k) + rem.val) =
        Function.update (Function.update c 4 0) (kToCnt k) (c (kToCnt k) + 5 * 0 + rem.val) := by
      have : Function.update c 4 0 = c := Function.update_eq_self_iff.2 hb.symm
      rw [this]; simp
    rw [hupd] at hn
    exact ⟨n + 1, by omega, StepsN.head h0 hn⟩
  | succ b ih =>
    let ck := kToCnt k
    let c' := Function.update c 4 b
    let c1 := Function.update c' ck (c' ck + 1)
    let c2 := Function.update c1 ck (c1 ck + 1)
    let c3 := Function.update c2 ck (c2 ck + 1)
    let c4' := Function.update c3 ck (c3 ck + 1)
    let c5 := Function.update c4' ck (c4' ck + 1)
    have s0 : CM.sstep prog (some (si, v, p, .rmul k rem nv), c) =
        some (some (si, v, p, .rmulInc k rem nv 0), c') := by
      have hne : c 4 ≠ 0 := by omega
      simp [CM.sstep, prog, hne, hb, c']
    have s1 : CM.sstep prog (some (si, v, p, .rmulInc k rem nv 0), c') =
        some (some (si, v, p, .rmulInc k rem nv 1), c1) := by simp [CM.sstep, prog, ck, c1]
    have s2 : CM.sstep prog (some (si, v, p, .rmulInc k rem nv 1), c1) =
        some (some (si, v, p, .rmulInc k rem nv 2), c2) := by simp [CM.sstep, prog, ck, c2]
    have s3 : CM.sstep prog (some (si, v, p, .rmulInc k rem nv 2), c2) =
        some (some (si, v, p, .rmulInc k rem nv 3), c3) := by simp [CM.sstep, prog, ck, c3]
    have s4 : CM.sstep prog (some (si, v, p, .rmulInc k rem nv 3), c3) =
        some (some (si, v, p, .rmulInc k rem nv 4), c4') := by simp [CM.sstep, prog, ck, c4']
    have s5 : CM.sstep prog (some (si, v, p, .rmulInc k rem nv 4), c4') =
        some (some (si, v, p, .rmul k rem nv), c5) := by simp [CM.sstep, prog, ck, c5]
    have hloop : StepsN (CM.sstep prog) 6
        (some (si, v, p, .rmul k rem nv), c)
        (some (si, v, p, .rmul k rem nv), c5) :=
      StepsN.head s0 (StepsN.head s1 (StepsN.head s2 (StepsN.head s3 (StepsN.head s4 (StepsN.single s5)))))
    have hc5_4 : c5 4 = b := by
      have hne : (4 : CM.Cnt) ≠ ck := Ne.symm (kToCnt_ne_4 k)
      simp [c5, c4', c3, c2, c1, c', hne]
    obtain ⟨n, _, hn⟩ := ih (c := c5) hc5_4
    have hupd : Function.update (Function.update c5 4 0) ck (c5 ck + 5 * b + rem.val) =
        Function.update (Function.update c 4 0) ck (c ck + 5 * (b + 1) + rem.val) := by
      funext j
      have hne : (4 : CM.Cnt) ≠ ck := Ne.symm (kToCnt_ne_4 k)
      by_cases hj : j = ck
      · subst hj; simp [c5, c4', c3, c2, c1, c', hne.symm]; omega
      · by_cases h4 : j = 4
        · subst h4; simp [hne]
        · simp [c5, c4', c3, c2, c1, c', hj, h4]
    rw [hupd] at hn
    exact ⟨6 + n, by omega, stepsN_trans hloop hn⟩

lemma sstep_moveTo4 {si v p} {k : Fin 4} {d : Fin 4} {c : CM.Cnt → ℕ} :
    ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
      (some (si, v, p, .moveTo4 k d), c)
      (some (si, v, p, .rmul k ⟨d.val + 1, by omega⟩ v),
        Function.update (Function.update c (kToCnt k) 0) 4 (c 4 + c (kToCnt k))) := by
  generalize ha : c (kToCnt k) = a
  induction a generalizing c with
  | zero =>
    refine ⟨1, by omega, StepsN.single ?_⟩
    have hupd : Function.update (Function.update c (kToCnt k) 0) 4 (c 4 + 0) = c := by
      have h1 : Function.update c (kToCnt k) 0 = c := Function.update_eq_self_iff.2 ha.symm
      rw [h1, Nat.add_zero]
      exact Function.update_eq_self_iff.2 rfl
    rw [hupd]
    simp [CM.sstep, prog, ha]
  | succ a ih =>
    let c1 := Function.update c (kToCnt k) a
    let c2 := Function.update c1 4 (c1 4 + 1)
    have s0 : CM.sstep prog (some (si, v, p, .moveTo4 k d), c) =
        some (some (si, v, p, .moveTo4Inc k d), c1) := by simp [CM.sstep, prog, ha, c1]
    have s1 : CM.sstep prog (some (si, v, p, .moveTo4Inc k d), c1) =
        some (some (si, v, p, .moveTo4 k d), c2) := by simp [CM.sstep, prog, c2]
    have hloop : StepsN (CM.sstep prog) 2
        (some (si, v, p, .moveTo4 k d), c)
        (some (si, v, p, .moveTo4 k d), c2) := StepsN.head s0 (StepsN.single s1)
    have hc2k : c2 (kToCnt k) = a := by simp [c2, c1, kToCnt_ne_4 k]
    obtain ⟨n, _, hn⟩ := ih (c := c2) hc2k
    have hupd : Function.update (Function.update c2 (kToCnt k) 0) 4 (c2 4 + a) =
        Function.update (Function.update c (kToCnt k) 0) 4 (c 4 + (a + 1)) := by
      have hne : (4 : CM.Cnt) ≠ kToCnt k := Ne.symm (kToCnt_ne_4 k)
      funext j
      by_cases h4 : j = 4
      · subst h4; simp [c2, c1, hne]; omega
      · by_cases hk : j = kToCnt k
        · subst hk; simp [h4]
        · simp [c2, c1, h4, hk]
    rw [hupd] at hn
    exact ⟨2 + n, by omega, stepsN_trans hloop hn⟩

lemma sstep_moveBack {si v p} {k : Fin 4} {nv : Option Γ'} {c : CM.Cnt → ℕ} :
    ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
      (some (si, v, p, .moveBack k nv), c)
      (some (si, nv, p ++ [false], .run),
        Function.update (Function.update c 4 0) (kToCnt k) (c (kToCnt k) + c 4)) := by
  generalize ha : c 4 = a
  induction a generalizing c with
  | zero =>
    refine ⟨1, by omega, StepsN.single ?_⟩
    have hupd : Function.update (Function.update c 4 0) (kToCnt k) (c (kToCnt k) + 0) = c := by
      have h1 : Function.update c 4 0 = c := Function.update_eq_self_iff.2 ha.symm
      rw [h1, Nat.add_zero]
      exact Function.update_eq_self_iff.2 rfl
    rw [hupd]
    simp [CM.sstep, prog, ha]
  | succ a ih =>
    let c1 := Function.update c 4 a
    let c2 := Function.update c1 (kToCnt k) (c1 (kToCnt k) + 1)
    have s0 : CM.sstep prog (some (si, v, p, .moveBack k nv), c) =
        some (some (si, v, p, .moveBackInc k nv), c1) := by simp [CM.sstep, prog, ha, c1]
    have s1 : CM.sstep prog (some (si, v, p, .moveBackInc k nv), c1) =
        some (some (si, v, p, .moveBack k nv), c2) := by simp [CM.sstep, prog, c2]
    have hloop : StepsN (CM.sstep prog) 2
        (some (si, v, p, .moveBack k nv), c)
        (some (si, v, p, .moveBack k nv), c2) := StepsN.head s0 (StepsN.single s1)
    have hc24 : c2 4 = a := by simp [c2, c1, Ne.symm (kToCnt_ne_4 k)]
    obtain ⟨n, _, hn⟩ := ih (c := c2) hc24
    have hupd : Function.update (Function.update c2 4 0) (kToCnt k) (c2 (kToCnt k) + a) =
        Function.update (Function.update c 4 0) (kToCnt k) (c (kToCnt k) + (a + 1)) := by
      have hne : (4 : CM.Cnt) ≠ kToCnt k := Ne.symm (kToCnt_ne_4 k)
      funext j
      by_cases hk : j = kToCnt k
      · subst hk; simp [c2, c1, hne.symm]; omega
      · by_cases h4 : j = 4
        · subst h4; simp [hk]
        · simp [c2, c1, h4, hk]
    rw [hupd] at hn
    exact ⟨2 + n, by omega, stepsN_trans hloop hn⟩

lemma sstep_divStep {si v p} {k : Fin 4} {isPop : Bool} {c : CM.Cnt → ℕ}
    (nvf : Fin 5 → Option Γ')
    (hnvf : ∀ t, nvf t = match getStmt si p with
      | some (.pop _ f _) => f v (remToOpt t)
      | some (.peek _ f _) => f v (remToOpt t)
      | _ => v) :
    ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
      (some (si, v, p, .divStep k isPop 0), c)
      (some (si, v, p,
          let r : Fin 5 := ⟨c (kToCnt k) % 5, Nat.mod_lt _ (by omega)⟩
          if isPop then .moveBack k (nvf r) else .rmul k r (nvf r)),
        Function.update (Function.update c (kToCnt k) 0) 4 (c 4 + c (kToCnt k) / 5)) := by
  have hne : (4 : CM.Cnt) ≠ kToCnt k := Ne.symm (kToCnt_ne_4 k)
  generalize hq : c (kToCnt k) / 5 = q
  induction q generalizing c with
  | zero =>
    have hlt : c (kToCnt k) < 5 := by omega
    have aux : ∀ rem t (ht : t < 5) (d : CM.Cnt → ℕ),
        rem = c (kToCnt k) - t → t ≤ c (kToCnt k) →
        d (kToCnt k) = rem → (∀ j, j ≠ kToCnt k → d j = c j) →
        ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
          (some (si, v, p, .divStep k isPop ⟨t, ht⟩), d)
          (some (si, v, p,
              let r : Fin 5 := ⟨c (kToCnt k) % 5, Nat.mod_lt _ (by omega)⟩
              if isPop then .moveBack k (nvf r) else .rmul k r (nvf r)),
            Function.update (Function.update c (kToCnt k) 0) 4 (c 4 + 0)) := by
      intro rem
      induction rem with
      | zero =>
        intro t ht d hrem hle hdk hrest
        have hmod : c (kToCnt k) % 5 = t := by
          have : c (kToCnt k) = t := by omega
          rw [this]; exact Nat.mod_eq_of_lt ht
        have hd_eq : d = Function.update (Function.update c (kToCnt k) 0) 4 (c 4 + 0) := by
          funext j
          by_cases h4 : j = 4
          · subst h4; simp [hrest 4 hne]
          · by_cases hk : j = kToCnt k
            · subst hk; simp [h4, hdk]
            · simp [h4, hk, hrest j hk]
        have hr : (⟨t, ht⟩ : Fin 5) = ⟨c (kToCnt k) % 5, Nat.mod_lt _ (by omega)⟩ := by
          ext; exact hmod.symm
        refine ⟨1, by omega, StepsN.single ?_⟩
        by_cases hp : isPop
        · simp [CM.sstep, prog, ← hnvf, hr, hp, hd_eq, hne.symm]
        · simp [CM.sstep, prog, ← hnvf, hr, hp, hd_eq, hne.symm]
      | succ rem' ih' =>
        intro t ht d hrem hle hdk hrest
        have ht4 : t < 4 := by omega
        let d' := Function.update d (kToCnt k) rem'
        have s0 : CM.sstep prog (some (si, v, p, .divStep k isPop ⟨t, ht⟩), d) =
            some (some (si, v, p, .divStep k isPop ⟨t + 1, by omega⟩), d') := by
          simp [CM.sstep, prog, hdk, ht4, d']
        have hd'k : d' (kToCnt k) = rem' := by simp [d']
        have hd'r : ∀ j, j ≠ kToCnt k → d' j = c j := fun j hj => by
          simp [d', hj, hrest j hj]
        obtain ⟨n, _, hn⟩ := ih' (t + 1) (by omega) d' (by omega) (by omega) hd'k hd'r
        exact ⟨n + 1, by omega, StepsN.head s0 hn⟩
    simpa [hq] using aux (c (kToCnt k)) 0 (by omega) c (by simp) (Nat.zero_le _) rfl (fun _ _ => rfl)
  | succ q ih =>
    have hge5 : 5 ≤ c (kToCnt k) := by omega
    let c1 := Function.update c (kToCnt k) (c (kToCnt k) - 1)
    let c2 := Function.update c (kToCnt k) (c (kToCnt k) - 2)
    let c3 := Function.update c (kToCnt k) (c (kToCnt k) - 3)
    let c4 := Function.update c (kToCnt k) (c (kToCnt k) - 4)
    let c5 := Function.update c (kToCnt k) (c (kToCnt k) - 5)
    let c6 := Function.update c5 4 (c5 4 + 1)
    have hstep_dec (t : Fin 5) (ht : t.val < 4) (m : ℕ) (hm : m + 1 ≤ c (kToCnt k)) :
        CM.sstep prog (some (si, v, p, .divStep k isPop t),
            Function.update c (kToCnt k) (c (kToCnt k) - m)) =
          some (some (si, v, p, .divStep k isPop ⟨t.val + 1, by omega⟩),
            Function.update c (kToCnt k) (c (kToCnt k) - (m + 1))) := by
      have hnz : c (kToCnt k) - m ≠ 0 := by omega
      have heq : Function.update (Function.update c (kToCnt k) (c (kToCnt k) - m)) (kToCnt k)
          (c (kToCnt k) - m - 1) = Function.update c (kToCnt k) (c (kToCnt k) - (m + 1)) := by
        funext j; by_cases hj : j = kToCnt k <;> simp [hj]; omega
      simp [CM.sstep, prog, hnz, ht, heq]
    have s0 : CM.sstep prog (some (si, v, p, .divStep k isPop 0), c) =
        some (some (si, v, p, .divStep k isPop 1), c1) := by
      have h := hstep_dec 0 (by omega) 0 (by omega)
      simpa [Function.update_eq_self_iff, c1] using h
    have s1 := hstep_dec 1 (by omega) 1 (by omega)
    have s2 := hstep_dec 2 (by omega) 2 (by omega)
    have s3 := hstep_dec 3 (by omega) 3 (by omega)
    have s4 : CM.sstep prog (some (si, v, p, .divStep k isPop 4), c4) =
        some (some (si, v, p, .divInc4 k isPop), c5) := by
      have hnz : c4 (kToCnt k) ≠ 0 := by simp [c4]; omega
      have heq : Function.update c4 (kToCnt k) (c4 (kToCnt k) - 1) = c5 := by
        funext j; by_cases hj : j = kToCnt k <;> simp [c4, c5, hj]; omega
      simp [CM.sstep, prog, hnz, heq]
    have s5 : CM.sstep prog (some (si, v, p, .divInc4 k isPop), c5) =
        some (some (si, v, p, .divStep k isPop 0), c6) := by
      simp [CM.sstep, prog, c6]
    have hloop : StepsN (CM.sstep prog) 6
        (some (si, v, p, .divStep k isPop 0), c)
        (some (si, v, p, .divStep k isPop 0), c6) :=
      StepsN.head s0 (StepsN.head s1 (StepsN.head s2 (StepsN.head s3 (StepsN.head s4 (StepsN.single s5)))))
    have hc6q : c6 (kToCnt k) / 5 = q := by
      simp [c6, c5, hne.symm]; omega
    obtain ⟨n, _, hn⟩ := ih (c := c6) hc6q
    have hmod : c6 (kToCnt k) % 5 = c (kToCnt k) % 5 := by
      simp [c6, c5, hne.symm]; omega
    have hupd : Function.update (Function.update c6 (kToCnt k) 0) 4 (c6 4 + q) =
        Function.update (Function.update c (kToCnt k) 0) 4 (c 4 + (q + 1)) := by
      funext j
      by_cases h4 : j = 4
      · subst h4; simp [c6, c5, hne]; omega
      · by_cases hk : j = kToCnt k
        · subst hk; simp [h4]
        · simp [c6, c5, h4, hk]
    rw [hupd] at hn
    have hfin : (⟨c6 (kToCnt k) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
        ⟨c (kToCnt k) % 5, Nat.mod_lt _ (by omega)⟩ := by ext; exact hmod
    rw [hfin] at hn
    exact ⟨6 + n, by omega, stepsN_trans hloop hn⟩

lemma sim_stmtAux (l : Λ') (hl : l ∈ suppFin) (v : Option Γ') (S : K' → List Γ')
    (p : List Bool) (q : Stmt') (hq : stmtAt (tr l) p = some q) :
    let res := TM2.stepAux q v S
    let si := findIdx l
    (∀ l', res.l = some l' → l' ∈ suppFin ∧
      ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
        (some (si, v, p, .run), encStacks S)
        (some (findIdx l', res.var, [], .run), encStacks res.stk)) ∧
    (res.l = none →
      ∃ n, 0 < n ∧ StepsN (CM.sstep prog) n
        (some (si, v, p, .run), encStacks S)
        (none, encStacks res.stk)) := by
  have hsup : TM2.SupportsStmt suppFin q := supports_of_stmtAt (supp_closed hl) hq
  induction q generalizing v S p with
  | push k f q' ih =>
    have hget : getStmt (findIdx l) p = some (.push k f q') := by
      simp [getStmt, List.getElem?_eq_getElem (findIdx_lt hl), suppList_findIdx hl, hq]
    have hnext : stmtAt (tr l) (p ++ [false]) = some q' := stmtAt_append_step.1 k f q' hq
    have s0 : CM.sstep prog (some (findIdx l, v, p, .run), encStacks S) =
        some (some (findIdx l, v, p, .moveTo4 (kIdx k) (gIdx (f v))), encStacks S) := by
      simp [CM.sstep, prog, hget, jump]
    obtain ⟨n₁, _, h1⟩ := sstep_moveTo4 (si := findIdx l) (v := v) (p := p)
      (k := kIdx k) (d := gIdx (f v)) (c := encStacks S)
    obtain ⟨n₂, _, h2⟩ := sstep_rmul (si := findIdx l) (v := v) (p := p)
      (k := kIdx k) (rem := ⟨(gIdx (f v)).val + 1, by have := (gIdx (f v)).isLt; omega⟩) (nv := v)
      (c := Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
        (encStacks S 4 + encStacks S (kToCnt (kIdx k))))
    have hstk : Function.update
        (Function.update
          (Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k)))) 4 0)
        (kToCnt (kIdx k))
        (Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k))) (kToCnt (kIdx k)) +
          5 * Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k))) 4 +
          ((gIdx (f v)).val + 1)) =
        encStacks (Function.update S k (f v :: S k)) := by
      have hne : (4 : CM.Cnt) ≠ kToCnt (kIdx k) := Ne.symm (kToCnt_ne_4 (kIdx k))
      rw [← encStacks_update]
      funext j
      by_cases hj : j = kToCnt (kIdx k)
      · subst hj
        simp only [Function.update_self, Function.update_of_ne (kToCnt_ne_4 (kIdx k)),
          encStacks_kToCnt, encStacks_4, Nat.zero_add, enc5]
        omega
      · by_cases h4 : j = 4
        · subst h4; simp [hne]
        · simp [hj, h4]
    rw [hstk] at h2
    have htot := stepsN_trans (stepsN_trans (StepsN.single s0) h1) h2
    have hih := ih v (Function.update S k (f v :: S k)) (p ++ [false]) hnext hsup
    simp only [TM2.stepAux]
    exact ⟨fun l' hl' => let ⟨hm, n₃, _, h3⟩ := hih.1 l' hl';
      ⟨hm, (1 + n₁) + n₂ + n₃, by omega, stepsN_trans htot h3⟩,
      fun hn => let ⟨n₃, _, h3⟩ := hih.2 hn;
      ⟨(1 + n₁) + n₂ + n₃, by omega, stepsN_trans htot h3⟩⟩
  | peek k f q' ih =>
    have hget : getStmt (findIdx l) p = some (.peek k f q') := by
      simp [getStmt, List.getElem?_eq_getElem (findIdx_lt hl), suppList_findIdx hl, hq]
    have hnext : stmtAt (tr l) (p ++ [false]) = some q' := stmtAt_append_step.2.1 k f q' hq
    have s0 : CM.sstep prog (some (findIdx l, v, p, .run), encStacks S) =
        some (some (findIdx l, v, p, .divStep (kIdx k) false 0), encStacks S) := by
      simp [CM.sstep, prog, hget, jump]
    let r : Fin 5 := ⟨encStacks S (kToCnt (kIdx k)) % 5, Nat.mod_lt _ (by omega)⟩
    have hr_opt : remToOpt r = (S k).head? := by
      simpa [r, encStacks_kToCnt] using enc5_mod5 (S k)
    obtain ⟨n₁, _, h1⟩ := sstep_divStep (si := findIdx l) (v := v) (p := p)
      (k := kIdx k) (isPop := false) (c := encStacks S)
      (fun t => f v (remToOpt t)) (fun t => by simp [hget])
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    change StepsN (CM.sstep prog) n₁ _ (some (_, _, _, .rmul (kIdx k) r (f v (remToOpt r))), _) at h1
    obtain ⟨n₂, _, h2⟩ := sstep_rmul (si := findIdx l) (v := v) (p := p)
      (k := kIdx k) (rem := r) (nv := f v (remToOpt r))
      (c := Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
        (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5))
    have hstk : Function.update
        (Function.update
          (Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5)) 4 0)
        (kToCnt (kIdx k))
        (Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5) (kToCnt (kIdx k)) +
          5 * Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5) 4 + r.val) =
        encStacks S := by
      have hne : (4 : CM.Cnt) ≠ kToCnt (kIdx k) := Ne.symm (kToCnt_ne_4 (kIdx k))
      funext j
      by_cases hj : j = kToCnt (kIdx k)
      · subst hj; simp [hne.symm, r]; omega
      · by_cases h4 : j = 4
        · subst h4; simp [hne]
        · simp [hj, h4]
    rw [hr_opt] at h1
    rw [hstk, hr_opt] at h2
    have htot := stepsN_trans (stepsN_trans (StepsN.single s0) h1) h2
    have hih := ih (f v (S k).head?) S (p ++ [false]) hnext hsup
    simp only [TM2.stepAux]
    exact ⟨fun l' hl' => let ⟨hm, n₃, _, h3⟩ := hih.1 l' hl';
      ⟨hm, (1 + n₁) + n₂ + n₃, by omega, stepsN_trans htot h3⟩,
      fun hn => let ⟨n₃, _, h3⟩ := hih.2 hn;
      ⟨(1 + n₁) + n₂ + n₃, by omega, stepsN_trans htot h3⟩⟩
  | pop k f q' ih =>
    have hget : getStmt (findIdx l) p = some (.pop k f q') := by
      simp [getStmt, List.getElem?_eq_getElem (findIdx_lt hl), suppList_findIdx hl, hq]
    have hnext : stmtAt (tr l) (p ++ [false]) = some q' := stmtAt_append_step.2.2.1 k f q' hq
    have s0 : CM.sstep prog (some (findIdx l, v, p, .run), encStacks S) =
        some (some (findIdx l, v, p, .divStep (kIdx k) true 0), encStacks S) := by
      simp [CM.sstep, prog, hget, jump]
    let r : Fin 5 := ⟨encStacks S (kToCnt (kIdx k)) % 5, Nat.mod_lt _ (by omega)⟩
    have hr_opt : remToOpt r = (S k).head? := by
      simpa [r, encStacks_kToCnt] using enc5_mod5 (S k)
    obtain ⟨n₁, _, h1⟩ := sstep_divStep (si := findIdx l) (v := v) (p := p)
      (k := kIdx k) (isPop := true) (c := encStacks S)
      (fun t => f v (remToOpt t)) (fun t => by simp [hget])
    simp only [↓reduceIte] at h1
    change StepsN (CM.sstep prog) n₁ _ (some (_, _, _, .moveBack (kIdx k) (f v (remToOpt r))), _) at h1
    obtain ⟨n₂, _, h2⟩ := sstep_moveBack (si := findIdx l) (v := v) (p := p)
      (k := kIdx k) (nv := f v (remToOpt r))
      (c := Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
        (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5))
    have hstk : Function.update
        (Function.update
          (Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5)) 4 0)
        (kToCnt (kIdx k))
        (Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5) (kToCnt (kIdx k)) +
          Function.update (Function.update (encStacks S) (kToCnt (kIdx k)) 0) 4
            (encStacks S 4 + encStacks S (kToCnt (kIdx k)) / 5) 4) =
        encStacks (Function.update S k (S k).tail) := by
      have hne : (4 : CM.Cnt) ≠ kToCnt (kIdx k) := Ne.symm (kToCnt_ne_4 (kIdx k))
      rw [← encStacks_update]
      funext j
      by_cases hj : j = kToCnt (kIdx k)
      · subst hj; simp [hne.symm, encStacks_kToCnt, enc5_div5]
      · by_cases h4 : j = 4
        · subst h4; simp [hne]
        · simp [hj, h4]
    rw [hr_opt] at h1
    rw [hstk, hr_opt] at h2
    have htot := stepsN_trans (stepsN_trans (StepsN.single s0) h1) h2
    have hih := ih (f v (S k).head?) (Function.update S k (S k).tail) (p ++ [false]) hnext hsup
    simp only [TM2.stepAux]
    exact ⟨fun l' hl' => let ⟨hm, n₃, _, h3⟩ := hih.1 l' hl';
      ⟨hm, (1 + n₁) + n₂ + n₃, by omega, stepsN_trans htot h3⟩,
      fun hn => let ⟨n₃, _, h3⟩ := hih.2 hn;
      ⟨(1 + n₁) + n₂ + n₃, by omega, stepsN_trans htot h3⟩⟩
  | load f q' ih =>
    have hget : getStmt (findIdx l) p = some (.load f q') := by
      simp [getStmt, List.getElem?_eq_getElem (findIdx_lt hl), suppList_findIdx hl, hq]
    have hnext : stmtAt (tr l) (p ++ [false]) = some q' := stmtAt_append_step.2.2.2.1 f q' hq
    have s0 : CM.sstep prog (some (findIdx l, v, p, .run), encStacks S) =
        some (some (findIdx l, f v, p ++ [false], .run), encStacks S) := by
      simp [CM.sstep, prog, hget, jump]
    have hih := ih (f v) S (p ++ [false]) hnext hsup
    simp only [TM2.stepAux]
    exact ⟨fun l' hl' => let ⟨hm, n₃, _, h3⟩ := hih.1 l' hl';
      ⟨hm, 1 + n₃, by omega, stepsN_trans (StepsN.single s0) h3⟩,
      fun hn => let ⟨n₃, _, h3⟩ := hih.2 hn;
      ⟨1 + n₃, by omega, stepsN_trans (StepsN.single s0) h3⟩⟩
  | branch f q₁ q₂ ih₁ ih₂ =>
    have hget : getStmt (findIdx l) p = some (.branch f q₁ q₂) := by
      simp [getStmt, List.getElem?_eq_getElem (findIdx_lt hl), suppList_findIdx hl, hq]
    have hnext := stmtAt_append_step.2.2.2.2 f q₁ q₂ hq
    simp only [TM2.stepAux]
    cases hb : f v with
    | true =>
      have s0 : CM.sstep prog (some (findIdx l, v, p, .run), encStacks S) =
          some (some (findIdx l, v, p ++ [false], .run), encStacks S) := by
        simp [CM.sstep, prog, hget, jump, hb]
      have hih := ih₁ v S (p ++ [false]) hnext.1 hsup.1
      exact ⟨fun l' hl' => let ⟨hm, n₃, _, h3⟩ := hih.1 l' hl';
        ⟨hm, 1 + n₃, by omega, stepsN_trans (StepsN.single s0) h3⟩,
        fun hn => let ⟨n₃, _, h3⟩ := hih.2 hn;
        ⟨1 + n₃, by omega, stepsN_trans (StepsN.single s0) h3⟩⟩
    | false =>
      have s0 : CM.sstep prog (some (findIdx l, v, p, .run), encStacks S) =
          some (some (findIdx l, v, p ++ [true], .run), encStacks S) := by
        simp [CM.sstep, prog, hget, jump, hb]
      have hih := ih₂ v S (p ++ [true]) hnext.2 hsup.2
      exact ⟨fun l' hl' => let ⟨hm, n₃, _, h3⟩ := hih.1 l' hl';
        ⟨hm, 1 + n₃, by omega, stepsN_trans (StepsN.single s0) h3⟩,
        fun hn => let ⟨n₃, _, h3⟩ := hih.2 hn;
        ⟨1 + n₃, by omega, stepsN_trans (StepsN.single s0) h3⟩⟩
  | goto f =>
    have hget : getStmt (findIdx l) p = some (.goto f) := by
      simp [getStmt, List.getElem?_eq_getElem (findIdx_lt hl), suppList_findIdx hl, hq]
    simp only [TM2.stepAux]
    refine ⟨fun l' hl' => ?_, fun hn => by cases hn⟩
    injection hl' with hl'; subst hl'
    refine ⟨hsup v, 1, by omega, StepsN.single ?_⟩
    simp [CM.sstep, prog, hget, jump]
  | halt =>
    have hget : getStmt (findIdx l) p = some .halt := by
      simp [getStmt, List.getElem?_eq_getElem (findIdx_lt hl), suppList_findIdx hl, hq]
    simp only [TM2.stepAux]
    refine ⟨(fun l' hl' => by cases hl'), (fun _ => ⟨1, by omega, StepsN.single ?_⟩)⟩
    simp [CM.sstep, prog, hget]

noncomputable def labList : List Lab :=
  (List.range suppList.length).flatMap fun si =>
    allVars.flatMap fun v =>
      let ps := match suppList[si]? with | none => [] | some l => allPaths (tr l)
      ps.flatMap fun p => allPhases.map fun ph => (si, v, p, ph)

lemma mem_labList {si : ℕ} {v : Option Γ'} {p : List Bool} {ph : Phase}
    (hsi : si < suppList.length) (hp : p ∈ allPaths (tr (suppList[si]'hsi))) :
    (si, v, p, ph) ∈ labList := by
  unfold labList
  refine List.mem_flatMap.2 ⟨si, List.mem_range.2 hsi, ?_⟩
  refine List.mem_flatMap.2 ⟨v, mem_allVars v, ?_⟩
  simp only [List.getElem?_eq_getElem hsi]
  refine List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem (mem_allPhases ph)⟩

noncomputable def labIdx (L : Lab) : ℕ := labList.idxOf L

def ValidLab : Lab → Prop
  | (si, _, p, .run) =>
    ∃ hsi : si < suppList.length, ∃ q, stmtAt (tr (suppList[si]'hsi)) p = some q
  | (si, _, p, .moveTo4 k _) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.push (kOfFin k) f q)
  | (si, _, p, .moveTo4Inc k _) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.push (kOfFin k) f q)
  | (si, _, p, .moveBack k _) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.pop (kOfFin k) f q)
  | (si, _, p, .moveBackInc k _) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.pop (kOfFin k) f q)
  | (si, _, p, .rmul k _ _) =>
    ∃ hsi : si < suppList.length,
      (∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.push (kOfFin k) f q)) ∨
      (∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.peek (kOfFin k) f q))
  | (si, _, p, .rmulInc k _ _ _) =>
    ∃ hsi : si < suppList.length,
      (∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.push (kOfFin k) f q)) ∨
      (∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.peek (kOfFin k) f q))
  | (si, _, p, .addRem k _ _) =>
    ∃ hsi : si < suppList.length,
      (∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.push (kOfFin k) f q)) ∨
      (∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.peek (kOfFin k) f q))
  | (si, _, p, .divStep k true _) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.pop (kOfFin k) f q)
  | (si, _, p, .divInc4 k true) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.pop (kOfFin k) f q)
  | (si, _, p, .divStep k false _) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.peek (kOfFin k) f q)
  | (si, _, p, .divInc4 k false) =>
    ∃ hsi : si < suppList.length, ∃ f q, stmtAt (tr (suppList[si]'hsi)) p = some (.peek (kOfFin k) f q)

lemma validLab_mem_labList {L : Lab} (hV : ValidLab L) : L ∈ labList := by
  obtain ⟨si, v, p, ph⟩ := L
  cases ph with
  | run => obtain ⟨hsi, q, hq⟩ := hV; exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | moveTo4 k d => obtain ⟨hsi, f, q, hq⟩ := hV; exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | moveTo4Inc k d => obtain ⟨hsi, f, q, hq⟩ := hV; exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | moveBack k nv => obtain ⟨hsi, f, q, hq⟩ := hV; exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | moveBackInc k nv => obtain ⟨hsi, f, q, hq⟩ := hV; exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | rmul k r nv =>
    obtain ⟨hsi, ⟨f, q, hq⟩ | ⟨f, q, hq⟩⟩ := hV <;> exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | rmulInc k r nv t =>
    obtain ⟨hsi, ⟨f, q, hq⟩ | ⟨f, q, hq⟩⟩ := hV <;> exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | addRem k r nv =>
    obtain ⟨hsi, ⟨f, q, hq⟩ | ⟨f, q, hq⟩⟩ := hV <;> exact mem_labList hsi (mem_allPaths_of_stmtAt hq)
  | divStep k b t =>
    cases b <;> (obtain ⟨hsi, f, q, hq⟩ := hV; exact mem_labList hsi (mem_allPaths_of_stmtAt hq))
  | divInc4 k b =>
    cases b <;> (obtain ⟨hsi, f, q, hq⟩ := hV; exact mem_labList hsi (mem_allPaths_of_stmtAt hq))

lemma sstep_jump_tgt {L : Type} {P : L → CM.SInstr L} {l l' : L} {tgt : L} {c c' : CM.Cnt → ℕ}
    (hP : P l = jump tgt) (hs : CM.sstep P (some l, c) = some (some l', c')) : l' = tgt := by
  simp only [CM.sstep, hP, jump] at hs
  by_cases hz : c 4 = 0 <;> simp [hz] at hs <;> exact hs.1.symm

lemma sstep_inc_tgt {L : Type} {P : L → CM.SInstr L} {l l' tgt : L} {j : CM.Cnt} {c c' : CM.Cnt → ℕ}
    (hP : P l = .inc j tgt) (hs : CM.sstep P (some l, c) = some (some l', c')) : l' = tgt := by
  simp only [CM.sstep, hP] at hs; simp at hs; exact hs.1.symm

lemma sstep_dec_tgt {L : Type} {P : L → CM.SInstr L} {l l' z nz : L} {j : CM.Cnt} {c c' : CM.Cnt → ℕ}
    (hP : P l = .dec j z nz) (hs : CM.sstep P (some l, c) = some (some l', c')) :
    l' = z ∨ l' = nz := by
  simp only [CM.sstep, hP] at hs
  by_cases hz : c j = 0 <;> simp [hz] at hs
  · left; exact hs.1.symm
  · right; exact hs.1.symm

lemma validLab_closed (L : Lab) (c : CM.Cnt → ℕ) (L' : Lab) (c' : CM.Cnt → ℕ)
    (hV : ValidLab L) (hs : CM.sstep prog (some L, c) = some (some L', c')) :
    ValidLab L' := by
  obtain ⟨si, v, p, ph⟩ := L
  cases ph with
  | run =>
    obtain ⟨hsi, q, hq⟩ := hV
    have hget : getStmt si p = some q := by simp [getStmt, List.getElem?_eq_getElem hsi, hq]; rfl
    cases q with
    | push k f q' =>
      have hp : prog (si, v, p, .run) = jump (si, v, p, .moveTo4 (kIdx k) (gIdx (f v))) := by
        simp [prog, hget]
      rw [sstep_jump_tgt hp hs]; exact ⟨hsi, f, q', by simpa using hq⟩
    | pop k f q' =>
      have hp : prog (si, v, p, .run) = jump (si, v, p, .divStep (kIdx k) true 0) := by
        simp [prog, hget]
      rw [sstep_jump_tgt hp hs]; exact ⟨hsi, f, q', by simpa using hq⟩
    | peek k f q' =>
      have hp : prog (si, v, p, .run) = jump (si, v, p, .divStep (kIdx k) false 0) := by
        simp [prog, hget]
      rw [sstep_jump_tgt hp hs]; exact ⟨hsi, f, q', by simpa using hq⟩
    | load f q' =>
      have hp : prog (si, v, p, .run) = jump (si, f v, p ++ [false], .run) := by
        simp [prog, hget]
      rw [sstep_jump_tgt hp hs]; exact ⟨hsi, q', stmtAt_append_step.2.2.2.1 f q' hq⟩
    | branch f q₁ q₂ =>
      have hp : prog (si, v, p, .run) = jump (si, v, p ++ [if f v then false else true], .run) := by
        simp [prog, hget]
      rw [sstep_jump_tgt hp hs]
      have hb := stmtAt_append_step.2.2.2.2 f q₁ q₂ hq
      cases hf : f v
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hsi, q₂, hb.2⟩
      · simp only [↓reduceIte]; exact ⟨hsi, q₁, hb.1⟩
    | goto f =>
      have hp : prog (si, v, p, .run) = jump (findIdx (f v), v, [], .run) := by
        simp [prog, hget]
      rw [sstep_jump_tgt hp hs]
      have hlm : suppList[si]'hsi ∈ suppFin := Finset.mem_toList.1 (List.getElem_mem hsi)
      have hfm : f v ∈ suppFin := supports_of_stmtAt (supp_closed hlm) hq v
      exact ⟨findIdx_lt hfm, tr (suppList[findIdx (f v)]'(findIdx_lt hfm)), stmtAt_nil _⟩
    | halt => simp [CM.sstep, prog, hget] at hs
  | moveTo4 k d =>
    obtain ⟨hsi, f, q, hq⟩ := hV
    rcases sstep_dec_tgt (by rfl : prog (si, v, p, .moveTo4 k d) = _) hs with rfl | rfl
    · exact ⟨hsi, Or.inl ⟨f, q, hq⟩⟩
    · exact ⟨hsi, f, q, hq⟩
  | moveTo4Inc k d =>
    obtain ⟨hsi, f, q, hq⟩ := hV
    rw [sstep_inc_tgt (by rfl : prog (si, v, p, .moveTo4Inc k d) = _) hs]
    exact ⟨hsi, f, q, hq⟩
  | moveBack k nv =>
    obtain ⟨hsi, f, q, hq⟩ := hV
    rcases sstep_dec_tgt (by rfl : prog (si, v, p, .moveBack k nv) = _) hs with rfl | rfl
    · exact ⟨hsi, q, stmtAt_append_step.2.2.1 (kOfFin k) f q hq⟩
    · exact ⟨hsi, f, q, hq⟩
  | moveBackInc k nv =>
    obtain ⟨hsi, f, q, hq⟩ := hV
    rw [sstep_inc_tgt (by rfl : prog (si, v, p, .moveBackInc k nv) = _) hs]
    exact ⟨hsi, f, q, hq⟩
  | rmul k r nv =>
    obtain ⟨hsi, hor⟩ := hV
    rcases sstep_dec_tgt (by rfl : prog (si, v, p, .rmul k r nv) = _) hs with rfl | rfl <;> exact ⟨hsi, hor⟩
  | rmulInc k r nv t =>
    obtain ⟨hsi, hor⟩ := hV
    by_cases ht : t.val < 4
    · have hp : prog (si, v, p, .rmulInc k r nv t) =
          .inc (kToCnt k) (si, v, p, .rmulInc k r nv ⟨t.val + 1, by omega⟩) := by simp [prog, ht]
      rw [sstep_inc_tgt hp hs]; exact ⟨hsi, hor⟩
    · have hp : prog (si, v, p, .rmulInc k r nv t) =
          .inc (kToCnt k) (si, v, p, .rmul k r nv) := by simp [prog, ht]
      rw [sstep_inc_tgt hp hs]; exact ⟨hsi, hor⟩
  | addRem k r nv =>
    obtain ⟨hsi, hor⟩ := hV
    by_cases hr : r.val = 0
    · have hp : prog (si, v, p, .addRem k r nv) = jump (si, nv, p ++ [false], .run) := by
        simp [prog, hr]
      rw [sstep_jump_tgt hp hs]
      rcases hor with ⟨f, q, hq⟩ | ⟨f, q, hq⟩
      · exact ⟨hsi, q, stmtAt_append_step.1 (kOfFin k) f q hq⟩
      · exact ⟨hsi, q, stmtAt_append_step.2.1 (kOfFin k) f q hq⟩
    · have hp : prog (si, v, p, .addRem k r nv) =
          .inc (kToCnt k) (si, v, p, .addRem k ⟨r.val - 1, by omega⟩ nv) := by simp [prog, hr]
      rw [sstep_inc_tgt hp hs]; exact ⟨hsi, hor⟩
  | divStep k b t =>
    cases b with
    | true =>
      obtain ⟨hsi, f, q, hq⟩ := hV
      rcases sstep_dec_tgt (by rfl : prog (si, v, p, .divStep k true t) = _) hs with rfl | rfl
      · exact ⟨hsi, f, q, hq⟩
      · by_cases ht : t.val < 4 <;> simp only [ht, ↓reduceDIte] <;> exact ⟨hsi, f, q, hq⟩
    | false =>
      obtain ⟨hsi, f, q, hq⟩ := hV
      rcases sstep_dec_tgt (by rfl : prog (si, v, p, .divStep k false t) = _) hs with rfl | rfl
      · exact ⟨hsi, Or.inr ⟨f, q, hq⟩⟩
      · by_cases ht : t.val < 4 <;> simp only [ht, ↓reduceDIte] <;> exact ⟨hsi, f, q, hq⟩
  | divInc4 k b =>
    cases b <;> (obtain ⟨hsi, f, q, hq⟩ := hV; rw [sstep_inc_tgt (by rfl : prog (si, v, p, .divInc4 k _) = _) hs]; exact ⟨hsi, f, q, hq⟩)

noncomputable def M_univ : List CM.Instr := CM.compile labList labIdx prog

noncomputable def entry0 : ℕ :=
  3 * labIdx (findIdx (trNormal cU Cont'.halt), none, [], .run)

/-- Primitive-recursive encoding of `enc5 (trList [e])`. -/
def bitsStep (s : ℕ × List Bool) : ℕ × List Bool :=
  if s.1 = 0 then (0, s.2)
  else (s.1 / 2, (s.1 % 2 == 1) :: s.2)

def bitsBigEndian (e : ℕ) : List Bool :=
  (Nat.iterate bitsStep e (e, [])).2

def enc5Input (e : ℕ) : ℕ :=
  (bitsBigEndian e).foldl (fun acc b => 5 * acc + if b then 4 else 3) 2

lemma enc5_append_cons (gs : List Γ') :
    enc5 (gs ++ [.cons]) = gs.foldr (fun g acc => 5 * acc + (gIdx g).val + 1) 2 := by
  induction gs with
  | nil => simp [enc5, gIdx]
  | cons g gs ih => simp [enc5, ih]

lemma bitsStep_iter (k n : ℕ) (acc : List Bool) (hk : n ≤ k) :
    (Nat.iterate bitsStep k (n, acc)).2 = (Nat.digits 2 n).reverse.map (· == 1) ++ acc := by
  induction k generalizing n acc with
  | zero =>
    have : n = 0 := by omega
    subst this; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      simpa [bitsStep] using ih 0 acc (Nat.zero_le _)
    | succ n' =>
      have hpos : n' + 1 ≠ 0 := Nat.succ_ne_zero _
      have hdiv : (n' + 1) / 2 ≤ k := by omega
      simp only [bitsStep, hpos, ↓reduceIte]
      rw [ih ((n' + 1) / 2) (((n' + 1) % 2 == 1) :: acc) hdiv]
      rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < n' + 1)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

lemma trPosNum_eq_digits (p : PosNum) :
    trPosNum p = (Nat.digits 2 (p : ℕ)).map (fun d => if d == 1 then Γ'.bit1 else Γ'.bit0) := by
  induction p with
  | one => simp [trPosNum]
  | bit0 p ih =>
    have hpos : 0 < (p : ℕ) := PosNum.cast_pos p
    have hcast : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by simp; omega
    rw [trPosNum, hcast, ih, Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * (p : ℕ))]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
  | bit1 p ih =>
    have hpos : 0 < (p : ℕ) := PosNum.cast_pos p
    have hcast : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by simp; omega
    rw [trPosNum, hcast, ih, Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * (p : ℕ) + 1)]
    have hm : (2 * (p : ℕ) + 1) % 2 = 1 := by omega
    have hd : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
    simp [hm, hd]

lemma trNat_eq_digits (e : ℕ) :
    trNat e = (Nat.digits 2 e).map (fun d => if d == 1 then Γ'.bit1 else Γ'.bit0) := by
  unfold trNat
  cases hn : (e : Num) with
  | zero =>
    have he : e = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    subst he; simp [trNum]
  | pos p =>
    have he : e = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    rw [he, trNum, trPosNum_eq_digits]

lemma enc5Input_eq (e : ℕ) : enc5Input e = enc5 (trList [e]) := by
  unfold enc5Input bitsBigEndian
  rw [bitsStep_iter e e [] le_rfl, List.append_nil]
  simp only [trList, enc5_append_cons, trNat_eq_digits, List.foldl_eq_foldr_reverse]
  rw [List.map_reverse, List.reverse_reverse, List.foldr_map, List.foldr_map]
  congr 1
  funext b acc
  by_cases hb : b = 1
  · simp [hb, gIdx]
  · simp [hb, gIdx]

lemma primrec_enc5Input : Primrec enc5Input := by
  have hbitsStep : Primrec bitsStep := by
    unfold bitsStep
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.pair (Primrec.const 0) Primrec.snd) ?_
    refine Primrec.pair
      (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))
      (Primrec.list_cons.comp
        (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1))
        Primrec.snd)
  have hbits : Primrec bitsBigEndian := by
    unfold bitsBigEndian
    exact Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const []))
      (hbitsStep.comp Primrec.snd).to₂)
  unfold enc5Input
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × Bool) => 5 * p.1 + if p.2 = true then 4 else 3) :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) (Primrec.fst.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 4) (Primrec.const 3))).to₂
  exact Primrec.list_foldl hbits (Primrec.const 2) hstep

noncomputable def initCfg (e : ℕ) : CM.Cfg :=
  ⟨entry0, fun j => if j = 0 then enc5Input e else 0⟩

lemma initCfg_eq_encStacks (e : ℕ) :
    (fun j : CM.Cnt => if j = 0 then enc5Input e else 0) =
      encStacks (Turing.PartrecToTM2.K'.elim (trList [e]) [] [] []) := by
  funext j
  fin_cases j <;> simp [encStacks, enc5Input_eq, Turing.PartrecToTM2.K'.elim, enc5]

lemma univ_halts_iff (e : ℕ) : CM.Halts M_univ (initCfg e) ↔ (univFn e).Dom := by
  let l0 : Λ' := trNormal cU Cont'.halt
  let L0 : Lab := (findIdx l0, none, [], .run)
  have hV0 : ValidLab L0 := ⟨findIdx_lt supp_init_mem, tr (suppList[findIdx l0]'(findIdx_lt supp_init_mem)), stmtAt_nil _⟩
  have hidx : ∀ L : Lab, ValidLab L → ∃ h : labIdx L < labList.length, labList[labIdx L]'h = L := by
    intro L hV
    have hm := validLab_mem_labList hV
    have hlt : labIdx L < labList.length := List.idxOf_lt_length_iff.2 hm
    exact ⟨hlt, List.getElem_idxOf hlt⟩
  have h1 : CM.Halts M_univ (initCfg e) ↔
      (StateTransition.eval (CM.sstep prog) (some L0,
        encStacks (Turing.PartrecToTM2.K'.elim (trList [e]) [] [] []))).Dom := by
    change CM.Halts (CM.compile labList labIdx prog) ⟨3 * labIdx L0, _⟩ ↔ _
    rw [initCfg_eq_encStacks]
    exact CM.compile_halts_iff_valid labList labIdx prog ValidLab hidx validLab_closed L0 hV0 _
  rw [h1, ← cU_dom_iff e]
  have htr_eq : (StateTransition.eval (TM2.step tr) (init cU [e])).Dom ↔ (cU.eval [e]).Dom := by
    rw [tr_eval cU [e]]
    simp [Part.map_eq_map]
  rw [← htr_eq]
  rw [eval_dom_iff_stepsN (CM.sstep prog)]
  have htm_iff := eval_dom_iff_stepsN (TM2.step tr) (init cU [e])
  refine Iff.trans ?_ htm_iff.symm
  have sim_iff : ∀ (l : Λ') (v : Option Γ') (S : K' → List Γ'), l ∈ suppFin →
      ((∃ n y, StepsN (CM.sstep prog) n (some (findIdx l, v, [], .run), encStacks S) y ∧ CM.sstep prog y = none) ↔
       (∃ k cfg, StepsN (TM2.step tr) k ⟨some l, v, S⟩ cfg ∧ TM2.step tr cfg = none)) := by
    intro l v S hl
    constructor
    · rintro ⟨n, y, hr, hy⟩
      induction n using Nat.strong_induction_on generalizing l v S with
      | _ n ih =>
        have hs := sim_stmtAux l hl v S [] (tr l) (stmtAt_nil (tr l))
        have hstep_eq : TM2.step tr ⟨some l, v, S⟩ = some (TM2.stepAux (tr l) v S) := rfl
        cases hres : (TM2.stepAux (tr l) v S).l with
        | none =>
          refine ⟨1, TM2.stepAux (tr l) v S, StepsN.single hstep_eq, ?_⟩
          cases hcfg : TM2.stepAux (tr l) v S
          rw [hcfg] at hres; simp at hres; subst hres; rfl
        | some l' =>
          obtain ⟨hl'mem, d, hdpos, hd⟩ := hs.1 l' hres
          obtain ⟨hdle, hrest⟩ := stepsN_of_none_le hd hr hy
          obtain ⟨k, cfg, hk, hcfg⟩ := ih (n - d) (by omega) l' (TM2.stepAux (tr l) v S).var
            (TM2.stepAux (tr l) v S).stk hl'mem hrest
          have hmid_eq : TM2.stepAux (tr l) v S =
              ⟨some l', (TM2.stepAux (tr l) v S).var, (TM2.stepAux (tr l) v S).stk⟩ := by
            cases h' : TM2.stepAux (tr l) v S; rw [h'] at hres; simp at hres; subst hres; rfl
          rw [hmid_eq] at hstep_eq
          exact ⟨k + 1, cfg, StepsN.head hstep_eq hk, hcfg⟩
    · rintro ⟨k, cfg, hr, hcfg⟩
      induction k generalizing l v S with
      | zero =>
        subst hr; simp [TM2.step] at hcfg
      | succ k ih =>
        obtain ⟨mid, hmid, hmidcfg⟩ := hr
        simp only [TM2.step, Option.some.injEq] at hmid
        subst hmid
        have hs := sim_stmtAux l hl v S [] (tr l) (stmtAt_nil (tr l))
        cases hres : (TM2.stepAux (tr l) v S).l with
        | none =>
          obtain ⟨d, _, hd⟩ := hs.2 hres
          exact ⟨d, (none, (encStacks (TM2.stepAux (tr l) v S).stk)), hd, rfl⟩
        | some l' =>
          obtain ⟨hl'mem, d, _, hd⟩ := hs.1 l' hres
          have hmid_eq : TM2.stepAux (tr l) v S =
              ⟨some l', (TM2.stepAux (tr l) v S).var, (TM2.stepAux (tr l) v S).stk⟩ := by
            cases h' : TM2.stepAux (tr l) v S; rw [h'] at hres; simp at hres; subst hres; rfl
          rw [hmid_eq] at hmidcfg
          obtain ⟨n, y, hn, hy⟩ := ih l' (TM2.stepAux (tr l) v S).var
            (TM2.stepAux (tr l) v S).stk hl'mem hmidcfg
          exact ⟨d + n, y, stepsN_trans hd hn, hy⟩
  exact sim_iff l0 none (K'.elim (trList [e]) [] [] []) supp_init_mem

end UnivCM


/-! ### Part 3: Switch-variable pattern reduction for 5-counter machines -/

namespace Graham

open OMA.S_erasing_pattern_language_equivalence

def encCfg (m : ℕ) (x : CM.Cfg) : List (Fin 2) :=
  List.replicate (min x.q m + 1) 0 ++
  List.replicate (x.c 0 + 1) 1 ++ List.replicate (m + 2) 0 ++
  List.replicate (x.c 1 + 1) 1 ++ List.replicate (m + 2) 0 ++
  List.replicate (x.c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++
  List.replicate (x.c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++
  List.replicate (x.c 4 + 1) 1

def IsHistory (M : List CM.Instr) (cs : List CM.Cfg) : Prop :=
  ∃ hne : cs ≠ [],
    (∀ i (h : i + 1 < cs.length), CM.step M cs[i] = some cs[i + 1]) ∧
    M.length ≤ (cs.getLast hne).q

lemma exists_history_of_halts {M : List CM.Instr} {x0 : CM.Cfg} (h : CM.Halts M x0) :
    ∃ cs : List CM.Cfg, cs.head? = some x0 ∧ IsHistory M cs := by
  rw [CM.Halts, eval_dom_iff_stepsN] at h
  obtain ⟨n, y, hr, hy⟩ := h
  induction n generalizing x0 with
  | zero =>
    subst hr
    refine ⟨[x0], rfl, List.cons_ne_nil _ _, ?_, ?_⟩
    · intro i hi; simp at hi
    · simpa using (CM.step_eq_none_iff M x0).1 hy
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := hr
    obtain ⟨cs, hhead, hne, hsteps, hlast⟩ := ih hzy
    refine ⟨x0 :: cs, rfl, List.cons_ne_nil _ _, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        cases cs with
        | nil => exact absurd rfl hne
        | cons z' cs' =>
          simp at hhead; subst hhead; simpa using hz
      | succ i' =>
        have hi' : i' + 1 < cs.length := by simpa using hi
        simpa using hsteps i' hi'
    · simpa [List.getLast_cons hne] using hlast

def histWord (M : List CM.Instr) (cs : List CM.Cfg) : List (Fin 2) :=
  List.replicate (M.length + 4) 0 ++ [1] ++
    cs.flatMap (encCfg M.length) ++ List.replicate (M.length + 3) 0 ++ [1, 1]

def noZerosAbove (b : ℕ) (w : List (Fin 2)) : Prop :=
  ¬ List.replicate (b + 1) 0 <:+: w

lemma replicate_infix_iff {α : Type*} {a : α} {k : ℕ} {w : List α} :
    List.replicate k a <:+: w ↔ ∃ p q, w = p ++ List.replicate k a ++ q := by
  constructor
  · rintro ⟨p, q, h⟩; exact ⟨p, q, h.symm⟩
  · rintro ⟨p, q, h⟩; exact ⟨p, q, h.symm⟩

lemma noZerosAbove_mono {a b : ℕ} {w : List (Fin 2)} (h : a ≤ b) (hw : noZerosAbove a w) :
    noZerosAbove b w := by
  intro hinf
  obtain ⟨p, q, heq⟩ := replicate_infix_iff.1 hinf
  apply hw
  refine replicate_infix_iff.2 ⟨p, List.replicate (b - a) 0 ++ q, ?_⟩
  rw [heq, List.append_assoc p, List.append_assoc p]
  have hrep : List.replicate (b + 1) (0 : Fin 2) =
      List.replicate (a + 1) 0 ++ List.replicate (b - a) 0 := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hrep, List.append_assoc]

lemma noZerosAbove_append {a b : ℕ} {u v : List (Fin 2)}
    (hu : noZerosAbove a u) (hv : noZerosAbove b v) :
    noZerosAbove (a + b) (u ++ v) := by
  intro hinf
  obtain ⟨p, q, heq⟩ := replicate_infix_iff.1 hinf
  by_cases hle : p.length + (a + 1) ≤ u.length
  · apply hu
    refine replicate_infix_iff.2 ⟨p, (u.drop (p.length + (a + 1))), ?_⟩
    have hsplit : u = (u ++ v).take u.length := by simp
    have ht := congrArg (List.take u.length) heq
    have hrep : List.replicate (a + b + 1) (0 : Fin 2) =
        List.replicate (a + 1) 0 ++ List.replicate b 0 := by
      rw [← List.replicate_add]; congr 1; omega
    have : u.take (p.length + (a + 1)) = p ++ List.replicate (a + 1) 0 := by
      rw [hsplit, ht, hrep]
      simp only [List.append_assoc]
      rw [List.take_take, Nat.min_eq_left hle]
      rw [List.take_append, List.take_of_length_le (by omega)]
      have : p.length + (a + 1) - p.length = a + 1 := by omega
      rw [this, List.take_append, List.take_of_length_le (by simp)]
      simp
    have hfull : u = p ++ List.replicate (a + 1) 0 ++ u.drop (p.length + (a + 1)) := by
      conv_lhs => rw [← List.take_append_drop (p.length + (a + 1)) u, this]
    exact hfull
  · -- starts past u.length - a, so at least b + 1 zeros lie in v
    have hgt : u.length < p.length + (a + 1) := Nat.lt_of_not_ge hle
    by_cases hpu : p.length ≤ u.length
    · set d := u.length - p.length
      have hd : d ≤ a := by omega
      have hdrop := congrArg (List.drop u.length) heq
      simp only [List.drop_left] at hdrop
      have hv_eq : v = List.replicate (a + b + 1 - d) 0 ++ q := by
        rw [hdrop, List.drop_append]
        have hdrop1 : (p ++ List.replicate (a + b + 1) 0).drop u.length = List.replicate (a + b + 1 - d) 0 := by
          rw [List.drop_append, List.drop_eq_nil_of_le hpu, List.nil_append, List.drop_replicate]
        rw [hdrop1]
        have hlenp : (p ++ List.replicate (a + b + 1) 0).length = p.length + (a + b + 1) := by simp
        rw [hlenp, show u.length - (p.length + (a + b + 1)) = 0 by omega, List.drop_zero]
      apply hv
      refine replicate_infix_iff.2 ⟨[], List.replicate (a - d) 0 ++ q, ?_⟩
      rw [List.nil_append, hv_eq, ← List.append_assoc, ← List.replicate_add]
      congr 2; omega
    · have hlt : u.length < p.length := Nat.lt_of_not_ge hpu
      have hdrop := congrArg (List.drop u.length) heq
      simp only [List.drop_left] at hdrop
      apply hv
      refine replicate_infix_iff.2 ⟨p.drop u.length, List.replicate a 0 ++ q, ?_⟩
      rw [hdrop, List.drop_append, List.drop_append]
      have h0 : u.length - p.length = 0 := by omega
      have hlenp : (p ++ List.replicate (a + b + 1) 0).length = p.length + (a + b + 1) := by simp
      have h0' : u.length - (p ++ List.replicate (a + b + 1) 0).length = 0 := by omega
      rw [h0, h0', List.drop_zero, List.drop_zero]
      have hrep : List.replicate (a + b + 1) (0 : Fin 2) =
          List.replicate (b + 1) 0 ++ List.replicate a 0 := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hrep, List.append_assoc, List.append_assoc]
      simp only [List.append_assoc]

lemma noZerosAbove_append_ones {b : ℕ} {u v : List (Fin 2)}
    (hu : noZerosAbove b u) (hv : noZerosAbove b v) :
    noZerosAbove b (u ++ [1] ++ v) := by
  intro hinf
  obtain ⟨p, q, heq⟩ := replicate_infix_iff.1 hinf
  by_cases hle : p.length + (b + 1) ≤ u.length
  · apply hu
    have hsplit : u = (u ++ [1] ++ v).take u.length := by
      simp [List.append_assoc]
    have ht := congrArg (List.take (p.length + (b + 1))) heq
    have hsub : u.take (p.length + (b + 1)) = p ++ List.replicate (b + 1) 0 := by
      rw [List.append_assoc] at heq
      have h1 : (u ++ ([1] ++ v)).take (p.length + (b + 1)) = u.take (p.length + (b + 1)) := by
        rw [List.take_append_of_le_length hle]
      rw [← h1, heq, List.append_assoc, List.take_append,
        List.take_of_length_le (by omega)]
      have : p.length + (b + 1) - p.length = b + 1 := by omega
      rw [this, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    refine replicate_infix_iff.2 ⟨p, u.drop (p.length + (b + 1)), ?_⟩
    conv_lhs => rw [← List.take_append_drop (p.length + (b + 1)) u, hsub]
  · by_cases hge : u.length + 1 ≤ p.length
    · apply hv
      have hd := congrArg (List.drop (u.length + 1)) heq
      rw [List.append_assoc] at hd
      have h1 : (u ++ ([1] ++ v)).drop (u.length + 1) = v := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        have : u.length + 1 - u.length = 1 := by omega
        rw [this]; rfl
      rw [h1] at hd
      refine replicate_infix_iff.2 ⟨p.drop (u.length + 1), q, ?_⟩
      rw [hd, List.append_assoc, List.drop_append]
      rw [show List.drop (u.length + 1 - p.length) (List.replicate (b + 1) 0 ++ q) = List.replicate (b + 1) 0 ++ q by
        rw [show u.length + 1 - p.length = 0 by omega, List.drop_zero]]
      rw [List.append_assoc]
    · -- the position u.length lies inside the run of zeros, contradiction!
      have hpos : p.length ≤ u.length ∧ u.length < p.length + (b + 1) := by omega
      have hidx := congrArg (fun l : List (Fin 2) => l[u.length]?) heq
      have hL : (u ++ [1] ++ v)[u.length]? = some (1 : Fin 2) := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      have hR : (p ++ List.replicate (b + 1) 0 ++ q)[u.length]? = some (0 : Fin 2) := by
        rw [List.append_assoc, List.getElem?_append_right hpos.1,
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp [show u.length - p.length < b + 1 by omega]
      rw [hL, hR] at hidx
      cases hidx

lemma noZerosAbove_ones (b k : ℕ) : noZerosAbove b (List.replicate k 1) := by
  intro hinf
  obtain ⟨p, q, heq⟩ := replicate_infix_iff.1 hinf
  have hmem : (0 : Fin 2) ∈ List.replicate k (1 : Fin 2) := by
    rw [heq]; simp [Nat.succ_ne_zero]
  simp at hmem

lemma noZerosAbove_zeros {b k : ℕ} (h : k ≤ b) : noZerosAbove b (List.replicate k 0) := by
  intro hinf
  have hlen := List.IsInfix.length_le hinf
  simp at hlen; omega

lemma noZerosAbove_encCfg (m : ℕ) (x : CM.Cfg) : noZerosAbove (m + 2) (encCfg m x) := by
  unfold encCfg
  have hq : noZerosAbove (m + 2) (List.replicate (min x.q m + 1) 0) :=
    noZerosAbove_zeros (by omega)
  have hm : noZerosAbove (m + 2) (List.replicate (m + 2) 0) :=
    noZerosAbove_zeros le_rfl
  have hsep (u v : List (Fin 2)) (c : ℕ) (hu : noZerosAbove (m + 2) u)
      (hv : noZerosAbove (m + 2) v) :
      noZerosAbove (m + 2) (u ++ List.replicate (c + 1) 1 ++ v) := by
    have : List.replicate (c + 1) (1 : Fin 2) = [1] ++ List.replicate c 1 := by
      rw [List.replicate_succ]; rfl
    rw [this]
    have hv' : noZerosAbove (m + 2) (List.replicate c 1 ++ v) := by
      cases c with
      | zero => simpa using hv
      | succ c' =>
        have : List.replicate (c' + 1) (1 : Fin 2) = [1] ++ List.replicate c' 1 := by
          rw [List.replicate_succ]; rfl
        have h1 : ∀ k, noZerosAbove (m + 2) v → noZerosAbove (m + 2) (List.replicate k 1 ++ v) := by
          intro k
          induction k with
          | zero => simpa using id
          | succ k ih =>
            intro hvv
            have hstep := noZerosAbove_append_ones (u := []) (v := List.replicate k 1 ++ v)
              (by intro hi; have := List.IsInfix.length_le hi; simp at this) (ih hvv)
            simpa [List.replicate_succ] using hstep
        exact h1 (c' + 1) hv
    simpa [List.append_assoc] using noZerosAbove_append_ones hu hv'
  have hlast : ∀ k, noZerosAbove (m + 2) (List.replicate k 1) := fun k => noZerosAbove_ones _ k
  have h0 : noZerosAbove (m + 2) (List.replicate (m + 2) 0 ++ List.replicate (x.c 4 + 1) 1) := by
    have : List.replicate (x.c 4 + 1) (1 : Fin 2) = [1] ++ List.replicate (x.c 4) 1 := by
      rw [List.replicate_succ]; rfl
    rw [this]
    simpa [List.append_assoc] using noZerosAbove_append_ones hm (hlast (x.c 4))
  have h1 := hsep (List.replicate (m + 2) 0) _ (x.c 3) hm h0
  have h2 := hsep (List.replicate (m + 2) 0) _ (x.c 2) hm h1
  have h3 := hsep (List.replicate (m + 2) 0) _ (x.c 1) hm h2
  have h4 := hsep (List.replicate (min x.q m + 1) 0) _ (x.c 0) hq h3
  simpa only [encCfg, List.append_assoc] using h4

lemma noZerosAbove_cons_ones {b : ℕ} {w : List (Fin 2)} (hw : noZerosAbove b w) :
    noZerosAbove b (1 :: w) := by
  simpa using noZerosAbove_append_ones (u := []) (v := w)
    (by intro hi; have := List.IsInfix.length_le hi; simp at this) hw

lemma noZerosAbove_snoc_ones {b : ℕ} {w : List (Fin 2)} (hw : noZerosAbove b w) :
    noZerosAbove b (w ++ [1]) := by
  simpa using noZerosAbove_append_ones (u := w) (v := []) hw
    (by intro hi; have := List.IsInfix.length_le hi; simp at this)

lemma noZerosAbove_histBody (m : ℕ) (cs : List CM.Cfg) :
    noZerosAbove (m + 3) (cs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]) := by
  have htrail : noZerosAbove (m + 3) (List.replicate (m + 3) 0 ++ [1, 1]) := by
    have h1 := noZerosAbove_snoc_ones (noZerosAbove_zeros (b := m + 3) le_rfl)
    have h2 := noZerosAbove_snoc_ones h1
    simpa [List.append_assoc] using h2
  induction cs with
  | nil => simpa using htrail
  | cons x xs ih =>
    have hx : noZerosAbove (m + 3) (encCfg m x) :=
      noZerosAbove_mono (by omega) (noZerosAbove_encCfg m x)
    have hne : encCfg m x ≠ [] := by unfold encCfg; simp
    have hlast : (encCfg m x).getLast hne = 1 := by
      unfold encCfg
      simp [List.append_assoc]
    have hsplit : encCfg m x = (encCfg m x).dropLast ++ [1] := by
      rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
    have hdl : noZerosAbove (m + 3) (encCfg m x).dropLast := by
      intro hinf
      apply hx
      rw [hsplit]
      exact hinf.trans (by simpa using List.infix_append (l₁ := []) (l₂ := (encCfg m x).dropLast) (l₃ := [1]))
    have hcomb := noZerosAbove_append_ones hdl ih
    simpa [List.flatMap_cons, List.append_assoc, ← hsplit] using hcomb

lemma noZerosAbove_histWord (M : List CM.Instr) (cs : List CM.Cfg) :
    noZerosAbove (M.length + 4) (histWord M cs) := by
  unfold histWord
  have hL : noZerosAbove (M.length + 4) (List.replicate (M.length + 4) 0) :=
    noZerosAbove_zeros le_rfl
  have hR : noZerosAbove (M.length + 4)
      (cs.flatMap (encCfg M.length) ++ List.replicate (M.length + 3) 0 ++ [1, 1]) :=
    noZerosAbove_mono (by omega) (noZerosAbove_histBody M.length cs)
  simpa [List.append_assoc] using noZerosAbove_append_ones hL hR

lemma histWord_noBorder (M : List CM.Instr) (cs : List CM.Cfg)
    (u : List (Fin 2)) (hne : u ≠ [])
    (hpref : u <+: histWord M cs) (hsuff : u <:+ histWord M cs) :
    u = histWord M cs := by
  set m := M.length
  set K := m + 4
  set D := histWord M cs
  by_contra hneD
  have hlt : u.length < D.length := by
    have hle := hpref.length_le
    refine lt_of_le_of_ne hle fun heq => hneD ?_
    obtain ⟨t, ht⟩ := hpref
    have hlt_len : u.length = D.length := heq
    have : t = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length ht; rw [List.length_append] at this; omega)
    subst this; simpa using ht
  by_cases huK : u.length ≤ K
  · have hu_zeros : u = List.replicate u.length 0 := by
      have hp : u <+: List.replicate K (0 : Fin 2) := by
        obtain ⟨t, ht⟩ := hpref
        have htD := congrArg (List.take u.length) ht
        have : D.take u.length = u := by
          rw [← ht, List.take_append_of_le_length le_rfl, List.take_length]
        rw [← this]
        have hD : D.take u.length = List.replicate u.length 0 := by
          simp only [D, histWord, List.append_assoc]
          rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
            Nat.min_eq_left huK]
        rw [hD]; exact ⟨List.replicate (K - u.length) 0, by rw [← List.replicate_add]; congr 1; omega⟩
      obtain ⟨t, ht⟩ := hp
      have := congrArg (List.take u.length) ht
      rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_replicate,
        Nat.min_eq_left huK] at this
      exact this
    have hu_last : u.getLast hne = 0 := by
      have hlen : 0 < u.length := List.length_pos_of_ne_nil hne
      have h1 : u.getLast hne = u[u.length - 1]'(by omega) := List.getLast_eq_getElem hne
      have h2 : u[u.length - 1]'(by omega) = (List.replicate u.length (0 : Fin 2))[u.length - 1]'(by simp; omega) := by
        congr 1
      rw [h1, h2, List.getElem_replicate]
    have hD_last : D.getLast (by unfold D histWord; simp) = 1 := by
      simp [D, histWord, List.append_assoc]
    obtain ⟨p, hp⟩ := hsuff
    have hget : D.getLast (by unfold D histWord; simp) = u.getLast hne := by
      have haux : ∀ (l : List (Fin 2)) (hl : l ≠ []), l = p ++ u → l.getLast hl = u.getLast hne := by
        rintro _ _ rfl; exact List.getLast_append_of_ne_nil (by simp [hne]) hne
      exact haux D _ hp.symm
    rw [hD_last, hu_last] at hget
    cases hget
  · have hKlt : K < u.length := Nat.lt_of_not_ge huK
    have h0K_u : List.replicate K 0 <+: u := by
      obtain ⟨t, ht⟩ := hpref
      have htake := congrArg (List.take K) ht
      rw [List.take_append_of_le_length (by omega)] at htake
      have hD : D.take K = List.replicate K 0 := by
        simp only [D, histWord, List.append_assoc]
        rw [List.take_append_of_le_length (by simp [K, m])]
        simp [K, m]
      rw [hD] at htake
      exact ⟨u.drop K, by rw [← htake, List.take_append_drop]⟩
    obtain ⟨p, hp⟩ := hsuff
    have hp_pos : 0 < p.length := by
      have := congrArg List.length hp; simp at this; omega
    obtain ⟨r, hr⟩ := h0K_u
    have hinf_body : List.replicate K 0 <:+:
        (cs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]) := by
      by_cases hpK : K + 1 ≤ p.length
      · refine replicate_infix_iff.2 ⟨p.drop (K + 1), r, ?_⟩
        have hdrop := congrArg (List.drop (K + 1)) hp
        have hDdrop : D.drop (K + 1) =
            cs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1] := by
          simp only [D, histWord, List.append_assoc]
          have : (List.replicate K (0 : Fin 2) ++ [1]).length = K + 1 := by simp
          rw [← List.append_assoc (List.replicate K 0) [1],
            List.drop_append, List.drop_eq_nil_of_le (by omega),
            this, Nat.sub_self, List.drop_zero, List.nil_append]
        have hstep : (p ++ u).drop (K + 1) = p.drop (K + 1) ++ List.replicate K 0 ++ r := by
          rw [List.drop_append_of_le_length hpK, ← hr, List.append_assoc]
        rw [← hDdrop, ← hdrop, hstep]
      · -- p.length ∈ [1, K], so index K in D equals 1 AND lies inside 0^K, contradiction!
        have hidx := congrArg (fun l : List (Fin 2) => l[K]?) hp
        have hR : D[K]? = some (1 : Fin 2) := by
          simp only [D, histWord, List.append_assoc]
          rw [List.getElem?_append_right (by simp [K, m])]
          simp [K, m]
        have hL : (p ++ u)[K]? = some (0 : Fin 2) := by
          rw [List.getElem?_append_right (by omega), ← hr,
            List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show K - p.length < K by omega]
        rw [hL, hR] at hidx
        cases hidx
    exact noZerosAbove_histBody m cs hinf_body

/-! #### Error tests -/

structure Test where
  hasL : Bool
  hasR : Bool
  body : Pattern 2
  deriving DecidableEq

def isAllOnes (w : List (Fin 2)) : Prop := ∀ a ∈ w, a = 1

lemma isAllOnes_comm {w : List (Fin 2)} (h : isAllOnes w) : w ++ [1] = [1] ++ w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ha : a = 1 := h a (List.mem_cons_self ..)
    have ht : isAllOnes t := fun b hb => h b (List.mem_cons_of_mem _ hb)
    subst ha
    simpa using ih ht

lemma isAllOnes_eq_replicate {w : List (Fin 2)} (h : isAllOnes w) :
    w = List.replicate w.length 1 := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have ha : a = 1 := h a (List.mem_cons_self ..)
    subst ha
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (1 :: ·) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

def Sat (t : Test) (w : List (Fin 2)) : Prop :=
  ∃ (pref suff : List (Fin 2)) (σ : ℕ → List (Fin 2)),
    (t.hasL = false → pref = []) ∧ (t.hasR = false → suff = []) ∧
    (∀ u, isAllOnes (σ u)) ∧ pref ++ subst σ t.body ++ suff = w

def bodyWF (body : Pattern 2) : Prop :=
  ∀ i (hi : i < body.length) (u : ℕ), body[i] = Sum.inr u →
    0 < i ∧ body[i - 1]? = some (Sum.inl 1)

lemma sat_unary_infix {t : Test} {w : List (Fin 2)} {u : ℕ}
    (hwf : bodyWF t.body) (hmem : Sum.inr u ∈ t.body)
    {pref suff : List (Fin 2)} {σ : ℕ → List (Fin 2)}
    (heq : pref ++ subst σ t.body ++ suff = w) :
    [1] ++ σ u <:+: w := by
  obtain ⟨i, hi, heqi⟩ := List.getElem_of_mem hmem
  obtain ⟨hipos, hprev⟩ := hwf i hi u heqi
  have hsplit : t.body = t.body.take (i - 1) ++ [Sum.inl 1, Sum.inr u] ++ t.body.drop (i + 1) := by
    have h1 : t.body[i - 1]'(by omega) = Sum.inl 1 := by
      rw [List.getElem?_eq_getElem (by omega)] at hprev; exact Option.some.inj hprev
    calc t.body
      _ = t.body.take (i + 1) ++ t.body.drop (i + 1) := (List.take_append_drop _ _).symm
      _ = (t.body.take i ++ [t.body[i]]) ++ t.body.drop (i + 1) := by
        rw [List.take_succ_eq_append_getElem hi]
      _ = ((t.body.take (i - 1) ++ [t.body[i - 1]'(by omega)]) ++ [t.body[i]]) ++ t.body.drop (i + 1) := by
        have hi' : i - 1 + 1 = i := by omega
        have := List.take_succ_eq_append_getElem (l := t.body) (i := i - 1) (by omega)
        rw [hi'] at this; rw [this]
      _ = _ := by rw [h1, heqi]; simp [List.append_assoc]
  have hsub : subst σ t.body =
      subst σ (t.body.take (i - 1)) ++ ([1] ++ σ u) ++ subst σ (t.body.drop (i + 1)) := by
    conv_lhs => rw [hsplit]
    simp [subst, List.flatMap_append, List.append_assoc]
  refine ⟨pref ++ subst σ (t.body.take (i - 1)), subst σ (t.body.drop (i + 1)) ++ suff, ?_⟩
  simp only [← heq, hsub, List.append_assoc]

-- Helper for transition tests (5 counters)
inductive Rule where | zero | same | inc | dec

def oldPat (u : ℕ) : Rule → Pattern 2
  | .zero => [Sum.inl 1]
  | .same => [Sum.inl 1, Sum.inr u]
  | .inc => [Sum.inl 1, Sum.inr u]
  | .dec => [Sum.inl 1, Sum.inl 1, Sum.inr u]

def errPairs : Rule → List (Pattern 2 × Pattern 2)
  | .zero => [([Sum.inl 1], [Sum.inl 1, Sum.inl 1])]
  | .same =>
    [([Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inr 11], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
     ([Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 1])]
  | .inc =>
    [([Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
     ([Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inr 11], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
     ([Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inl 1])]
  | .dec =>
    [([Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inl 1, Sum.inr 11], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
     ([Sum.inl 1, Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 1])]

def oldBlock (m : ℕ) (rs : CM.Cnt → Rule) (override : Option (CM.Cnt × Pattern 2)) : Pattern 2 :=
  let sep := List.replicate (m + 2) (Sum.inl 0 : Fin 2 ⊕ ℕ)
  let part (j : CM.Cnt) : Pattern 2 :=
    match override with
    | some (j', p) => if j = j' then p else oldPat j.val (rs j)
    | none => oldPat j.val (rs j)
  part 0 ++ sep ++ part 1 ++ sep ++ part 2 ++ sep ++ part 3 ++ sep ++ part 4

def newPref (m pHat j : ℕ) : Pattern 2 :=
  List.replicate pHat (Sum.inl 0) ++
    (List.range j).flatMap fun a =>
      [Sum.inl 1, Sum.inr (5 + a)] ++ List.replicate (m + 2) (Sum.inl 0)

def transTests (m q pHat : ℕ) (rs : CM.Cnt → Rule) : List Test :=
  let base := [Sum.inl 1] ++ List.replicate (q + 1) (Sum.inl 0) ++ oldBlock m rs none
  let tQShort := ((List.range pHat).drop 1).map fun k =>
    ⟨true, true, base ++ List.replicate k (Sum.inl 0) ++ [Sum.inl 1]⟩
  let tQLong := [⟨true, true, base ++ List.replicate (pHat + 1) (Sum.inl 0)⟩]
  let tSeps := (List.range 4).flatMap fun s =>
    let pref := base ++ List.replicate pHat (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 5] ++
      (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])
    (((List.range (m + 2)).drop 1).map fun k =>
      ⟨true, true, pref ++ List.replicate k (Sum.inl 0) ++ [Sum.inl 1]⟩) ++
    [⟨true, true, pref ++ List.replicate (m + 3) (Sum.inl 0)⟩]
  let tCnts := ([0, 1, 2, 3, 4] : List CM.Cnt).flatMap fun j =>
    (errPairs (rs j)).map fun pr =>
      ⟨true, true,
        [Sum.inl 1] ++ List.replicate (q + 1) (Sum.inl 0) ++
          oldBlock m rs (some (j, pr.1)) ++ newPref m pHat j.val ++ pr.2⟩
  tQShort ++ tQLong ++ tSeps ++ tCnts

def instrTests (M : List CM.Instr) (q : ℕ) : List Test :=
  let m := M.length
  match M[q]? with
  | none => []
  | some (CM.Instr.inc j) =>
    transTests m q (min (q + 1) m + 1) (fun i => if i = j then .inc else .same)
  | some (CM.Instr.dec j tgt) =>
    transTests m q (min (q + 1) m + 1) (fun i => if i = j then .zero else .same) ++
    transTests m q (min tgt m + 1) (fun i => if i = j then .dec else .same)

def testsIV (M : List CM.Instr) : List Test :=
  (List.range M.length).flatMap (instrTests M)

def testsIII (m : ℕ) : List Test :=
  ((List.range (m + 3)).drop 1).map fun k =>
    ⟨true, false, [Sum.inl 1] ++ List.replicate k (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 0]⟩

def testsI (S : List (Fin 2)) : List Test :=
  (List.range S.length).map fun i =>
    ⟨false, true, (S.take i).map Sum.inl ++ [Sum.inl (match S[i]? with | some 0 => (1 : Fin 2) | _ => 0)]⟩

def testsII (S : List (Fin 2)) : List Test :=
  (List.range S.length).map fun i =>
    ⟨true, false, (S.take (i + 1)).map Sum.inl⟩

def t1 : Test := ⟨true, false, [Sum.inl 0]⟩

def buildTests (M : List CM.Instr) (S : List (Fin 2)) : List Test :=
  t1 :: (testsI S ++ testsII S ++ testsIII M.length ++ testsIV M)

lemma buildTests_hasCtx {M : List CM.Instr} {S : List (Fin 2)} {t : Test}
    (ht : t ∈ buildTests M S) : t.hasL = true ∨ t.hasR = true := by
  simp only [buildTests, List.mem_cons, List.mem_append, t1, testsI, testsII, testsIII,
    testsIV, List.mem_map, List.mem_flatMap, instrTests, transTests] at ht
  rcases ht with rfl | (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨q, _, ht⟩)
  · left; rfl
  · right; rfl
  · left; rfl
  · left; rfl
  · cases hM : M[q]? with
    | none => simp [hM] at ht
    | some ins =>
      rw [hM] at ht
      cases ins with
      | inc j =>
        simp only [transTests, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at ht
        rcases ht with ((⟨_, _, rfl⟩ | rfl) | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩) | ⟨_, _, _, _, rfl⟩ <;>
          first | (left; rfl) | (right; rfl)
      | dec j tgt =>
        simp only [List.mem_append, transTests, List.mem_map, List.mem_flatMap, List.mem_singleton] at ht
        rcases ht with (((⟨_, _, rfl⟩ | rfl) | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩) | ⟨_, _, _, _, rfl⟩) |
            (((⟨_, _, rfl⟩ | rfl) | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩) | ⟨_, _, _, _, rfl⟩) <;>
          first | (left; rfl) | (right; rfl)

end Graham


/-! ### Part 4: Rows, separator, `Primrec` construction, and Propositions 6 & 7 -/

namespace SwitchRows

open OMA.S_erasing_pattern_language_equivalence

def vx : ℕ := Nat.pair 0 0
def vz : ℕ := Nat.pair 0 1
def vA : ℕ := Nat.pair 0 2
def vB : ℕ := Nat.pair 0 3
def vR : ℕ := Nat.pair 0 4
def vT : ℕ := Nat.pair 0 5
def vd : ℕ := Nat.pair 0 6
def vF : ℕ := Nat.pair 0 7
def vH (i : ℕ) : ℕ := Nat.pair 1 (2 * i)
def vJ (i : ℕ) : ℕ := Nat.pair 1 (2 * i + 1)
def vStar (ri side : ℕ) : ℕ := Nat.pair 2 (Nat.pair ri side)
def vCtx (ti side : ℕ) : ℕ := Nat.pair 3 (Nat.pair ti side)
def vUvar (ti u : ℕ) : ℕ := Nat.pair 4 (Nat.pair ti u)
def vU (ti ei : ℕ) : ℕ := Nat.pair 5 (Nat.pair ti (2 * ei))
def vW (ti ei : ℕ) : ℕ := Nat.pair 5 (Nat.pair ti (2 * ei + 1))
def vG (ti u : ℕ) : ℕ := Nat.pair 6 (Nat.pair ti (2 * u))
def vN (ti u : ℕ) : ℕ := Nat.pair 6 (Nat.pair ti (2 * u + 1))

def patOfTest (ti : ℕ) (t : Graham.Test) : Pattern 2 :=
  (if t.hasL then [Sum.inr (vCtx ti 0)] else []) ++
  t.body.map (fun s => match s with
    | Sum.inl 0 => Sum.inr (vJ ti)
    | Sum.inl 1 => Sum.inr (vH ti)
    | Sum.inr u => Sum.inr (vUvar ti u)) ++
  (if t.hasR then [Sum.inr (vCtx ti 1)] else [])

def unaryOccs (body : Pattern 2) : List ℕ :=
  body.filterMap fun s => match s with | Sum.inr u => some u | Sum.inl _ => none

def testExprs (ti : ℕ) (t : Graham.Test) : List (Pattern 2) :=
  patOfTest ti t ::
    (unaryOccs t.body).flatMap fun u =>
      [[Sum.inr (vG ti u), Sum.inr (vUvar ti u), Sum.inr (vH ti), Sum.inr (vN ti u)],
       [Sum.inr (vG ti u), Sum.inr (vH ti), Sum.inr (vUvar ti u), Sum.inr (vN ti u)]]

-- A row is indexed by ri for fresh star variables.
def groupRows (ti ei : ℕ) (e : Pattern 2) : List (Pattern 2) :=
  [[Sum.inr vd, Sum.inr vx] ++ e ++ [Sum.inr (vU ti ei), Sum.inl 1, Sum.inr (vStar (Nat.pair 10 (Nat.pair ti (3 * ei))) 1)],
   [Sum.inr (vStar (Nat.pair 10 (Nat.pair ti (3 * ei + 1))) 0), Sum.inl 1, Sum.inr (vW ti ei)] ++ e ++ [Sum.inr vx, Sum.inr vd],
   [Sum.inr vx, Sum.inr (vU ti ei), Sum.inl 1, Sum.inr (vStar (Nat.pair 10 (Nat.pair ti (3 * ei + 2))) 1)]]

def allRowsP (ts : List Graham.Test) : List (Pattern 2) :=
  let n := ts.length
  let H : Pattern 2 := (List.range (n + 1)).map (fun i => Sum.inr (vH i))
  let J : Pattern 2 := (List.range (n + 1)).map (fun i => Sum.inr (vJ i))
  let HJ : Pattern 2 := (List.range (n + 1)).flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)])
  let HJrev : Pattern 2 := (List.range (n + 1)).reverse.flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)])
  let sw : List (Pattern 2) :=
    [[Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vz, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)],
     [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vz, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)],
     [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vz, Sum.inr vB, Sum.inr (vStar 2 1)]]
  let sel : List (Pattern 2) :=
    [[Sum.inr vx] ++ H ++ [Sum.inr vR, Sum.inr vR, Sum.inl 0, Sum.inr (vStar 3 1)],
     [Sum.inr (vStar 4 0), Sum.inl 1, Sum.inr vT, Sum.inr vT] ++ J ++ [Sum.inr vx],
     [Sum.inr (vStar 5 0), Sum.inr vx] ++ H ++ J ++ [Sum.inr (vStar 5 1)],
     [Sum.inr (vStar 6 0), Sum.inr vx] ++ HJ ++ [Sum.inr (vStar 6 1)],
     [Sum.inr (vStar 7 0), Sum.inr vx] ++ HJrev ++ [Sum.inr (vStar 7 1)],
     [Sum.inr (vStar 8 0), Sum.inl 1, Sum.inr vx, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inl 0, Sum.inr (vStar 8 1)],
     [Sum.inr vd, Sum.inr vx, Sum.inr (vH 0), Sum.inr vF, Sum.inl 0, Sum.inr (vStar 9 1)]]
  let grps : List (Pattern 2) :=
    (List.range n).flatMap fun idx =>
      match ts[idx]? with
      | none => []
      | some t =>
        let es := testExprs (idx + 1) t
        (List.range es.length).flatMap fun ei =>
          match es[ei]? with
          | none => []
          | some e => groupRows (idx + 1) ei e
  sw ++ sel ++ grps

def totalLen (rows : List (Pattern 2)) : ℕ :=
  (rows.map List.length).sum

def sepPat (lam : ℕ) : Pattern 2 :=
  [Sum.inl 1] ++ List.replicate lam (Sum.inl 0) ++ [Sum.inl 1]

def joinRows (lam : ℕ) (rows : List (Pattern 2)) : Pattern 2 :=
  rows.flatMap (fun r => sepPat lam ++ r) ++ sepPat lam

def buildP (M : List CM.Instr) (S : List (Fin 2)) : Pattern 2 :=
  let rows := allRowsP (Graham.buildTests M S)
  let lam := (M.length + 4) * totalLen rows + 1
  joinRows lam rows

def delZ (p : Pattern 2) : Pattern 2 :=
  p.filter (fun s => decide (s ≠ Sum.inr vz))

def buildQ (M : List CM.Instr) (S : List (Fin 2)) : Pattern 2 :=
  delZ (buildP M S)

lemma delZ_joinRows (lam : ℕ) (rows : List (Pattern 2)) :
    delZ (joinRows lam rows) = joinRows lam (rows.map delZ) := by
  have hsep : (sepPat lam).filter (fun s => decide (s ≠ Sum.inr vz)) = sepPat lam := by
    apply List.filter_eq_self.2
    intro s hs
    simp only [decide_eq_true_eq]
    intro he; subst he
    simp only [sepPat, List.mem_append, List.mem_singleton, List.mem_replicate] at hs
    rcases hs with (h | ⟨_, h⟩) | h <;> cases h
  unfold delZ joinRows
  induction rows with
  | nil => exact hsep
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_cons, hsep, List.append_assoc] at ih ⊢
    rw [ih]

end SwitchRows


/-! ### Part 5: Lemma 5 (tests completeness & soundness), Propositions 6 & 7, and OMA.disproof -/

namespace EpTests

open OMA.S_erasing_pattern_language_equivalence Graham

lemma isAllOnes_append {u v : List (Fin 2)} (hu : isAllOnes u) (hv : isAllOnes v) :
    isAllOnes (u ++ v) := by
  intro a ha; rcases List.mem_append.1 ha with h | h <;> [exact hu a h; exact hv a h]

lemma isAllOnes_replicate (k : ℕ) : isAllOnes (List.replicate k 1) := by
  intro a ha; exact List.eq_of_mem_replicate ha

lemma subst_eq_of_no_vars {σ : ℕ → List (Fin 2)} {w : List (Fin 2)} :
    subst σ (w.map Sum.inl) = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, subst, List.flatMap_cons, Sum.elim_inl, List.singleton_append]
    exact congrArg (a :: ·) ih

lemma subst_append {σ : ℕ → List (Fin 2)} (p q : Pattern 2) :
    subst σ (p ++ q) = subst σ p ++ subst σ q := by
  simp [subst, List.flatMap_append]

lemma subst_replicate_inl {σ : ℕ → List (Fin 2)} (k : ℕ) (a : Fin 2) :
    subst σ (List.replicate k (Sum.inl a)) = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, subst, List.flatMap_cons, Sum.elim_inl, List.singleton_append]
    exact congrArg (a :: ·) ih

def leadRun (a : Fin 2) : List (Fin 2) → ℕ
  | [] => 0
  | b :: t => if b = a then leadRun a t + 1 else 0

lemma leadRun_spec (a : Fin 2) (w : List (Fin 2)) :
    w = List.replicate (leadRun a w) a ++ w.drop (leadRun a w) ∧
    (∀ h : leadRun a w < w.length, w[leadRun a w]'h ≠ a) := by
  induction w with
  | nil => simp [leadRun]
  | cons b t ih =>
    by_cases hb : b = a
    · subst hb
      simp only [leadRun, ↓reduceIte, List.replicate_succ, List.cons_append, List.drop_succ_cons]
      refine ⟨congrArg (b :: ·) ih.1, fun h => ?_⟩
      simpa using ih.2 (by simp at h; omega)
    · simp [leadRun, hb]

lemma leadRun_pos_of_head {a : Fin 2} {w : List (Fin 2)} (h : w.head? = some a) :
    0 < leadRun a w := by
  cases w with
  | nil => simp at h
  | cons b t => simp at h; subst h; simp [leadRun]

lemma leadRun_replicate_append (a b : Fin 2) (hab : b ≠ a) (k : ℕ) (t : List (Fin 2)) :
    leadRun a (List.replicate k a ++ b :: t) = k := by
  induction k with
  | zero => simp [leadRun, hab]
  | succ k ih => simp [List.replicate_succ, leadRun, ih]

lemma fin2_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by fin_cases a <;> simp_all
lemma fin2_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by fin_cases a <;> simp_all

def ruleOk : Rule → ℕ → Prop
  | .zero, k => k = 1
  | .same, k => 1 ≤ k
  | .inc, k => 1 ≤ k
  | .dec, k => 2 ≤ k

def ruleNext : Rule → ℕ → ℕ
  | .zero, _ => 1
  | .same, k => k
  | .inc, k => k + 1
  | .dec, k => k - 1

lemma errPairs_complete (r : Rule) (k l : ℕ) (hk : ruleOk r k) (hl : 1 ≤ l)
    (hne : l ≠ ruleNext r k) :
    ∃ pr ∈ errPairs r, ∃ σ : ℕ → List (Fin 2), (∀ u, isAllOnes (σ u)) ∧
      subst σ pr.1 = List.replicate k 1 ∧
      subst σ pr.2 <+: List.replicate l 1 ++ [0] := by
  cases r with
  | zero =>
    simp only [ruleOk] at hk; subst hk
    simp only [ruleNext] at hne
    have hl2 : 2 ≤ l := by omega
    refine ⟨([Sum.inl 1], [Sum.inl 1, Sum.inl 1]), by simp [errPairs], fun _ => [],
      (fun _ _ h => by cases h), rfl, ⟨List.replicate (l - 2) 1 ++ [0], ?_⟩⟩
    have : l = 2 + (l - 2) := by omega
    rw [this, List.replicate_add]
    simp [subst, List.append_assoc]
  | same =>
    simp only [ruleOk] at hk; simp only [ruleNext] at hne
    by_cases hlt : l < k
    · refine ⟨([Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inr 11], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
        by simp [errPairs],
        fun u => if u = 10 then List.replicate (l - 1) 1 else if u = 11 then List.replicate (k - l - 1) 1 else [],
        fun u => by dsimp only; split_ifs <;> first | exact isAllOnes_replicate _ | (intro _ h; cases h), ?_, ?_⟩
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, show (10 : ℕ) = 10 from rfl, ↓reduceIte,
          show (11 : ℕ) ≠ 10 by omega, show (11 : ℕ) = 11 from rfl]
        rw [show List.replicate k (1 : Fin 2) = 1 :: (List.replicate (l - 1) 1 ++ (1 :: List.replicate (k - l - 1) 1)) by
          rw [show (1 : Fin 2) :: List.replicate (k - l - 1) 1 = List.replicate (1 + (k - l - 1)) 1 by
            rw [Nat.add_comm, List.replicate_succ],
            ← List.replicate_add, ← List.replicate_succ]
          congr 1; omega]
      · refine ⟨[], ?_⟩
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [show List.replicate l (1 : Fin 2) = 1 :: List.replicate (l - 1) 1 by
          rw [← List.replicate_succ]; congr 1; omega]
        simp [List.append_assoc]
    · have hgt : k < l := by omega
      refine ⟨([Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 1]),
        by simp [errPairs],
        fun u => if u = 10 then List.replicate (k - 1) 1 else [],
        fun u => by dsimp only; split_ifs <;> first | exact isAllOnes_replicate _ | (intro _ h; cases h), ?_, ?_⟩
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [← List.replicate_succ]; congr 1; omega
      · refine ⟨List.replicate (l - k - 1) 1 ++ [0], ?_⟩
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [show List.replicate l (1 : Fin 2) =
          1 :: List.replicate (k - 1) 1 ++ [1] ++ List.replicate (l - k - 1) 1 by
          simp only [show (1 : Fin 2) :: List.replicate (k - 1) 1 = List.replicate (1 + (k - 1)) 1 by
            rw [Nat.add_comm, List.replicate_succ],
            show ([1] : List (Fin 2)) = List.replicate 1 1 by rfl,
            ← List.replicate_add]
          congr 1; omega]
        simp [List.append_assoc]
  | inc =>
    simp only [ruleOk] at hk; simp only [ruleNext] at hne
    by_cases heq : l = k
    · refine ⟨([Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
        by simp [errPairs], fun u => if u = 10 then List.replicate (k - 1) 1 else [],
        fun u => by dsimp only; split_ifs <;> first | exact isAllOnes_replicate _ | (intro _ h; cases h), ?_, ⟨[], ?_⟩⟩
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [← List.replicate_succ]; congr 1; omega
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [heq, show List.replicate k (1 : Fin 2) = 1 :: List.replicate (k - 1) 1 by
          rw [← List.replicate_succ]; congr 1; omega]
        simp [List.append_assoc]
    · by_cases hlt : l < k
      · refine ⟨([Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inr 11], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
          by simp [errPairs],
          fun u => if u = 10 then List.replicate (l - 1) 1 else if u = 11 then List.replicate (k - l - 1) 1 else [],
          fun u => by dsimp only; split_ifs <;> first | exact isAllOnes_replicate _ | (intro _ h; cases h), ?_, ⟨[], ?_⟩⟩
        · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, List.singleton_append, ↓reduceIte, show (11 : ℕ) ≠ 10 by omega]
          rw [show List.replicate k (1 : Fin 2) = 1 :: (List.replicate (l - 1) 1 ++ (1 :: List.replicate (k - l - 1) 1)) by
            rw [show (1 : Fin 2) :: List.replicate (k - l - 1) 1 = List.replicate (1 + (k - l - 1)) 1 by
              rw [Nat.add_comm, List.replicate_succ],
              ← List.replicate_add, ← List.replicate_succ]
            congr 1; omega]
        · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, List.singleton_append, ↓reduceIte]
          rw [show List.replicate l (1 : Fin 2) = 1 :: List.replicate (l - 1) 1 by
            rw [← List.replicate_succ]; congr 1; omega]
          simp [List.append_assoc]
      · have hgt : k + 2 ≤ l := by omega
        refine ⟨([Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inl 1]),
          by simp [errPairs], fun u => if u = 10 then List.replicate (k - 1) 1 else [],
          fun u => by dsimp only; split_ifs <;> first | exact isAllOnes_replicate _ | (intro _ h; cases h), ?_,
          ⟨List.replicate (l - k - 2) 1 ++ [0], ?_⟩⟩
        · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, List.singleton_append, ↓reduceIte]
          rw [← List.replicate_succ]; congr 1; omega
        · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, List.singleton_append, ↓reduceIte]
          rw [show List.replicate l (1 : Fin 2) =
            1 :: List.replicate (k - 1) 1 ++ [1, 1] ++ List.replicate (l - k - 2) 1 by
            simp only [show (1 : Fin 2) :: List.replicate (k - 1) 1 = List.replicate (1 + (k - 1)) 1 by
              rw [Nat.add_comm, List.replicate_succ],
              show ([1, 1] : List (Fin 2)) = List.replicate 2 1 by rfl,
              ← List.replicate_add]
            congr 1; omega]
          simp [List.append_assoc]
  | dec =>
    simp only [ruleOk] at hk; simp only [ruleNext] at hne
    by_cases hlt : l ≤ k - 2
    · refine ⟨([Sum.inl 1, Sum.inr 10, Sum.inl 1, Sum.inl 1, Sum.inr 11], [Sum.inl 1, Sum.inr 10, Sum.inl 0]),
        by simp [errPairs],
        fun u => if u = 10 then List.replicate (l - 1) 1 else if u = 11 then List.replicate (k - l - 2) 1 else [],
        fun u => by dsimp only; split_ifs <;> first | exact isAllOnes_replicate _ | (intro _ h; cases h), ?_, ⟨[], ?_⟩⟩
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte, show (11 : ℕ) ≠ 10 by omega]
        rw [show List.replicate k (1 : Fin 2) =
          1 :: (List.replicate (l - 1) 1 ++ (1 :: 1 :: List.replicate (k - l - 2) 1)) by
          rw [show (1 : Fin 2) :: 1 :: List.replicate (k - l - 2) 1 = List.replicate (2 + (k - l - 2)) 1 by
            rw [Nat.add_comm, List.replicate_succ, List.replicate_succ],
            ← List.replicate_add, ← List.replicate_succ]
          congr 1; omega]
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [show List.replicate l (1 : Fin 2) = 1 :: List.replicate (l - 1) 1 by
          rw [← List.replicate_succ]; congr 1; omega]
        simp [List.append_assoc]
    · have hgt : k ≤ l := by omega
      refine ⟨([Sum.inl 1, Sum.inl 1, Sum.inr 10], [Sum.inl 1, Sum.inr 10, Sum.inl 1]),
        by simp [errPairs], fun u => if u = 10 then List.replicate (k - 2) 1 else [],
        fun u => by dsimp only; split_ifs <;> first | exact isAllOnes_replicate _ | (intro _ h; cases h), ?_,
        ⟨List.replicate (l - k) 1 ++ [0], ?_⟩⟩
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [← List.replicate_succ, ← List.replicate_succ]; congr 1; omega
      · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append, ↓reduceIte]
        rw [show List.replicate l (1 : Fin 2) =
          1 :: List.replicate (k - 2) 1 ++ [1] ++ List.replicate (l - k) 1 by
          simp only [show (1 : Fin 2) :: List.replicate (k - 2) 1 = List.replicate (1 + (k - 2)) 1 by
            rw [Nat.add_comm, List.replicate_succ],
            show ([1] : List (Fin 2)) = List.replicate 1 1 by rfl,
            ← List.replicate_add]
          congr 1; omega]
        simp [List.append_assoc]

lemma prefix_ones_zero_eq {a b : ℕ} {tail : List (Fin 2)}
    (h : List.replicate a (1 : Fin 2) ++ [0] <+: List.replicate b 1 ++ 0 :: tail) :
    a = b := by
  have h1 := leadRun_replicate_append 1 0 (by decide) a []
  have h2 := leadRun_replicate_append 1 0 (by decide) b tail
  obtain ⟨r, hr⟩ := h
  have : List.replicate a (1 : Fin 2) ++ 0 :: r = List.replicate b 1 ++ 0 :: tail := by
    simpa [List.append_assoc] using hr
  have := congrArg (leadRun 1) this
  rw [leadRun_replicate_append 1 0 (by decide), leadRun_replicate_append 1 0 (by decide)] at this
  exact this

lemma prefix_ones_le {a b : ℕ} {tail : List (Fin 2)}
    (h : List.replicate a (1 : Fin 2) <+: List.replicate b 1 ++ 0 :: tail) :
    a ≤ b := by
  by_contra hgt
  have hlt : b < a := Nat.lt_of_not_ge hgt
  obtain ⟨r, hr⟩ := h
  have hidx := congrArg (fun l : List (Fin 2) => l[b]?) hr
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
    List.getElem?_append_right (by simp)] at hidx
  simp [hlt] at hidx

lemma errPairs_sound (r : Rule) (k : ℕ) (hk : ruleOk r k) (pr : Pattern 2 × Pattern 2)
    (hpr : pr ∈ errPairs r) (σ : ℕ → List (Fin 2)) (hu : ∀ u, isAllOnes (σ u))
    (h1 : subst σ pr.1 = List.replicate k 1)
    {tail : List (Fin 2)}
    (h2 : subst σ pr.2 <+: List.replicate (ruleNext r k) 1 ++ 0 :: tail) : False := by
  cases r with
  | zero =>
    simp only [ruleOk] at hk; subst hk
    simp only [errPairs, List.mem_singleton] at hpr; subst hpr
    simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, List.append_nil,
      List.singleton_append, ruleNext] at h2
    have := prefix_ones_le (a := 2) (b := 1) h2; omega
  | same =>
    simp only [ruleOk] at hk; simp only [ruleNext] at h2
    simp only [errPairs, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · have hl1 := congrArg List.length h1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.length_cons, List.length_append,
        List.length_replicate] at hl1
      have h2' : List.replicate ((σ 10).length + 1) 1 ++ [0] <+:
          List.replicate k 1 ++ 0 :: tail := by
        have hrep := isAllOnes_eq_replicate (hu 10)
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append] at h2
        rw [hrep] at h2
        rw [List.replicate_succ]
        simpa [List.append_assoc] using h2
      have heq := prefix_ones_zero_eq h2'
      omega
    · have hl1 := congrArg List.length h1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.length_cons, List.length_replicate] at hl1
      have h2' : List.replicate ((σ 10).length + 2) 1 <+:
          List.replicate k 1 ++ 0 :: tail := by
        have hrep := isAllOnes_eq_replicate (hu 10)
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append] at h2
        rw [hrep] at h2
        have : List.replicate ((σ 10).length + 2) (1 : Fin 2) = 1 :: (List.replicate (σ 10).length 1 ++ [1]) := by
          rw [show (σ 10).length + 2 = ((σ 10).length + 1) + 1 by omega, List.replicate_succ, List.replicate_succ']
        rw [this]; exact h2
      have := prefix_ones_le h2'
      omega
  | inc =>
    simp only [ruleOk] at hk; simp only [ruleNext] at h2
    simp only [errPairs, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · have hl1 := congrArg List.length h1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.length_cons, List.length_replicate] at hl1
      have h2' : List.replicate ((σ 10).length + 1) 1 ++ [0] <+:
          List.replicate (k + 1) 1 ++ 0 :: tail := by
        have hrep := isAllOnes_eq_replicate (hu 10)
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append] at h2
        rw [hrep] at h2
        rw [List.replicate_succ]
        simpa [List.append_assoc] using h2
      have heq := prefix_ones_zero_eq h2'
      omega
    · have hl1 := congrArg List.length h1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.length_cons, List.length_append,
        List.length_replicate] at hl1
      have h2' : List.replicate ((σ 10).length + 1) 1 ++ [0] <+:
          List.replicate (k + 1) 1 ++ 0 :: tail := by
        have hrep := isAllOnes_eq_replicate (hu 10)
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append] at h2
        rw [hrep] at h2
        rw [List.replicate_succ]
        simpa [List.append_assoc] using h2
      have heq := prefix_ones_zero_eq h2'
      omega
    · have hl1 := congrArg List.length h1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.length_cons, List.length_replicate] at hl1
      have h2' : List.replicate ((σ 10).length + 3) 1 <+:
          List.replicate (k + 1) 1 ++ 0 :: tail := by
        have hrep := isAllOnes_eq_replicate (hu 10)
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append] at h2
        rw [hrep] at h2
        have : List.replicate ((σ 10).length + 3) (1 : Fin 2) = 1 :: (List.replicate (σ 10).length 1 ++ [1, 1]) := by
          rw [show (σ 10).length + 3 = ((σ 10).length + 2) + 1 by omega, List.replicate_succ, List.replicate_add]
          rfl
        rw [this]; exact h2
      have := prefix_ones_le h2'
      omega
  | dec =>
    simp only [ruleOk] at hk; simp only [ruleNext] at h2
    simp only [errPairs, List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl
    · have hl1 := congrArg List.length h1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.length_cons, List.length_append,
        List.length_replicate] at hl1
      have h2' : List.replicate ((σ 10).length + 1) 1 ++ [0] <+:
          List.replicate (k - 1) 1 ++ 0 :: tail := by
        have hrep := isAllOnes_eq_replicate (hu 10)
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append] at h2
        rw [hrep] at h2
        rw [List.replicate_succ]
        simpa [List.append_assoc] using h2
      have heq := prefix_ones_zero_eq h2'
      omega
    · have hl1 := congrArg List.length h1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.length_cons, List.length_replicate] at hl1
      have h2' : List.replicate ((σ 10).length + 2) 1 <+:
          List.replicate (k - 1) 1 ++ 0 :: tail := by
        have hrep := isAllOnes_eq_replicate (hu 10)
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, List.singleton_append] at h2
        rw [hrep] at h2
        have : List.replicate ((σ 10).length + 2) (1 : Fin 2) = 1 :: (List.replicate (σ 10).length 1 ++ [1]) := by
          rw [show (σ 10).length + 2 = ((σ 10).length + 1) + 1 by omega, List.replicate_succ, List.replicate_succ']
        rw [this]; exact h2
      have := prefix_ones_le h2'
      omega

end EpTests


/-! ### Part 6: Separator alignment, Propositions 6 & 7, Primrec, and OMA.disproof -/

namespace EpMain

open OMA.S_erasing_pattern_language_equivalence Graham SwitchRows EpTests

/-! #### Basic list/infix helpers -/

lemma infix_zero_one_of_mem_one {u : List (Fin 2)} (h1 : (1 : Fin 2) ∈ u) :
    [0, 1] <:+: [0] ++ u := by
  have hp := leadRun_pos_of_head (a := 0) (w := 0 :: u) rfl
  obtain ⟨hsp, hne⟩ := leadRun_spec 0 (0 :: u)
  set r := leadRun 0 (0 :: u)
  have hlt : r < (0 :: u).length := by
    by_contra hge
    have hreq : r = (0 :: u).length := by
      have : r ≤ (0 :: u).length := by
        have := congrArg List.length hsp; simp only [List.length_append, List.length_replicate, List.length_drop] at this; omega
      omega
    have hdrop : (0 :: u).drop r = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil] at hsp
    have : (1 : Fin 2) ∈ List.replicate r 0 := by rw [← hsp]; exact List.mem_cons_of_mem _ h1
    simp at this
  have hval : (0 :: u)[r]'hlt = 1 := fin2_ne_zero (hne hlt)
  have hdrop : (0 :: u).drop r = 1 :: (0 :: u).drop (r + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hval]
  rw [hdrop] at hsp
  refine ⟨List.replicate (r - 1) 0, (0 :: u).drop (r + 1), ?_⟩
  calc List.replicate (r - 1) 0 ++ [0, 1] ++ (0 :: u).drop (r + 1)
    _ = (List.replicate (r - 1) 0 ++ [0]) ++ 1 :: (0 :: u).drop (r + 1) := by simp [List.append_assoc]
    _ = List.replicate r 0 ++ 1 :: (0 :: u).drop (r + 1) := by
      congr 1; rw [show r = (r - 1) + 1 by omega, List.replicate_succ]; simp
      -- wait: replicate (k+1) 0 = replicate k 0 ++ [0]
      exact (List.replicate_succ' ..).symm
    _ = [0] ++ u := by simpa using hsp.symm

lemma infix_one_zero_of_mem_zero {u : List (Fin 2)} (h0 : (0 : Fin 2) ∈ u) :
    [1, 0] <:+: [1] ++ u := by
  obtain ⟨hsp, hne⟩ := leadRun_spec 1 (1 :: u)
  set r := leadRun 1 (1 :: u)
  have hrpos : 0 < r := leadRun_pos_of_head rfl
  have hlt : r < (1 :: u).length := by
    by_contra hge
    have hdrop : (1 :: u).drop r = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil] at hsp
    have : (0 : Fin 2) ∈ List.replicate r 1 := by rw [← hsp]; exact List.mem_cons_of_mem _ h0
    simp at this
  have hval : (1 :: u)[r]'hlt = 0 := fin2_ne_one (hne hlt)
  have hdrop : (1 :: u).drop r = 0 :: (1 :: u).drop (r + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hval]
  rw [hdrop] at hsp
  refine ⟨List.replicate (r - 1) 1, (1 :: u).drop (r + 1), ?_⟩
  calc List.replicate (r - 1) 1 ++ [1, 0] ++ (1 :: u).drop (r + 1)
    _ = (List.replicate (r - 1) 1 ++ [1]) ++ 0 :: (1 :: u).drop (r + 1) := by simp [List.append_assoc]
    _ = List.replicate r 1 ++ 0 :: (1 :: u).drop (r + 1) := by
      congr 1; rw [show r = (r - 1) + 1 by omega]; exact (List.replicate_succ' ..).symm
    _ = [1] ++ u := by simpa using hsp.symm

lemma infix_zeros_one_of_mem_one {a : ℕ} {u : List (Fin 2)} (h1 : (1 : Fin 2) ∈ u) :
    List.replicate a 0 ++ [1] <:+: List.replicate a 0 ++ u := by
  obtain ⟨hsp, hne⟩ := leadRun_spec 0 u
  set r := leadRun 0 u
  have hlt : r < u.length := by
    by_contra hge
    have hdrop : u.drop r = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil] at hsp
    have : (1 : Fin 2) ∈ List.replicate r 0 := by rw [← hsp]; exact h1
    simp at this
  have hval : u[r]'hlt = 1 := fin2_ne_zero (hne hlt)
  have hdrop : u.drop r = 1 :: u.drop (r + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hval]
  have hsp1 : u = List.replicate r 0 ++ 1 :: u.drop (r + 1) := by
    rwa [hdrop] at hsp
  refine ⟨List.replicate r 0, u.drop (r + 1), ?_⟩
  have hcomm : List.replicate r (0 : Fin 2) ++ List.replicate a 0 =
      List.replicate a 0 ++ List.replicate r 0 := by
    rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm]
  calc List.replicate r 0 ++ (List.replicate a 0 ++ [1]) ++ u.drop (r + 1)
      = (List.replicate r 0 ++ List.replicate a 0) ++ 1 :: u.drop (r + 1) := by
        simp only [List.append_assoc, List.singleton_append]
    _ = List.replicate a 0 ++ (List.replicate r 0 ++ 1 :: u.drop (r + 1)) := by
        rw [hcomm, List.append_assoc]
    _ = List.replicate a 0 ++ u := by rw [← hsp1]

lemma infix_zero_ones_of_mem_zero {a : ℕ} {u : List (Fin 2)} (h0 : (0 : Fin 2) ∈ u) :
    [0] ++ List.replicate a 1 <:+: u ++ List.replicate a 1 := by
  have hrev := infix_zeros_one_of_mem_one (a := a) (u := u.reverse.map (fun x : Fin 2 => if x = 0 then 1 else 0))
    (List.mem_map.2 ⟨0, List.mem_reverse.2 h0, by simp⟩)
  obtain ⟨p, q, hpq⟩ := hrev
  let flip : Fin 2 → Fin 2 := fun x => if x = 0 then 1 else 0
  have hflip2 : ∀ x, flip (flip x) = x := by intro x; fin_cases x <;> rfl
  refine ⟨q.reverse.map flip, p.reverse.map flip, ?_⟩
  have h := congrArg (fun l => l.reverse.map flip) hpq
  have hfn : ∀ l : List (Fin 2), (l.map (flip ∘ flip)) = l := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [hflip2, ih]
  simp only [List.reverse_append, List.map_append, List.map_reverse, List.reverse_reverse,
    List.map_replicate, List.reverse_replicate, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append] at h
  have hmap_u : (u.map flip).map flip = u := by
    simpa [List.map_map] using hfn u
  rw [hmap_u] at h
  simpa [flip, List.append_assoc] using h

lemma prefix_ones_zero_of_mem_zero {u : List (Fin 2)} (h0 : (0 : Fin 2) ∈ u) :
    ∃ p : List (Fin 2), p ++ [0] <+: u := by
  obtain ⟨hsp, hne⟩ := leadRun_spec 1 u
  set r := leadRun 1 u
  have hlt : r < u.length := by
    by_contra hge
    have hdrop : u.drop r = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil] at hsp
    have : (0 : Fin 2) ∈ List.replicate r 1 := by rw [← hsp]; exact h0
    simp at this
  have hval : u[r]'hlt = 0 := fin2_ne_one (hne hlt)
  refine ⟨List.replicate r 1, u.drop (r + 1), ?_⟩
  rw [List.drop_eq_getElem_cons hlt, hval] at hsp
  simpa [List.append_assoc] using hsp.symm

lemma prefix_zeros_one_of_mem_one {u : List (Fin 2)} (h1 : (1 : Fin 2) ∈ u) :
    ∃ p : List (Fin 2), p ++ [1] <+: u := by
  obtain ⟨hsp, hne⟩ := leadRun_spec 0 u
  set r := leadRun 0 u
  have hlt : r < u.length := by
    by_contra hge
    have hdrop : u.drop r = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop, List.append_nil] at hsp
    have : (1 : Fin 2) ∈ List.replicate r 0 := by rw [← hsp]; exact h1
    simp at this
  have hval : u[r]'hlt = 1 := fin2_ne_zero (hne hlt)
  refine ⟨List.replicate r 0, u.drop (r + 1), ?_⟩
  rw [List.drop_eq_getElem_cons hlt, hval] at hsp
  simpa [List.append_assoc] using hsp.symm

lemma suffix_one_zeros_of_mem_one {u : List (Fin 2)} (h1 : (1 : Fin 2) ∈ u) :
    ∃ s : List (Fin 2), [1] ++ s <:+ u := by
  obtain ⟨p, q, hpq⟩ := prefix_zeros_one_of_mem_one (u := u.reverse) (List.mem_reverse.2 h1)
  refine ⟨p.reverse, q.reverse, ?_⟩
  have := congrArg List.reverse hpq
  simpa [List.append_assoc] using this

/-! #### Separator alignment (Lemma 8) -/

lemma sep_align {lam : ℕ} {rowsP rowsQ : List (Pattern 2)}
    {σ θ : ℕ → List (Fin 2)}
    (hlen : rowsQ.length = rowsP.length)
    (hzeros : ∀ r ∈ rowsP, noZerosAbove (lam - 1) (subst σ r))
    (hlam : 1 ≤ lam)
    (heq : subst θ (joinRows lam rowsQ) = subst σ (joinRows lam rowsP)) :
    ∀ i (hi : i < rowsP.length),
      subst θ (rowsQ[i]'(by omega)) = subst σ (rowsP[i]'hi) := by
  -- Every separator [1] ++ 0^lam ++ [1] in subst σ (joinRows lam rowsP) starts at an exact row boundary!
  let sep : List (Fin 2) := [1] ++ List.replicate lam 0 ++ [1]
  have hsub_sep (τ : ℕ → List (Fin 2)) : subst τ (sepPat lam) = sep := by
    simp only [sepPat, sep, subst_append, subst_replicate_inl]; simp [subst]
  have hsub_join (τ : ℕ → List (Fin 2)) (rs : List (Pattern 2)) :
      subst τ (joinRows lam rs) = rs.flatMap (fun r => sep ++ subst τ r) ++ sep := by
    unfold joinRows
    induction rs with
    | nil => simp [hsub_sep]
    | cons r rs ih =>
      simp only [List.flatMap_cons, subst_append, hsub_sep, List.append_assoc] at ih ⊢
      rw [ih]
  rw [hsub_join θ rowsQ, hsub_join σ rowsP] at heq
  -- Key lemma: if sep ++ X = A ++ sep ++ B where A has noZerosAbove (lam - 1) and B starts with sep?
  -- Even simpler: prove by induction on rowsP/rowsQ using `sep_split_unique`!
  have hsep_not_mid : ∀ (r : List (Fin 2)) (rest : List (Fin 2)),
      noZerosAbove (lam - 1) r →
      ∀ (p q : List (Fin 2)), p ++ sep ++ q = r ++ sep ++ rest → r.length ≤ p.length := by
    intro r rest hr p q hpq
    by_contra hlt
    have hp_lt : p.length < r.length := Nat.lt_of_not_ge hlt
    have hrun_pos : p.length + 1 ≤ r.length := by omega
    by_cases hfit : p.length + 1 + lam ≤ r.length
    · apply hr
      refine replicate_infix_iff.2 ⟨p ++ [1], r.drop (p.length + 1 + lam), ?_⟩
      have ht := congrArg (List.take (p.length + 1 + lam)) hpq
      have hR : (r ++ sep ++ rest).take (p.length + 1 + lam) = r.take (p.length + 1 + lam) := by
        rw [List.append_assoc, List.take_append_of_le_length hfit]
      have hL : (p ++ sep ++ q).take (p.length + 1 + lam) = p ++ [1] ++ List.replicate lam 0 := by
        simp only [sep, List.append_assoc]
        rw [List.take_append, List.take_of_length_le (by omega)]
        have h1 : p.length + 1 + lam - p.length = 1 + lam := by omega
        rw [h1]
        have : ([1] ++ (List.replicate lam (0 : Fin 2) ++ ([1] ++ q))).take (1 + lam) =
            [1] ++ List.replicate lam 0 := by
          rw [List.take_append, List.take_of_length_le (by simp)]
          simp [List.take_append_of_le_length (by simp : lam ≤ (List.replicate lam (0 : Fin 2)).length)]
        rw [this]
      rw [hL, hR] at ht
      have hlam_eq : lam - 1 + 1 = lam := by omega
      rw [hlam_eq]
      conv_lhs => rw [← List.take_append_drop (p.length + 1 + lam) r, ← ht]
    · -- Position r.length lies inside 0^lam of sep, contradicting sep[0] = 1 at index r.length!
      have hidx := congrArg (fun l : List (Fin 2) => l[r.length]?) hpq
      have hR : (r ++ sep ++ rest)[r.length]? = some (1 : Fin 2) := by
        rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp [sep]
      have hL : (p ++ sep ++ q)[r.length]? = some (0 : Fin 2) := by
        have hge : p.length + 1 ≤ r.length := by omega
        have hlt2 : r.length - (p.length + 1) < lam := by omega
        simp only [sep, List.append_assoc]
        rw [List.getElem?_append_right (by omega)]
        have hsub : r.length - p.length = (r.length - (p.length + 1)) + 1 := by omega
        rw [hsub, List.singleton_append, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp [hlt2]
      rw [hL, hR] at hidx
      cases hidx
  have hpos_mem : ∀ (rs : List (List (Fin 2))) (off : ℕ) (p q : List (Fin 2)),
      (∀ r ∈ rs, noZerosAbove (lam - 1) r) →
      p ++ sep ++ q = rs.flatMap (fun r => sep ++ r) ++ sep →
      ∃ i, i ≤ rs.length ∧ p.length = (rs.take i).foldl (fun acc r => acc + sep.length + r.length) 0 := by
    intro rs
    induction rs with
    | nil =>
      intro _ p q _ h
      have hlen_eq := congrArg List.length h
      simp only [List.flatMap_nil, List.nil_append, List.length_append] at hlen_eq
      have hp0 : p.length = 0 := by omega
      exact ⟨0, le_rfl, by simp [hp0]⟩
    | cons r rs ih =>
      intro _ p q hz h
      simp only [List.flatMap_cons, List.append_assoc] at h
      by_cases hp0 : p.length = 0
      · exact ⟨0, Nat.zero_le _, by simp [hp0]⟩
      · by_cases hlt1 : p.length ≤ lam
        · -- position p.length is 1 in LHS, 0 in RHS (inside 0^lam of first sep)
          have hidx := congrArg (fun l : List (Fin 2) => l[p.length]?) h
          have hL : (p ++ sep ++ q)[p.length]? = some (1 : Fin 2) := by
            rw [List.append_assoc, List.getElem?_append_right (le_refl _)]; simp [sep]
          have hR : (sep ++ (r ++ (rs.flatMap (fun r => sep ++ r) ++ sep)))[p.length]? = some (0 : Fin 2) := by
            rw [List.getElem?_append_left (by simp [sep]; omega)]
            have hp_sub : p.length = (p.length - 1) + 1 := by omega
            rw [hp_sub]
            simp only [sep, List.append_assoc, List.singleton_append, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
            simp [show p.length - 1 < lam by omega]
          rw [List.append_assoc] at hL
          rw [hL, hR] at hidx; cases hidx
        · have hge_sep : sep.length ≤ p.length := by
            by_contra hlt2
            -- p.length = lam + 1, so sep starts at lam + 1, overlapping r at offset 0!
            have hpeq : p.length = lam + 1 := by simp [sep] at hlt2; omega
            have hdrop := congrArg (List.drop sep.length) h
            have hR : (sep ++ (r ++ (rs.flatMap (fun r => sep ++ r) ++ sep))).drop sep.length =
                r ++ (rs.flatMap (fun r => sep ++ r) ++ sep) := by simp
            rw [hR] at hdrop
            -- In LHS, dropping lam+2 leaves 0^lam ++ [1] ++ q? No, p has len lam+1, sep[0]=1 is at lam+1, so 0^lam starts at lam+2 = sep.length!
            have hL : (p ++ sep ++ q).drop sep.length = List.replicate lam 0 ++ [1] ++ q := by
              rw [show p ++ sep ++ q = p ++ (sep ++ q) by simp [List.append_assoc], List.drop_append,
                List.drop_eq_nil_of_le (by simp [sep]; omega), List.nil_append,
                show sep.length - p.length = 1 by simp [sep]; omega]
              simp [sep, List.append_assoc]
            rw [show p ++ sep ++ q = p ++ (sep ++ q) by simp [List.append_assoc]] at hL
            rw [hL] at hdrop
            -- So 0^lam is a prefix of r ++ sep ++ rest! Since r has noZerosAbove (lam-1), r.length < lam,
            -- so index r.length (which is 1, start of next sep!) lies inside 0^lam!
            have hrl : r.length < lam := by
              by_contra hge
              have htake := congrArg (List.take lam) hdrop
              rw [List.append_assoc, List.take_append_of_le_length (by simp),
                List.take_append_of_le_length (by omega)] at htake
              have hr_inf : List.replicate (lam - 1 + 1) 0 <:+: r := by
                refine replicate_infix_iff.2 ⟨[], r.drop lam, ?_⟩
                rw [List.nil_append, show lam - 1 + 1 = lam by omega,
                  show List.replicate lam (0 : Fin 2) = r.take lam by simpa using htake]
                exact (List.take_append_drop lam r).symm
              exact hz r (List.mem_cons_self ..) hr_inf
            have hidx := congrArg (fun l : List (Fin 2) => l[r.length]?) hdrop
            have hL0 : (List.replicate lam (0 : Fin 2) ++ [1] ++ q)[r.length]? = some 0 := by
              rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
                List.getElem?_replicate]
              simp [hrl]
            have hR1 : (r ++ (rs.flatMap (fun r => sep ++ r) ++ sep))[r.length]? = some 1 := by
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
              cases rs with
              | nil => simp [sep]
              | cons r' rs' => simp [sep]
            rw [hL0, hR1] at hidx; cases hidx
          -- Now sep.length ≤ p.length, strip first sep and apply hsep_not_mid!
          have hdrop := congrArg (List.drop sep.length) h
          have hLdrop : (p ++ (sep ++ q)).drop sep.length = p.drop sep.length ++ (sep ++ q) := by
            rw [List.drop_append_of_le_length hge_sep]
          have hRdrop : (sep ++ (r ++ (rs.flatMap (fun r => sep ++ r) ++ sep))).drop sep.length =
              r ++ (rs.flatMap (fun r => sep ++ r) ++ sep) := List.drop_left
          rw [hLdrop, hRdrop] at hdrop
          have hih_eq : (p.drop sep.length).drop r.length ++ sep ++ q =
              rs.flatMap (fun r => sep ++ r) ++ sep := by
            cases rs with
            | nil =>
              simp only [List.flatMap_nil, List.nil_append] at hdrop ⊢
              have hmid_eq : p.drop sep.length ++ sep ++ q = r ++ sep ++ [] := by
                simpa only [List.append_assoc, List.append_nil] using hdrop
              have hge_r : r.length ≤ (p.drop sep.length).length :=
                hsep_not_mid r [] (hz r (List.mem_cons_self ..)) _ _ hmid_eq
              have hdrop2 := congrArg (List.drop r.length) hmid_eq
              have hL2 : (p.drop sep.length ++ sep ++ q).drop r.length =
                  (p.drop sep.length).drop r.length ++ (sep ++ q) := by
                rw [List.append_assoc, List.drop_append_of_le_length hge_r]
              have hR2 : (r ++ sep ++ []).drop r.length = sep := by
                rw [List.append_nil, List.drop_left]
              rw [hL2, hR2] at hdrop2
              simpa only [List.append_assoc] using hdrop2
            | cons r' rs' =>
              simp only [List.flatMap_cons] at hdrop ⊢
              have hmid_eq : p.drop sep.length ++ sep ++ q =
                  r ++ sep ++ (r' ++ (rs'.flatMap (fun r => sep ++ r) ++ sep)) := by
                simpa only [List.append_assoc] using hdrop
              have hge_r : r.length ≤ (p.drop sep.length).length :=
                hsep_not_mid r (r' ++ (rs'.flatMap (fun r => sep ++ r) ++ sep))
                  (hz r (List.mem_cons_self ..)) _ _ hmid_eq
              have hdrop2 := congrArg (List.drop r.length) hmid_eq
              have hL2 : (p.drop sep.length ++ sep ++ q).drop r.length =
                  (p.drop sep.length).drop r.length ++ (sep ++ q) := by
                rw [List.append_assoc, List.drop_append_of_le_length hge_r]
              have hR2 : (r ++ sep ++ (r' ++ (rs'.flatMap (fun r => sep ++ r) ++ sep))).drop r.length =
                  sep ++ (r' ++ (rs'.flatMap (fun r => sep ++ r) ++ sep)) := by
                rw [List.append_assoc, List.drop_left]
              rw [hL2, hR2] at hdrop2
              simpa only [List.append_assoc] using hdrop2
          have hge_r : r.length ≤ (p.drop sep.length).length := by
            have hmid0 : p.drop sep.length ++ sep ++ q =
                r ++ sep ++ (match rs with | [] => [] | r' :: rs' => r' ++ (rs'.flatMap (fun r => sep ++ r) ++ sep)) := by
              cases rs <;> simp only [List.flatMap_nil, List.flatMap_cons, List.nil_append, List.append_nil] at hdrop ⊢ <;>
                simpa only [List.append_assoc] using hdrop
            exact hsep_not_mid r _ (hz r (List.mem_cons_self ..)) _ _ hmid0
          obtain ⟨i, hi, hpi⟩ := ih 0 ((p.drop sep.length).drop r.length) q
            (fun x hx => hz x (List.mem_cons_of_mem _ hx)) (by simpa only [List.append_assoc] using hih_eq)
          refine ⟨i + 1, Nat.succ_le_succ hi, ?_⟩
          have hlen_p : p.length = sep.length + r.length + ((p.drop sep.length).drop r.length).length := by
            simp only [List.length_drop] at hge_r ⊢; omega
          rw [hlen_p, hpi]
          have hfold : ∀ (xs : List (List (Fin 2))) (acc : ℕ),
              xs.foldl (fun a x => a + sep.length + x.length) acc =
              acc + xs.foldl (fun a x => a + sep.length + x.length) 0 := by
            intro xs
            induction xs with
            | nil => intro acc; simp
            | cons x xs ihx =>
              intro acc
              simp only [List.foldl_cons, Nat.zero_add]
              rw [ihx (acc + sep.length + x.length), ihx (sep.length + x.length)]
              omega
          simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
          rw [hfold (rs.take i) (sep.length + r.length)]
  -- Helper: position of separator i
  let posOf (rs : List (List (Fin 2))) (i : ℕ) : ℕ :=
    (rs.take i).foldl (fun acc r => acc + sep.length + r.length) 0
  have hpos_mono (rs : List (List (Fin 2))) :
      ∀ {i j}, i < j → j ≤ rs.length → posOf rs i < posOf rs j := by
    intro i j hij hj
    induction rs generalizing i j with
    | nil => simp at hj; omega
    | cons r rs ih =>
      have hfold (xs : List (List (Fin 2))) (acc : ℕ) :
          xs.foldl (fun a x => a + sep.length + x.length) acc =
          acc + xs.foldl (fun a x => a + sep.length + x.length) 0 := by
        induction xs generalizing acc with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihx (acc + sep.length + x.length), ihx (sep.length + x.length)]; omega
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [posOf, List.take_zero, List.foldl_nil, List.take_succ_cons, List.foldl_cons, Nat.zero_add]
          rw [hfold]; simp [sep]
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hsub := ih (i := i') (j := j') (by omega) (by simpa using hj)
          simp only [posOf, List.take_succ_cons, List.foldl_cons, Nat.zero_add] at hsub ⊢
          rw [hfold (rs.take i') (sep.length + r.length), hfold (rs.take j') (sep.length + r.length)]
          simpa [posOf] using hsub
  have hsplit_at (rs : List (List (Fin 2))) (i : ℕ) (hi : i ≤ rs.length) :
      ∃ p q, p.length = posOf rs i ∧
        p ++ sep ++ q = rs.flatMap (fun r => sep ++ r) ++ sep ∧
        (∀ hlt : i < rs.length, rs[i] ++ sep <+: q) := by
    induction rs generalizing i with
    | nil =>
      have : i = 0 := by simp at hi; omega
      subst this; exact ⟨[], [], rfl, by simp, fun h => by simp at h⟩
    | cons r rs ih =>
      cases i with
      | zero =>
        refine ⟨[], rs.flatMap (fun x => sep ++ x) ++ sep |> (r ++ ·), rfl, ?_, fun _ => ?_⟩
        · cases rs <;> simp [List.flatMap_cons, List.append_assoc]
        · cases rs with
          | nil => simp [List.append_assoc]
          | cons r' rs' =>
            exact ⟨r' ++ rs'.flatMap (fun x => sep ++ x) ++ sep, by simp [List.flatMap_cons, List.append_assoc]⟩
      | succ i' =>
        obtain ⟨p, q, hplen, hpq, hqpref⟩ := ih i' (by simpa using hi)
        have hfold (xs : List (List (Fin 2))) (acc : ℕ) :
            xs.foldl (fun a x => a + sep.length + x.length) acc =
            acc + xs.foldl (fun a x => a + sep.length + x.length) 0 := by
          induction xs generalizing acc with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [ihx (acc + sep.length + x.length), ihx (sep.length + x.length)]; omega
        refine ⟨sep ++ r ++ p, q, ?_, ?_, fun hlt => hqpref (by simpa using hlt)⟩
        · simp only [posOf, List.take_succ_cons, List.foldl_cons, Nat.zero_add, List.length_append]
          rw [hfold, hplen]
        · simp only [List.flatMap_cons, List.append_assoc]
          rw [← hpq]; simp only [List.append_assoc]
  -- Map each i ≤ N to f i ≤ N with posOf rQs i = posOf rPs (f i)
  set rPs := rowsP.map (subst σ)
  set rQs := rowsQ.map (subst θ)
  have hlen' : rQs.length = rPs.length := by simp [rQs, rPs, hlen]
  have hmem_map : ∀ i, i ≤ rQs.length → ∃ j, j ≤ rPs.length ∧ posOf rQs i = posOf rPs j := by
    intro i hi
    obtain ⟨p, q, hplen, hpq, _⟩ := hsplit_at rQs i hi
    have heq' : rQs.flatMap (fun r => sep ++ r) ++ sep = rPs.flatMap (fun r => sep ++ r) ++ sep := by
      simpa [rQs, rPs, List.flatMap_map] using heq
    rw [heq'] at hpq
    obtain ⟨j, hj, hpj⟩ := hpos_mem rPs 0 p q
      (fun r hr => by
        obtain ⟨pat, hpat, rfl⟩ := List.mem_map.1 hr
        exact hzeros pat hpat) hpq
    exact ⟨j, hj, hplen.symm.trans hpj⟩
  let f : Fin (rPs.length + 1) → Fin (rPs.length + 1) := fun i =>
    let h := hmem_map i.val (by omega)
    ⟨Classical.choose h, by have := (Classical.choose_spec h).1; omega⟩
  have hf_eq (i : Fin (rPs.length + 1)) : posOf rQs i.val = posOf rPs (f i).val :=
    (Classical.choose_spec (hmem_map i.val (by omega))).2
  have hf_mono : StrictMono f := by
    intro a b hab
    have hlt := hpos_mono rQs hab (by omega)
    rw [hf_eq a, hf_eq b] at hlt
    by_contra hge
    have hle : (f b).val ≤ (f a).val := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with he | hl
    · rw [he] at hlt; exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hpos_mono rPs hl (by omega))
  have hf_id : ∀ i : Fin (rPs.length + 1), (f i).val = i.val := by
    have hsurj : Function.Surjective f :=
      Finite.injective_iff_surjective.1 hf_mono.injective
    have hle : ∀ i, i.val ≤ (f i).val := fun i => by
      have : ∀ k (hk : k < rPs.length + 1), k ≤ (f ⟨k, hk⟩).val := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
            hf_mono (show (⟨k, by omega⟩ : Fin _) < ⟨k + 1, hk⟩ by simp)
          omega
      exact this i.val i.isLt
    intro i
    have hge : ∀ k (hk : k < rPs.length + 1), (f ⟨rPs.length - k, by omega⟩).val ≤ rPs.length - k := by
      intro k
      induction k with
      | zero => intro _; have := (f ⟨rPs.length, by omega⟩).isLt; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : (f ⟨rPs.length - (k + 1), by omega⟩).val < (f ⟨rPs.length - k, by omega⟩).val :=
          hf_mono (show (⟨rPs.length - (k + 1), by omega⟩ : Fin _) < ⟨rPs.length - k, by omega⟩ by
            simp only [Fin.mk_lt_mk]; omega)
        omega
    have h1 := hle i
    have h2 := hge (rPs.length - i.val) (by have := i.isLt; omega)
    have hidx_eq : rPs.length - (rPs.length - i.val) = i.val := by have := i.isLt; omega
    have hfin_eq : (⟨rPs.length - (rPs.length - i.val), by have := i.isLt; omega⟩ : Fin (rPs.length + 1)) = i :=
      Fin.ext hidx_eq
    rw [hfin_eq] at h2
    omega
  -- Now extract row i!
  intro i hi
  have hlenP : rPs.length = rowsP.length := by simp [rPs]
  have hpi := hf_eq ⟨i, by omega⟩
  rw [hf_id ⟨i, by omega⟩] at hpi
  dsimp only at hpi
  have hpi1 := hf_eq ⟨i + 1, by omega⟩
  rw [hf_id ⟨i + 1, by omega⟩] at hpi1
  dsimp only at hpi1
  have hfold (xs : List (List (Fin 2))) (acc : ℕ) :
      xs.foldl (fun a x => a + sep.length + x.length) acc =
      acc + xs.foldl (fun a x => a + sep.length + x.length) 0 := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ihx (acc + sep.length + x.length), ihx (sep.length + x.length)]; omega
  have hpos_succ (rs : List (List (Fin 2))) (j : ℕ) (hj : j < rs.length) :
      posOf rs (j + 1) = posOf rs j + sep.length + (rs[j]'hj).length := by
    simp only [posOf, List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen_i : (rQs[i]'(by omega)).length = (rPs[i]'(by omega)).length := by
    have := hpos_succ rQs i (by omega)
    have := hpos_succ rPs i (by omega)
    omega
  obtain ⟨pQ, qQ, hpQlen, hpQeq, hqQ⟩ := hsplit_at rQs i (by omega)
  obtain ⟨pP, qP, hpPlen, hpPeq, hqP⟩ := hsplit_at rPs i (by omega)
  have hdrop := congrArg (List.drop (posOf rPs i + sep.length))
    (by simpa [rQs, rPs, List.flatMap_map] using heq :
      rQs.flatMap (fun r => sep ++ r) ++ sep = rPs.flatMap (fun r => sep ++ r) ++ sep)
  rw [← hpPeq, ← hpQeq] at hdrop
  have hL : (pQ ++ sep ++ qQ).drop (posOf rPs i + sep.length) = qQ := by
    have : (pQ ++ sep).length = posOf rPs i + sep.length := by simp [hpQlen, hpi]
    rw [← this, List.drop_left]
  have hR : (pP ++ sep ++ qP).drop (posOf rPs i + sep.length) = qP := by
    have : (pP ++ sep).length = posOf rPs i + sep.length := by simp [hpPlen]
    rw [← this, List.drop_left]
  rw [hL, hR] at hdrop
  obtain ⟨tQ, htQ⟩ := hqQ (by omega)
  obtain ⟨tP, htP⟩ := hqP (by simp [rPs]; exact hi)
  have ht := congrArg (List.take (rPs[i]'(by simp [rPs]; exact hi)).length) hdrop
  rw [← htQ, ← htP] at ht
  simp only [List.append_assoc] at ht
  rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length le_rfl,
    List.take_of_length_le (by omega), List.take_length] at ht
  simpa [rQs, rPs] using ht

end EpMain


/-! ### Part 7: Lemmas 9–11, Propositions 6 & 7, Primrec, and OMA.disproof -/

namespace EpProof

open OMA.S_erasing_pattern_language_equivalence Graham SwitchRows EpTests EpMain

/-! #### Lemmas 9, 10, 11 (for `σ(x)=[1,0], σ(z)=[0,1], σ(d)=D`) -/

def sigmaHalts (D : List (Fin 2)) (v : ℕ) : List (Fin 2) :=
  if v = vx then [1, 0]
  else if v = vz then [0, 1]
  else if v = vd then D
  else []

lemma v_ne_tests :
    vx ≠ vz ∧ vx ≠ vd ∧ vx ≠ vA ∧ vx ≠ vB ∧ vx ≠ vR ∧ vx ≠ vT ∧ vx ≠ vF ∧
    vz ≠ vd ∧ vz ≠ vA ∧ vz ≠ vB ∧ vz ≠ vR ∧ vz ≠ vT ∧ vz ≠ vF ∧
    vd ≠ vA ∧ vd ≠ vB ∧ vd ≠ vR ∧ vd ≠ vT ∧ vd ≠ vF := by
  simp [vx, vz, vd, vA, vB, vR, vT, vF, Nat.pair_eq_pair]

lemma sigmaHalts_vals (D : List (Fin 2)) :
    sigmaHalts D vx = [1, 0] ∧ sigmaHalts D vz = [0, 1] ∧ sigmaHalts D vd = D ∧
    sigmaHalts D vA = [] ∧ sigmaHalts D vB = [] ∧ sigmaHalts D vR = [] ∧
    sigmaHalts D vT = [] ∧ sigmaHalts D vF = [] ∧
    (∀ i, sigmaHalts D (vH i) = []) ∧ (∀ i, sigmaHalts D (vJ i) = []) ∧
    (∀ r s, sigmaHalts D (vStar r s) = []) := by
  simp [sigmaHalts, vx, vz, vd, vA, vB, vR, vT, vF, vH, vJ, vStar, Nat.pair_eq_pair]

lemma lemma9_theta_x {θ : ℕ → List (Fin 2)}
    (hs1 : [0] ++ θ vA ++ (θ vx ++ θ vx ++ θ vx ++ θ vx) ++ [1] <:+:
      [0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1])
    (hs2 : [0] ++ (θ vx ++ θ vx ++ θ vx ++ θ vx) ++ θ vB ++ [1] <:+:
      [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1])
    (hs3 : θ vA ++ θ vB <:+: [0, 1]) :
    θ vx = [] := by
  -- |θ vx| ≤ 2 since 4|ξ| + 2 ≤ 12
  have hlen : (θ vx).length ≤ 2 := by
    have h := List.IsInfix.length_le hs1
    simp at h; omega
  -- Enumerate all lists over Fin 2 of length ≤ 2 (only 7 lists!)
  have hfin : ∀ w : List (Fin 2), w.length ≤ 2 →
      w = [] ∨ w = [0] ∨ w = [1] ∨ w = [0, 0] ∨ w = [0, 1] ∨ w = [1, 0] ∨ w = [1, 1] := by
    intro w hw
    match w with
    | [] => simp
    | [a] => fin_cases a <;> simp
    | [a, b] => fin_cases a <;> fin_cases b <;> simp
    | a :: b :: c :: t => simp at hw
  rcases hfin (θ vx) hlen with h | h | h | h | h | h | h
  · exact h
  · exfalso; rw [h] at hs1
    obtain ⟨p, q, hpq⟩ := hs1
    have hsub : [0, 0, 0, 0] <:+: ([0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) :=
      ⟨p ++ [0] ++ θ vA, [1] ++ q, by simpa [List.append_assoc] using hpq⟩
    revert hsub; decide
  · exfalso; rw [h] at hs1
    obtain ⟨p, q, hpq⟩ := hs1
    have hsub : [1, 1, 1, 1] <:+: ([0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) :=
      ⟨p ++ [0] ++ θ vA, [1] ++ q, by simpa [List.append_assoc] using hpq⟩
    revert hsub; decide
  · exfalso; rw [h] at hs1
    obtain ⟨p, q, hpq⟩ := hs1
    have hsub : [0, 0, 0, 0] <:+: ([0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) :=
      ⟨p ++ [0] ++ θ vA, [0, 0, 0, 0, 1] ++ q, by simpa [List.append_assoc] using hpq⟩
    revert hsub; decide
  · exfalso; rw [h] at hs2
    obtain ⟨p, q, hpq⟩ := hs2
    have hsub : [0, 0, 1, 0, 1, 0, 1, 0, 1] <:+: ([0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2)) := by
      -- (01)^4 occurs only at index 0 in [0,1,0,1,0,1,0,1,0,0,1,1], so 0++(01)^4 cannot occur!
      exact ⟨p, θ vB ++ [1] ++ q, by simpa [List.append_assoc] using hpq⟩
    -- Wait: [0,0,1,0,1,0,1,0,1] vs [0,0,1,0,1,0,1,0,1] - fix typo: [0] ++ [0,1,0,1,0,1,0,1]
    have hsub' : ([0, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) <:+:
        [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] := hsub
    revert hsub'; decide
  · exfalso; rw [h] at hs1 hs2
    -- In hs1: 0 ++ α ++ (10)^4 ++ 1 infix of 001(10)^4 1 → α ∈ {[1], [0,1]}
    -- Wait: (10)^4 occurs only at index 3 in 001(10)^4 1!
    obtain ⟨p1, q1, hp1⟩ := hs1
    have hlen1 := congrArg List.length hp1
    simp at hlen1
    have hp1_le : p1.length + (θ vA).length ≤ 2 := by omega
    have hα_pos : 1 ≤ (θ vA).length := by
      by_contra h0
      have : θ vA = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this] at hp1
      have : ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) <:+:
          [0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] := ⟨p1, q1, by simpa [List.append_assoc] using hp1⟩
      revert this; decide
    have hα_le2 : (θ vA).length ≤ 2 := by omega
    have hp1_eq : p1.length + 1 + (θ vA).length = 3 := by
      have hidx : ∀ k ≤ 2, k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hidx p1.length (by omega) with hk | hk | hk
      · have : p1 = [] := List.eq_nil_of_length_eq_zero hk
        subst this
        have hlenA : (θ vA).length = 1 ∨ (θ vA).length = 2 := by omega
        rcases hlenA with hA1 | hA2
        · exfalso
          have h3 := congrArg (fun l : List (Fin 2) => l[3]?) hp1
          have hL3 : ([] ++ ([0] ++ θ vA ++ ([1, 0] ++ [1, 0] ++ [1, 0] ++ [1, 0]) ++ [1]) ++ q1)[3]? = some (0 : Fin 2) := by
            rw [List.nil_append, List.getElem?_append_left (by simp),
              List.getElem?_append_left (by simp),
              List.getElem?_append_right (by simp; omega)]
            simp [hA1]
          have hR3 : ([0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))[3]? = some 1 := rfl
          rw [hL3, hR3] at h3; cases h3
        · omega
      · omega
      · omega
    -- Check α ends with 1 (from index 2 of 001(10)^4 1 = 1!)
    have hα_last : (θ vA).getLast (by intro he; rw [he] at hα_pos; simp at hα_pos) = 1 := by
      have hidx := congrArg (fun l : List (Fin 2) => l[2]?) hp1
      have hL : (p1 ++ ([0] ++ θ vA ++ ([1, 0] ++ [1, 0] ++ [1, 0] ++ [1, 0]) ++ [1]) ++ q1)[2]? =
          some ((θ vA).getLast (by intro he; rw [he] at hα_pos; simp at hα_pos)) := by
        rw [List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega),
          List.getElem?_append_right (by simp; omega)]
        simp only [List.length_singleton]
        have hlt_a : 2 - p1.length - 1 < (θ vA).length := by omega
        rw [List.getLast_eq_getElem, List.getElem?_eq_getElem hlt_a]
        congr 2; omega
      have hR : ([0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2))[2]? = some 1 := rfl
      rw [hL, hR] at hidx; exact Option.some.inj hidx
    -- Similarly in hs2: 0 ++ (10)^4 ++ β ++ 1 infix of 0(10)^4 011!
    obtain ⟨p2, q2, hp2⟩ := hs2
    have hlen2 := congrArg List.length hp2
    simp at hlen2
    have hp2_eq : p2.length = 0 := by
      have : p2.length ≤ 2 := by omega
      have hcases : p2.length = 0 ∨ p2.length = 1 ∨ p2.length = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact h0
      · exfalso
        have hidx := congrArg (fun l : List (Fin 2) => l[1]?) hp2
        have hL : (p2 ++ ([0] ++ ([1, 0] ++ [1, 0] ++ [1, 0] ++ [1, 0]) ++ θ vB ++ [1]) ++ q2)[1]? = some 0 := by
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by omega)]
          simp [h1]
        have hR : ([0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2))[1]? = some 1 := rfl
        rw [hL, hR] at hidx; cases hidx
      · exfalso
        have hidx9 := congrArg (fun l : List (Fin 2) => l[9]?) hp2
        have hL9 : (p2 ++ ([0] ++ ([1, 0] ++ [1, 0] ++ [1, 0] ++ [1, 0]) ++ θ vB ++ [1]) ++ q2)[9]? = some 1 := by
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by omega)]
          simp [h2]
        have hR9 : ([0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2))[9]? = some 0 := rfl
        rw [hL9, hR9] at hidx9; cases hidx9
    have hβ_pos : 1 ≤ (θ vB).length := by
      by_contra h0
      have : θ vB = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this] at hp2
      have hidx9 := congrArg (fun l : List (Fin 2) => l[9]?) hp2
      have hL : (p2 ++ ([0] ++ ([1, 0] ++ [1, 0] ++ [1, 0] ++ [1, 0]) ++ [] ++ [1]) ++ q2)[9]? = some 1 := by
        rw [List.getElem?_append_left (by simp),
          List.getElem?_append_right (by omega)]
        simp [hp2_eq]
      have hR9 : ([0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2))[9]? = some 0 := rfl
      rw [hL, hR9] at hidx9; cases hidx9
    have hβ_head : (θ vB).head? = some 0 := by
      have hidx9 := congrArg (fun l : List (Fin 2) => l[9]?) hp2
      cases hb : θ vB with
      | nil => rw [hb] at hβ_pos; simp at hβ_pos
      | cons c cs =>
        have hL9 : (p2 ++ ([0] ++ ([1, 0] ++ [1, 0] ++ [1, 0] ++ [1, 0]) ++ c :: cs ++ [1]) ++ q2)[9]? = some c := by
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by omega)]
          simp [hp2_eq]
        have hR9 : ([0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] : List (Fin 2))[9]? = some 0 := rfl
        rw [hb] at hidx9; rw [hL9, hR9] at hidx9; exact hidx9
    -- Therefore [1, 0] <:+: θ vA ++ θ vB <:+: [0, 1], contradiction!
    have h10 : [1, 0] <:+: θ vA ++ θ vB := by
      have hneA : θ vA ≠ [] := by intro he; rw [he] at hα_pos; simp at hα_pos
      cases hb : θ vB with
      | nil => rw [hb] at hβ_head; simp at hβ_head
      | cons c cs =>
        rw [hb] at hβ_head; simp at hβ_head; subst hβ_head
        refine ⟨(θ vA).dropLast, cs, ?_⟩
        have hAeq : (θ vA).dropLast ++ [1] = θ vA := by
          rw [← hα_last]; exact List.dropLast_append_getLast hneA
        rw [← hAeq]; simp [List.append_assoc]
    have hbad : ([1, 0] : List (Fin 2)) <:+: [0, 1] := h10.trans hs3
    revert hbad; decide
  · exfalso; rw [h] at hs1
    obtain ⟨p, q, hpq⟩ := hs1
    have hsub : [1, 1, 1, 1] <:+: ([0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) :=
      ⟨p ++ [0] ++ θ vA, [1, 1, 1, 1, 1] ++ q, by simpa [List.append_assoc] using hpq⟩
    revert hsub; decide

lemma lemma10_selector {n : ℕ} {θ : ℕ → List (Fin 2)}
    (ht1 : ((List.range (n + 1)).flatMap fun i => θ (vH i)) ++ θ vR ++ θ vR ++ [0] <+: [1, 0, 0])
    (ht2 : [1] ++ θ vT ++ θ vT ++ ((List.range (n + 1)).flatMap fun i => θ (vJ i)) <:+ [1, 1, 0])
    (ht3 : ((List.range (n + 1)).flatMap fun i => θ (vH i)) ++
      ((List.range (n + 1)).flatMap fun i => θ (vJ i)) <:+: [1, 0])
    (ht4 : ((List.range (n + 1)).flatMap fun i => θ (vH i) ++ θ (vJ i)) <:+: [1, 0])
    (ht5 : ((List.range (n + 1)).reverse.flatMap fun i => θ (vH i) ++ θ (vJ i)) <:+: [1, 0]) :
    ∃ i ≤ n, θ (vH i) = [1] ∧ θ (vJ i) = [0] ∧
      (∀ k ≤ n, k ≠ i → θ (vH k) = [] ∧ θ (vJ k) = []) := by
  set H := (List.range (n + 1)).flatMap fun i => θ (vH i)
  set J := (List.range (n + 1)).flatMap fun i => θ (vJ i)
  have hH_ne : H ≠ [] := by
    intro h0; rw [h0, List.nil_append] at ht1
    have hlen := ht1.length_le; simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hr : (θ vR).length = 0 ∨ (θ vR).length = 1 := by omega
    rcases hr with hr0 | hr1
    · have : θ vR = [] := List.eq_nil_of_length_eq_zero hr0
      rw [this] at ht1; revert ht1; decide
    · obtain ⟨t, ht⟩ := ht1
      have hlen_t : t = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length ht; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega)
      subst hlen_t
      cases hrv : θ vR with
      | nil => rw [hrv] at hr1; simp at hr1
      | cons a as =>
        have : as = [] := List.eq_nil_of_length_eq_zero (by rw [hrv] at hr1; simpa using hr1)
        subst this; rw [hrv] at ht; fin_cases a <;> simp at ht
  have hJ_ne : J ≠ [] := by
    intro h0; rw [h0, List.append_nil] at ht2
    have hlen := ht2.length_le; simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have ht_cases : (θ vT).length = 0 ∨ (θ vT).length = 1 := by omega
    rcases ht_cases with ht0 | ht1'
    · have : θ vT = [] := List.eq_nil_of_length_eq_zero ht0
      rw [this] at ht2; revert ht2; decide
    · obtain ⟨p, hp⟩ := ht2
      have hlen_p : p = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length hp; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega)
      subst hlen_p
      cases htv : θ vT with
      | nil => rw [htv] at ht1'; simp at ht1'
      | cons a as =>
        have : as = [] := List.eq_nil_of_length_eq_zero (by rw [htv] at ht1'; simpa using ht1')
        subst this; rw [htv] at hp; fin_cases a <;> simp at hp
  have hHJ : H = [1] ∧ J = [0] := by
    obtain ⟨p, q, hpq⟩ := ht3
    have hlen := congrArg List.length hpq; simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hposH : 1 ≤ H.length := List.length_pos_of_ne_nil hH_ne
    have hposJ : 1 ≤ J.length := List.length_pos_of_ne_nil hJ_ne
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0; subst hq0; simp only [List.nil_append, List.append_nil] at hpq
    cases hHv : H with
    | nil => exact absurd hHv hH_ne
    | cons a as =>
      rw [hHv] at hpq hposH hlen
      have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst has
      cases hJv : J with
      | nil => exact absurd hJv hJ_ne
      | cons b bs =>
        rw [hJv] at hpq hposJ hlen
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
        subst hbs
        simp only [List.singleton_append, List.cons.injEq] at hpq
        exact ⟨by simp [hpq.1], by simp [hpq.2]⟩
  -- Extract unique i with θ (vH i) = [1] and unique k with θ (vJ k) = [0]
  have unique_one : ∀ (ls : List ℕ) (f : ℕ → List (Fin 2)) (c : Fin 2),
      ls.Nodup → ls.flatMap f = [c] →
      ∃ i ∈ ls, f i = [c] ∧ ∀ k ∈ ls, k ≠ i → f k = [] := by
    intro ls f c hnd hfm
    induction ls with
    | nil => simp at hfm
    | cons a t ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.flatMap_cons] at hfm
      cases hfa : f a with
      | nil =>
        rw [hfa, List.nil_append] at hfm
        obtain ⟨i, hi, hfi, hrest⟩ := ih hnd.2 hfm
        refine ⟨i, List.mem_cons_of_mem _ hi, hfi, fun k hk hki => ?_⟩
        rcases List.mem_cons.1 hk with rfl | hkt
        · exact hfa
        · exact hrest k hkt hki
      | cons x xs =>
        rw [hfa] at hfm
        have hlen := congrArg List.length hfm
        simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at hlen
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        have htf : t.flatMap f = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxs; simp [htf] at hfm; subst hfm
        refine ⟨a, List.mem_cons_self .., hfa, fun k hk hka => ?_⟩
        rcases List.mem_cons.1 hk with rfl | hkt
        · exact absurd rfl hka
        · exact List.flatMap_eq_nil_iff.1 htf k hkt
  obtain ⟨i, hi_mem, hi_eq, hi_rest⟩ := unique_one (List.range (n + 1)) (fun a => θ (vH a)) 1 List.nodup_range hHJ.1
  obtain ⟨k, hk_mem, hk_eq, hk_rest⟩ := unique_one (List.range (n + 1)) (fun a => θ (vJ a)) 0 List.nodup_range hHJ.2
  have hi_le : i ≤ n := Nat.lt_succ_iff.1 (List.mem_range.1 hi_mem)
  have hk_le : k ≤ n := Nat.lt_succ_iff.1 (List.mem_range.1 hk_mem)
  have hik : i = k := by
    have flatMap_eq_01 : ∀ (ls : List ℕ),
        i ∈ ls → k ∈ ls → i ≠ k → ls.Nodup →
        (∀ t ∈ ls, t ≠ i → θ (vH t) = []) →
        (∀ t ∈ ls, t ≠ k → θ (vJ t) = []) →
        ls.idxOf k < ls.idxOf i →
        ls.flatMap (fun t => θ (vH t) ++ θ (vJ t)) = [0, 1] := by
      intro ls hi_l hk_l hne' hnd hH hJ hord
      induction ls with
      | nil => simp at hi_l
      | cons x xs ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.flatMap_cons]
        by_cases hxk : x = k
        · subst hxk
          have hHi : θ (vH x) = [] := hH x (List.mem_cons_self ..) (Ne.symm hne')
          have hi_xs : i ∈ xs := (List.mem_cons.1 hi_l).resolve_left hne'
          have hrest : xs.flatMap (fun t => θ (vH t) ++ θ (vJ t)) = [1] := by
            have aux : ∀ (ys : List ℕ), i ∈ ys → ys.Nodup →
                (∀ t ∈ ys, t ≠ i → θ (vH t) = []) → (∀ t ∈ ys, θ (vJ t) = []) →
                ys.flatMap (fun t => θ (vH t) ++ θ (vJ t)) = [1] := by
              intro ys hiy hndy hHy hJy
              induction ys with
              | nil => simp at hiy
              | cons y ys' ihy =>
                simp only [List.nodup_cons] at hndy
                simp only [List.flatMap_cons]
                by_cases hyi : y = i
                · subst hyi
                  have hnil : ys'.flatMap (fun t => θ (vH t) ++ θ (vJ t)) = [] :=
                    List.flatMap_eq_nil_iff.2 fun t ht => by
                      have hti : t ≠ y := fun he => hndy.1 (he ▸ ht)
                      simp [hHy t (List.mem_cons_of_mem _ ht) hti, hJy t (List.mem_cons_of_mem _ ht)]
                  simp [hi_eq, hJy y (List.mem_cons_self ..), hnil]
                · have hiy' : i ∈ ys' := (List.mem_cons.1 hiy).resolve_left (Ne.symm hyi)
                  simp [hHy y (List.mem_cons_self ..) hyi, hJy y (List.mem_cons_self ..),
                    ihy hiy' hndy.2 (fun t ht => hHy t (List.mem_cons_of_mem _ ht))
                      (fun t ht => hJy t (List.mem_cons_of_mem _ ht))]
            exact aux xs hi_xs hnd.2 (fun t ht => hH t (List.mem_cons_of_mem _ ht))
              (fun t ht => hJ t (List.mem_cons_of_mem _ ht) (fun he => hnd.1 (he ▸ ht)))
          simp [hHi, hk_eq, hrest]
        · have hxi : x ≠ i := by
            intro he; subst he; simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hxk] at hord; omega
          have hi_xs : i ∈ xs := (List.mem_cons.1 hi_l).resolve_left (Ne.symm hxi)
          have hk_xs : k ∈ xs := (List.mem_cons.1 hk_l).resolve_left (Ne.symm hxk)
          simp only [List.idxOf_cons_ne _ hxk, List.idxOf_cons_ne _ hxi] at hord
          simp [hH x (List.mem_cons_self ..) hxi, hJ x (List.mem_cons_self ..) hxk,
            ih hi_xs hk_xs hnd.2
              (fun t ht => hH t (List.mem_cons_of_mem _ ht))
              (fun t ht => hJ t (List.mem_cons_of_mem _ ht)) (by omega)]
    have idx_range : ∀ a ≤ n, (List.range (n + 1)).idxOf a = a := by
      intro a ha
      have hlt : a < (List.range (n + 1)).length := by simp; omega
      have hget : (List.range (n + 1))[a]'hlt = a := List.getElem_range hlt
      exact (List.Nodup.idxOf_getElem List.nodup_range a hlt) |> fun e => by simpa [hget] using e
    have idx_rev : ∀ a ≤ n, (List.range (n + 1)).reverse.idxOf a = n - a := by
      intro a ha
      have hlt : n - a < (List.range (n + 1)).reverse.length := by simp
      have hget : (List.range (n + 1)).reverse[n - a]'hlt = a := by
        simp [List.getElem_reverse, List.getElem_range]; omega
      exact (List.Nodup.idxOf_getElem (List.nodup_reverse.2 List.nodup_range) (n - a) hlt) |> fun e => by
        simpa [hget] using e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq := flatMap_eq_01 (List.range (n + 1)).reverse
        (List.mem_reverse.2 hi_mem) (List.mem_reverse.2 hk_mem) hne
        (List.nodup_reverse.2 List.nodup_range)
        (fun t ht => hi_rest t (List.mem_reverse.1 ht))
        (fun t ht => hk_rest t (List.mem_reverse.1 ht))
        (by rw [idx_rev k hk_le, idx_rev i hi_le]; omega)
      rw [heq] at ht5; revert ht5; decide
    · have heq := flatMap_eq_01 (List.range (n + 1)) hi_mem hk_mem hne List.nodup_range
        hi_rest hk_rest (by rw [idx_range k hk_le, idx_range i hi_le]; omega)
      rw [heq] at ht4; revert ht4; decide
  subst hik
  refine ⟨i, hi_le, hi_eq, hk_eq, fun t ht hti => ?_⟩
  exact ⟨hi_rest t (List.mem_range.2 (by omega)) hti, hk_rest t (List.mem_range.2 (by omega)) hti⟩

lemma lemma11_d_and_e {D : List (Fin 2)} {η ω ue we : List (Fin 2)}
    (hD0 : D.head? = some 0) (hD1 : [1, 1] <:+ D)
    (hnb : ∀ u, u ≠ [] → u <+: D → u <:+ D → u = D)
    (hc0 : [1] ++ (η ++ η ++ η ++ η) ++ [0] <:+: [1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0])
    (hc1 : η ++ ω ++ ue ++ [1] <+: D ++ [1, 0, 1])
    (hc3 : [1] ++ we ++ ω ++ η <:+ [1, 1, 0] ++ D)
    (hc5 : ue ++ [1] <+: [1, 0, 1]) :
    η = [] ∧ ω = D := by
  have hDlen : 2 ≤ D.length := by have := hD1.length_le; simpa using this
  have hD_ne : D ≠ [] := by intro h; rw [h] at hDlen; simp at hDlen
  have hηω_pref : η ++ ω <+: D ++ [1, 0] := by
    have hle : (η ++ ω).length ≤ (D ++ [1, 0]).length := by
      have := hc1.length_le; simp at this ⊢; omega
    obtain ⟨t, ht⟩ := hc1
    have htake := congrArg (List.take (η ++ ω).length) ht
    rw [show η ++ ω ++ ue ++ [1] ++ t = (η ++ ω) ++ (ue ++ [1] ++ t) by simp [List.append_assoc],
      List.take_left,
      show D ++ [1, 0, 1] = (D ++ [1, 0]) ++ [1] by simp,
      List.take_append_of_le_length hle] at htake
    exact ⟨(D ++ [1, 0]).drop (η ++ ω).length, by
      have htd := List.take_append_drop (η ++ ω).length (D ++ [1, 0])
      rwa [← htake] at htd⟩
  have hωη_suff : ω ++ η <:+ [1, 0] ++ D := by
    have hle : (ω ++ η).length ≤ ([1, 0] ++ D).length := by
      have := hc3.length_le; simp at this ⊢; omega
    obtain ⟨p, hp⟩ := hc3
    have hlen_l := congrArg List.length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l hle
    have hdrop := congrArg (fun l => l.drop (([1, 1, 0] ++ D).length - (ω ++ η).length)) hp
    have hL : (p ++ ([1] ++ we ++ ω ++ η)).drop (([1, 1, 0] ++ D).length - (ω ++ η).length) = ω ++ η := by
      have hidx : ([1, 1, 0] ++ D).length - (ω ++ η).length = (p ++ [1] ++ we).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [hidx, show p ++ ([1] ++ we ++ ω ++ η) = (p ++ [1] ++ we) ++ (ω ++ η) by simp [List.append_assoc],
        List.drop_left]
    have hR : ([1, 1, 0] ++ D).drop (([1, 1, 0] ++ D).length - (ω ++ η).length) =
        ([1, 0] ++ D).drop (([1, 0] ++ D).length - (ω ++ η).length) := by
      rw [show [1, 1, 0] ++ D = [1] ++ ([1, 0] ++ D) by simp, List.drop_append]
      rw [List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
      congr 1; simp; omega
    rw [hL, hR] at hdrop
    exact ⟨([1, 0] ++ D).take (([1, 0] ++ D).length - (ω ++ η).length), by
      have := List.take_append_drop (([1, 0] ++ D).length - (ω ++ η).length) ([1, 0] ++ D)
      rwa [← hdrop] at this⟩
  have hη_pref : η <+: D ++ [1, 0] := (List.prefix_append η ω).trans hηω_pref
  have hη_suff : η <:+ [1, 0] ++ D := (List.suffix_append ω η).trans hωη_suff
  have hη_le : η.length ≤ D.length := by
    have := List.IsInfix.length_le hc0; simp at this; omega
  have hη_prefD : η <+: D := by
    obtain ⟨t, ht⟩ := hη_pref
    have htake := congrArg (List.take η.length) ht
    rw [List.take_left, List.take_append_of_le_length hη_le] at htake
    exact ⟨D.drop η.length, by
      have := List.take_append_drop η.length D
      rwa [← htake] at this⟩
  have hη_suffD : η <:+ D := by
    obtain ⟨p, hp⟩ := hη_suff
    have hlen_l := congrArg List.length hp
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l
    have hdrop := congrArg (fun l => l.drop (([1, 0] ++ D).length - η.length)) hp
    have hL : (p ++ η).drop (([1, 0] ++ D).length - η.length) = η := by
      have : ([1, 0] ++ D).length - η.length = p.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega
      rw [this, List.drop_left]
    have hR : ([1, 0] ++ D).drop (([1, 0] ++ D).length - η.length) = D.drop (D.length - η.length) := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.nil_append]
      congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [hL, hR] at hdrop
    exact ⟨D.take (D.length - η.length), by
      have := List.take_append_drop (D.length - η.length) D
      rwa [← hdrop] at this⟩
  have hη_nil : η = [] := by
    by_cases h0 : η = []
    · exact h0
    · exfalso
      have hηD : η = D := hnb η h0 hη_prefD hη_suffD
      rw [hηD] at hc0
      obtain ⟨p, q, hpq⟩ := hc0
      have hlen_pq := congrArg List.length hpq; simp only [List.length_append, List.length_cons, List.length_nil] at hlen_pq
      have hpq_le : p.length + q.length = 2 := by omega
      have hq_nil : q = [] := by
        by_contra hqne
        have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hqne
        have hq_cases : q.length = 1 ∨ q.length = 2 := by omega
        have hidx3 := congrArg (fun l : List (Fin 2) => l[([1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0]).length - 1 - q.length]?) hpq
        have hL0 : (p ++ ([1] ++ (D ++ D ++ D ++ D) ++ [0]) ++ q)[([1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0]).length - 1 - q.length]? = some 0 := by
          have : ([1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0]).length - 1 - q.length =
              (p ++ [1] ++ (D ++ D ++ D ++ D)).length := by simp only [List.length_append, List.length_cons, List.length_nil] at hlen_pq ⊢; omega
          rw [this, show p ++ ([1] ++ (D ++ D ++ D ++ D) ++ [0]) ++ q =
            (p ++ [1] ++ (D ++ D ++ D ++ D)) ++ ([0] ++ q) by simp [List.append_assoc],
            List.getElem?_append_right (le_refl _)]; simp
        obtain ⟨dpre, hdpre⟩ := hD1
        have hR1 : ([1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0])[([1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0]).length - 1 - q.length]? = some 1 := by
          rw [← hdpre]
          rcases hq_cases with hq1 | hq2
          · rw [hq1]
            have hbig : [1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1])) ++ [0] =
                ([1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ dpre)) ++ [1, 1, 0] := by
              simp [List.append_assoc]
            have hidx_eq : ([1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1])) ++ [0]).length - 1 - 1 =
                ([1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ dpre)).length + 1 := by
              simp; omega
            rw [hidx_eq, hbig, List.getElem?_append_right (by omega)]
            simp
          · rw [hq2]
            have hbig : [1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1])) ++ [0] =
                ([1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ dpre)) ++ [1, 1, 0] := by
              simp [List.append_assoc]
            have hidx_eq : ([1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1])) ++ [0]).length - 1 - 2 =
                ([1, 1, 0] ++ ((dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ (dpre ++ [1, 1]) ++ dpre)).length := by
              simp; omega
            rw [hidx_eq, hbig, List.getElem?_append_right le_rfl]
            simp
        rw [hL0, hR1] at hidx3; cases hidx3
      subst hq_nil
      have hp_len : p.length = 2 := by omega
      have hidx2 := congrArg (fun l : List (Fin 2) => l[2]?) hpq
      have hL1 : (p ++ ([1] ++ (D ++ D ++ D ++ D) ++ [0]) ++ [])[2]? = some 1 := by
        rw [List.append_nil, List.getElem?_append_right (by omega), hp_len]; simp
      have hR0 : ([1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0])[2]? = some 0 := rfl
      rw [hL1, hR0] at hidx2; cases hidx2
  subst hη_nil
  refine ⟨rfl, ?_⟩
  simp only [List.nil_append, List.append_nil] at hηω_pref hωη_suff hc1
  have hω_le : ω.length ≤ D.length + 2 := by
    have := hηω_pref.length_le; simp at this; omega
  by_cases h1 : ω.length = D.length + 2
  · exfalso
    have heq1 : ω = D ++ [1, 0] := by
      obtain ⟨t, ht⟩ := hηω_pref
      have : t = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length ht; simp at this; omega)
      subst this; simpa using ht
    have heq2 : ω = [1, 0] ++ D := by
      obtain ⟨p, hp⟩ := hωη_suff
      have : p = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hp; simp at this; omega)
      subst this; simpa using hp
    have := congrArg List.head? (heq1.symm.trans heq2)
    have hL : (D ++ [1, 0]).head? = some 0 := by cases D with | nil => exact absurd rfl hD_ne | cons a t => simpa using hD0
    rw [hL] at this; simp at this
  · by_cases h2 : ω.length = D.length + 1
    · exfalso
      have heq1 : ω = D ++ [1] := by
        obtain ⟨t, ht⟩ := hηω_pref
        have ht1 := congrArg (List.take (D.length + 1)) ht
        rw [List.take_append_of_le_length (by omega), show ω.take (D.length + 1) = ω by
          rw [← h2, List.take_length]] at ht1
        have hR : (D ++ [1, 0]).take (D.length + 1) = D ++ [1] := by
          rw [show D ++ [1, 0] = (D ++ [1]) ++ [0] by simp, List.take_append_of_le_length (by simp)]
          simp
        exact ht1.trans hR
      have heq2 : ω = [0] ++ D := by
        obtain ⟨p, hp⟩ := hωη_suff
        have hplen : p.length = 1 := by have := congrArg List.length hp; simp at this; omega
        have hp1 := congrArg (List.drop 1) hp
        rw [List.drop_append_of_le_length (by omega), show p.drop 1 = [] by
          rw [List.drop_eq_nil_of_le (by omega)], List.nil_append] at hp1
        exact hp1
      have hc := congrArg (List.count 1) (heq1.symm.trans heq2)
      simp at hc
    · have hω_leD : ω.length ≤ D.length := by omega
      have hω_prefD : ω <+: D := by
        obtain ⟨t, ht⟩ := hηω_pref
        have htake := congrArg (List.take ω.length) ht
        rw [List.take_left, List.take_append_of_le_length hω_leD] at htake
        exact ⟨D.drop ω.length, by
          have := List.take_append_drop ω.length D
          rwa [← htake] at this⟩
      have hω_suffD : ω <:+ D := by
        obtain ⟨p, hp⟩ := hωη_suff
        have hlen_l := congrArg List.length hp
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l
        have hdrop := congrArg (fun l => l.drop (([1, 0] ++ D).length - ω.length)) hp
        have hL : (p ++ ω).drop (([1, 0] ++ D).length - ω.length) = ω := by
          have : ([1, 0] ++ D).length - ω.length = p.length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen_l ⊢; omega
          rw [this, List.drop_left]
        have hR : ([1, 0] ++ D).drop (([1, 0] ++ D).length - ω.length) = D.drop (D.length - ω.length) := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.nil_append]
          congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [hL, hR] at hdrop
        exact ⟨D.take (D.length - ω.length), by
          have := List.take_append_drop (D.length - ω.length) D
          rwa [← hdrop] at this⟩
      by_cases hω0 : ω = []
      · exfalso
        rw [hω0, List.nil_append] at hc1
        have h1 : (ue ++ [1]).head? = some 1 := by
          obtain ⟨t, ht⟩ := hc5
          have := congrArg List.head? ht
          simpa [List.head?_append_of_ne_nil (ue ++ [1]) (by simp)] using this
        have h0 : (ue ++ [1]).head? = some 0 := by
          obtain ⟨t, ht⟩ := hc1
          have := congrArg List.head? ht
          rw [List.head?_append_of_ne_nil _ (by simp), List.head?_append_of_ne_nil _ hD_ne, hD0] at this
          exact this
        rw [h1] at h0; cases h0
      · exact hnb ω hω0 hω_prefD hω_suffD

end EpProof



/-! ### Part 8: Lemma 5(a) & 5(b), `bodyWF`, `Primrec`, Propositions 6 & 7, and `OMA.disproof` -/

namespace EpLem5

open OMA.S_erasing_pattern_language_equivalence Graham SwitchRows EpTests

lemma bodyWF_nil : bodyWF [] := fun _ hi => by simp at hi

lemma bodyWF_inl (a : Fin 2) : bodyWF [Sum.inl a] := fun i hi u h => by
  have : i = 0 := by simp at hi; omega
  subst this; simp at h

lemma bodyWF_replicate_inl (k : ℕ) (a : Fin 2) : bodyWF (List.replicate k (Sum.inl a)) := by
  intro i hi u h
  rw [List.getElem_replicate] at h; cases h

lemma bodyWF_append {a b : Pattern 2} (ha : bodyWF a) (hb : bodyWF b) : bodyWF (a ++ b) := by
  intro i hi u h
  by_cases hlt : i < a.length
  · rw [List.getElem_append_left hlt] at h
    obtain ⟨hp, hprev⟩ := ha i hlt u h
    exact ⟨hp, by rw [List.getElem?_append_left (by omega)]; exact hprev⟩
  · have hge : a.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge] at h
    obtain ⟨hp, hprev⟩ := hb (i - a.length) (by simp at hi; omega) u h
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by omega)]
    have : i - 1 - a.length = i - a.length - 1 := by omega
    rw [this]; exact hprev

lemma bodyWF_one_var (u : ℕ) : bodyWF [Sum.inl 1, Sum.inr u] := by
  intro i hi v h
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl <;> simp at h
  exact ⟨by omega, rfl⟩

lemma bodyWF_oldPat (u : ℕ) (r : Rule) : bodyWF (oldPat u r) := by
  cases r with
  | zero => exact bodyWF_inl 1
  | same => exact bodyWF_one_var u
  | inc => exact bodyWF_one_var u
  | dec => exact bodyWF_append (bodyWF_inl 1) (bodyWF_one_var u)

lemma bodyWF_errPairs_fst (r : Rule) (pr : Pattern 2 × Pattern 2) (hpr : pr ∈ errPairs r) :
    bodyWF pr.1 := by
  cases r <;> simp [errPairs] at hpr
  · subst hpr; exact bodyWF_inl 1
  · rcases hpr with rfl | rfl
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_one_var 11)
    · exact bodyWF_one_var 10
  · rcases hpr with rfl | rfl | rfl
    · exact bodyWF_one_var 10
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_one_var 11)
    · exact bodyWF_one_var 10
  · rcases hpr with rfl | rfl
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_append (bodyWF_inl 1) (bodyWF_one_var 11))
    · exact bodyWF_append (bodyWF_inl 1) (bodyWF_one_var 10)

lemma bodyWF_errPairs_snd (r : Rule) (pr : Pattern 2 × Pattern 2) (hpr : pr ∈ errPairs r) :
    bodyWF pr.2 := by
  cases r <;> simp [errPairs] at hpr
  · subst hpr; exact bodyWF_append (bodyWF_inl 1) (bodyWF_inl 1)
  · rcases hpr with rfl | rfl
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_inl 0)
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_inl 1)
  · rcases hpr with rfl | rfl | rfl
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_inl 0)
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_inl 0)
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_append (bodyWF_inl 1) (bodyWF_inl 1))
  · rcases hpr with rfl | rfl
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_inl 0)
    · exact bodyWF_append (bodyWF_one_var 10) (bodyWF_inl 1)

lemma bodyWF_flatMap {α : Type*} {xs : List α} {f : α → Pattern 2}
    (h : ∀ x ∈ xs, bodyWF (f x)) : bodyWF (xs.flatMap f) := by
  induction xs with
  | nil => exact bodyWF_nil
  | cons a t ih =>
    exact bodyWF_append (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

lemma bodyWF_oldBlock (m : ℕ) (rs : CM.Cnt → Rule) (ov : Option (CM.Cnt × Pattern 2))
    (hov : ∀ j p, ov = some (j, p) → bodyWF p) : bodyWF (oldBlock m rs ov) := by
  unfold oldBlock
  have hs := bodyWF_replicate_inl (m + 2) 0
  cases ov with
  | none =>
    simp only [oldBlock]
    exact bodyWF_append (bodyWF_append (bodyWF_append (bodyWF_append
      (bodyWF_append (bodyWF_append (bodyWF_append (bodyWF_append
        (bodyWF_oldPat _ _) hs) (bodyWF_oldPat _ _)) hs) (bodyWF_oldPat _ _)) hs)
        (bodyWF_oldPat _ _)) hs) (bodyWF_oldPat _ _)
  | some jp =>
    have hq (j : CM.Cnt) : bodyWF (if j = jp.1 then jp.2 else oldPat j.val (rs j)) := by
      by_cases h : j = jp.1
      · simp [h]; exact hov jp.1 jp.2 rfl
      · simp [h]; exact bodyWF_oldPat _ _
    simp only [oldBlock]
    exact bodyWF_append (bodyWF_append (bodyWF_append (bodyWF_append
      (bodyWF_append (bodyWF_append (bodyWF_append (bodyWF_append
        (hq 0) hs) (hq 1)) hs) (hq 2)) hs) (hq 3)) hs) (hq 4)

lemma bodyWF_newPref (m pHat j : ℕ) : bodyWF (newPref m pHat j) :=
  bodyWF_append (bodyWF_replicate_inl pHat 0)
    (bodyWF_flatMap (xs := List.range j) fun a _ =>
      bodyWF_append (bodyWF_one_var (5 + a)) (bodyWF_replicate_inl (m + 2) 0))

lemma buildTests_wf (M : List CM.Instr) (S : List (Fin 2)) (t : Test)
    (ht : t ∈ buildTests M S) : bodyWF t.body := by
  have hmap_inl (xs : List (Fin 2)) : bodyWF (xs.map Sum.inl) := by
    intro i hi u h; simp at h
  simp only [buildTests, List.mem_cons, List.mem_append, t1, testsI, testsII, testsIII,
    testsIV, List.mem_map, List.mem_flatMap, instrTests] at ht
  rcases ht with rfl | (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨k, _, rfl⟩) | ⟨q, _, ht⟩)
  · exact bodyWF_inl 0
  · exact bodyWF_append (hmap_inl _) (bodyWF_inl _)
  · exact hmap_inl _
  · exact bodyWF_append (bodyWF_append (bodyWF_inl 1) (bodyWF_replicate_inl k 0)) (bodyWF_one_var 0)
  · have htrans (pHat : ℕ) (rs : CM.Cnt → Rule) (t' : Test) (ht' : t' ∈ transTests M.length q pHat rs) :
        bodyWF t'.body := by
      simp only [transTests, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at ht'
      have hbase : bodyWF ([Sum.inl 1] ++ List.replicate (q + 1) (Sum.inl 0) ++ oldBlock M.length rs none) :=
        bodyWF_append (bodyWF_append (bodyWF_inl 1) (bodyWF_replicate_inl _ 0))
          (bodyWF_oldBlock M.length rs none (fun _ _ h => by cases h))
      rcases ht' with ((⟨k, _, rfl⟩ | rfl) | ⟨s, _, ⟨k, _, rfl⟩ | rfl⟩) | ⟨j, _, pr, hpr, rfl⟩
      · exact bodyWF_append (bodyWF_append hbase (bodyWF_replicate_inl k 0)) (bodyWF_inl 1)
      · exact bodyWF_append hbase (bodyWF_replicate_inl (pHat + 1) 0)
      · have hpr' : bodyWF ([Sum.inl 1] ++ List.replicate (q + 1) (Sum.inl 0) ++ oldBlock M.length rs none ++
            List.replicate pHat (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 5] ++
            (List.range s).flatMap (fun a => List.replicate (M.length + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])) :=
          bodyWF_append (bodyWF_append (bodyWF_append hbase (bodyWF_replicate_inl pHat 0))
            (bodyWF_one_var 5))
            (bodyWF_flatMap (xs := List.range s) fun a _ =>
              bodyWF_append (bodyWF_replicate_inl (M.length + 2) 0) (bodyWF_one_var (6 + a)))
        exact bodyWF_append (bodyWF_append hpr' (bodyWF_replicate_inl k 0)) (bodyWF_inl 1)
      · have hpr' : bodyWF ([Sum.inl 1] ++ List.replicate (q + 1) (Sum.inl 0) ++ oldBlock M.length rs none ++
            List.replicate pHat (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 5] ++
            (List.range s).flatMap (fun a => List.replicate (M.length + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])) :=
          bodyWF_append (bodyWF_append (bodyWF_append hbase (bodyWF_replicate_inl pHat 0))
            (bodyWF_one_var 5))
            (bodyWF_flatMap (xs := List.range s) fun a _ =>
              bodyWF_append (bodyWF_replicate_inl (M.length + 2) 0) (bodyWF_one_var (6 + a)))
        exact bodyWF_append hpr' (bodyWF_replicate_inl (M.length + 3) 0)
      · exact bodyWF_append (bodyWF_append (bodyWF_append (bodyWF_append (bodyWF_inl 1)
          (bodyWF_replicate_inl (q + 1) 0))
          (bodyWF_oldBlock M.length rs (some (j, pr.1))
            (fun _ _ h => by cases h; exact bodyWF_errPairs_fst (rs j) pr hpr)))
          (bodyWF_newPref M.length pHat j.val)) (bodyWF_errPairs_snd (rs j) pr hpr)
    cases hMq : M[q]? with
    | none => simp [hMq] at ht
    | some ins =>
      rw [hMq] at ht
      cases ins with
      | inc j => exact htrans _ _ _ ht
      | dec j tgt =>
        rcases List.mem_append.1 ht with h | h <;> exact htrans _ _ _ h

lemma oldPat_match {u : ℕ} {r : Rule} {k : ℕ} (hk : ruleOk r k) :
    ∃ w : List (Fin 2), isAllOnes w ∧
      subst (fun x => if x = u then w else []) (oldPat u r) = List.replicate k 1 := by
  cases r with
  | zero =>
    simp only [ruleOk] at hk; subst hk
    exact ⟨[], (fun _ h => by cases h), rfl⟩
  | same =>
    simp only [ruleOk] at hk
    refine ⟨List.replicate (k - 1) 1, isAllOnes_replicate _, ?_⟩
    simp only [oldPat, subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
      List.append_nil, List.singleton_append, ↓reduceIte]
    rw [← List.replicate_succ]; congr 1; omega
  | inc =>
    simp only [ruleOk] at hk
    refine ⟨List.replicate (k - 1) 1, isAllOnes_replicate _, ?_⟩
    simp only [oldPat, subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
      List.append_nil, List.singleton_append, ↓reduceIte]
    rw [← List.replicate_succ]; congr 1; omega
  | dec =>
    simp only [ruleOk] at hk
    refine ⟨List.replicate (k - 2) 1, isAllOnes_replicate _, ?_⟩
    simp only [oldPat, subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
      List.append_nil, List.singleton_append, ↓reduceIte]
    rw [← List.replicate_succ, ← List.replicate_succ]; congr 1; omega

lemma oldBlock_match (m : ℕ) (x : CM.Cfg) (rs : CM.Cnt → Rule)
    (hok : ∀ j : CM.Cnt, ruleOk (rs j) (x.c j + 1)) :
    ∃ σ : ℕ → List (Fin 2), (∀ u, isAllOnes (σ u)) ∧ (∀ u, 5 ≤ u → σ u = []) ∧
      (∀ j : CM.Cnt, subst σ (oldPat j.val (rs j)) = List.replicate (x.c j + 1) 1) ∧
      ([Sum.inl 1] ++ List.replicate (min x.q m + 1) (Sum.inl 0) ++ oldBlock m rs none
        |> subst σ) = [1] ++ encCfg m x := by
  choose ws hws hmeq using fun j : CM.Cnt => oldPat_match (u := j.val) (hok j)
  let σ : ℕ → List (Fin 2) := fun u =>
    if h : u < 5 then ws ⟨u, h⟩ else []
  have hpart (j : CM.Cnt) : subst σ (oldPat j.val (rs j)) = List.replicate (x.c j + 1) 1 := by
    have heq : subst σ (oldPat j.val (rs j)) =
        subst (fun u => if u = j.val then ws j else []) (oldPat j.val (rs j)) := by
      cases rs j <;> simp [oldPat, subst, σ, j.isLt]
    rw [heq]; exact hmeq j
  refine ⟨σ, (fun u => by dsimp only [σ]; split_ifs with h; exact hws ⟨u, h⟩; exact fun _ hm => by cases hm),
    (fun u hu => by simp [σ, show ¬ u < 5 by omega]), hpart, ?_⟩
  simp only [oldBlock, subst_append, subst_replicate_inl, encCfg, List.append_assoc]
  have hp0 := hpart 0; have hp1 := hpart 1; have hp2 := hpart 2; have hp3 := hpart 3; have hp4 := hpart 4
  rw [hp0, hp1, hp2, hp3, hp4]
  simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, List.append_nil,
    List.singleton_append, List.cons_append, List.nil_append, List.append_assoc]

lemma subst_congr {σ₁ σ₂ : ℕ → List (Fin 2)} {p : Pattern 2}
    (h : ∀ u, Sum.inr u ∈ p → σ₁ u = σ₂ u) : subst σ₁ p = subst σ₂ p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
    simp only [subst, List.flatMap_cons]
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [show List.flatMap (fun s => Sum.elim (fun a => [a]) σ₁ s) t =
        List.flatMap (fun s => Sum.elim (fun a => [a]) σ₂ s) t from ht]
    cases s with
    | inl a => rfl
    | inr u => simp [h u (List.mem_cons_self ..)]

lemma oldBlock_vars_lt5 (m : ℕ) (rs : CM.Cnt → Rule) (u : ℕ)
    (hu : Sum.inr u ∈ oldBlock m rs none) : u < 5 := by
  have hpat (j : CM.Cnt) (v : ℕ) (hv : Sum.inr v ∈ oldPat j.val (rs j)) : v < 5 := by
    have hj := j.isLt
    have aux (u : ℕ) (hu : u < 5) (r : Rule) (hv' : Sum.inr v ∈ oldPat u r) : v < 5 := by
      cases r with
      | zero => simp [oldPat] at hv'
      | same => simp [oldPat] at hv'; subst hv'; exact hu
      | inc => simp [oldPat] at hv'; subst hv'; exact hu
      | dec => simp [oldPat] at hv'; subst hv'; exact hu
    exact aux j.val hj (rs j) hv
  simp only [oldBlock, List.mem_append, List.mem_replicate] at hu
  rcases hu with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hpat 0 u h
  · simp at h
  · exact hpat 1 u h
  · simp at h
  · exact hpat 2 u h
  · simp at h
  · exact hpat 3 u h
  · simp at h
  · exact hpat 4 u h

lemma oldBlock_override_vars (m : ℕ) (rs : CM.Cnt → Rule) (j : CM.Cnt) (p : Pattern 2)
    (hp : ∀ v, Sum.inr v ∈ p → v = 10 ∨ v = 11) (u : ℕ)
    (hu : Sum.inr u ∈ oldBlock m rs (some (j, p))) : u < 5 ∨ u = 10 ∨ u = 11 := by
  have hpart (i : CM.Cnt) (v : ℕ) (hv : Sum.inr v ∈ (if i = j then p else oldPat i.val (rs i))) :
      v < 5 ∨ v = 10 ∨ v = 11 := by
    have hi := i.isLt
    by_cases h : i = j
    · simp [h] at hv; right; exact hp v hv
    · simp [h] at hv; left
      have aux (u : ℕ) (hu : u < 5) (r : Rule) (hv' : Sum.inr v ∈ oldPat u r) : v < 5 := by
        cases r with
        | zero => simp [oldPat] at hv'
        | same => simp [oldPat] at hv'; subst hv'; exact hu
        | inc => simp [oldPat] at hv'; subst hv'; exact hu
        | dec => simp [oldPat] at hv'; subst hv'; exact hu
      exact aux i.val hi (rs i) hv
  simp only [oldBlock, List.mem_append, List.mem_replicate] at hu
  rcases hu with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hpart 0 u h
  · simp at h
  · exact hpart 1 u h
  · simp at h
  · exact hpart 2 u h
  · simp at h
  · exact hpart 3 u h
  · simp at h
  · exact hpart 4 u h

lemma errPairs_vars (r : Rule) (pr : Pattern 2 × Pattern 2) (hpr : pr ∈ errPairs r) :
    (∀ v, Sum.inr v ∈ pr.1 → v = 10 ∨ v = 11) ∧ (∀ v, Sum.inr v ∈ pr.2 → v = 10 ∨ v = 11) := by
  cases r <;> simp [errPairs] at hpr
  · subst hpr; simp
  · rcases hpr with rfl | rfl <;> simp
  · rcases hpr with rfl | rfl | rfl <;> simp
  · rcases hpr with rfl | rfl <;> simp

lemma newPref_vars (m pHat j u : ℕ) (hj : j ≤ 4) (hu : Sum.inr u ∈ newPref m pHat j) :
    5 ≤ u ∧ u < 5 + j := by
  simp only [newPref, List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range] at hu
  rcases hu with h | ⟨a, ha, h⟩
  · cases h.2
  · simp at h; subst h; omega

lemma newPref_match (m pHat j : ℕ) (hj : j ≤ 4) (cs : Fin 5 → ℕ) :
    ∃ σ : ℕ → List (Fin 2), (∀ u, isAllOnes (σ u)) ∧
      subst σ (newPref m pHat j) =
        List.replicate pHat 0 ++ (List.range j).flatMap
          (fun a => List.replicate (cs ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) := by
  let σ : ℕ → List (Fin 2) := fun u =>
    if h : 5 ≤ u ∧ u < 5 + j then List.replicate (cs ⟨u - 5, by omega⟩) 1 else []
  refine ⟨σ, fun u => by dsimp only [σ]; split_ifs <;> [exact isAllOnes_replicate _; exact fun _ h => by cases h], ?_⟩
  simp only [newPref, subst_append, subst_replicate_inl]
  congr 1
  have aux (xs : List ℕ) (hxs : ∀ a ∈ xs, a < j) :
      subst σ (xs.flatMap fun a => [Sum.inl 1, Sum.inr (5 + a)] ++ List.replicate (m + 2) (Sum.inl 0)) =
      xs.flatMap fun a => List.replicate (cs ⟨min a 4, by omega⟩ + 1) 1 ++
        List.replicate (m + 2) 0 := by
    induction xs with
    | nil => rfl
    | cons a t ih =>
      have ha : a < j := hxs a (List.mem_cons_self ..)
      have hmin : min a 4 = a := by omega
      simp only [List.flatMap_cons, subst_append, subst_replicate_inl,
        ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))]
      congr 1
      simp [subst, σ, ha, hmin, ← List.replicate_succ]
  exact aux (List.range j) (fun a ha => List.mem_range.1 ha)

lemma prefix_append_enc (m : ℕ) (x : CM.Cfg) (j : ℕ) (hj : j ≤ 4) :
    List.replicate (min x.q m + 1) 0 ++ (List.range j).flatMap
      (fun a => List.replicate (x.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
      List.replicate (x.c ⟨j, by omega⟩ + 1) 1 <+: encCfg m x := by
  unfold encCfg
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · refine ⟨List.replicate (m + 2) 0 ++ List.replicate (x.c 1 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (x.c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++ List.replicate (x.c 3 + 1) 1 ++
      List.replicate (m + 2) 0 ++ List.replicate (x.c 4 + 1) 1, ?_⟩
    simp [List.append_assoc]
  · refine ⟨List.replicate (m + 2) 0 ++ List.replicate (x.c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (x.c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++ List.replicate (x.c 4 + 1) 1, ?_⟩
    simp [List.range_succ, List.append_assoc]
  · refine ⟨List.replicate (m + 2) 0 ++ List.replicate (x.c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (x.c 4 + 1) 1, ?_⟩
    simp [List.range_succ, List.append_assoc]
  · refine ⟨List.replicate (m + 2) 0 ++ List.replicate (x.c 4 + 1) 1, ?_⟩
    simp [List.range_succ, List.append_assoc]
  · exact ⟨[], by simp [List.range_succ, List.append_assoc]⟩

lemma get_step_rule (M : List CM.Instr) (x : CM.Cfg) (hq : x.q < M.length) :
    ∃ (pHat : ℕ) (rs : CM.Cnt → Rule) (x' : CM.Cfg),
      CM.step M x = some x' ∧
      pHat = min x'.q M.length + 1 ∧
      (∀ j : CM.Cnt, ruleOk (rs j) (x.c j + 1) ∧ x'.c j + 1 = ruleNext (rs j) (x.c j + 1)) ∧
      transTests M.length x.q pHat rs ⊆ instrTests M x.q := by
  have hget : M[x.q]? = some (M[x.q]'hq) := List.getElem?_eq_getElem hq
  cases hins : M[x.q]'hq with
  | inc j =>
    rw [hins] at hget
    let x' : CM.Cfg := ⟨x.q + 1, Function.update x.c j (x.c j + 1)⟩
    refine ⟨min (x.q + 1) M.length + 1, fun i => if i = j then .inc else .same, x',
      by simp [CM.step, hget, x'], rfl, ?_, by simp [instrTests, hget]⟩
    intro i
    by_cases hi : i = j
    · subst hi; simp [ruleOk, ruleNext, x']
    · simp [hi, ruleOk, ruleNext, x']
  | dec j tgt =>
    rw [hins] at hget
    by_cases hz : x.c j = 0
    · let x' : CM.Cfg := ⟨x.q + 1, x.c⟩
      refine ⟨min (x.q + 1) M.length + 1, fun i => if i = j then .zero else .same, x',
        by simp [CM.step, hget, hz, x'], rfl, ?_, by simp [instrTests, hget]⟩
      intro i
      by_cases hi : i = j
      · subst hi; simp [ruleOk, ruleNext, hz, x']
      · simp [hi, ruleOk, ruleNext, x']
    · let x' : CM.Cfg := ⟨tgt, Function.update x.c j (x.c j - 1)⟩
      refine ⟨min tgt M.length + 1, fun i => if i = j then .dec else .same, x',
        by simp [CM.step, hget, hz, x'], rfl, ?_, by simp [instrTests, hget]⟩
      intro i
      by_cases hi : i = j
      · subst hi; simp [ruleOk, ruleNext, x']; omega
      · simp [hi, ruleOk, ruleNext, x']

/-! #### Lemma 5(a): If no test matches `w`, then `M` halts from `x0` -/

lemma halts_of_no_test (M : List CM.Instr) (x0 : CM.Cfg) (w : List (Fin 2))
    (hw0 : w.head? = some 0) (hw1 : w.getLast? = some 1)
    (hno : ∀ t ∈ buildTests M (List.replicate (M.length + 4) 0 ++ [1] ++ encCfg M.length x0 ++ [0]),
      ¬ Sat t w) :
    CM.Halts M x0 := by
  set m := M.length
  set S := List.replicate (m + 4) 0 ++ [1] ++ encCfg m x0 ++ [0]
  have hmem_I (i : ℕ) (hi : i < S.length) :
      ⟨false, true, (S.take i).map Sum.inl ++ [Sum.inl (match S[i]? with | some 0 => (1 : Fin 2) | _ => 0)]⟩ ∈
        buildTests M S := by
    simp only [buildTests, List.mem_cons, List.mem_append, testsI, List.mem_map, List.mem_range]
    right; left; left; left; exact ⟨i, hi, rfl⟩
  have hmem_II (i : ℕ) (hi : i < S.length) :
      ⟨true, false, ((S.take (i + 1)).map Sum.inl : Pattern 2)⟩ ∈ buildTests M S := by
    simp only [buildTests, List.mem_cons, List.mem_append, testsII, List.mem_map, List.mem_range]
    right; left; left; right; exact ⟨i, hi, rfl⟩
  have hmem_III (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2) :
      ⟨true, false, ([(Sum.inl 1 : Fin 2 ⊕ ℕ)] ++ List.replicate k (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 0] : Pattern 2)⟩ ∈
        buildTests M S := by
    simp only [buildTests, List.mem_cons, List.mem_append, testsIII, List.mem_map, List.mem_range]
    right; left; right
    refine ⟨k, ?_, rfl⟩
    have : k ∈ (List.range (m + 3)).drop 1 := by
      rw [List.mem_drop_iff_getElem]
      refine ⟨k - 1, by simp; omega, by simp; omega⟩
    exact this
  have hmem_IV {q : ℕ} (hq : q < m) {t : Test} (ht : t ∈ instrTests M q) : t ∈ buildTests M S := by
    simp only [buildTests, List.mem_cons, List.mem_append, testsIV, List.mem_flatMap, List.mem_range]
    right; right; exact ⟨q, hq, ht⟩
  -- Step 1: S <+: w
  have hSpref : S <+: w := by
    by_contra hnot
    by_cases hwS : w <+: S
    · have hw_ne : w ≠ [] := by intro h; rw [h] at hw0; simp at hw0
      have hpos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
      have hle : w.length ≤ S.length := hwS.length_le
      have htake : S.take w.length = w := by
        obtain ⟨r, hr⟩ := hwS
        rw [← hr, List.take_left]
      apply hno _ (hmem_II (w.length - 1) (by omega))
      refine ⟨[], [], fun _ => [], fun _ => rfl, fun _ => rfl, (fun _ _ h => by cases h), ?_⟩
      simp [subst_eq_of_no_vars, show w.length - 1 + 1 = w.length by omega, htake]
    · -- Find first mismatch index i < min w.length S.length
      have hex : ∃ i, i < min w.length S.length ∧ w[i]? ≠ S[i]? := by
        by_contra hall
        push_neg at hall
        by_cases hle : S.length ≤ w.length
        · apply hnot
          refine ⟨w.drop S.length, ?_⟩
          have : w.take S.length = S := List.ext_getElem (by simp [hle]) fun i hi _ => by
            have := hall i (by omega)
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp at hi; omega)] at this
            simpa using Option.some.inj this
          have htd := List.take_append_drop S.length w
          rwa [this] at htd
        · apply hwS
          refine ⟨S.drop w.length, ?_⟩
          have : S.take w.length = w := List.ext_getElem (by simp; omega) fun i hi _ => by
            have := hall i (by simp at hi; omega)
            rw [List.getElem?_eq_getElem (by simp at hi; omega), List.getElem?_eq_getElem (by omega)] at this
            simpa using Option.some.inj this.symm
          have htd := List.take_append_drop w.length S
          rwa [this] at htd
      let i := Nat.find hex
      have hi_spec := Nat.find_spec hex
      have hi_min := fun j (hj : j < i) => not_not.1 (fun h => Nat.find_min hex hj ⟨by omega, h⟩)
      have hpre_eq : S.take i = w.take i := List.ext_getElem (by simp; omega) fun j hj _ => by
        have := hi_min j (by simp at hj; omega)
        rw [List.getElem?_eq_getElem (by simp at hj; omega), List.getElem?_eq_getElem (by simp at hj; omega)] at this
        exact Option.some.inj (by simpa only [List.getElem_take] using this.symm)
      have hiS : i < S.length := by omega
      have hiw : i < w.length := by omega
      have hflip : w[i]'hiw = (match S[i]? with | some 0 => 1 | _ => 0) := by
        rw [List.getElem?_eq_getElem hiS]
        have hne : w[i]'hiw ≠ S[i]'hiS := by
          intro heq; apply hi_spec.2
          rw [List.getElem?_eq_getElem hiw, List.getElem?_eq_getElem hiS, heq]
        have hS_cases : S[i]'hiS = 0 ∨ S[i]'hiS = 1 :=
          (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (S[i]'hiS)
        rcases hS_cases with hS | hS
        · rw [hS]; exact fin2_ne_zero (by simpa [hS] using hne)
        · rw [hS]; exact fin2_ne_one (by simpa [hS] using hne)
      apply hno _ (hmem_I i hiS)
      refine ⟨[], w.drop (i + 1), fun _ => [], fun _ => rfl, (fun h => by cases h), (fun _ _ h => by cases h), ?_⟩
      simp only [List.nil_append, subst_append, subst_eq_of_no_vars]
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, List.append_nil, hpre_eq, ← hflip]
      rw [← List.take_succ_eq_append_getElem hiw, List.take_append_drop]
  -- Step 2: induction on Z.length
  have hw_last_ne0 : ∀ l : List (Fin 2), w = l → l.getLast? = some 1 := fun _ h => h ▸ hw1
  have split_zero_run (p : List (Fin 2)) (Z : List (Fin 2)) (heq : w = p ++ Z)
      (hZ0 : Z.head? = some 0) :
      ∃ j Z', 1 ≤ j ∧ Z = List.replicate j 0 ++ [1] ++ Z' := by
    have hjpos : 1 ≤ leadRun 0 Z := leadRun_pos_of_head hZ0
    obtain ⟨hsp, hne⟩ := leadRun_spec 0 Z
    set j := leadRun 0 Z
    have hlt : j < Z.length := by
      by_contra hge
      have hd : Z.drop j = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd, List.append_nil] at hsp
      have hlast : w.getLast? = some 0 := by
        rw [heq, hsp, List.getLast?_append_of_ne_nil _ (by simp; omega)]
        simp [List.getLast?_replicate, show j ≠ 0 by omega]
      rw [hw1] at hlast; cases hlast
    have hval : Z[j]'hlt = 1 := fin2_ne_zero (hne hlt)
    refine ⟨j, Z.drop (j + 1), hjpos, ?_⟩
    rw [List.drop_eq_getElem_cons hlt, hval] at hsp
    simpa [List.append_assoc] using hsp
  have split_one_run (p : List (Fin 2)) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2)
      (Z : List (Fin 2)) (heq : w = p ++ [1] ++ List.replicate k 0 ++ Z)
      (hZ1 : Z.head? = some 1) :
      ∃ l Z', 1 ≤ l ∧ Z = List.replicate l 1 ++ [0] ++ Z' := by
    have hlpos : 1 ≤ leadRun 1 Z := leadRun_pos_of_head hZ1
    obtain ⟨hsp, hne⟩ := leadRun_spec 1 Z
    set l := leadRun 1 Z
    have hlt : l < Z.length := by
      by_contra hge
      have hd : Z.drop l = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd, List.append_nil] at hsp
      apply hno _ (hmem_III k hk1 hk2)
      refine ⟨p, [], fun u => if u = 0 then List.replicate (l - 1) 1 else [],
        (fun h => by cases h), fun _ => rfl,
        (fun u => by dsimp only; split_ifs <;> [exact isAllOnes_replicate _; exact (fun _ h => by cases h)]), ?_⟩
      simp only [subst_append, subst_replicate_inl]
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, ↓reduceIte, List.append_assoc]
      rw [heq, hsp]
      have : (1 : Fin 2) :: List.replicate (l - 1) 1 = List.replicate l 1 := by
        rw [← List.replicate_succ]; congr 1; omega
      simp [this, List.append_assoc]
    have hval : Z[l]'hlt = 0 := fin2_ne_one (hne hlt)
    refine ⟨l, Z.drop (l + 1), hlpos, ?_⟩
    rw [List.drop_eq_getElem_cons hlt, hval] at hsp
    simpa [List.append_assoc] using hsp
  have hind : ∀ (len : ℕ) (U : List (Fin 2)) (x : CM.Cfg) (Z : List (Fin 2)),
      Z.length = len → w = U ++ [1] ++ encCfg m x ++ Z → Z.head? = some 0 → CM.Halts M x := by
    intro len
    induction len using Nat.strong_induction_on with
    | _ len ih =>
      intro U x Z hZlen hw hZ0
      by_cases hhalt : m ≤ x.q
      · rw [CM.Halts, eval_dom_iff_stepsN]
        exact ⟨0, x, rfl, (CM.step_eq_none_iff M x).2 hhalt⟩
      · have hqlt : x.q < m := Nat.lt_of_not_ge hhalt
        obtain ⟨pHat, rs, x', hstep, hpHat_eq, hrules, hsub⟩ := get_step_rule M x hqlt
        have hpHat_pos : 1 ≤ pHat := by omega
        have hpHat_le : pHat ≤ m + 1 := by omega
        obtain ⟨σOld, hσOld1, hσOld5, hσOld_part, hσOld_eq⟩ := oldBlock_match m x rs (fun j => (hrules j).1)
        have hbase_eq : subst σOld ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++ oldBlock m rs none) =
            [1] ++ encCfg m x := by
          have : min x.q m = x.q := Nat.min_eq_left (by omega)
          simpa [this] using hσOld_eq
        -- Parse pHat zeros
        obtain ⟨j0, Z1, hj0pos, hZeq1⟩ := split_zero_run (U ++ [1] ++ encCfg m x) Z
          (by simpa [List.append_assoc] using hw) hZ0
        have hj0_eq : j0 = pHat := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : ⟨true, true,
                ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++ oldBlock m rs none) ++
                  List.replicate j0 (Sum.inl 0) ++ [Sum.inl 1]⟩ ∈ transTests m x.q pHat rs := by
              simp only [transTests, List.mem_append, List.mem_map, List.mem_range]
              left; left; left
              refine ⟨j0, ?_, rfl⟩
              rw [List.mem_drop_iff_getElem]; exact ⟨j0 - 1, by simp; omega, by simp; omega⟩
            apply hno _ (hmem_IV hqlt (hsub hmem))
            refine ⟨U, Z1, σOld, (fun h => by cases h), (fun h => by cases h), hσOld1, ?_⟩
            have hb' : [1] ++ List.replicate (x.q + 1) 0 ++ subst σOld (oldBlock m rs none) = [1] ++ encCfg m x := by
              rw [subst_append, subst_append, subst_replicate_inl] at hbase_eq
              simpa [subst] using hbase_eq
            rw [subst_append, subst_append, subst_append, subst_append, subst_replicate_inl, subst_replicate_inl]
            rw [show subst σOld [Sum.inl 1] = [1] from rfl]
            rw [hb', hw, hZeq1]; simp [List.append_assoc]
          · have hmem : ⟨true, true,
                ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++ oldBlock m rs none) ++
                  List.replicate (pHat + 1) (Sum.inl 0)⟩ ∈ transTests m x.q pHat rs := by
              simp [transTests]
            apply hno _ (hmem_IV hqlt (hsub hmem))
            refine ⟨U, List.replicate (j0 - (pHat + 1)) 0 ++ [1] ++ Z1, σOld,
              (fun h => by cases h), (fun h => by cases h), hσOld1, ?_⟩
            have hb' : [1] ++ List.replicate (x.q + 1) 0 ++ subst σOld (oldBlock m rs none) = [1] ++ encCfg m x := by
              rw [subst_append, subst_append, subst_replicate_inl] at hbase_eq
              simpa [subst] using hbase_eq
            rw [subst_append, subst_append, subst_append, subst_replicate_inl, subst_replicate_inl]
            rw [show subst σOld [Sum.inl 1] = [1] from rfl]
            rw [hb', hw, hZeq1]
            have : List.replicate j0 (0 : Fin 2) = List.replicate (pHat + 1) 0 ++ List.replicate (j0 - (pHat + 1)) 0 := by
              rw [← List.replicate_add]; congr 1; omega
            rw [this]; simp only [List.append_assoc]
        subst j0
        -- Helper to verify counter j's run of ones equals x'.c j + 1
        have check_cnt (j : CM.Cnt) (l : ℕ) (hl : 1 ≤ l) (rest : List (Fin 2))
            (hZpref : List.replicate pHat 0 ++
              (List.range j.val).flatMap (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
              List.replicate l 1 ++ [0] ++ rest = Z) :
            l = x'.c j + 1 := by
          by_contra hne
          have hne' : l ≠ ruleNext (rs j) (x.c j + 1) := by rw [← (hrules j).2]; exact hne
          obtain ⟨pr, hpr, σE, hσE1, hσE_old, hσE_new⟩ :=
            errPairs_complete (rs j) (x.c j + 1) l (hrules j).1 hl hne'
          obtain ⟨σN, hσN1, hσN_eq⟩ := newPref_match m pHat j.val (by omega) x'.c
          let σ : ℕ → List (Fin 2) := fun u =>
            if u < 5 then σOld u else if u < 9 then σN u else σE u
          have hσ1 : ∀ u, isAllOnes (σ u) := fun u => by
            dsimp only [σ]; split_ifs <;> [exact hσOld1 u; exact hσN1 u; exact hσE1 u]
          have hσ_old : subst σ (oldBlock m rs (some (j, pr.1))) =
              subst σOld (oldBlock m rs none) := by
            have hpart (i : CM.Cnt) :
                subst σ (if i = j then pr.1 else oldPat i.val (rs i)) =
                subst σOld (oldPat i.val (rs i)) := by
              by_cases hij : i = j
              · subst hij; simp only [↓reduceIte]
                have h1 : subst σ pr.1 = subst σE pr.1 := subst_congr fun u hu => by
                  rcases (errPairs_vars (rs i) pr hpr).1 u hu with rfl | rfl <;> simp [σ]
                have h2 : subst σOld (oldPat i.val (rs i)) = List.replicate (x.c i + 1) 1 := hσOld_part i
                rw [h1, hσE_old, h2]
              · simp only [hij, ↓reduceIte]
                exact subst_congr fun u hu => by
                  have hi5 : i.val < 5 := i.isLt
                  have hu5 : u < 5 := by
                    cases hr : rs i <;> rw [hr] at hu <;>
                      simp [oldPat] at hu
                    · subst hu; exact hi5
                    · subst hu; exact hi5
                    · subst hu; exact hi5
                  simp [σ, hu5]
            simp only [oldBlock, subst_append, subst_replicate_inl, hpart]
          have hσ_new : subst σ (newPref m pHat j.val) = subst σN (newPref m pHat j.val) :=
            subst_congr fun u hu => by
              have := newPref_vars m pHat j.val u (by omega) hu
              simp [σ, show ¬ u < 5 by omega, show u < 9 by omega]
          have hσ_pr2 : subst σ pr.2 = subst σE pr.2 :=
            subst_congr fun u hu => by
              rcases (errPairs_vars (rs j) pr hpr).2 u hu with rfl | rfl <;> simp [σ]
          obtain ⟨rem, hrem⟩ := hσE_new
          have hmem : ⟨true, true,
              [Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++
                oldBlock m rs (some (j, pr.1)) ++ newPref m pHat j.val ++ pr.2⟩ ∈
              transTests m x.q pHat rs := by
            simp only [transTests, List.mem_append, List.mem_map, List.mem_flatMap]
            right; exact ⟨j, by fin_cases j <;> simp, pr, hpr, rfl⟩
          apply hno _ (hmem_IV hqlt (hsub hmem))
          refine ⟨U, rem ++ rest, σ, (fun h => by cases h), (fun h => by cases h), hσ1, ?_⟩
          have hbody_eq : subst σ ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++
              oldBlock m rs (some (j, pr.1)) ++ newPref m pHat j.val ++ pr.2) =
              subst σOld ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++ oldBlock m rs none) ++
              subst σN (newPref m pHat j.val) ++ subst σE pr.2 := by
            simp only [subst_append, subst_replicate_inl, hσ_old, hσ_new, hσ_pr2, List.append_assoc]
            rfl
          rw [hbody_eq, hbase_eq, hσN_eq, hw, ← hZpref]
          have hrem' : subst σE pr.2 ++ rem = List.replicate l 1 ++ [0] := hrem
          calc U ++ ([1] ++ encCfg m x ++
                (List.replicate pHat 0 ++ (List.range j.val).flatMap
                  (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0)) ++
                subst σE pr.2) ++ (rem ++ rest)
              = U ++ [1] ++ encCfg m x ++
                (List.replicate pHat 0 ++ (List.range j.val).flatMap
                  (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
                  (subst σE pr.2 ++ rem) ++ rest) := by simp [List.append_assoc]
            _ = _ := by rw [hrem']; simp [List.append_assoc]
        -- Helper to verify separator s ∈ {0,1,2,3} has length m + 2
        have check_sep (s : ℕ) (hs : s < 4) (js : ℕ) (hjs : 1 ≤ js) (rest : List (Fin 2))
            (hZpref : List.replicate pHat 0 ++
              (List.range s).flatMap (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
              List.replicate (x'.c ⟨s, by omega⟩ + 1) 1 ++ List.replicate js 0 ++ [1] ++ rest = Z) :
            js = m + 2 := by
          by_contra hne
          let σN : ℕ → List (Fin 2) := fun u =>
            if h : 5 ≤ u ∧ u < 5 + (s + 1) then List.replicate (x'.c ⟨u - 5, by omega⟩) 1 else []
          let σ : ℕ → List (Fin 2) := fun u => if u < 5 then σOld u else σN u
          have hσ1 : ∀ u, isAllOnes (σ u) := fun u => by
            dsimp only [σ, σN]; split_ifs <;> [exact hσOld1 u; exact isAllOnes_replicate _; exact fun _ h => by cases h]
          have hbase' : subst σ ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++ oldBlock m rs none) =
              [1] ++ encCfg m x := by
            rw [subst_congr (σ₂ := σOld) fun u hu => by
              simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hu
              rcases hu with (h | h) | h
              · cases h
              · cases h.2
              · simp [σ, oldBlock_vars_lt5 m rs u h]]
            exact hbase_eq
          let pref : Pattern 2 :=
            ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++ oldBlock m rs none) ++
              List.replicate pHat (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 5] ++
              (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])
          have hpref_eq : subst σ pref =
              [1] ++ encCfg m x ++ List.replicate pHat 0 ++
              (List.range s).flatMap (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
              List.replicate (x'.c ⟨s, by omega⟩ + 1) 1 := by
            have aux (k : ℕ) (hk : k ≤ s) :
                subst σ ([Sum.inl 1, Sum.inr 5] ++
                  (List.range k).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])) =
                (List.range k).flatMap (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
                List.replicate (x'.c ⟨k, by omega⟩ + 1) 1 := by
              induction k with
              | zero =>
                simp [subst, σ, σN, ← List.replicate_succ]
              | succ k ihk =>
                rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, ← List.append_assoc, subst_append, ihk (by omega),
                  subst_append, subst_replicate_inl]
                have h6 : subst σ [Sum.inl 1, Sum.inr (6 + k)] = List.replicate (x'.c ⟨k + 1, by omega⟩ + 1) 1 := by
                  simp [subst, σ, σN, show ¬ (6 + k < 5) by omega, show 5 ≤ 6 + k by omega,
                    show 6 + k < 5 + (s + 1) by omega, show 6 + k - 5 = k + 1 by omega, ← List.replicate_succ]
                rw [h6]
                have hmink : min k 4 = k := by omega
                simp [List.range_succ, hmink, List.append_assoc]
            have := aux s le_rfl
            have hgoal : subst σ pref =
                subst σ ([Sum.inl 1] ++ List.replicate (x.q + 1) (Sum.inl 0) ++ oldBlock m rs none) ++
                subst σ (List.replicate pHat (Sum.inl 0)) ++
                subst σ ([Sum.inl 1, Sum.inr 5] ++
                  (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])) := by
              simp only [pref, subst_append, List.append_assoc]
            rw [hgoal, hbase', subst_replicate_inl, this]
            simp only [List.append_assoc]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : ⟨true, true, pref ++ List.replicate js (Sum.inl 0) ++ [Sum.inl 1]⟩ ∈
                transTests m x.q pHat rs := by
              simp only [transTests, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
              left; right; refine ⟨s, hs, Or.inl ⟨js, ?_, rfl⟩⟩
              rw [List.mem_drop_iff_getElem]; exact ⟨js - 1, by simp; omega, by simp; omega⟩
            apply hno _ (hmem_IV hqlt (hsub hmem))
            refine ⟨U, rest, σ, (fun h => by cases h), (fun h => by cases h), hσ1, ?_⟩
            simp only [subst_append, subst_replicate_inl, hpref_eq]
            rw [hw, ← hZpref]; simp [subst, List.append_assoc]
          · have hmem : ⟨true, true, pref ++ List.replicate (m + 3) (Sum.inl 0)⟩ ∈
                transTests m x.q pHat rs := by
              simp only [transTests, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton]
              left; right; refine ⟨s, hs, Or.inr rfl⟩
            apply hno _ (hmem_IV hqlt (hsub hmem))
            refine ⟨U, List.replicate (js - (m + 3)) 0 ++ [1] ++ rest, σ,
              (fun h => by cases h), (fun h => by cases h), hσ1, ?_⟩
            simp only [subst_append, subst_replicate_inl, hpref_eq]
            rw [hw, ← hZpref]
            have : List.replicate js (0 : Fin 2) = List.replicate (m + 3) 0 ++ List.replicate (js - (m + 3)) 0 := by
              rw [← List.replicate_add]; congr 1; omega
            rw [this]; simp only [List.append_assoc]
        -- Unroll all 5 counters and 4 separators!
        have henc_last : (encCfg m x).getLast (by unfold encCfg; simp) = 1 := by
          unfold encCfg; simp [List.append_assoc]
        have henc_split : encCfg m x = (encCfg m x).dropLast ++ [1] := by
          rw [← henc_last]; exact (List.dropLast_append_getLast _).symm
        obtain ⟨l0, Z2, hl0pos, hZ1eq⟩ := split_one_run (U ++ [1] ++ (encCfg m x).dropLast) pHat hpHat_pos (by omega) ([1] ++ Z1)
          (by
            rw [hw, hZeq1]
            conv_lhs => rw [henc_split]
            simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]) rfl
        have hl0 : l0 = x'.c 0 + 1 := check_cnt 0 l0 hl0pos Z2 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq ⊢; rw [hZ1eq]; simp)
        subst l0
        obtain ⟨j1, Z3, hj1pos, hZ2eq⟩ := split_zero_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0 + 1) 1) ([0] ++ Z2)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq ⊢; rw [hZ1eq]) rfl
        have hj1 : j1 = m + 2 := check_sep 0 (by omega) j1 hj1pos Z3 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq ⊢; rw [hZ1eq, hZ2eq]; simp)
        subst j1
        obtain ⟨l1, Z4, hl1pos, hZ3eq⟩ := split_one_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0) 1) (m + 2) (by omega) le_rfl ([1] ++ Z3)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq ⊢; rw [hZ1eq, hZ2eq, List.replicate_succ' (n := x'.c 0)]; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]) rfl
        have hl1 : l1 = x'.c 1 + 1 := check_cnt 1 l1 hl1pos Z4 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq]; simp [List.range_succ, List.append_assoc])
        subst l1
        obtain ⟨j2, Z5, hj2pos, hZ4eq⟩ := split_zero_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 1 + 1) 1) ([0] ++ Z4)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq]) rfl
        have hj2 : j2 = m + 2 := check_sep 1 (by omega) j2 hj2pos Z5 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq]; simp [List.range_succ, List.append_assoc])
        subst j2
        obtain ⟨l2, Z6, hl2pos, hZ5eq⟩ := split_one_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 1) 1) (m + 2) (by omega) le_rfl ([1] ++ Z5)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, List.replicate_succ' (n := x'.c 1)]; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]) rfl
        have hl2 : l2 = x'.c 2 + 1 := check_cnt 2 l2 hl2pos Z6 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq]; simp [List.range_succ, List.append_assoc])
        subst l2
        obtain ⟨j3, Z7, hj3pos, hZ6eq⟩ := split_zero_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 1 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 2 + 1) 1) ([0] ++ Z6)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq]) rfl
        have hj3 : j3 = m + 2 := check_sep 2 (by omega) j3 hj3pos Z7 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq]; simp [List.range_succ, List.append_assoc])
        subst j3
        obtain ⟨l3, Z8, hl3pos, hZ7eq⟩ := split_one_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 1 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 2) 1) (m + 2) (by omega) le_rfl ([1] ++ Z7)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq, List.replicate_succ' (n := x'.c 2)]; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]) rfl
        have hl3 : l3 = x'.c 3 + 1 := check_cnt 3 l3 hl3pos Z8 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq hZ7eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq, hZ7eq]; simp [List.range_succ, List.append_assoc])
        subst l3
        obtain ⟨j4, Z9, hj4pos, hZ8eq⟩ := split_zero_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 1 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 2 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 3 + 1) 1) ([0] ++ Z8)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq hZ7eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq, hZ7eq]) rfl
        have hj4 : j4 = m + 2 := check_sep 3 (by omega) j4 hj4pos Z9 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq hZ7eq hZ8eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq, hZ7eq, hZ8eq]; simp [List.range_succ, List.append_assoc])
        subst j4
        obtain ⟨l4, Z10, hl4pos, hZ9eq⟩ := split_one_run
          (U ++ [1] ++ encCfg m x ++ List.replicate pHat 0 ++ List.replicate (x'.c 0 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 1 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 2 + 1) 1 ++
            List.replicate (m + 2) 0 ++ List.replicate (x'.c 3) 1) (m + 2) (by omega) le_rfl ([1] ++ Z9)
          (by rw [hw, hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq hZ7eq hZ8eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq, hZ7eq, hZ8eq, List.replicate_succ' (n := x'.c 3)]; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]) rfl
        have hl4 : l4 = x'.c 4 + 1 := check_cnt 4 l4 hl4pos Z10 (by
          rw [hZeq1]; simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq hZ7eq hZ8eq hZ9eq ⊢; rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq, hZ7eq, hZ8eq, hZ9eq]; simp [List.range_succ, List.append_assoc])
        subst l4
        -- Z = encCfg m x' ++ ([0] ++ Z10)
        have hZ_fin : Z = encCfg m x' ++ ([0] ++ Z10) := by
          rw [hZeq1]
          simp only [List.append_assoc] at hZ1eq hZ2eq hZ3eq hZ4eq hZ5eq hZ6eq hZ7eq hZ8eq hZ9eq ⊢
          rw [hZ1eq, hZ2eq, hZ3eq, hZ4eq, hZ5eq, hZ6eq, hZ7eq, hZ8eq, hZ9eq]
          simp [encCfg, hpHat_eq, m, List.append_assoc]
        have hlen_lt : ([0] ++ Z10).length < len := by
          have := congrArg List.length hZ_fin; simp [encCfg, hZlen] at this ⊢; omega
        have henc_last : (encCfg m x).getLast (by unfold encCfg; simp) = 1 := by
          unfold encCfg; simp [List.append_assoc]
        have henc_split : encCfg m x = (encCfg m x).dropLast ++ [1] := by
          rw [← henc_last]; exact (List.dropLast_append_getLast _).symm
        have hw' : w = (U ++ [1] ++ (encCfg m x).dropLast) ++ [1] ++ encCfg m x' ++ ([0] ++ Z10) := by
          rw [hw, hZ_fin, henc_split]; simp [List.append_assoc]
        have hhalts' : CM.Halts M x' := ih ([0] ++ Z10).length hlen_lt _ x' ([0] ++ Z10) rfl hw' rfl
        rw [CM.Halts, eval_dom_iff_stepsN] at hhalts' ⊢
        obtain ⟨n, y, hn, hy⟩ := hhalts'
        exact ⟨n + 1, y, StepsN.head hstep hn, hy⟩
  obtain ⟨Z0, hZ0eq⟩ := hSpref
  have hS_split : S = (List.replicate (m + 4) 0 ++ [1]) ++ encCfg m x0 ++ [0] := by
    simp [S, List.append_assoc]
  rw [hS_split] at hZ0eq
  exact hind ([0] ++ Z0).length (List.replicate (m + 4) 0) x0 ([0] ++ Z0) rfl
    (by rw [← hZ0eq]; simp [List.append_assoc]) rfl

end EpLem5


/-! ### Part 9: Lemma 5(b), Proposition 7, Proposition 6, Primrec, and OMA.disproof -/

namespace EpFin

open OMA.S_erasing_pattern_language_equivalence Graham SwitchRows EpTests EpMain EpProof EpLem5

/-! #### Lemma 5(b): Halting history satisfies no test -/

lemma S_prefix_histWord {M : List CM.Instr} {cs : List CM.Cfg} {x0 : CM.Cfg}
    (hh : cs.head? = some x0) :
    List.replicate (M.length + 4) 0 ++ [1] ++ encCfg M.length x0 ++ [0] <+: histWord M cs := by
  cases cs with
  | nil => simp at hh
  | cons x rest =>
    simp at hh; subst hh
    unfold histWord
    cases rest with
    | nil =>
      refine ⟨List.replicate (M.length + 2) 0 ++ [1, 1], ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
      have : List.replicate (M.length + 3) (0 : Fin 2) = [0] ++ List.replicate (M.length + 2) 0 := by
        rw [List.replicate_succ]; rfl
      rw [this]; simp [List.append_assoc]
    | cons y ys =>
      have hy0 : ∃ yt, encCfg M.length y = 0 :: yt := by
        unfold encCfg
        refine ⟨List.replicate (min y.q M.length) 0 ++
          List.replicate (y.c 0 + 1) 1 ++ List.replicate (M.length + 2) 0 ++
          List.replicate (y.c 1 + 1) 1 ++ List.replicate (M.length + 2) 0 ++
          List.replicate (y.c 2 + 1) 1 ++ List.replicate (M.length + 2) 0 ++
          List.replicate (y.c 3 + 1) 1 ++ List.replicate (M.length + 2) 0 ++
          List.replicate (y.c 4 + 1) 1, ?_⟩
        rw [List.replicate_succ]; simp [List.append_assoc]
      obtain ⟨yt, hyt⟩ := hy0
      refine ⟨yt ++ ys.flatMap (encCfg M.length) ++ List.replicate (M.length + 3) 0 ++ [1, 1], ?_⟩
      simp only [List.flatMap_cons, hyt, List.append_assoc]; rfl

lemma not_marker_in_encCfg_body {m q : ℕ} (hq : q < m) (x : CM.Cfg)
    (p rest : List (Fin 2))
    (h : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest = encCfg m x) :
    False := by
  -- Every 1 0^k 1 inside encCfg m x has k = m + 2 > q + 1!
  have h1 := congrArg (fun l : List (Fin 2) => l) h
  unfold encCfg at h1
  set r0 := List.replicate (min x.q m + 1) (0 : Fin 2)
  set o0 := List.replicate (x.c 0 + 1) (1 : Fin 2)
  set o1 := List.replicate (x.c 1 + 1) (1 : Fin 2)
  set o2 := List.replicate (x.c 2 + 1) (1 : Fin 2)
  set o3 := List.replicate (x.c 3 + 1) (1 : Fin 2)
  set o4 := List.replicate (x.c 4 + 1) (1 : Fin 2)
  set sep := List.replicate (m + 2) (0 : Fin 2)
  have hchk (a b : List (Fin 2)) (hc : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
      a ++ sep ++ b) (hpa : p.length + 1 = a.length) : False := by
    have hd := congrArg (List.drop a.length) hc
    have hLdrop : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest).drop a.length =
        List.replicate (q + 1) 0 ++ [1] ++ rest := by
      rw [show p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
        (p ++ [1]) ++ (List.replicate (q + 1) 0 ++ [1] ++ rest) by simp [List.append_assoc],
        show a.length = (p ++ [1]).length by simp [hpa], List.drop_left]
    have hRdrop : (a ++ sep ++ b).drop a.length = sep ++ b := by
      rw [List.append_assoc, List.drop_left]
    rw [hLdrop, hRdrop] at hd
    have hidx := congrArg (fun l : List (Fin 2) => l[q + 1]?) hd
    rw [List.append_assoc, List.getElem?_append_right (by simp)] at hidx
    rw [List.getElem?_append_left (show q + 1 < sep.length by simp [sep]; omega)] at hidx
    have hL1 : ([1] ++ rest)[q + 1 - (List.replicate (q + 1) (0 : Fin 2)).length]? = some (1 : Fin 2) := by simp
    have hR0 : sep[q + 1]? = some (0 : Fin 2) := by simp [sep, List.getElem?_replicate, show q + 1 < m + 2 by omega]
    rw [hL1, hR0] at hidx; cases hidx
  have hno_in_ones (u : List (Fin 2)) (v : List (Fin 2)) (k : ℕ) (hp_lo : u.length ≤ p.length)
      (hp_hi : p.length + 1 < u.length + (k + 1))
      (hc : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest = u ++ List.replicate (k + 1) 1 ++ v) :
      False := by
    have hidx := congrArg (fun l : List (Fin 2) => l[p.length + 1]?) hc
    have hL : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest)[p.length + 1]? = some 0 := by
      rw [show p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
        (p ++ [1]) ++ (List.replicate (q + 1) 0 ++ [1] ++ rest) by simp [List.append_assoc],
        List.getElem?_append_right (by simp)]
      rw [List.length_append, List.length_singleton, Nat.sub_self, List.append_assoc,
        List.getElem?_append_left (by simp)]
      simp only [List.getElem?_replicate, Nat.zero_lt_succ, ↓reduceIte]
    have hR : (u ++ List.replicate (k + 1) 1 ++ v)[p.length + 1]? = some 1 := by
      rw [List.append_assoc, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show p.length + 1 - u.length < k + 1 by omega]
    rw [hL, hR] at hidx; cases hidx
  have hno_in_zeros (u v : List (Fin 2)) (k : ℕ) (hp_lo : u.length ≤ p.length)
      (hp_hi : p.length < u.length + k)
      (hc : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest = u ++ List.replicate k 0 ++ v) :
      False := by
    have hidx := congrArg (fun l : List (Fin 2) => l[p.length]?) hc
    have hL : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest)[p.length]? = some 1 := by
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl]; simp
    have hR : (u ++ List.replicate k 0 ++ v)[p.length]? = some 0 := by
      rw [List.append_assoc, List.getElem?_append_right hp_lo,
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show p.length - u.length < k by omega]
    rw [hL, hR] at hidx; cases hidx
  have hcase_sep (u v : List (Fin 2)) (ku : ℕ)
      (hc : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest = u ++ List.replicate (ku + 1) 1 ++ sep ++ v)
      (hlo : u.length ≤ p.length) (hhi : p.length < u.length + (ku + 1)) : False := by
    by_cases heq : p.length + 1 = u.length + (ku + 1)
    · exact hchk (u ++ List.replicate (ku + 1) 1) v (by simpa [List.append_assoc] using hc) (by simp; omega)
    · exact hno_in_ones u (sep ++ v) ku hlo (by omega) (by simpa [List.append_assoc] using hc)
  have h1' : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
      r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep ++ o4 := by
    simpa [r0, o0, o1, o2, o3, o4, sep, List.append_assoc] using h1
  have hlen_p : p.length < (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep ++ o4).length := by
    have := congrArg List.length h1'
    simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  have hr0l : r0.length = min x.q m + 1 := by simp [r0]
  have ho0l : o0.length = x.c 0 + 1 := by simp [o0]
  have ho1l : o1.length = x.c 1 + 1 := by simp [o1]
  have ho2l : o2.length = x.c 2 + 1 := by simp [o2]
  have ho3l : o3.length = x.c 3 + 1 := by simp [o3]
  have ho4l : o4.length = x.c 4 + 1 := by simp [o4]
  have hsepl : sep.length = m + 2 := by simp [sep]
  by_cases c0 : p.length < r0.length
  · exact hno_in_zeros [] (o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep ++ o4) (min x.q m + 1)
      (Nat.zero_le _) (by omega) (by simpa [r0, List.append_assoc] using h1')
  · by_cases c1 : p.length < (r0 ++ o0).length
    · simp only [List.length_append] at c1
      exact hcase_sep r0 (o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep ++ o4) (x.c 0)
        (by simpa [o0, List.append_assoc] using h1') (by omega) (by omega)
    · by_cases c2 : p.length < (r0 ++ o0 ++ sep).length
      · simp only [List.length_append] at c1 c2
        exact hno_in_zeros (r0 ++ o0) (o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep ++ o4) (m + 2)
          (by simp; omega) (by simp; omega) (by simpa [sep, List.append_assoc] using h1')
      · by_cases c3 : p.length < (r0 ++ o0 ++ sep ++ o1).length
        · simp only [List.length_append] at c2 c3
          exact hcase_sep (r0 ++ o0 ++ sep) (o2 ++ sep ++ o3 ++ sep ++ o4) (x.c 1)
            (by simpa [o1, List.append_assoc] using h1') (by simp; omega) (by simp; omega)
        · by_cases c4 : p.length < (r0 ++ o0 ++ sep ++ o1 ++ sep).length
          · simp only [List.length_append] at c3 c4
            exact hno_in_zeros (r0 ++ o0 ++ sep ++ o1) (o2 ++ sep ++ o3 ++ sep ++ o4) (m + 2)
              (by simp; omega) (by simp; omega) (by simpa [sep, List.append_assoc] using h1')
          · by_cases c5 : p.length < (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2).length
            · simp only [List.length_append] at c4 c5
              exact hcase_sep (r0 ++ o0 ++ sep ++ o1 ++ sep) (o3 ++ sep ++ o4) (x.c 2)
                (by simpa [o2, List.append_assoc] using h1') (by simp; omega) (by simp; omega)
            · by_cases c6 : p.length < (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep).length
              · simp only [List.length_append] at c5 c6
                exact hno_in_zeros (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2) (o3 ++ sep ++ o4) (m + 2)
                  (by simp; omega) (by simp; omega) (by simpa [sep, List.append_assoc] using h1')
              · by_cases c7 : p.length < (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3).length
                · simp only [List.length_append] at c6 c7
                  exact hcase_sep (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep) o4 (x.c 3)
                    (by simpa [o3, List.append_assoc] using h1') (by simp; omega) (by simp; omega)
                · by_cases c8 : p.length < (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep).length
                  · simp only [List.length_append] at c7 c8
                    exact hno_in_zeros (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3) o4 (m + 2)
                      (by simp; omega) (by simp; omega) (by simpa [sep, List.append_assoc] using h1')
                  · -- p lies inside o4 = 1^{x.c 4 + 1}, so p.length + 1 < len (since ending 1 of marker would be past o4, impossible: q+1 zeros hit last char of o4 which is 1!)
                    simp only [List.length_append] at c8 hlen_p
                    have hpos4 : p.length + 1 < (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep).length + (x.c 4 + 1) := by
                      have := congrArg List.length h1'
                      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
                    exact hno_in_ones (r0 ++ o0 ++ sep ++ o1 ++ sep ++ o2 ++ sep ++ o3 ++ sep) [] (x.c 4)
                      (by simp; omega) hpos4 (by simpa [o4, List.append_assoc] using h1')

lemma find_marker_in_histWord {M : List CM.Instr} {cs : List CM.Cfg} {q : ℕ} (hq : q < M.length)
    {p rest : List (Fin 2)}
    (h : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest = histWord M cs) :
    ∃ (idx : ℕ) (hi : idx < cs.length), (cs[idx]'hi).q = q ∧
      List.replicate (q + 1) 0 ++ [1] ++ rest =
        encCfg M.length (cs[idx]'hi) ++ (cs.drop (idx + 1)).flatMap (encCfg M.length) ++
          List.replicate (M.length + 3) 0 ++ [1, 1] := by
  set m := M.length
  unfold histWord at h
  have h1 : ∀ (prev : List (Fin 2)) (xs : List CM.Cfg),
      p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
      prev ++ [1] ++ xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1] →
      prev.length ≤ p.length →
      ∃ (idx : ℕ) (hi : idx < xs.length), (xs[idx]'hi).q = q ∧
        List.replicate (q + 1) 0 ++ [1] ++ rest =
          encCfg m (xs[idx]'hi) ++ (xs.drop (idx + 1)).flatMap (encCfg m) ++
            List.replicate (m + 3) 0 ++ [1, 1] := by
    intro prev xs
    induction xs generalizing prev with
    | nil =>
      intro heq hle
      exfalso
      simp only [List.flatMap_nil, List.append_nil] at heq
      have hlen := congrArg List.length heq; simp at hlen
      by_cases hp0 : p.length = prev.length
      · have hd := congrArg (List.drop (prev.length + 1)) heq
        have hL : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest).drop (prev.length + 1) =
            List.replicate (q + 1) 0 ++ [1] ++ rest := by
          rw [show p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
            (p ++ [1]) ++ (List.replicate (q + 1) 0 ++ [1] ++ rest) by simp [List.append_assoc],
            show prev.length + 1 = (p ++ [1]).length by simp [hp0], List.drop_left]
        have hR : (prev ++ [1] ++ List.replicate (m + 3) 0 ++ [1, 1]).drop (prev.length + 1) =
            List.replicate (m + 3) 0 ++ [1, 1] := by
          rw [show prev ++ [1] ++ List.replicate (m + 3) 0 ++ [1, 1] =
            (prev ++ [1]) ++ (List.replicate (m + 3) 0 ++ [1, 1]) by simp [List.append_assoc],
            show prev.length + 1 = (prev ++ [1]).length by simp, List.drop_left]
        rw [hL, hR] at hd
        have hidx := congrArg (fun l : List (Fin 2) => l[q + 1]?) hd
        have hL0 : (List.replicate (q + 1) (0 : Fin 2) ++ [1] ++ rest)[q + 1]? = some 1 := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
        have hR0 : (List.replicate (m + 3) (0 : Fin 2) ++ [1, 1])[q + 1]? = some 0 := by
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp [show q + 1 < m + 3 by omega]
        rw [hL0, hR0] at hidx; cases hidx
      · by_cases hlt : p.length < prev.length + 1 + (m + 3)
        · have hidx := congrArg (fun l : List (Fin 2) => l[p.length]?) heq
          have hL : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest)[p.length]? = some 1 := by
            rw [List.append_assoc, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl]; simp
          have hR : (prev ++ [1] ++ List.replicate (m + 3) 0 ++ [1, 1])[p.length]? = some 0 := by
            rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
            simp only [List.singleton_append]
            rw [show p.length - prev.length = (p.length - prev.length - 1) + 1 by omega,
              List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
            rw [List.getElem?_replicate]
            simp [show p.length - prev.length - 1 < m + 3 by omega]
          rw [hL, hR] at hidx; cases hidx
        · have := congrArg List.length heq; simp at this; omega
    | cons x xs ih =>
      intro heq hle
      simp only [List.flatMap_cons] at heq
      by_cases hp0 : p.length = prev.length
      · have hd := congrArg (List.drop (prev.length + 1)) heq
        have hL : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest).drop (prev.length + 1) =
            List.replicate (q + 1) 0 ++ [1] ++ rest := by
          rw [show p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
            (p ++ [1]) ++ (List.replicate (q + 1) 0 ++ [1] ++ rest) by simp [List.append_assoc],
            show prev.length + 1 = (p ++ [1]).length by simp [hp0], List.drop_left]
        have hR : (prev ++ [1] ++ (encCfg m x ++ xs.flatMap (encCfg m)) ++ List.replicate (m + 3) 0 ++ [1, 1]).drop (prev.length + 1) =
            encCfg m x ++ xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1] := by
          rw [show prev ++ [1] ++ (encCfg m x ++ xs.flatMap (encCfg m)) ++ List.replicate (m + 3) 0 ++ [1, 1] =
            (prev ++ [1]) ++ (encCfg m x ++ xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]) by simp [List.append_assoc],
            show prev.length + 1 = (prev ++ [1]).length by simp, List.drop_left]
        rw [hL, hR] at hd
        have hlead := congrArg (leadRun 0) hd
        have hL0 : leadRun 0 (List.replicate (q + 1) 0 ++ [1] ++ rest) = q + 1 := by
          simpa [List.append_assoc] using leadRun_replicate_append 0 1 (by decide) (q + 1) rest
        have hR0 : leadRun 0 (encCfg m x ++ xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]) =
            min x.q m + 1 := by
          unfold encCfg
          have hrep : (List.replicate (x.c 0 + 1) (1 : Fin 2)) = 1 :: List.replicate (x.c 0) 1 :=
            List.replicate_succ
          rw [hrep]; simpa [List.append_assoc] using leadRun_replicate_append 0 1 (by decide) (min x.q m + 1) _
        rw [hL0, hR0] at hlead
        have hxq : x.q = q := by omega
        exact ⟨0, Nat.zero_lt_succ _, hxq, by simpa using hd⟩
      · have hgt : prev.length + 1 ≤ p.length := by omega
        have henc_last : (encCfg m x).getLast (by unfold encCfg; simp) = 1 := by
          unfold encCfg; simp [List.append_assoc]
        have henc_split : encCfg m x = (encCfg m x).dropLast ++ [1] := by
          rw [← henc_last]; exact (List.dropLast_append_getLast _).symm
        by_cases hin : p.length < prev.length + (encCfg m x).length
        · exfalso
          -- Marker lies strictly inside encCfg m x!
          have hd := congrArg (List.drop (prev.length + 1)) heq
          have hp_drop : p.length - (prev.length + 1) < (encCfg m x).length - 1 := by omega
          -- Since encCfg m x ends in 1 and rest starts after [1] (or next is 0), q+1 zeros + [1] fits inside encCfg m x!
          have hsub : (p.drop (prev.length + 1)) ++ [1] ++ List.replicate (q + 1) 0 ++ [1] <+:
              encCfg m x := by
            have hL : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest).drop (prev.length + 1) =
                p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest := by
              rw [show p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
                p ++ ([1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest) by simp [List.append_assoc],
                List.drop_append_of_le_length hgt]; simp [List.append_assoc]
            have hR : (prev ++ [1] ++ (encCfg m x ++ xs.flatMap (encCfg m)) ++ List.replicate (m + 3) 0 ++ [1, 1]).drop (prev.length + 1) =
                encCfg m x ++ (xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]) := by
              rw [show prev ++ [1] ++ (encCfg m x ++ xs.flatMap (encCfg m)) ++ List.replicate (m + 3) 0 ++ [1, 1] =
                (prev ++ [1]) ++ (encCfg m x ++ (xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1])) by simp [List.append_assoc],
                show prev.length + 1 = (prev ++ [1]).length by simp, List.drop_left]
            rw [hL, hR] at hd
            have hnext0 : (xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]).head? = some 0 := by
              cases xs with
              | nil => simp [List.append_assoc, List.replicate_succ]
              | cons y ys =>
                simp only [List.flatMap_cons, encCfg, List.append_assoc]
                rw [List.replicate_succ]; simp
            have hlen_le : (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1]).length ≤
                (encCfg m x).length := by
              by_contra hbig
              have hlt' : (encCfg m x).length < (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1]).length :=
                Nat.lt_of_not_ge hbig
              have hlen_d : (p.drop (prev.length + 1)).length = p.length - (prev.length + 1) := List.length_drop
              have henc_pos : 1 ≤ (encCfg m x).length := by unfold encCfg; simp; omega
              have hlast_idx : (encCfg m x).length - 1 < (encCfg m x).length := by omega
              have hR1 : (encCfg m x ++ (xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]))[(encCfg m x).length - 1]? = some 1 := by
                rw [List.getElem?_append_left hlast_idx, List.getElem?_eq_getElem hlast_idx,
                  ← List.getLast_eq_getElem (by unfold encCfg; simp), henc_last]
              have hR0 : (encCfg m x ++ (xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]))[(encCfg m x).length]? = some 0 := by
                rw [List.getElem?_append_right le_rfl, Nat.sub_self]
                cases hxs_c : (xs.flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]) with
                | nil => rw [hxs_c] at hnext0; simp at hnext0
                | cons a as => rw [hxs_c] at hnext0; simpa using hnext0
              simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlt'
              by_cases hmid : (encCfg m x).length - 1 = (p.drop (prev.length + 1)).length
              · omega
              · by_cases hin0 : (encCfg m x).length - 1 < (p.drop (prev.length + 1)).length + 1 + (q + 1)
                · have hidx := congrArg (fun l : List (Fin 2) => l[(encCfg m x).length - 1]?) hd
                  have hL0 : (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest)[(encCfg m x).length - 1]? = some 0 := by
                    have hge_l : (p.drop (prev.length + 1) ++ [1]).length ≤ (encCfg m x).length - 1 := by
                      rw [List.length_append, List.length_singleton, hlen_d]; omega
                    have hlt_l : (encCfg m x).length - 1 - (p.drop (prev.length + 1) ++ [1]).length < q + 1 := by
                      rw [List.length_append, List.length_singleton, hlen_d]
                      rw [hlen_d] at hin0; omega
                    rw [show p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
                      (p.drop (prev.length + 1) ++ [1]) ++ (List.replicate (q + 1) 0 ++ ([1] ++ rest)) by simp [List.append_assoc],
                      List.getElem?_append_right hge_l,
                      List.getElem?_append_left (by rw [List.length_replicate]; exact hlt_l),
                      List.getElem?_replicate, if_pos hlt_l]
                  rw [hL0, hR1] at hidx; cases hidx
                · have heq_idx : (encCfg m x).length = (p.drop (prev.length + 1)).length + 1 + (q + 1) := by omega
                  have hidx := congrArg (fun l : List (Fin 2) => l[(encCfg m x).length]?) hd
                  have hL1 : (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest)[(encCfg m x).length]? = some 1 := by
                    have hlen_pre : (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0).length = (encCfg m x).length := by
                      simp [heq_idx]; omega
                    rw [List.append_assoc (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0),
                      List.getElem?_append_right (le_of_eq hlen_pre), hlen_pre, Nat.sub_self]; simp
                  rw [hL1, hR0] at hidx; cases hidx
            have hlen_t : (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1]).length ≤ (encCfg m x).length := hlen_le
            have ht := congrArg (List.take (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1]).length) hd
            rw [show p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
                (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1]) ++ rest by simp [List.append_assoc],
              List.take_left, List.take_append_of_le_length hlen_t] at ht
            exact ⟨(encCfg m x).drop (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1]).length, by
              have htd := List.take_append_drop (p.drop (prev.length + 1) ++ [1] ++ List.replicate (q + 1) 0 ++ [1]).length (encCfg m x)
              rwa [← ht] at htd⟩
          obtain ⟨r', hr'⟩ := hsub
          exact not_marker_in_encCfg_body hq x (p.drop (prev.length + 1)) r' (by simpa [List.append_assoc] using hr')
        · have hprev_eq : (prev ++ [1] ++ (encCfg m x).dropLast) ++ [1] = prev ++ [1] ++ encCfg m x := by
            conv_rhs => rw [henc_split]
            simp [List.append_assoc]
          have hle' : (prev ++ [1] ++ (encCfg m x).dropLast).length ≤ p.length := by
            have := congrArg List.length henc_split
            simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
          have heq' : p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest =
              (prev ++ [1] ++ (encCfg m x).dropLast) ++ [1] ++ xs.flatMap (encCfg m) ++
                List.replicate (m + 3) 0 ++ [1, 1] := by
            rw [hprev_eq]; simpa [List.append_assoc] using heq
          obtain ⟨idx, hi, hxq, hrest⟩ := ih (prev ++ [1] ++ (encCfg m x).dropLast) heq' hle'
          exact ⟨idx + 1, Nat.succ_lt_succ hi, hxq, by simpa using hrest⟩
  have hpref_ok : (List.replicate (M.length + 4) (0 : Fin 2)).length ≤ p.length := by
    by_contra hlt
    have hidx := congrArg (fun l : List (Fin 2) => l[p.length]?) h
    have hL : (p ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ rest)[p.length]? = some 1 := by
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl]; simp
    have hR : (List.replicate (M.length + 4) 0 ++ [1] ++ cs.flatMap (encCfg M.length) ++
        List.replicate (M.length + 3) 0 ++ [1, 1])[p.length]? = some 0 := by
      simp only [List.append_assoc]
      rw [List.getElem?_append_left (by simp at hlt ⊢; exact hlt)]
      rw [List.getElem?_replicate]
      simp [show p.length < M.length + 4 by simp at hlt; omega]
    rw [hL, hR] at hidx; cases hidx
  exact h1 (List.replicate (M.length + 4) 0) cs h hpref_ok

end EpFin


/-! ### Part 10: `histWord_no_test` (Lemma 5(b)) and `prop7_not_subset` (Proposition 7) -/

namespace EpClose

open OMA.S_erasing_pattern_language_equivalence Graham SwitchRows EpTests EpMain EpProof EpLem5 EpFin

lemma eq_ones_of_zero_sep {a b : ℕ} {t1 t2 : List (Fin 2)}
    (h : List.replicate a (1 : Fin 2) ++ 0 :: t1 = List.replicate b 1 ++ 0 :: t2) :
    a = b ∧ t1 = t2 := by
  have h1 := congrArg (leadRun 1) h
  rw [leadRun_replicate_append 1 0 (by decide), leadRun_replicate_append 1 0 (by decide)] at h1
  subst h1
  have h2 := List.append_cancel_left h
  exact ⟨rfl, (List.cons.inj h2).2⟩

lemma match_oldBlock_exact {m : ℕ} {rs : CM.Cnt → Rule} {ov : Option (CM.Cnt × Pattern 2)}
    {σ : ℕ → List (Fin 2)}
    (hov_ones : ∀ j p, ov = some (j, p) → isAllOnes (subst σ p))
    (hpat_ones : ∀ j, isAllOnes (subst σ (oldPat j.val (rs j))))
    {c : CM.Cnt → ℕ} {t1 t2 : List (Fin 2)}
    (heq : subst σ (oldBlock m rs ov) ++ 0 :: t1 =
      List.replicate (c 0 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 1 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 4 + 1) 1 ++ 0 :: t2) :
    (∀ j : CM.Cnt, subst σ (match ov with
        | some (j', p) => if j = j' then p else oldPat j.val (rs j)
        | none => oldPat j.val (rs j)) = List.replicate (c j + 1) 1) ∧ t1 = t2 := by
  let part (j : CM.Cnt) : List (Fin 2) := subst σ (match ov with
    | some (j', p) => if j = j' then p else oldPat j.val (rs j)
    | none => oldPat j.val (rs j))
  have hpo (j : CM.Cnt) : isAllOnes (part j) := by
    dsimp only [part]
    cases ov with
    | none => exact hpat_ones j
    | some jp =>
      by_cases h : j = jp.1
      · simp [h]; exact hov_ones jp.1 jp.2 rfl
      · simp [h]; exact hpat_ones j
  have hstep (j : CM.Cnt) (s1 s2 : List (Fin 2))
      (he : part j ++ 0 :: s1 = List.replicate (c j + 1) 1 ++ 0 :: s2) :
      part j = List.replicate (c j + 1) 1 ∧ s1 = s2 := by
    have hrep := isAllOnes_eq_replicate (hpo j)
    rw [hrep] at he
    obtain ⟨hl, hs⟩ := eq_ones_of_zero_sep he
    exact ⟨by rw [hrep, hl], hs⟩
  have hm0 : List.replicate (m + 2) (0 : Fin 2) = 0 :: List.replicate (m + 1) 0 := List.replicate_succ
  have heq' : part 0 ++ List.replicate (m + 2) 0 ++ part 1 ++ List.replicate (m + 2) 0 ++
      part 2 ++ List.replicate (m + 2) 0 ++ part 3 ++ List.replicate (m + 2) 0 ++ part 4 ++ 0 :: t1 =
      List.replicate (c 0 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 1 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++
      List.replicate (c 4 + 1) 1 ++ 0 :: t2 := by
    have h0 := heq
    unfold oldBlock at h0
    simp only [subst_append, subst_replicate_inl, List.append_assoc] at h0
    cases ov with
    | none => simpa only [part, List.append_assoc] using h0
    | some jp => simpa only [part, List.append_assoc] using h0
  rw [hm0] at heq'
  simp only [List.append_assoc, List.cons_append] at heq'
  obtain ⟨p0, r1⟩ := hstep 0 _ _ (by simpa [List.append_assoc, List.cons_append] using heq')
  have r1' := List.append_cancel_left r1
  obtain ⟨p1, r2⟩ := hstep 1 _ _ (by simpa [List.append_assoc, List.cons_append] using r1')
  have r2' := List.append_cancel_left r2
  obtain ⟨p2, r3⟩ := hstep 2 _ _ (by simpa [List.append_assoc, List.cons_append] using r2')
  have r3' := List.append_cancel_left r3
  obtain ⟨p3, r4⟩ := hstep 3 _ _ (by simpa [List.append_assoc, List.cons_append] using r3')
  have r4' := List.append_cancel_left r4
  obtain ⟨p4, rt⟩ := hstep 4 _ _ (by simpa [List.append_assoc, List.cons_append] using r4')
  refine ⟨fun j => ?_, rt⟩
  cases ov with
  | none => fin_cases j <;> assumption
  | some jp => fin_cases j <;> assumption

lemma oldPat_ones {u : ℕ} {r : Rule} {σ : ℕ → List (Fin 2)} (hu : ∀ v, isAllOnes (σ v)) :
    isAllOnes (subst σ (oldPat u r)) := by
  intro a ha
  cases r <;> simp only [oldPat, subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl,
    Sum.elim_inr, List.append_nil, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  · exact ha
  · rcases ha with rfl | h
    · rfl
    · exact hu u a h
  · rcases ha with rfl | h
    · rfl
    · exact hu u a h
  · rcases ha with rfl | rfl | h
    · rfl
    · rfl
    · exact hu u a h

lemma errPairs_fst_ones {r : Rule} {pr : Pattern 2 × Pattern 2} (hpr : pr ∈ errPairs r)
    {σ : ℕ → List (Fin 2)} (hu : ∀ v, isAllOnes (σ v)) : isAllOnes (subst σ pr.1) := by
  intro a ha
  cases r
  · simp [errPairs] at hpr; subst hpr; simp [subst] at ha; exact ha
  · simp [errPairs] at hpr; rcases hpr with rfl | rfl <;>
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | h | rfl | h
      · rfl
      · exact hu 10 a h
      · rfl
      · exact hu 11 a h
    · rcases ha with rfl | h
      · rfl
      · exact hu 10 a h
  · simp [errPairs] at hpr; rcases hpr with rfl | rfl | rfl <;>
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | h
      · rfl
      · exact hu 10 a h
    · rcases ha with rfl | h | rfl | h
      · rfl
      · exact hu 10 a h
      · rfl
      · exact hu 11 a h
    · rcases ha with rfl | h
      · rfl
      · exact hu 10 a h
  · simp [errPairs] at hpr; rcases hpr with rfl | rfl <;>
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
        List.append_nil, List.singleton_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
    · rcases ha with rfl | h | rfl | rfl | h
      · rfl
      · exact hu 10 a h
      · rfl
      · rfl
      · exact hu 11 a h
    · rcases ha with rfl | rfl | h
      · rfl
      · rfl
      · exact hu 10 a h

lemma errPairs_fst_head1 {r : Rule} {pr : Pattern 2 × Pattern 2} (hpr : pr ∈ errPairs r) :
    ∃ t, pr.1 = Sum.inl 1 :: t := by
  cases r <;> simp [errPairs] at hpr
  · subst hpr; exact ⟨[], rfl⟩
  · rcases hpr with rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases hpr with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases hpr with rfl | rfl <;> exact ⟨_, rfl⟩

lemma errPairs_fst_ruleOk {r : Rule} {pr : Pattern 2 × Pattern 2} (hpr : pr ∈ errPairs r)
    {σ : ℕ → List (Fin 2)} {k : ℕ} (h : subst σ pr.1 = List.replicate k 1) : ruleOk r k := by
  have hl := congrArg List.length h
  cases r <;> simp [errPairs] at hpr
  · subst hpr; simp [subst, ruleOk] at hl ⊢; omega
  · rcases hpr with rfl | rfl <;> simp [subst, ruleOk] at hl ⊢ <;> omega
  · rcases hpr with rfl | rfl | rfl <;> simp [subst, ruleOk] at hl ⊢ <;> omega
  · rcases hpr with rfl | rfl <;> simp [subst, ruleOk] at hl ⊢ <;> omega

lemma oldPat_ruleOk {u : ℕ} {r : Rule} {σ : ℕ → List (Fin 2)} {k : ℕ}
    (h : subst σ (oldPat u r) = List.replicate k 1) : ruleOk r k := by
  have hl := congrArg List.length h
  cases r <;> simp [oldPat, subst, ruleOk] at hl ⊢ <;> omega

lemma match_newPref_drop {m : ℕ} {σ : ℕ → List (Fin 2)} (hu : ∀ u, isAllOnes (σ u))
    (j : ℕ) (hj : j ≤ 4) {c : CM.Cnt → ℕ} {t1 t2 : List (Fin 2)}
    (heq : subst σ ((List.range j).flatMap fun a =>
        [Sum.inl 1, Sum.inr (5 + a)] ++ List.replicate (m + 2) (Sum.inl 0)) ++ t1 =
      (List.range j).flatMap (fun a =>
        List.replicate (c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
        List.replicate (c ⟨j, by omega⟩ + 1) 1 ++ 0 :: t2) :
    t1 = List.replicate (c ⟨j, by omega⟩ + 1) 1 ++ 0 :: t2 := by
  have hm0 : List.replicate (m + 2) (0 : Fin 2) = 0 :: List.replicate (m + 1) 0 := List.replicate_succ
  have step1 (a : ℕ) (ha : a < 5) (s1 s2 : List (Fin 2))
      (he : 1 :: (σ (5 + a) ++ (List.replicate (m + 2) 0 ++ s1)) =
        List.replicate (c ⟨a, ha⟩ + 1) 1 ++ (List.replicate (m + 2) 0 ++ s2)) :
      s1 = s2 := by
    have h1 : isAllOnes (1 :: σ (5 + a)) := fun b hb => by
      rcases List.mem_cons.1 hb with rfl | h' <;> [rfl; exact hu _ b h']
    have hrep := isAllOnes_eq_replicate h1
    have he' : List.replicate (1 + (σ (5 + a)).length) 1 ++ (0 :: (List.replicate (m + 1) 0 ++ s1)) =
        List.replicate (c ⟨a, ha⟩ + 1) 1 ++ (0 :: (List.replicate (m + 1) 0 ++ s2)) := by
      have hl : (1 :: σ (5 + a)) = List.replicate (1 + (σ (5 + a)).length) 1 := by
        simpa [Nat.add_comm] using hrep
      rw [hm0] at he
      simpa [← hl, List.append_assoc] using he
    obtain ⟨_, hr⟩ := eq_ones_of_zero_sep he'
    exact List.append_cancel_left hr
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl
  · simp only [List.range_zero, List.flatMap_nil, subst, List.nil_append] at heq; exact heq
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, subst_append, subst_replicate_inl, List.append_assoc] at heq
    exact step1 0 (by omega) _ _ (by simpa [subst, List.append_assoc] using heq)
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, subst_append, subst_replicate_inl, List.append_assoc] at heq
    have r1 := step1 0 (by omega) _ _ (by simpa [subst, List.append_assoc] using heq)
    exact step1 1 (by omega) _ _ (by simpa [subst, List.append_assoc] using r1)
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, subst_append, subst_replicate_inl, List.append_assoc] at heq
    have r1 := step1 0 (by omega) _ _ (by simpa [subst, List.append_assoc] using heq)
    have r2 := step1 1 (by omega) _ _ (by simpa [subst, List.append_assoc] using r1)
    exact step1 2 (by omega) _ _ (by simpa [subst, List.append_assoc] using r2)
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, subst_append, subst_replicate_inl, List.append_assoc] at heq
    have r1 := step1 0 (by omega) _ _ (by simpa [subst, List.append_assoc] using heq)
    have r2 := step1 1 (by omega) _ _ (by simpa [subst, List.append_assoc] using r1)
    have r3 := step1 2 (by omega) _ _ (by simpa [subst, List.append_assoc] using r2)
    exact step1 3 (by omega) _ _ (by simpa [subst, List.append_assoc] using r3)

lemma match_tSeps_drop {m : ℕ} {σ : ℕ → List (Fin 2)} (hu : ∀ u, isAllOnes (σ u))
    (s : ℕ) (hs : s < 4) {c : CM.Cnt → ℕ} {t1 t2 : List (Fin 2)}
    (ht1 : t1.head? = some 0)
    (heq : subst σ ([Sum.inl 1, Sum.inr 5] ++
        (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])) ++ t1 =
      List.replicate (c 0 + 1) 1 ++
        (List.range s).flatMap (fun a => List.replicate (m + 2) 0 ++ List.replicate (c ⟨min (a + 1) 4, by omega⟩ + 1) 1) ++
        List.replicate (m + 2) 0 ++ 1 :: t2) :
    t1 = List.replicate (m + 2) 0 ++ 1 :: t2 := by
  have hm0 : List.replicate (m + 2) (0 : Fin 2) = 0 :: List.replicate (m + 1) 0 := List.replicate_succ
  have step1 (u : ℕ) (a : CM.Cnt) (s1 s2 : List (Fin 2))
      (he : 1 :: (σ u ++ (List.replicate (m + 2) 0 ++ s1)) =
        List.replicate (c a + 1) 1 ++ (List.replicate (m + 2) 0 ++ s2)) :
      s1 = s2 := by
    have h1 : isAllOnes (1 :: σ u) := fun b hb => by
      rcases List.mem_cons.1 hb with rfl | h' <;> [rfl; exact hu _ b h']
    have hrep := isAllOnes_eq_replicate h1
    have he' : List.replicate (1 + (σ u).length) 1 ++ (0 :: (List.replicate (m + 1) 0 ++ s1)) =
        List.replicate (c a + 1) 1 ++ (0 :: (List.replicate (m + 1) 0 ++ s2)) := by
      have hl : (1 :: σ u) = List.replicate (1 + (σ u).length) 1 := by
        simpa [Nat.add_comm] using hrep
      rw [hm0] at he
      simpa [← hl, List.append_assoc] using he
    obtain ⟨_, hr⟩ := eq_ones_of_zero_sep he'
    exact List.append_cancel_left hr
  have stepLast (u : ℕ) (a : CM.Cnt) (s2 : List (Fin 2))
      (he : 1 :: (σ u ++ t1) = List.replicate (c a + 1) 1 ++ (List.replicate (m + 2) 0 ++ s2)) :
      t1 = List.replicate (m + 2) 0 ++ s2 := by
    cases htc : t1 with
    | nil => rw [htc] at ht1; simp at ht1
    | cons x xs =>
      rw [htc] at ht1; simp at ht1; subst ht1
      have h1 : isAllOnes (1 :: σ u) := fun b hb => by
        rcases List.mem_cons.1 hb with rfl | h' <;> [rfl; exact hu _ b h']
      have hrep := isAllOnes_eq_replicate h1
      have he' : List.replicate (1 + (σ u).length) 1 ++ (0 :: xs) =
          List.replicate (c a + 1) 1 ++ (0 :: (List.replicate (m + 1) 0 ++ s2)) := by
        have hl : (1 :: σ u) = List.replicate (1 + (σ u).length) 1 := by
          simpa [Nat.add_comm] using hrep
        rw [hm0] at he
        rw [htc] at he
        simpa [← hl, List.append_assoc] using he
      obtain ⟨_, hr⟩ := eq_ones_of_zero_sep he'
      rw [hm0]; simpa [List.append_assoc] using congrArg (0 :: ·) hr
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hsc with rfl | rfl | rfl | rfl
  · simp only [List.range_zero, List.flatMap_nil, List.append_nil, subst_append, List.append_assoc] at heq
    exact stepLast 5 0 _ (by simpa [subst, List.append_assoc] using heq)
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, subst_append, subst_replicate_inl, List.append_assoc] at heq
    have r1 := step1 5 0 _ _ (by simpa [subst, List.append_assoc] using heq)
    exact stepLast 6 1 _ (by simpa [subst, List.append_assoc] using r1)
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, subst_append, subst_replicate_inl, List.append_assoc] at heq
    have r1 := step1 5 0 _ _ (by simpa [subst, List.append_assoc] using heq)
    have r2 := step1 6 1 _ _ (by simpa [subst, List.append_assoc] using r1)
    exact stepLast 7 2 _ (by simpa [subst, List.append_assoc] using r2)
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, subst_append, subst_replicate_inl, List.append_assoc] at heq
    have r1 := step1 5 0 _ _ (by simpa [subst, List.append_assoc] using heq)
    have r2 := step1 6 1 _ _ (by simpa [subst, List.append_assoc] using r1)
    have r3 := step1 7 2 _ _ (by simpa [subst, List.append_assoc] using r2)
    exact stepLast 8 3 _ (by simpa [subst, List.append_assoc] using r3)

lemma encCfg_split_at_sep (m : ℕ) (x : CM.Cfg) (s : ℕ) (hs : s < 4) :
    encCfg m x =
      List.replicate (min x.q m + 1) 0 ++ List.replicate (x.c 0 + 1) 1 ++
        (List.range s).flatMap (fun a => List.replicate (m + 2) 0 ++ List.replicate (x.c ⟨min (a + 1) 4, by omega⟩ + 1) 1) ++
        List.replicate (m + 2) 0 ++ 1 :: (List.replicate (x.c ⟨s + 1, by omega⟩) 1 ++
          (List.range (3 - s)).flatMap (fun a => List.replicate (m + 2) 0 ++ List.replicate (x.c ⟨min (s + 2 + a) 4, by omega⟩ + 1) 1)) := by
  unfold encCfg
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hsc with rfl | rfl | rfl | rfl <;>
    simp [List.range_succ, List.append_assoc, List.replicate_succ]

lemma encCfg_split_at_cnt (m : ℕ) (x : CM.Cfg) (j : ℕ) (hj : j ≤ 4) :
    ∃ tail : List (Fin 2), encCfg m x ++ [0] =
      List.replicate (min x.q m + 1) 0 ++
        (List.range j).flatMap (fun a => List.replicate (x.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
        List.replicate (x.c ⟨j, by omega⟩ + 1) 1 ++ 0 :: tail := by
  obtain ⟨r, hr⟩ := prefix_append_enc m x j hj
  by_cases h4 : j = 4
  · subst h4; refine ⟨[], ?_⟩
    have : r = [] := by
      have := congrArg List.length hr; simp [encCfg, List.range_succ] at this; omega
    subst this; simp at hr; rw [← hr]; simp [List.append_assoc]
  · unfold encCfg
    have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hjc with rfl | rfl | rfl | rfl
    · refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x.c 1 + 1) 1 ++ List.replicate (m + 2) 0 ++
        List.replicate (x.c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++ List.replicate (x.c 3 + 1) 1 ++
        List.replicate (m + 2) 0 ++ List.replicate (x.c 4 + 1) 1 ++ [0], ?_⟩
      simp [List.append_assoc, List.replicate_succ]
    · refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x.c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++
        List.replicate (x.c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++ List.replicate (x.c 4 + 1) 1 ++ [0], ?_⟩
      simp [List.range_succ, List.append_assoc, List.replicate_succ]
    · refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x.c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++
        List.replicate (x.c 4 + 1) 1 ++ [0], ?_⟩
      simp [List.range_succ, List.append_assoc, List.replicate_succ]
    · refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x.c 4 + 1) 1 ++ [0], ?_⟩
      simp [List.range_succ, List.append_assoc, List.replicate_succ]

lemma histWord_no_test (M : List CM.Instr) (x0 : CM.Cfg) (cs : List CM.Cfg)
    (hh : cs.head? = some x0) (hhist : IsHistory M cs)
    (t : Test) (ht : t ∈ buildTests M (List.replicate (M.length + 4) 0 ++ [1] ++ encCfg M.length x0 ++ [0])) :
    ¬ Sat t (histWord M cs) := by
  set m := M.length
  set S := List.replicate (m + 4) 0 ++ [1] ++ encCfg m x0 ++ [0]
  set D := histWord M cs
  have hS_pref : S <+: D := S_prefix_histWord hh
  have hD_suff : [1, 1] <:+ D := ⟨List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m) ++
    List.replicate (m + 3) 0, by simp [D, histWord, m, List.append_assoc]⟩
  have hD_ne : D ≠ [] := by unfold D histWord; simp
  have hS_lt_D : S.length < D.length := by
    have hle := hS_pref.length_le
    refine lt_of_le_of_ne hle fun he => ?_
    obtain ⟨r, hr⟩ := hS_pref
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length hr; simp at this; omega)
    subst hr0; simp at hr
    have hS_last : S.getLast (by simp [S]) = 0 := by simp [S, List.append_assoc]
    have hD_last : D.getLast hD_ne = 1 := by simp [D, histWord, List.append_assoc]
    have heqSD : S = D := hr
    have h1 : S.getLast (by simp [S]) = D.getLast hD_ne := by simp [heqSD]
    rw [hS_last, hD_last] at h1; cases h1
  intro ⟨pref, suff, σ, hL, hR, hu, heq⟩
  simp only [buildTests, List.mem_cons, List.mem_append, t1, testsI, testsII, testsIII,
    testsIV, List.mem_map, List.mem_flatMap, List.mem_range, instrTests] at ht
  rcases ht with rfl | (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨q, hq, hti⟩)
  · -- t1: D ends in 1
    have hs0 := hR rfl; subst hs0
    have hD_last : D.getLast hD_ne = 1 := by simp [D, histWord, List.append_assoc]
    have hget : D.getLast hD_ne = 0 := by
      have haux : ∀ (l : List (Fin 2)) (hl : l ≠ []), l = pref ++ [0] → l.getLast hl = 0 := by
        rintro _ _ rfl; simp
      exact haux D hD_ne (by simpa [subst, List.append_assoc] using heq.symm)
    rw [hget] at hD_last; cases hD_last
  · -- testsI: S <+: D
    have hp0 := hL rfl; subst hp0
    obtain ⟨r, hr⟩ := hS_pref
    have hidx := congrArg (fun l : List (Fin 2) => l[i]?) (heq.trans hr.symm)
    have hlen_t : (S.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
    simp only [List.nil_append, subst_append, subst_eq_of_no_vars] at hidx
    simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, List.append_nil] at hidx
    have hLidx : ((S.take i ++ [match S[i]? with | some 0 => (1 : Fin 2) | _ => 0]) ++ suff)[i]? =
        some (match S[i]? with | some 0 => (1 : Fin 2) | _ => 0) := by
      rw [List.append_assoc, List.getElem?_append_right (by rw [hlen_t])]
      rw [hlen_t, Nat.sub_self]; simp
    have hRidx : (S ++ r)[i]? = some (S[i]'hi) := by
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    rw [hLidx, hRidx] at hidx
    have hval := Option.some.inj hidx.symm
    rw [List.getElem?_eq_getElem hi] at hval
    generalize S[i]'hi = x at hval
    fin_cases x <;> simp at hval
  · -- testsII: noBorder D
    have hs0 := hR rfl; subst hs0
    have hsub : S.take (i + 1) <+: D := (List.take_prefix (i + 1) S).trans hS_pref
    have hsuff' : S.take (i + 1) <:+ D := ⟨pref, by
      have hsub_eq : subst σ ((S.take (i + 1)).map Sum.inl) = S.take (i + 1) := subst_eq_of_no_vars
      rw [List.append_nil, hsub_eq] at heq
      exact heq⟩
    have hne' : S.take (i + 1) ≠ [] := by
      intro h; have := congrArg List.length h
      rw [List.length_take_of_le (by omega)] at this; simp at this
    have hEq := histWord_noBorder M cs (S.take (i + 1)) hne' hsub hsuff'
    have := congrArg List.length hEq
    rw [List.length_take_of_le (by omega)] at this
    dsimp only [D] at hS_lt_D; omega
  · -- testsIII: D ends with 0^{m+3} 1 1
    have hs0 := hR rfl; subst hs0
    have hk_bounds : 1 ≤ k ∧ k ≤ m + 2 := by
      obtain ⟨j, hj, hje⟩ := List.mem_drop_iff_getElem.1 hk
      simp at hj hje; omega
    set l := (σ 0).length + 1
    have hl_eq : [1] ++ σ 0 = List.replicate l 1 := by
      rw [isAllOnes_eq_replicate (hu 0)]; simp [l, List.replicate_succ]
    have heq2 : pref ++ ([1] ++ List.replicate k 0 ++ List.replicate l 1) = D := by
      have hbody_eq : subst σ ([Sum.inl 1] ++ List.replicate k (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 0]) =
          [1] ++ List.replicate k 0 ++ List.replicate l 1 := by
        rw [subst_append, subst_append, subst_replicate_inl, ← hl_eq]
        simp [subst]
      have heq0 : pref ++ subst σ ([Sum.inl 1] ++ List.replicate k (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 0]) = D := by
        simpa only [List.append_nil] using heq
      rw [hbody_eq] at heq0; exact heq0
    have hD_split : D = (List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m) ++
        List.replicate (m + 3) 0) ++ [1, 1] := by simp [D, histWord, m, List.append_assoc]
    have hlen_D : D.length = (List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m)).length + (m + 3) + 2 := by
      simp [D, histWord, m]; omega
    have hD_at (j : ℕ) (hj : j < m + 3) :
        D[(List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m)).length + j]? = some 0 := by
      have hDs : D = (List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m)) ++
          (List.replicate (m + 3) 0 ++ [1, 1]) := by simp [D, histWord, m, List.append_assoc]
      rw [hDs, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp; exact hj), List.getElem?_replicate]
      simp [hj]
    have hcases : l = 1 ∨ l = 2 ∨ 3 ≤ l := by omega
    rcases hcases with hl1 | hl2 | hl3
    · have hidx := congrArg (fun x : List (Fin 2) => x[D.length - 2]?) heq2
      have hL : (pref ++ ([1] ++ List.replicate k 0 ++ List.replicate l 1))[D.length - 2]? = some 0 := by
        have hlen_eq := congrArg List.length heq2; simp at hlen_eq
        have hge1 : (pref ++ [1]).length ≤ D.length - 2 := by simp; omega
        have hlt1 : D.length - 2 - (pref ++ [1]).length < k := by simp; omega
        rw [show pref ++ ([1] ++ List.replicate k 0 ++ List.replicate l 1) =
          (pref ++ [1]) ++ (List.replicate k 0 ++ List.replicate l 1) by simp [List.append_assoc],
          List.getElem?_append_right hge1,
          List.getElem?_append_left (by rw [List.length_replicate]; exact hlt1),
          List.getElem?_replicate, if_pos hlt1]
      have hR : D[D.length - 2]? = some 1 := by
        have hlen_s : D.length - 2 = (List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m) ++
          List.replicate (m + 3) 0).length := by simp [D, histWord, m]; omega
        rw [hlen_s, hD_split, List.getElem?_append_right le_rfl]; simp
      rw [hL, hR] at hidx; cases hidx
    · have hidx := congrArg (fun x : List (Fin 2) => x[D.length - 2 - k - 1]?) heq2
      have hlen_eq := congrArg List.length heq2; simp at hlen_eq
      have hL : (pref ++ ([1] ++ List.replicate k 0 ++ List.replicate l 1))[D.length - 2 - k - 1]? = some 1 := by
        rw [List.getElem?_append_right (by omega)]
        rw [show D.length - 2 - k - 1 - pref.length = 0 by omega]; simp
      have hR := hD_at (m + 3 - k - 1) (by omega)
      have heq_pos : D.length - 2 - k - 1 = (List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m)).length + (m + 3 - k - 1) := by
        omega
      rw [hL, heq_pos, hR] at hidx; cases hidx
    · have hidx := congrArg (fun x : List (Fin 2) => x[D.length - 3]?) heq2
      have hlen_eq := congrArg List.length heq2; simp at hlen_eq
      have hL : (pref ++ ([1] ++ List.replicate k 0 ++ List.replicate l 1))[D.length - 3]? = some 1 := by
        have hge3 : (pref ++ [1] ++ List.replicate k 0).length ≤ D.length - 3 := by simp; omega
        have hlt3 : D.length - 3 - (pref ++ [1] ++ List.replicate k 0).length < l := by simp; omega
        rw [show pref ++ ([1] ++ List.replicate k 0 ++ List.replicate l 1) =
          (pref ++ [1] ++ List.replicate k 0) ++ List.replicate l 1 by simp [List.append_assoc],
          List.getElem?_append_right hge3, List.getElem?_replicate, if_pos hlt3]
      have hR := hD_at (m + 2) (by omega)
      have heq_pos : D.length - 3 = (List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m)).length + (m + 2) := by
        omega
      rw [hL, heq_pos, hR] at hidx; cases hidx
  · -- testsIV: marker 1 0^{q+1} 1 locates cs[idx] with q < m!
    have check_trans (pHat : ℕ) (hpHat_pos' : 1 ≤ pHat) (rs : CM.Cnt → Rule)
        (hrule_match : ∀ x : CM.Cfg, x.q = q → (∀ j : CM.Cnt, ruleOk (rs j) (x.c j + 1)) →
          ∃ x', CM.step M x = some x' ∧ pHat = min x'.q m + 1 ∧
            ∀ j : CM.Cnt, x'.c j + 1 = ruleNext (rs j) (x.c j + 1))
        (ht' : t ∈ transTests m q pHat rs) : False := by
      -- First handle all 4 families of transTests uniformly via find_marker_in_histWord!
      have extract_base (ov : Option (CM.Cnt × Pattern 2)) (tailPat : Pattern 2)
          (hov_ones : ∀ j p, ov = some (j, p) → isAllOnes (subst σ p))
          (hov_head : ∀ j p, ov = some (j, p) → ∃ t, p = Sum.inl 1 :: t)
          (hov_ok : ∀ j p k, ov = some (j, p) → subst σ p = List.replicate k 1 → ruleOk (rs j) k)
          (htail_zero : ∃ t, tailPat = Sum.inl 0 :: t)
          (hte : t.body = [Sum.inl 1] ++ List.replicate (q + 1) (Sum.inl 0) ++
            oldBlock m rs ov ++ tailPat) :
          ∃ (idx : ℕ) (hi : idx < cs.length) (hi1 : idx + 1 < cs.length)
            (x x' : CM.Cfg),
            x = cs[idx]'hi ∧ x' = cs[idx + 1]'hi1 ∧
            x.q = q ∧ CM.step M x = some x' ∧
            pHat = min x'.q m + 1 ∧
            (∀ j : CM.Cnt, subst σ (match ov with
              | some (j', p) => if j = j' then p else oldPat j.val (rs j)
              | none => oldPat j.val (rs j)) = List.replicate (x.c j + 1) 1) ∧
            (∀ j : CM.Cnt, ruleOk (rs j) (x.c j + 1) ∧ x'.c j + 1 = ruleNext (rs j) (x.c j + 1)) ∧
            subst σ tailPat ++ suff = encCfg m x' ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++
              List.replicate (m + 3) 0 ++ [1, 1] := by
        rw [hte] at heq
        have hsubst_eq : subst σ ([Sum.inl 1] ++ List.replicate (q + 1) (Sum.inl 0) ++
            oldBlock m rs ov ++ tailPat) =
            [1] ++ List.replicate (q + 1) 0 ++ subst σ (oldBlock m rs ov) ++ subst σ tailPat := by
          rw [subst_append, subst_append, subst_append, subst_replicate_inl]
          rfl
        rw [hsubst_eq] at heq
        have hstart1 : (subst σ (oldBlock m rs ov)).head? = some 1 := by
          unfold oldBlock
          have hp0 : ∃ t, subst σ (match ov with | some (j', p) => if (0 : CM.Cnt) = j' then p else oldPat 0 (rs 0) | none => oldPat 0 (rs 0)) = 1 :: t := by
            cases ov with
            | none => cases rs 0 <;> simp [oldPat, subst]
            | some jp =>
              by_cases h0 : (0 : CM.Cnt) = jp.1
              · simp only [h0, ↓reduceIte]
                obtain ⟨tp, htp⟩ := hov_head jp.1 jp.2 rfl
                exact ⟨subst σ tp, by rw [htp]; simp [subst]⟩
              · simp only [h0, ↓reduceIte]; cases rs 0 <;> simp [oldPat, subst]
          obtain ⟨t0, ht0⟩ := hp0
          simp [subst_append, ht0, List.append_assoc]
        obtain ⟨b0, hb0_t, hb0⟩ := List.exists_cons_of_ne_nil (by intro h; rw [h] at hstart1; simp at hstart1 : subst σ (oldBlock m rs ov) ≠ [])
        rw [hb0] at hstart1; simp at hstart1; subst hstart1
        have hmark : pref ++ [1] ++ List.replicate (q + 1) 0 ++ [1] ++ (hb0_t ++ subst σ tailPat ++ suff) = D := by
          rw [hb0] at heq
          simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using heq
        obtain ⟨idx, hi, hxq, hrest⟩ := find_marker_in_histWord hq hmark
        obtain ⟨hne, hsteps, hlast⟩ := hhist
        have hi1 : idx + 1 < cs.length := by
          by_contra hge
          have hlast_eq : idx = cs.length - 1 := by omega
          have hq_last : (cs[idx]'hi).q = (cs.getLast hne).q := by
            congr 1; simp [List.getLast_eq_getElem, hlast_eq]
          omega
        have hstep := hsteps idx hi1
        have hdrop_eq : cs.drop (idx + 1) = cs[idx + 1]'hi1 :: cs.drop (idx + 2) :=
          List.drop_eq_getElem_cons hi1
        rw [hdrop_eq, List.flatMap_cons] at hrest
        have hrest' : List.replicate (q + 1) 0 ++ subst σ (oldBlock m rs ov) ++ (subst σ tailPat ++ suff) =
            List.replicate (q + 1) 0 ++
              (List.replicate (cs[idx].c 0 + 1) 1 ++ List.replicate (m + 2) 0 ++
               List.replicate (cs[idx].c 1 + 1) 1 ++ List.replicate (m + 2) 0 ++
               List.replicate (cs[idx].c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++
               List.replicate (cs[idx].c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++
               List.replicate (cs[idx].c 4 + 1) 1) ++
              (encCfg m cs[idx + 1] ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++
                List.replicate (m + 3) 0 ++ [1, 1]) := by
          conv at hrest => rhs; arg 1; arg 1; rw [encCfg]
          rw [show min cs[idx].q m = q by omega] at hrest
          rw [hb0]
          simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, m] using hrest
        have hrest'' : subst σ (oldBlock m rs ov) ++ (subst σ tailPat ++ suff) =
            (List.replicate (cs[idx].c 0 + 1) 1 ++ List.replicate (m + 2) 0 ++
             List.replicate (cs[idx].c 1 + 1) 1 ++ List.replicate (m + 2) 0 ++
             List.replicate (cs[idx].c 2 + 1) 1 ++ List.replicate (m + 2) 0 ++
             List.replicate (cs[idx].c 3 + 1) 1 ++ List.replicate (m + 2) 0 ++
             List.replicate (cs[idx].c 4 + 1) 1) ++
            (encCfg m cs[idx + 1] ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++
              List.replicate (m + 3) 0 ++ [1, 1]) := by
          dsimp only [m] at hrest' ⊢
          simp only [List.append_assoc] at hrest' ⊢
          exact List.append_cancel_left hrest'
        have hnext0 : (encCfg m cs[idx + 1] ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++
            List.replicate (m + 3) 0 ++ [1, 1]).head? = some 0 := by
          unfold encCfg; rw [List.replicate_succ]; simp
        obtain ⟨n0, hn0⟩ : ∃ n0, encCfg m cs[idx + 1] ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++
            List.replicate (m + 3) 0 ++ [1, 1] = 0 :: n0 := by
          cases he' : encCfg m cs[idx + 1] ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++
              List.replicate (m + 3) 0 ++ [1, 1] with
          | nil => rw [he'] at hnext0; simp at hnext0
          | cons a as => rw [he'] at hnext0; simp at hnext0; subst hnext0; exact ⟨as, rfl⟩
        have htail0 : ∃ m0, subst σ tailPat ++ suff = 0 :: m0 := by
          obtain ⟨tp, htp⟩ := htail_zero
          exact ⟨subst σ tp ++ suff, by rw [htp]; simp [subst]⟩
        obtain ⟨m0, hm0⟩ := htail0
        rw [hm0, hn0] at hrest''
        obtain ⟨hparts, hmeq⟩ := match_oldBlock_exact hov_ones (fun j => oldPat_ones hu)
          (by simpa [List.append_assoc] using hrest'')
        have htail_eq : subst σ tailPat ++ suff = encCfg m cs[idx + 1] ++
            (cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1] := by
          rw [hm0, hn0, hmeq]
        have hoks : ∀ j : CM.Cnt, ruleOk (rs j) (cs[idx].c j + 1) := by
          intro j
          have hpj := hparts j
          cases ov with
          | none => exact oldPat_ruleOk hpj
          | some jp =>
            by_cases hjj : j = jp.1
            · rw [hjj] at hpj ⊢; simp only [↓reduceIte] at hpj
              exact hov_ok jp.1 jp.2 _ rfl hpj
            · simp only [hjj, ↓reduceIte] at hpj; exact oldPat_ruleOk hpj
        obtain ⟨x', hstep', hpHat', hnext'⟩ := hrule_match cs[idx] hxq hoks
        have hx'eq : x' = cs[idx + 1] := Option.some.inj (hstep'.symm.trans hstep)
        rw [hx'eq] at hstep' hpHat' hnext'
        exact ⟨idx, hi, hi1, cs[idx], cs[idx + 1], rfl, rfl, hxq, hstep, hpHat', hparts,
          fun j => ⟨hoks j, hnext' j⟩, htail_eq⟩
      simp only [transTests, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_range, List.mem_singleton] at ht'
      rcases ht' with ((⟨k, hk, rfl⟩ | rfl) | ⟨s, hs, ⟨k, hk, rfl⟩ | rfl⟩) | ⟨j, _, pr, hpr, rfl⟩
      · have hk_b : 1 ≤ k ∧ k < pHat := by
          obtain ⟨a, ha, hae⟩ := List.mem_drop_iff_getElem.1 hk; simp at ha hae; omega
        obtain ⟨idx, hi, hi1, x, x', _, _, _, _, hpHat, _, _, ht_eq⟩ :=
          extract_base none (List.replicate k (Sum.inl 0) ++ [Sum.inl 1])
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
            ⟨List.replicate (k - 1) (Sum.inl 0) ++ [Sum.inl 1], by rw [← List.cons_append, ← List.replicate_succ]; congr 2; omega⟩
            (by simp [List.append_assoc])
        rw [subst_append, subst_replicate_inl, show subst σ [Sum.inl 1] = [1] from rfl] at ht_eq
        simp only [List.append_assoc, List.singleton_append] at ht_eq
        have hlead := congrArg (leadRun 0) ht_eq
        have hL0 : leadRun 0 (List.replicate k 0 ++ 1 :: suff) = k :=
          leadRun_replicate_append 0 1 (by decide) k suff
        unfold encCfg at hlead
        rw [List.replicate_succ (n := x'.c 0)] at hlead
        simp only [List.append_assoc, List.cons_append] at hlead
        rw [hL0, leadRun_replicate_append 0 1 (by decide)] at hlead
        omega
      · obtain ⟨idx, hi, hi1, x, x', _, _, _, _, hpHat, _, _, ht_eq⟩ :=
          extract_base none (List.replicate (pHat + 1) (Sum.inl 0))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
            ⟨List.replicate pHat (Sum.inl 0), List.replicate_succ⟩
            (by simp [List.append_assoc])
        simp only [subst_replicate_inl] at ht_eq
        have hidx := congrArg (fun l : List (Fin 2) => l[pHat]?) ht_eq
        have hL : (List.replicate (pHat + 1) 0 ++ suff)[pHat]? = some 0 := by
          rw [List.getElem?_append_left (by simp), List.getElem?_replicate]; simp
        have hR : (encCfg m x' ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1])[pHat]? = some 1 := by
          unfold encCfg; simp only [List.append_assoc]
          rw [List.getElem?_append_right (by simp; omega)]
          simp [hpHat, List.replicate_succ]
        rw [hL, hR] at hidx; cases hidx
      · have hk_b : 1 ≤ k ∧ k ≤ m + 1 := by
          obtain ⟨a, ha, hae⟩ := List.mem_drop_iff_getElem.1 hk; simp at ha hae; omega
        obtain ⟨idx, hi, hi1, x, x', _, _, _, _, hpHat, _, _, ht_eq⟩ :=
          extract_base none (List.replicate pHat (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 5] ++
            (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)]) ++
            List.replicate k (Sum.inl 0) ++ [Sum.inl 1])
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
            ⟨List.replicate (pHat - 1) (Sum.inl 0) ++ ([Sum.inl 1, Sum.inr 5] ++
              (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)]) ++
              List.replicate k (Sum.inl 0) ++ [Sum.inl 1]), by
              simp only [List.append_assoc, ← List.cons_append, ← List.replicate_succ]
              rw [show pHat - 1 + 1 = pHat by omega]⟩
            (by simp [List.append_assoc])
        rw [subst_append, subst_append, subst_append, subst_append, subst_replicate_inl,
          subst_replicate_inl, show subst σ [Sum.inl 1] = [1] from rfl] at ht_eq
        simp only [List.append_assoc] at ht_eq
        rw [hpHat] at ht_eq
        rw [encCfg_split_at_sep m x' s hs] at ht_eq
        simp only [List.append_assoc] at ht_eq
        have ht1 := List.append_cancel_left ht_eq
        rw [← List.append_assoc (subst σ [Sum.inl 1, Sum.inr 5]), ← subst_append] at ht1
        have ht1' :
            subst σ ([Sum.inl 1, Sum.inr 5] ++
              (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])) ++
            (List.replicate k 0 ++ ([1] ++ suff)) =
            List.replicate (x'.c 0 + 1) 1 ++
              (List.range s).flatMap (fun a => List.replicate (m + 2) 0 ++ List.replicate (x'.c ⟨min (a + 1) 4, by omega⟩ + 1) 1) ++
            List.replicate (m + 2) 0 ++
            1 :: (List.replicate (x'.c ⟨s + 1, by omega⟩) 1 ++
              (List.range (3 - s)).flatMap (fun a => List.replicate (m + 2) 0 ++ List.replicate (x'.c ⟨min (s + 2 + a) 4, by omega⟩ + 1) 1) ++
              ((cs.drop (idx + 2)).flatMap (encCfg m) ++ (List.replicate (m + 3) 0 ++ [1, 1]))) := by
          simpa only [List.append_assoc, List.cons_append] using ht1
        have hdrop := match_tSeps_drop hu s hs
          (t1 := List.replicate k 0 ++ ([1] ++ suff))
          (by rw [show k = (k - 1) + 1 by omega, List.replicate_succ]; rfl)
          ht1'
        have hlead := congrArg (leadRun 0) hdrop
        rw [List.singleton_append, leadRun_replicate_append 0 1 (by decide), leadRun_replicate_append 0 1 (by decide)] at hlead
        omega
      · obtain ⟨idx, hi, hi1, x, x', _, _, _, _, hpHat, _, _, ht_eq⟩ :=
          extract_base none (List.replicate pHat (Sum.inl 0) ++ [Sum.inl 1, Sum.inr 5] ++
            (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)]) ++
            List.replicate (m + 3) (Sum.inl 0))
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
            ⟨List.replicate (pHat - 1) (Sum.inl 0) ++ ([Sum.inl 1, Sum.inr 5] ++
              (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)]) ++
              List.replicate (m + 3) (Sum.inl 0)), by
              simp only [List.append_assoc, ← List.cons_append, ← List.replicate_succ]
              rw [show pHat - 1 + 1 = pHat by omega]⟩
            (by simp [List.append_assoc])
        rw [subst_append, subst_append, subst_append, subst_replicate_inl, subst_replicate_inl] at ht_eq
        simp only [List.append_assoc] at ht_eq
        rw [hpHat, encCfg_split_at_sep m x' s hs] at ht_eq
        simp only [List.append_assoc] at ht_eq
        have ht1 := List.append_cancel_left ht_eq
        rw [← List.append_assoc (subst σ [Sum.inl 1, Sum.inr 5]), ← subst_append] at ht1
        have ht1' :
            subst σ ([Sum.inl 1, Sum.inr 5] ++
              (List.range s).flatMap (fun a => List.replicate (m + 2) (Sum.inl 0) ++ [Sum.inl 1, Sum.inr (6 + a)])) ++
            (List.replicate (m + 3) 0 ++ suff) =
            List.replicate (x'.c 0 + 1) 1 ++
              (List.range s).flatMap (fun a => List.replicate (m + 2) 0 ++ List.replicate (x'.c ⟨min (a + 1) 4, by omega⟩ + 1) 1) ++
            List.replicate (m + 2) 0 ++
            1 :: (List.replicate (x'.c ⟨s + 1, by omega⟩) 1 ++
              (List.range (3 - s)).flatMap (fun a => List.replicate (m + 2) 0 ++ List.replicate (x'.c ⟨min (s + 2 + a) 4, by omega⟩ + 1) 1) ++
              ((cs.drop (idx + 2)).flatMap (encCfg m) ++ (List.replicate (m + 3) 0 ++ [1, 1]))) := by
          simpa only [List.append_assoc, List.cons_append] using ht1
        have hdrop := match_tSeps_drop hu s hs
          (t1 := List.replicate (m + 3) 0 ++ suff)
          (by rw [List.replicate_succ]; rfl)
          ht1'
        have hidx := congrArg (fun l : List (Fin 2) => l[m + 2]?) hdrop
        rw [List.getElem?_append_left (by simp), List.getElem?_replicate,
          List.getElem?_append_right (by simp)] at hidx
        simp at hidx
      · obtain ⟨idx, hi, hi1, x, x', _, _, _, _, hpHat, hparts, hoks, ht_eq⟩ :=
          extract_base (some (j, pr.1)) (newPref m pHat j.val ++ pr.2)
            (fun _ _ h => by cases h; exact errPairs_fst_ones hpr hu)
            (fun _ _ h => by cases h; exact errPairs_fst_head1 hpr)
            (fun _ _ _ h he => by cases h; exact errPairs_fst_ruleOk hpr he)
            ⟨List.replicate (pHat - 1) (Sum.inl 0) ++ ((List.range j.val).flatMap
              (fun a => [Sum.inl 1, Sum.inr (5 + a)] ++ List.replicate (m + 2) (Sum.inl 0)) ++ pr.2), by
              simp only [newPref, List.append_assoc, ← List.cons_append, ← List.replicate_succ]
              rw [show pHat - 1 + 1 = pHat by omega]⟩
            (by simp [List.append_assoc])
        obtain ⟨encTail, hencT⟩ := encCfg_split_at_cnt m x' j.val (by omega)
        have hnext0 : ((cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]).head? = some 0 := by
          cases cs.drop (idx + 2) with
          | nil => simp [List.append_assoc, List.replicate_succ]
          | cons y ys => simp [encCfg, List.append_assoc, List.replicate_succ]
        obtain ⟨tl0, htl0⟩ : ∃ tl0, encCfg m x' ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++
            List.replicate (m + 3) 0 ++ [1, 1] =
            List.replicate (min x'.q m + 1) 0 ++
              (List.range j.val).flatMap (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
              List.replicate (x'.c j + 1) 1 ++ 0 :: tl0 := by
          by_cases h4 : j.val = 4
          · cases hrest' : (cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1] with
            | nil => rw [hrest'] at hnext0; simp at hnext0
            | cons a as =>
              rw [hrest'] at hnext0; simp at hnext0; subst hnext0
              refine ⟨as, ?_⟩
              rw [show encCfg m x' ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1] =
                encCfg m x' ++ 0 :: as by simpa [List.append_assoc] using congrArg (encCfg m x' ++ ·) hrest']
              unfold encCfg; simp [show j = 4 from Fin.ext h4, List.range_succ, List.append_assoc]
          · have hne_s : ∃ tl, encCfg m x' =
                List.replicate (min x'.q m + 1) 0 ++
                  (List.range j.val).flatMap (fun a => List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
                  List.replicate (x'.c j + 1) 1 ++ 0 :: tl := by
              unfold encCfg
              have hjc : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
              rcases hjc with h | h | h | h
              · have hj' : j = 0 := Fin.ext h; subst hj'
                rw [List.replicate_succ (n := m + 1)]
                refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x'.c 1 + 1) 1 ++
                  List.replicate (m + 2) 0 ++ List.replicate (x'.c 2 + 1) 1 ++
                  List.replicate (m + 2) 0 ++ List.replicate (x'.c 3 + 1) 1 ++
                  List.replicate (m + 2) 0 ++ List.replicate (x'.c 4 + 1) 1, by
                  simp [List.range_zero, List.append_assoc, List.replicate_succ]⟩
              · have hj' : j = 1 := Fin.ext h; subst hj'
                rw [List.replicate_succ (n := m + 1)]
                refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x'.c 2 + 1) 1 ++
                  List.replicate (m + 2) 0 ++ List.replicate (x'.c 3 + 1) 1 ++
                  List.replicate (m + 2) 0 ++ List.replicate (x'.c 4 + 1) 1, by
                  simp [List.range_succ, List.append_assoc, List.replicate_succ]⟩
              · have hj' : j = 2 := Fin.ext h; subst hj'
                rw [List.replicate_succ (n := m + 1)]
                refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x'.c 3 + 1) 1 ++
                  List.replicate (m + 2) 0 ++ List.replicate (x'.c 4 + 1) 1, by
                  simp [List.range_succ, List.append_assoc, List.replicate_succ]⟩
              · have hj' : j = 3 := Fin.ext h; subst hj'
                rw [List.replicate_succ (n := m + 1)]
                refine ⟨List.replicate (m + 1) 0 ++ List.replicate (x'.c 4 + 1) 1, by
                  simp [List.range_succ, List.append_assoc, List.replicate_succ]⟩
            obtain ⟨tl, htl⟩ := hne_s
            exact ⟨tl ++ ((cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]), by
              rw [show encCfg m x' ++ (cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1] =
                encCfg m x' ++ ((cs.drop (idx + 2)).flatMap (encCfg m) ++ List.replicate (m + 3) 0 ++ [1, 1]) by
                  simp [List.append_assoc], htl]
              simp [List.append_assoc]⟩
        rw [htl0] at ht_eq
        simp only [newPref, subst_append, subst_replicate_inl, hpHat, List.append_assoc] at ht_eq
        have ht1 := List.append_cancel_left ht_eq
        have ht1' :
            subst σ ((List.range j.val).flatMap fun a =>
              [Sum.inl 1, Sum.inr (5 + a)] ++ List.replicate (m + 2) (Sum.inl 0)) ++ (subst σ pr.2 ++ suff) =
            (List.range j.val).flatMap (fun a =>
              List.replicate (x'.c ⟨min a 4, by omega⟩ + 1) 1 ++ List.replicate (m + 2) 0) ++
              List.replicate (x'.c j + 1) 1 ++ 0 :: tl0 := by
          simpa only [List.append_assoc, List.cons_append] using ht1
        have hdrop := match_newPref_drop hu j.val (by omega) ht1'
        have hpref2 : subst σ pr.2 <+: List.replicate (ruleNext (rs j) (x.c j + 1)) 1 ++ 0 :: tl0 :=
          ⟨suff, by rw [← (hoks j).2]; exact hdrop⟩
        exact errPairs_sound (rs j) (x.c j + 1) (hoks j).1 pr hpr σ hu
          (by simpa using hparts j) hpref2
    cases hM : M[q]? with
    | none => simp [hM] at hti
    | some ins =>
      rw [hM] at hti
      cases ins with
      | inc j =>
        refine check_trans (min (q + 1) m + 1) (by omega) (fun i => if i = j then .inc else .same) ?_ hti
        intro x hxq _
        refine ⟨⟨q + 1, Function.update x.c j (x.c j + 1)⟩, by simp [CM.step, hxq, hM], rfl, ?_⟩
        intro i; by_cases hi : i = j <;> simp [hi, ruleNext]
      | dec j tgt =>
        rcases List.mem_append.1 hti with h | h
        · refine check_trans (min (q + 1) m + 1) (by omega) (fun i => if i = j then .zero else .same) ?_ h
          intro x hxq hok
          have hz : x.c j = 0 := by have := hok j; simp [ruleOk] at this; omega
          refine ⟨⟨q + 1, x.c⟩, by simp [CM.step, hxq, hM, hz], rfl, ?_⟩
          intro i; by_cases hi : i = j <;> simp [hi, hz, ruleNext]
        · refine check_trans (min tgt m + 1) (by omega) (fun i => if i = j then .dec else .same) ?_ h
          intro x hxq hok
          have hpos : x.c j ≠ 0 := by have := hok j; simp [ruleOk] at this; omega
          refine ⟨⟨tgt, Function.update x.c j (x.c j - 1)⟩, by simp [CM.step, hxq, hM, hpos], rfl, ?_⟩
          intro i; by_cases hi : i = j <;> simp [hi, ruleNext]; omega

end EpClose


/-! ### Part 11: Propositions 6 & 7, `Primrec` for `buildP`/`buildQ`, and `OMA.disproof` -/

namespace EpFinal

open OMA.S_erasing_pattern_language_equivalence Graham SwitchRows EpTests EpMain EpProof EpLem5 EpFin EpClose

lemma comm_one_implies_isAllOnes (w : List (Fin 2)) (h : w ++ [1] = [1] ++ w) :
    isAllOnes w := by
  induction w with
  | nil => intro _ ha; cases ha
  | cons a t ih =>
    simp only [List.cons_append, List.singleton_append, List.cons.injEq] at h
    have hh1 := h.1; subst hh1
    intro b hb
    rcases List.mem_cons.1 hb with rfl | ht
    · rfl
    · exact ih h.2 b ht

lemma subst_delZ_eq_of_no_z {σ : ℕ → List (Fin 2)} {r : Pattern 2} (hz : Sum.inr vz ∉ r) :
    subst σ (delZ r) = subst σ r := by
  unfold delZ
  have : r.filter (fun s => decide (s ≠ Sum.inr vz)) = r :=
    List.filter_eq_self.2 fun s hs => by
      simp only [decide_eq_true_eq]
      intro he; exact hz (he ▸ hs)
  rw [this]

lemma no_z_in_grps (ts : List Test) (ti ei : ℕ) (e : Pattern 2)
    (he : ∀ s ∈ e, s ≠ Sum.inr vz) :
    ∀ r ∈ groupRows ti ei e, Sum.inr vz ∉ r := by
  intro r hr
  simp only [groupRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    simp [vx, vz, vd, vU, vW, vStar, Nat.pair_eq_pair] <;>
    exact fun h => he _ h rfl

lemma no_z_in_patOfTest (ti : ℕ) (t : Test) : ∀ s ∈ patOfTest ti t, s ≠ Sum.inr vz := by
  intro s hs he; subst he
  simp only [patOfTest, List.mem_append, List.mem_map] at hs
  rcases hs with (h | ⟨x, _, hx⟩) | h
  · split_ifs at h <;> simp [vz, vCtx, Nat.pair_eq_pair] at h
  · cases x with
    | inl a => fin_cases a <;> simp [vz, vJ, vH, Nat.pair_eq_pair] at hx
    | inr u => simp [vz, vUvar, Nat.pair_eq_pair] at hx
  · split_ifs at h <;> simp [vz, vCtx, Nat.pair_eq_pair] at h

lemma no_z_in_testExprs (ti : ℕ) (t : Test) :
    ∀ e ∈ testExprs ti t, ∀ s ∈ e, s ≠ Sum.inr vz := by
  intro e he s hs hsz; subst hsz
  simp only [testExprs, List.mem_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | ⟨u, _, rfl | rfl⟩
  · exact no_z_in_patOfTest ti t _ hs rfl
  · simp [vz, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hs
  · simp [vz, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hs

lemma testExprs_all_inr (ti : ℕ) (t : Test) :
    ∀ e ∈ testExprs ti t, ∀ s ∈ e, ∃ v, s = Sum.inr v := by
  intro e he s hs
  simp only [testExprs, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at he
  rcases he with rfl | ⟨u, _, rfl | rfl⟩
  · simp only [patOfTest, List.mem_append, List.mem_map] at hs
    rcases hs with (h | ⟨x, _, rfl⟩) | h
    · split_ifs at h
      · simp at h; exact ⟨_, h⟩
      · simp at h
    · cases x with
      | inl a => fin_cases a <;> exact ⟨_, rfl⟩
      | inr u => exact ⟨_, rfl⟩
    · split_ifs at h
      · simp at h; exact ⟨_, h⟩
      · simp at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

lemma no_z_in_sel_and_grps (ts : List Test) (i : ℕ) (hi1 : 3 ≤ i)
    (hi2 : i < (allRowsP ts).length) : Sum.inr vz ∉ (allRowsP ts)[i]'hi2 := by
  intro hz
  have hmem : ∀ r ∈ (allRowsP ts).drop 3, Sum.inr vz ∉ r := by
    intro r hr
    have hdrop : (allRowsP ts).drop 3 =
        ([[Sum.inr vx] ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vH i)) ++ [Sum.inr vR, Sum.inr vR, Sum.inl 0, Sum.inr (vStar 3 1)],
          [Sum.inr (vStar 4 0), Sum.inl 1, Sum.inr vT, Sum.inr vT] ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vJ i)) ++ [Sum.inr vx],
          [Sum.inr (vStar 5 0), Sum.inr vx] ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vH i)) ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vJ i)) ++ [Sum.inr (vStar 5 1)],
          [Sum.inr (vStar 6 0), Sum.inr vx] ++ (List.range (ts.length + 1)).flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) ++ [Sum.inr (vStar 6 1)],
          [Sum.inr (vStar 7 0), Sum.inr vx] ++ (List.range (ts.length + 1)).reverse.flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) ++ [Sum.inr (vStar 7 1)],
          [Sum.inr (vStar 8 0), Sum.inl 1, Sum.inr vx, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inl 0, Sum.inr (vStar 8 1)],
          [Sum.inr vd, Sum.inr vx, Sum.inr (vH 0), Sum.inr vF, Sum.inl 0, Sum.inr (vStar 9 1)]] : List (Pattern 2)) ++
        (List.range ts.length).flatMap fun idx =>
          match ts[idx]? with
          | none => []
          | some t =>
            let es := testExprs (idx + 1) t
            (List.range es.length).flatMap fun ei =>
              match es[ei]? with
              | none => []
              | some e => groupRows (idx + 1) ei e := by
      unfold allRowsP; simp [List.append_assoc]
    rw [hdrop] at hr
    rcases List.mem_append.1 hr with hsel | hgrp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsel
      rcases hsel with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
          List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq, false_or, or_self] <;>
        intro h <;>
        simp [vx, vz, vd, vR, vT, vF, vH, vJ, vStar, Nat.pair_eq_pair] at h
    · simp only [List.mem_flatMap, List.mem_range] at hgrp
      obtain ⟨idx, hidx, hgrp⟩ := hgrp
      cases hti : ts[idx]? with
      | none => simp [hti] at hgrp
      | some t =>
        simp only [hti, List.mem_flatMap, List.mem_range] at hgrp
        obtain ⟨ei, hei, hgrp⟩ := hgrp
        cases he : (testExprs (idx + 1) t)[ei]? with
        | none => simp [he] at hgrp
        | some e =>
          simp only [he] at hgrp
          exact no_z_in_grps ts (idx + 1) ei e
            (no_z_in_testExprs (idx + 1) t e (List.mem_of_getElem? he)) r hgrp
  exact hmem _ (by
    have := List.getElem_drop (xs := allRowsP ts) (i := 3) (j := i - 3) (h := by simp; omega)
    have hidx : 3 + (i - 3) = i := by omega
    simp only [hidx] at this
    rw [← this]; exact List.getElem_mem _) hz

lemma lang_Q_subset_P (M : List CM.Instr) (S : List (Fin 2)) :
    ELang (buildQ M S) ⊆ ELang (buildP M S) := by
  rintro _ ⟨θ, rfl⟩
  refine ⟨fun v => if v = vz then [] else θ v, ?_⟩
  unfold buildQ delZ
  set p := buildP M S
  induction p with
  | nil => rfl
  | cons s t ih =>
    simp only [subst, List.filter_cons]
    by_cases hs : s = Sum.inr vz
    · subst hs; simpa [subst] using ih
    · have hd : decide (s ≠ Sum.inr vz) = true := decide_eq_true hs
      simp only [hd, ↓reduceIte, List.flatMap_cons]
      have ht : List.flatMap (fun s => Sum.elim (fun a => [a]) (fun v => if v = vz then [] else θ v) s) t =
          List.flatMap (fun s => Sum.elim (fun a => [a]) θ s) (t.filter (fun s => decide (s ≠ Sum.inr vz))) := ih
      rw [ht]
      cases s with
      | inl a => rfl
      | inr v =>
        have hv : v ≠ vz := fun he => hs (congrArg Sum.inr he)
        simp [hv]

lemma noZerosAbove_sigmaHalts_row {M : List CM.Instr} {D : List (Fin 2)}
    (hD : noZerosAbove (M.length + 4) D) (r : Pattern 2) :
    noZerosAbove ((M.length + 4) * r.length) (subst (sigmaHalts D) r) := by
  set K := M.length + 4
  have hK : 2 ≤ K := by omega
  induction r with
  | nil =>
    intro h; have h1 := List.IsInfix.length_le h; simp [subst] at h1
  | cons s t ih =>
    have hs : noZerosAbove K (Sum.elim (fun a => [a]) (sigmaHalts D) s) := by
      cases s with
      | inl a =>
        intro h; have h1 := List.IsInfix.length_le h; simp at h1
      | inr v =>
        simp only [Sum.elim_inr]
        unfold sigmaHalts
        split_ifs
        · intro h; have h1 := List.IsInfix.length_le h; simp at h1; omega
        · intro h; have h1 := List.IsInfix.length_le h; simp at h1; omega
        · exact hD
        · intro h; have h1 := List.IsInfix.length_le h; simp at h1
    have hmul : K * (s :: t).length = K + K * t.length := by simp [Nat.mul_succ]; omega
    rw [hmul]
    exact noZerosAbove_append hs ih

lemma totalLen_ge_length {rows : List (Pattern 2)} {r : Pattern 2} (hr : r ∈ rows) :
    r.length ≤ totalLen rows := by
  unfold totalLen
  induction rows with
  | nil => simp at hr
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hr with rfl | ht
    · omega
    · have := ih ht; omega

/-! #### Proposition 7: If `M` halts from `x0`, then `¬ (ELang P ⊆ ELang Q)` -/

theorem prop7_not_subset (M : List CM.Instr) (x0 : CM.Cfg) (hhalts : CM.Halts M x0) :
    ¬ (ELang (buildP M (List.replicate (M.length + 4) 0 ++ [1] ++ encCfg M.length x0 ++ [0])) ⊆
       ELang (buildQ M (List.replicate (M.length + 4) 0 ++ [1] ++ encCfg M.length x0 ++ [0]))) := by
  set m := M.length
  set S := List.replicate (m + 4) 0 ++ [1] ++ encCfg m x0 ++ [0]
  set ts := buildTests M S
  set n := ts.length
  set rows := allRowsP ts
  set lam := (m + 4) * totalLen rows + 1
  obtain ⟨cs, hhead, hhist⟩ := exists_history_of_halts hhalts
  set D := histWord M cs
  set σ := sigmaHalts D
  have hD0 : D.head? = some 0 := by unfold D histWord; rw [List.replicate_succ]; simp
  have hD1 : [1, 1] <:+ D := ⟨List.replicate (m + 4) 0 ++ [1] ++ cs.flatMap (encCfg m) ++
    List.replicate (m + 3) 0, by simp [D, histWord, m, List.append_assoc]⟩
  have hD_nb := histWord_noBorder M cs
  have hD_nz := noZerosAbove_histWord M cs
  have hσ := sigmaHalts_vals D
  intro hsub
  have hmem : subst σ (buildP M S) ∈ ELang (buildQ M S) := hsub ⟨σ, rfl⟩
  obtain ⟨θ, hθ⟩ := hmem
  -- Align every row!
  have halign : ∀ i (hi : i < rows.length),
      subst θ (delZ (rows[i]'hi)) = subst σ (rows[i]'hi) := by
    have hP : buildP M S = joinRows lam rows := rfl
    have hQ : buildQ M S = joinRows lam (rows.map delZ) := delZ_joinRows lam rows
    rw [hP, hQ] at hθ
    have h := sep_align (lam := lam) (rowsP := rows) (rowsQ := rows.map delZ)
      (by simp)
      (fun r hr => noZerosAbove_mono (by
        have hle := totalLen_ge_length hr
        change (M.length + 4) * r.length ≤ lam - 1
        have hlam_eq : lam - 1 = (M.length + 4) * totalLen rows := by
          dsimp only [lam, m]; omega
        rw [hlam_eq]
        exact Nat.mul_le_mul_left _ hle) (noZerosAbove_sigmaHalts_row hD_nz r))
      (by omega) hθ
    intro i hi; simpa using h i hi
  have hrow_eq (i : ℕ) (hi : i < rows.length) (hnoz : Sum.inr vz ∉ rows[i]'hi) :
      subst θ (rows[i]'hi) = subst σ (rows[i]'hi) := by
    rw [← subst_delZ_eq_of_no_z hnoz]; exact halign i hi
  have h10_lt : 10 ≤ rows.length := by
    change 10 ≤ (allRowsP ts).length
    unfold allRowsP
    rw [List.length_append, List.length_append]
    simp
  have h10_lt' : 10 ≤ (allRowsP ts).length := h10_lt
  -- Switch rows 0, 1, 2 -> Lemma 9: θ vx = []
  have hS1 : subst θ (delZ (rows[0]'(by omega))) = subst σ (rows[0]'(by omega)) := halign 0 (by omega)
  have hS2 : subst θ (delZ (rows[1]'(by omega))) = subst σ (rows[1]'(by omega)) := halign 1 (by omega)
  have hS3 : subst θ (delZ (rows[2]'(by omega))) = subst σ (rows[2]'(by omega)) := halign 2 (by omega)
  have hθx : θ vx = [] := by
    apply lemma9_theta_x (θ := θ)
    · refine ⟨θ (vStar 0 0), θ (vStar 0 1), ?_⟩
      have h0 : delZ (rows[0]'(by omega)) = [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] := by
        have hr0 : rows[0]'(by omega) = [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vz, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] := by
          change (allRowsP ts)[0]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
          simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_zero]
        rw [hr0]; simp [delZ, vx, vz, vA, vStar, Nat.pair_eq_pair]
      have hσ0 : subst σ (rows[0]'(by omega)) = [0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1] := by
        have hr0 : rows[0]'(by omega) = [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vz, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] := by
          change (allRowsP ts)[0]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
          simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_zero]
        rw [hr0]; simp [subst, σ, hσ]
      rw [h0, hσ0] at hS1; simpa [subst, List.append_assoc] using hS1
    · refine ⟨θ (vStar 1 0), θ (vStar 1 1), ?_⟩
      have h1 : delZ (rows[1]'(by omega)) = [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] := by
        have hr1 : rows[1]'(by omega) = [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vz, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] := by
          change (allRowsP ts)[1]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
          simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hr1]; simp [delZ, vx, vz, vB, vStar, Nat.pair_eq_pair]
      have hσ1 : subst σ (rows[1]'(by omega)) = [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1] := by
        have hr1 : rows[1]'(by omega) = [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vz, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] := by
          change (allRowsP ts)[1]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
          simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hr1]; simp [subst, σ, hσ]
      rw [h1, hσ1] at hS2; simpa [subst, List.append_assoc] using hS2
    · refine ⟨θ (vStar 2 0), θ (vStar 2 1), ?_⟩
      have h2 : delZ (rows[2]'(by omega)) = [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vB, Sum.inr (vStar 2 1)] := by
        have hr2 : rows[2]'(by omega) = [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vz, Sum.inr vB, Sum.inr (vStar 2 1)] := by
          change (allRowsP ts)[2]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
          simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hr2]; simp [delZ, vz, vA, vB, vStar, Nat.pair_eq_pair]
      have hσ2 : subst σ (rows[2]'(by omega)) = [0, 1] := by
        have hr2 : rows[2]'(by omega) = [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vz, Sum.inr vB, Sum.inr (vStar 2 1)] := by
          change (allRowsP ts)[2]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
          simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hr2]; simp [subst, σ, hσ]
      rw [h2, hσ2] at hS3; simpa [subst, List.append_assoc] using hS3
  -- Selector rows 3, 4, 5, 6, 7 -> Lemma 10
  have hsub_map (f : ℕ → ℕ) (ls : List ℕ) :
      subst θ (ls.map fun i => Sum.inr (f i)) = ls.flatMap (fun i => θ (f i)) := by
    induction ls with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons, List.flatMap_cons, subst, List.flatMap_cons]
      exact congrArg (θ (f a) ++ ·) ih
  have hsub_HJ (ls : List ℕ) :
      subst θ (ls.flatMap fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) =
        ls.flatMap (fun i => θ (vH i) ++ θ (vJ i)) := by
    induction ls with
    | nil => rfl
    | cons a t ih =>
      rw [List.flatMap_cons, List.flatMap_cons, subst_append, ih]
      simp [subst]
  have hσ_nil_map (f : ℕ → ℕ) (hf : ∀ i, σ (f i) = []) (ls : List ℕ) :
      subst σ (ls.map fun i => Sum.inr (f i)) = [] := by
    induction ls with
    | nil => rfl
    | cons a t ih => simp [subst, hf, ih]
  have hσ_nil_HJ (ls : List ℕ) :
      subst σ (ls.flatMap fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) = [] := by
    induction ls with
    | nil => rfl
    | cons a t ih =>
      rw [List.flatMap_cons, subst_append, ih]
      simp [subst, σ, hσ]
  have hσH : ∀ k, σ (vH k) = [] := hσ.2.2.2.2.2.2.2.2.1
  have hσJ : ∀ k, σ (vJ k) = [] := hσ.2.2.2.2.2.2.2.2.2.1
  have hT1 := hrow_eq 3 (by omega) (no_z_in_sel_and_grps ts 3 (by omega) (by omega))
  have hT2 := hrow_eq 4 (by omega) (no_z_in_sel_and_grps ts 4 (by omega) (by omega))
  have hT3 := hrow_eq 5 (by omega) (no_z_in_sel_and_grps ts 5 (by omega) (by omega))
  have hT4 := hrow_eq 6 (by omega) (no_z_in_sel_and_grps ts 6 (by omega) (by omega))
  have hT5 := hrow_eq 7 (by omega) (no_z_in_sel_and_grps ts 7 (by omega) (by omega))
  obtain ⟨i, hi_le, hHi, hJi, hothers⟩ := lemma10_selector (n := n) (θ := θ)
    (by
      refine ⟨θ (vStar 3 1), ?_⟩
      have hr3 : rows[3]'(by omega) = [Sum.inr vx] ++ (List.range (n + 1)).map (fun i => Sum.inr (vH i)) ++ [Sum.inr vR, Sum.inr vR, Sum.inl 0, Sum.inr (vStar 3 1)] := by
        change (allRowsP ts)[3]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
        simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero, n]
      rw [hr3] at hT1
      simp only [subst_append, hsub_map, hσ_nil_map _ hσH] at hT1
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, hθx, σ, hσ] at hT1
      simpa [List.append_assoc] using hT1)
    (by
      refine ⟨θ (vStar 4 0), ?_⟩
      have hr4 : rows[4]'(by omega) = [Sum.inr (vStar 4 0), Sum.inl 1, Sum.inr vT, Sum.inr vT] ++ (List.range (n + 1)).map (fun i => Sum.inr (vJ i)) ++ [Sum.inr vx] := by
        change (allRowsP ts)[4]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
        simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero, n]
      rw [hr4] at hT2
      simp only [subst_append, hsub_map, hσ_nil_map _ hσJ] at hT2
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, hθx, σ, hσ] at hT2
      simpa [List.append_assoc] using hT2)
    (by
      refine ⟨θ (vStar 5 0), θ (vStar 5 1), ?_⟩
      have hr5 : rows[5]'(by omega) = [Sum.inr (vStar 5 0), Sum.inr vx] ++ (List.range (n + 1)).map (fun i => Sum.inr (vH i)) ++ (List.range (n + 1)).map (fun i => Sum.inr (vJ i)) ++ [Sum.inr (vStar 5 1)] := by
        change (allRowsP ts)[5]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
        simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero, n]
      rw [hr5] at hT3
      simp only [subst_append, hsub_map, hσ_nil_map _ hσH, hσ_nil_map _ hσJ] at hT3
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, hθx, σ, hσ] at hT3
      simpa [List.append_assoc] using hT3)
    (by
      refine ⟨θ (vStar 6 0), θ (vStar 6 1), ?_⟩
      have hr6 : rows[6]'(by omega) = [Sum.inr (vStar 6 0), Sum.inr vx] ++ (List.range (n + 1)).flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) ++ [Sum.inr (vStar 6 1)] := by
        change (allRowsP ts)[6]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
        simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero, n]
      rw [hr6] at hT4
      simp only [subst_append, hsub_HJ, hσ_nil_HJ] at hT4
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, hθx, σ, hσ] at hT4
      simpa [List.append_assoc] using hT4)
    (by
      refine ⟨θ (vStar 7 0), θ (vStar 7 1), ?_⟩
      have hr7 : rows[7]'(by omega) = [Sum.inr (vStar 7 0), Sum.inr vx] ++ (List.range (n + 1)).reverse.flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) ++ [Sum.inr (vStar 7 1)] := by
        change (allRowsP ts)[7]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
        simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero, n]
      rw [hr7] at hT5
      simp only [subst_append, hsub_HJ, hσ_nil_HJ] at hT5
      simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, hθx, σ, hσ] at hT5
      simpa [List.append_assoc] using hT5)
  -- Row 8 (C0) and Row 9 (F)
  have hC0 := hrow_eq 8 (by omega) (no_z_in_sel_and_grps ts 8 (by omega) (by omega))
  have hC0' : [1] ++ (θ vd ++ θ vd ++ θ vd ++ θ vd) ++ [0] <:+: [1, 1, 0] ++ (D ++ D ++ D ++ D) ++ [0] := by
    refine ⟨θ (vStar 8 0), θ (vStar 8 1), ?_⟩
    have hr8 : rows[8]'(by omega) = [Sum.inr (vStar 8 0), Sum.inl 1, Sum.inr vx, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inl 0, Sum.inr (vStar 8 1)] := by
      change (allRowsP ts)[8]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
      simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [hr8] at hC0
    simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, hθx, σ, hσ] at hC0
    simpa [List.append_assoc] using hC0
  -- Group rows give Lemma 11 for every expression e in testExprs (idx + 1) t!
  have hgrp_eq : ∀ (idx : ℕ) (hidx : idx < ts.length) (ei : ℕ)
      (hei : ei < (testExprs (idx + 1) (ts[idx]'hidx)).length),
      let e := (testExprs (idx + 1) (ts[idx]'hidx))[ei]'hei
      θ vd = [] ∧ subst θ e = D := by
    intro idx hidx ei hei
    set t := ts[idx]'hidx
    set e := (testExprs (idx + 1) t)[ei]'hei
    have hmem_grp : ∀ r ∈ groupRows (idx + 1) ei e, r ∈ rows := by
      intro r hr
      unfold rows allRowsP
      apply List.mem_append_right
      refine List.mem_flatMap.2 ⟨idx, List.mem_range.2 hidx, ?_⟩
      rw [List.getElem?_eq_getElem hidx]
      refine List.mem_flatMap.2 ⟨ei, List.mem_range.2 hei, ?_⟩
      rw [List.getElem?_eq_getElem hei]
      exact hr
    have hσ_e : subst σ e = [] := by
      have he_mem : e ∈ testExprs (idx + 1) t := List.getElem_mem hei
      have hne_all : ∀ s ∈ e, s ≠ Sum.inr vx ∧ s ≠ Sum.inr vz ∧ s ≠ Sum.inr vd := by
        intro s hs
        refine ⟨?_, no_z_in_testExprs (idx + 1) t e he_mem s hs, ?_⟩
        · intro hx; subst hx
          simp only [testExprs, List.mem_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he_mem
          rcases he_mem with heq | ⟨u, _, heq | heq⟩
          · rw [heq] at hs; simp only [patOfTest, List.mem_append, List.mem_map] at hs
            rcases hs with (h | ⟨y, _, hy⟩) | h
            · split_ifs at h <;> simp [vx, vCtx, Nat.pair_eq_pair] at h
            · cases y with
              | inl a => fin_cases a <;> simp [vx, vJ, vH, Nat.pair_eq_pair] at hy
              | inr u => simp [vx, vUvar, Nat.pair_eq_pair] at hy
            · split_ifs at h <;> simp [vx, vCtx, Nat.pair_eq_pair] at h
          · rw [heq] at hs; simp [vx, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hs
          · rw [heq] at hs; simp [vx, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hs
        · intro hd; subst hd
          simp only [testExprs, List.mem_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he_mem
          rcases he_mem with heq | ⟨u, _, heq | heq⟩
          · rw [heq] at hs; simp only [patOfTest, List.mem_append, List.mem_map] at hs
            rcases hs with (h | ⟨y, _, hy⟩) | h
            · split_ifs at h <;> simp [vd, vCtx, Nat.pair_eq_pair] at h
            · cases y with
              | inl a => fin_cases a <;> simp [vd, vJ, vH, Nat.pair_eq_pair] at hy
              | inr u => simp [vd, vUvar, Nat.pair_eq_pair] at hy
            · split_ifs at h <;> simp [vd, vCtx, Nat.pair_eq_pair] at h
          · rw [heq] at hs; simp [vd, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hs
          · rw [heq] at hs; simp [vd, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hs
      have h_inr := testExprs_all_inr (idx + 1) t e he_mem
      have haux : ∀ (l : Pattern 2),
          (∀ s ∈ l, s ≠ Sum.inr vx ∧ s ≠ Sum.inr vz ∧ s ≠ Sum.inr vd) →
          (∀ s ∈ l, ∃ v, s = Sum.inr v) → subst σ l = [] := by
        intro l hne' hinr'
        induction l with
        | nil => rfl
        | cons s r ih =>
          have hs' := hne' s (List.mem_cons_self ..)
          have hsi := hinr' s (List.mem_cons_self ..)
          have hr' := ih (fun a ha => hne' a (List.mem_cons_of_mem _ ha))
            (fun a ha => hinr' a (List.mem_cons_of_mem _ ha))
          rw [subst, List.flatMap_cons]
          change _ ++ subst σ r = []
          rw [hr', List.append_nil]
          obtain ⟨v, rfl⟩ := hsi
          have hvx : v ≠ vx := fun h => hs'.1 (congrArg Sum.inr h)
          have hvz : v ≠ vz := fun h => hs'.2.1 (congrArg Sum.inr h)
          have hvd : v ≠ vd := fun h => hs'.2.2 (congrArg Sum.inr h)
          simp [σ, sigmaHalts, hvx, hvz, hvd]
      exact haux e hne_all h_inr
    have hrow_in (r : Pattern 2) (hr : r ∈ groupRows (idx + 1) ei e) :
        subst θ r = subst σ r := by
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (hmem_grp r hr)
      rw [← hje]
      refine hrow_eq j hj ?_
      rw [hje]
      exact no_z_in_grps ts (idx + 1) ei e (no_z_in_testExprs (idx + 1) t e (List.getElem_mem hei)) r hr
    have hC1 := hrow_in
      ([Sum.inr vd, Sum.inr vx] ++ e ++ [Sum.inr (vU (idx + 1) ei), Sum.inl 1,
        Sum.inr (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei))) 1)]) (by simp [groupRows])
    have hC3 := hrow_in
      ([Sum.inr (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 1))) 0), Sum.inl 1,
        Sum.inr (vW (idx + 1) ei)] ++ e ++ [Sum.inr vx, Sum.inr vd]) (by simp [groupRows])
    have hC5 := hrow_in
      ([Sum.inr vx, Sum.inr (vU (idx + 1) ei), Sum.inl 1,
        Sum.inr (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 2))) 1)]) (by simp [groupRows])
    have hσU : σ (vU (idx + 1) ei) = [] := by simp [σ, sigmaHalts, vx, vz, vd, vU, Nat.pair_eq_pair]
    have hσW : σ (vW (idx + 1) ei) = [] := by simp [σ, sigmaHalts, vx, vz, vd, vW, Nat.pair_eq_pair]
    exact lemma11_d_and_e hD0 hD1 hD_nb hC0'
      ⟨θ (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei))) 1), by
        rw [subst_append, subst_append, subst_append, subst_append, hσ_e] at hC1
        have hθ1 : subst θ [Sum.inr vd, Sum.inr vx] = θ vd := by simp [subst, hθx]
        have hθ2 : subst θ [Sum.inr (vU (idx + 1) ei), Sum.inl 1,
            Sum.inr (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei))) 1)] =
            θ (vU (idx + 1) ei) ++ [1] ++ θ (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei))) 1) := by
          simp [subst, List.append_assoc]
        have hσ1 : subst σ [Sum.inr vd, Sum.inr vx] = D ++ [1, 0] := by simp [subst, σ, hσ]
        have hσ2 : subst σ [Sum.inr (vU (idx + 1) ei), Sum.inl 1,
            Sum.inr (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei))) 1)] = [1] := by
          simp [subst, σ, hσ, hσU]
        rw [hθ1, hθ2, hσ1, hσ2] at hC1
        simpa only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hC1⟩
      ⟨θ (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 1))) 0), by
        rw [subst_append, subst_append, subst_append, subst_append, hσ_e] at hC3
        have hθ1 : subst θ [Sum.inr (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 1))) 0), Sum.inl 1,
            Sum.inr (vW (idx + 1) ei)] =
            θ (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 1))) 0) ++ [1] ++ θ (vW (idx + 1) ei) := by
          simp [subst, List.append_assoc]
        have hθ2 : subst θ [Sum.inr vx, Sum.inr vd] = θ vd := by simp [subst, hθx]
        have hσ1 : subst σ [Sum.inr (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 1))) 0), Sum.inl 1,
            Sum.inr (vW (idx + 1) ei)] = [1] := by simp [subst, σ, hσ, hσW]
        have hσ2 : subst σ [Sum.inr vx, Sum.inr vd] = [1, 0] ++ D := by simp [subst, σ, hσ]
        rw [hθ1, hθ2, hσ1, hσ2] at hC3
        simpa only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hC3⟩
      ⟨θ (vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 2))) 1), by
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
          List.append_nil, hθx, σ, hσ, hσU] at hC5
        simpa [List.append_assoc] using hC5⟩
  have hts_pos : 0 < ts.length := by unfold ts buildTests; simp
  have hθd : θ vd = [] := (hgrp_eq 0 hts_pos 0 (by simp [testExprs])).1
  have hi_ne0 : i ≠ 0 := by
    intro hi0; subst hi0
    have hF := hrow_eq 9 (by omega) (no_z_in_sel_and_grps ts 9 (by omega) (by omega))
    have hr9 : rows[9]'(by omega) = [Sum.inr vd, Sum.inr vx, Sum.inr (vH 0), Sum.inr vF, Sum.inl 0, Sum.inr (vStar 9 1)] := by
      change (allRowsP ts)[9]'(Nat.lt_of_lt_of_le (by omega) h10_lt') = _
      simp only [allRowsP, List.append_assoc, List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [hr9] at hF
    simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil, hθx, hθd, hHi, hσ] at hF
    have h1 := congrArg List.head? hF
    have hL : ([] ++ ([] ++ ([1] ++ (θ vF ++ ([0] ++ θ (vStar 9 1)))))).head? = some 1 := rfl
    have hR : (σ vd ++ (σ vx ++ (σ (vH 0) ++ (σ vF ++ ([0] ++ σ (vStar 9 1)))))).head? = some 0 := by
      simp only [σ, hσ]
      rw [List.head?_append_of_ne_nil _ (by intro h; rw [h] at hD0; simp at hD0), hD0]
    rw [hL, hR] at h1; cases h1
  have hi_pos : 1 ≤ i := by omega
  set idx := i - 1
  have hidx_lt : idx < ts.length := by omega
  have hti_eq : idx + 1 = i := by omega
  set t := ts[idx]'hidx_lt
  have hpat_eq : subst θ (patOfTest i t) = D := by
    have := (hgrp_eq idx hidx_lt 0 (by simp [testExprs])).2
    simpa [testExprs, hti_eq] using this
  -- Every unary var u in t.body satisfies isAllOnes (θ (vUvar i u))!
  have hunary : ∀ u, Sum.inr u ∈ t.body → isAllOnes (θ (vUvar i u)) := by
    intro u hu
    have hu_mem : u ∈ unaryOccs t.body := by
      simp only [unaryOccs, List.mem_filterMap]; exact ⟨Sum.inr u, hu, rfl⟩
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem (by
      unfold testExprs
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨u, hu_mem, by simp⟩) :
      [Sum.inr (vG i u), Sum.inr (vUvar i u), Sum.inr (vH i), Sum.inr (vN i u)] ∈ testExprs i t)
    have he1 : θ (vG i u) ++ θ (vUvar i u) ++ [1] ++ θ (vN i u) = D := by
      have := (hgrp_eq idx hidx_lt j (by simpa [hti_eq] using hj)).2
      simp only [hti_eq] at this; rw [hje] at this
      simpa [subst, hHi, List.append_assoc] using this
    obtain ⟨j2, hj2, hje2⟩ := List.getElem_of_mem (by
      unfold testExprs
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨u, hu_mem, by simp⟩) :
      [Sum.inr (vG i u), Sum.inr (vH i), Sum.inr (vUvar i u), Sum.inr (vN i u)] ∈ testExprs i t)
    have he2 : θ (vG i u) ++ [1] ++ θ (vUvar i u) ++ θ (vN i u) = D := by
      have := (hgrp_eq idx hidx_lt j2 (by simpa [hti_eq] using hj2)).2
      simp only [hti_eq] at this; rw [hje2] at this
      simpa [subst, hHi, List.append_assoc] using this
    have hcomm1 := List.append_cancel_left (by simpa [List.append_assoc] using he1.trans he2.symm :
      θ (vG i u) ++ ((θ (vUvar i u) ++ [1]) ++ θ (vN i u)) =
      θ (vG i u) ++ (([1] ++ θ (vUvar i u)) ++ θ (vN i u)))
    have hcomm := List.append_cancel_right hcomm1
    exact comm_one_implies_isAllOnes (θ (vUvar i u)) hcomm
  -- Build Sat t D!
  have hsat : Sat t D := by
    classical
    refine ⟨if t.hasL then θ (vCtx i 0) else [],
      if t.hasR then θ (vCtx i 1) else [],
      fun u => if Sum.inr u ∈ t.body then θ (vUvar i u) else [],
      fun h => by simp [h], fun h => by simp [h],
      (fun u => by dsimp only; split_ifs with hu; exact hunary u hu; exact fun _ hm => by cases hm), ?_⟩
    rw [← hpat_eq]; unfold patOfTest
    simp only [subst_append]
    congr 1
    · congr 1
      · cases t.hasL <;> simp [subst]
      · have hbody_eq (b : Pattern 2) (hb : ∀ u, Sum.inr u ∈ b → Sum.inr u ∈ t.body) :
            subst (fun u => if Sum.inr u ∈ t.body then θ (vUvar i u) else []) b =
            subst θ (b.map fun s => match s with
              | Sum.inl 0 => Sum.inr (vJ i)
              | Sum.inl 1 => Sum.inr (vH i)
              | Sum.inr u => Sum.inr (vUvar i u)) := by
          induction b with
          | nil => rfl
          | cons s r ih =>
            rw [List.map_cons, subst, List.flatMap_cons, subst, List.flatMap_cons]
            refine congrArg₂ (· ++ ·) ?_ (ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)))
            cases s with
            | inl a => fin_cases a <;> simp [hHi, hJi]
            | inr u => simp [hb u (List.mem_cons_self ..)]
        exact hbody_eq t.body (fun _ h => h)
    · cases t.hasR <;> simp [subst]
  exact histWord_no_test M x0 cs hhead hhist t (List.getElem_mem hidx_lt) hsat

end EpFinal


/-! ### Part 12: Proposition 6, `Primrec` for `buildP`/`buildQ`, and `OMA.disproof` -/

namespace EpFinal

open OMA.S_erasing_pattern_language_equivalence Graham SwitchRows EpTests EpMain EpProof EpLem5 EpFin EpClose

lemma subst_joinRows_eq {lam : ℕ} {rowsP rowsQ : List (Pattern 2)} {σ θ : ℕ → List (Fin 2)}
    (heq : List.Forall₂ (fun rQ rP => subst θ rQ = subst σ rP) rowsQ rowsP) :
    subst θ (joinRows lam rowsQ) = subst σ (joinRows lam rowsP) := by
  have hsub_sep (τ : ℕ → List (Fin 2)) : subst τ (sepPat lam) = [1] ++ List.replicate lam 0 ++ [1] := by
    simp only [sepPat, subst_append, subst_replicate_inl]; simp [subst]
  unfold joinRows
  induction heq with
  | nil => simp [hsub_sep]
  | cons hr _ ih =>
    rename_i rQ rP rsQ rsP
    simp only [List.flatMap_cons, List.append_assoc, subst_append, hsub_sep] at ih ⊢
    rw [hr, ← ih]

lemma forall2_map_delZ {rows : List (Pattern 2)} {σ θ : ℕ → List (Fin 2)}
    (h : ∀ r ∈ rows, subst θ (delZ r) = subst σ r) :
    List.Forall₂ (fun rQ rP => subst θ rQ = subst σ rP) (rows.map delZ) rows := by
  induction rows with
  | nil => exact List.Forall₂.nil
  | cons r rs ih =>
    exact List.Forall₂.cons (h r (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma no_z_in_row_of_ge3 (ts : List Test) (r : Pattern 2) (hr : r ∈ (allRowsP ts).drop 3) :
    Sum.inr vz ∉ r := by
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hr
  have hlen : 3 + j < (allRowsP ts).length := by simp at hj; omega
  have heq : (allRowsP ts)[3 + j]'hlen = r := by
    rw [← List.getElem_drop (xs := allRowsP ts) (i := 3) (j := j) (h := by simp; omega)]; exact hje
  rw [← heq]
  exact no_z_in_sel_and_grps ts (3 + j) (by omega) hlen

lemma not_vStar_of_unpair_ne {v : ℕ} (h : (Nat.unpair v).1 ≠ 2) :
    ∀ ri side, v ≠ vStar ri side := by
  intro ri side he; subst he; simp [vStar] at h

lemma nat_pair_10_gt_9 (y : ℕ) : 9 < Nat.pair 10 y := by
  unfold Nat.pair
  split_ifs with h
  · have : 100 ≤ y * y := by nlinarith
    omega
  · omega

def withStars (base : ℕ → List (Fin 2)) (sL sR : ℕ → List (Fin 2)) (v : ℕ) : List (Fin 2) :=
  if (Nat.unpair v).1 = 2 then
    let p := Nat.unpair (Nat.unpair v).2
    if p.2 = 0 then sL p.1 else sR p.1
  else base v

lemma withStars_star0 (base sL sR : ℕ → List (Fin 2)) (ri : ℕ) :
    withStars base sL sR (vStar ri 0) = sL ri := by
  simp [withStars, vStar]

lemma withStars_star1 (base sL sR : ℕ → List (Fin 2)) (ri : ℕ) :
    withStars base sL sR (vStar ri 1) = sR ri := by
  simp [withStars, vStar]

lemma withStars_base (base sL sR : ℕ → List (Fin 2)) {v : ℕ} (h : (Nat.unpair v).1 ≠ 2) :
    withStars base sL sR v = base v := by
  simp [withStars, h]

lemma subst_eq_of_eq_on {σ₁ σ₂ : ℕ → List (Fin 2)} {p : Pattern 2}
    (h : ∀ v, Sum.inr v ∈ p → σ₁ v = σ₂ v) : subst σ₁ p = subst σ₂ p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
    simp only [subst, List.flatMap_cons]
    congr 1
    · cases s with
      | inl _ => rfl
      | inr v => exact h v (List.mem_cons_self ..)
    · exact ih fun v hv => h v (List.mem_cons_of_mem _ hv)

lemma no_star_in_patOfTest (ti : ℕ) (t : Test) :
    ∀ v, Sum.inr v ∈ patOfTest ti t → (Nat.unpair v).1 ≠ 2 := by
  intro v hv
  simp only [patOfTest, List.mem_append, List.mem_map] at hv
  rcases hv with (h | ⟨x, _, hx⟩) | h
  · split_ifs at h
    · simp at h; subst h; simp [vCtx]
    · simp at h
  · cases x with
    | inl a => fin_cases a <;> (simp at hx; subst hx; simp [vJ, vH])
    | inr u => simp at hx; subst hx; simp [vUvar]
  · split_ifs at h
    · simp at h; subst h; simp [vCtx]
    · simp at h

lemma no_star_in_testExprs (ti : ℕ) (t : Test) :
    ∀ e ∈ testExprs ti t, ∀ v, Sum.inr v ∈ e → (Nat.unpair v).1 ≠ 2 := by
  intro e he v hv
  simp only [testExprs, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at he
  rcases he with rfl | ⟨u, _, rfl | rfl⟩
  · exact no_star_in_patOfTest ti t v hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [vG, vUvar, vH, vN]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [vG, vUvar, vH, vN]

lemma no_switch_vars_in_drop3 (ts : List Test) (r : Pattern 2) (hr : r ∈ (allRowsP ts).drop 3) :
    Sum.inr vA ∉ r ∧ Sum.inr vB ∉ r ∧
    Sum.inr (vStar 0 0) ∉ r ∧ Sum.inr (vStar 0 1) ∉ r ∧
    Sum.inr (vStar 1 0) ∉ r ∧ Sum.inr (vStar 1 1) ∉ r ∧
    Sum.inr (vStar 2 0) ∉ r ∧ Sum.inr (vStar 2 1) ∉ r := by
  have hdrop : (allRowsP ts).drop 3 =
      ([[Sum.inr vx] ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vH i)) ++ [Sum.inr vR, Sum.inr vR, Sum.inl 0, Sum.inr (vStar 3 1)],
        [Sum.inr (vStar 4 0), Sum.inl 1, Sum.inr vT, Sum.inr vT] ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vJ i)) ++ [Sum.inr vx],
        [Sum.inr (vStar 5 0), Sum.inr vx] ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vH i)) ++ (List.range (ts.length + 1)).map (fun i => Sum.inr (vJ i)) ++ [Sum.inr (vStar 5 1)],
        [Sum.inr (vStar 6 0), Sum.inr vx] ++ (List.range (ts.length + 1)).flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) ++ [Sum.inr (vStar 6 1)],
        [Sum.inr (vStar 7 0), Sum.inr vx] ++ (List.range (ts.length + 1)).reverse.flatMap (fun i => [Sum.inr (vH i), Sum.inr (vJ i)]) ++ [Sum.inr (vStar 7 1)],
        [Sum.inr (vStar 8 0), Sum.inl 1, Sum.inr vx, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inl 0, Sum.inr (vStar 8 1)],
        [Sum.inr vd, Sum.inr vx, Sum.inr (vH 0), Sum.inr vF, Sum.inl 0, Sum.inr (vStar 9 1)]] : List (Pattern 2)) ++
      (List.range ts.length).flatMap fun idx =>
        match ts[idx]? with
        | none => []
        | some t =>
          let es := testExprs (idx + 1) t
          (List.range es.length).flatMap fun ei =>
            match es[ei]? with
            | none => []
            | some e => groupRows (idx + 1) ei e := by
    unfold allRowsP; simp [List.append_assoc]
  rw [hdrop] at hr
  have hcheck : ∀ v, v = vA ∨ v = vB ∨ v = vStar 0 0 ∨ v = vStar 0 1 ∨
      v = vStar 1 0 ∨ v = vStar 1 1 ∨ v = vStar 2 0 ∨ v = vStar 2 1 → Sum.inr v ∉ r := by
    intro v hv hmem
    rcases List.mem_append.1 hr with hsel | hgrp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsel
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rcases hsel with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [vx, vd, vA, vB, vR, vT, vF, vH, vJ, vStar, Nat.pair_eq_pair] at hmem)
    · simp only [List.mem_flatMap, List.mem_range] at hgrp
      obtain ⟨idx, _, hgrp⟩ := hgrp
      cases hti : ts[idx]? with
      | none => simp [hti] at hgrp
      | some t =>
        simp only [hti, List.mem_flatMap, List.mem_range] at hgrp
        obtain ⟨ei, _, hgrp⟩ := hgrp
        cases he : (testExprs (idx + 1) t)[ei]? with
        | none => simp [he] at hgrp
        | some e =>
          simp only [he, groupRows, List.mem_cons, List.not_mem_nil, or_false] at hgrp
          have hno_e : Sum.inr v ∉ e := by
            intro hve
            have hne2 := no_star_in_testExprs (idx + 1) t e (List.mem_of_getElem? he) v hve
            have he_mem : e ∈ testExprs (idx + 1) t := List.mem_of_getElem? he
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [testExprs, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at he_mem
              rcases he_mem with rfl | ⟨u, _, rfl | rfl⟩
              · simp only [patOfTest, List.mem_append, List.mem_map] at hve
                rcases hve with (h | ⟨x, _, hx⟩) | h
                · split_ifs at h <;> simp [vA, vCtx, Nat.pair_eq_pair] at h
                · cases x with
                  | inl a => fin_cases a <;> simp [vA, vJ, vH, Nat.pair_eq_pair] at hx
                  | inr u => simp [vA, vUvar, Nat.pair_eq_pair] at hx
                · split_ifs at h <;> simp [vA, vCtx, Nat.pair_eq_pair] at h
              · simp [vA, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hve
              · simp [vA, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hve
            · simp only [testExprs, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at he_mem
              rcases he_mem with rfl | ⟨u, _, rfl | rfl⟩
              · simp only [patOfTest, List.mem_append, List.mem_map] at hve
                rcases hve with (h | ⟨x, _, hx⟩) | h
                · split_ifs at h <;> simp [vB, vCtx, Nat.pair_eq_pair] at h
                · cases x with
                  | inl a => fin_cases a <;> simp [vB, vJ, vH, Nat.pair_eq_pair] at hx
                  | inr u => simp [vB, vUvar, Nat.pair_eq_pair] at hx
                · split_ifs at h <;> simp [vB, vCtx, Nat.pair_eq_pair] at h
              · simp [vB, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hve
              · simp [vB, vG, vUvar, vH, vN, Nat.pair_eq_pair] at hve
            · exact hne2 (by simp [vStar])
            · exact hne2 (by simp [vStar])
            · exact hne2 (by simp [vStar])
            · exact hne2 (by simp [vStar])
            · exact hne2 (by simp [vStar])
            · exact hne2 (by simp [vStar])
          have hgt : ∀ k, 9 < Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + k)) := fun _ => nat_pair_10_gt_9 _
          have hne_v : v ≠ vx ∧ v ≠ vd ∧ v ≠ vU (idx + 1) ei ∧ v ≠ vW (idx + 1) ei ∧
              ∀ k, v ≠ vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + k))) 0 ∧
                   v ≠ vStar (Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + k))) 1 := by
            rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (refine ⟨by simp [vA, vB, vx, vStar, Nat.pair_eq_pair],
                by simp [vA, vB, vd, vStar, Nat.pair_eq_pair],
                by simp [vA, vB, vU, vStar, Nat.pair_eq_pair],
                by simp [vA, vB, vW, vStar, Nat.pair_eq_pair],
                fun k => ⟨?_, ?_⟩⟩ <;>
                simp only [vA, vB, vStar, ne_eq, Nat.pair_eq_pair] <;>
                intro h <;> (have := hgt k; omega))
          obtain ⟨hvx, hvd, hvU, hvW, hvs⟩ := hne_v
          rcases hgrp with rfl | rfl | rfl
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              Sum.inr.injEq, reduceCtorEq, false_or] at hmem
            rcases hmem with ((h | h) | h) | h | h
            · exact hvd h
            · exact hvx h
            · exact hno_e h
            · exact hvU h
            · exact (hvs 0).2 h
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              Sum.inr.injEq, reduceCtorEq, false_or] at hmem
            rcases hmem with ((h | h) | h) | h | h
            · exact (hvs 1).1 h
            · exact hvW h
            · exact hno_e h
            · exact hvx h
            · exact hvd h
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              Sum.inr.injEq, reduceCtorEq, false_or] at hmem
            rcases hmem with h | h | h
            · exact hvx h
            · exact hvU h
            · exact (hvs 2).2 h
  exact ⟨hcheck vA (by simp), hcheck vB (by simp),
    hcheck (vStar 0 0) (by simp), hcheck (vStar 0 1) (by simp),
    hcheck (vStar 1 0) (by simp), hcheck (vStar 1 1) (by simp),
    hcheck (vStar 2 0) (by simp), hcheck (vStar 2 1) (by simp)⟩

/-! #### Proposition 6: If `M` does not halt from `x0`, then `ELang P ⊆ ELang Q` -/

open Classical in
set_option maxHeartbeats 1200000 in
theorem prop6_subset (M : List CM.Instr) (x0 : CM.Cfg) (hnohalt : ¬ CM.Halts M x0) :
    ELang (buildP M (List.replicate (M.length + 4) 0 ++ [1] ++ encCfg M.length x0 ++ [0])) ⊆
    ELang (buildQ M (List.replicate (M.length + 4) 0 ++ [1] ++ encCfg M.length x0 ++ [0])) := by
  set m := M.length
  set S := List.replicate (m + 4) 0 ++ [1] ++ encCfg m x0 ++ [0]
  set ts := buildTests M S
  set n := ts.length
  set rows := allRowsP ts
  set lam := (m + 4) * totalLen rows + 1
  rintro _ ⟨σ, rfl⟩
  have hPQ : buildQ M S = joinRows lam (rows.map delZ) := delZ_joinRows lam rows
  change subst σ (joinRows lam rows) ∈ ELang (buildQ M S)
  rw [hPQ]
  set w := σ vx
  set δ := σ vd
  have hrow_match_of_all : ∀ θ : ℕ → List (Fin 2),
      (∀ r ∈ rows, subst θ (delZ r) = subst σ r) →
      ∃ θ', subst θ' (joinRows lam (rows.map delZ)) = subst σ (joinRows lam rows) :=
    fun θ h => ⟨θ, subst_joinRows_eq (forall2_map_delZ h)⟩
  -- Split by whether w contains both 0 and 1!
  by_cases hboth : (0 : Fin 2) ∈ w ∧ (1 : Fin 2) ∈ w
  · -- Case 2: w contains both 0 and 1
    obtain ⟨h0w, h1w⟩ := hboth
    have hw_ne : w ≠ [] := by intro h; rw [h] at h0w; simp at h0w
    set a := leadRun 1 w
    set b := leadRun 0 w.reverse
    set p := leadRun 0 w
    have ha_lt : a < w.length := by
      by_contra hge
      obtain ⟨hsp, _⟩ := leadRun_spec 1 w
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge), List.append_nil] at hsp
      have : (0 : Fin 2) ∈ List.replicate a 1 := by rw [← hsp]; exact h0w
      simp at this
    have hb_lt : b < w.length := by
      by_contra hge
      obtain ⟨hsp, _⟩ := leadRun_spec 0 w.reverse
      rw [List.drop_eq_nil_of_le (by simp; omega), List.append_nil] at hsp
      have : (1 : Fin 2) ∈ List.replicate b 0 := by rw [← hsp]; exact List.mem_reverse.2 h1w
      simp at this
    have hp_lt : p < w.length := by
      by_contra hge
      obtain ⟨hsp, _⟩ := leadRun_spec 0 w
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge), List.append_nil] at hsp
      have : (1 : Fin 2) ∈ List.replicate p 0 := by rw [← hsp]; exact h1w
      simp at this
    have hw_a : List.replicate a 1 ++ [0] <+: w := by
      obtain ⟨hsp, hne⟩ := leadRun_spec 1 w
      have hval : w[a]'ha_lt = 0 := fin2_ne_one (hne ha_lt)
      refine ⟨w.drop (a + 1), ?_⟩
      rw [List.drop_eq_getElem_cons ha_lt, hval] at hsp
      simpa [List.append_assoc] using hsp.symm
    have hw_b : [1] ++ List.replicate b 0 <:+ w := by
      obtain ⟨hsp, hne⟩ := leadRun_spec 0 w.reverse
      have hlt' : b < w.reverse.length := by simp [hb_lt]
      have hval : w.reverse[b]'hlt' = 1 := fin2_ne_zero (hne hlt')
      refine ⟨(w.reverse.drop (b + 1)).reverse, ?_⟩
      have h := congrArg List.reverse hsp
      rw [List.drop_eq_getElem_cons hlt', hval] at h
      simpa [List.append_assoc] using h.symm
    have hw_p : List.replicate p 0 ++ [1] <+: w := by
      obtain ⟨hsp, hne⟩ := leadRun_spec 0 w
      have hval : w[p]'hp_lt = 1 := fin2_ne_zero (hne hp_lt)
      refine ⟨w.drop (p + 1), ?_⟩
      rw [List.drop_eq_getElem_cons hp_lt, hval] at hsp
      simpa [List.append_assoc] using hsp.symm
    -- Choose index i ≤ n and satisfaction data!
    have hts_pos : 0 < n := by unfold n ts buildTests; simp
    have ht0_eq : ts[0]'hts_pos = t1 := rfl
    have hchoose_i : ∃ (i : ℕ) (hi_le : i ≤ n),
        (i = 0 → a % 2 = 0 ∨ δ = [] ∨ δ.head? = some 1) ∧
        (∀ hi : 1 ≤ i,
          let hi' : i - 1 < n := by omega
          let t := ts[i - 1]'hi'
          (a % 2 = 1 ∧ b % 2 = 0 ∧ i = 1) ∨
          (a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ i = 1 ∧ δ.getLast? = some 0) ∨
          (a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧ Sat t δ)) := by
      by_cases ha_ev : a % 2 = 0
      · exact ⟨0, Nat.zero_le _, fun _ => Or.inl ha_ev, fun hi => by omega⟩
      · have ha_odd : a % 2 = 1 := by omega
        by_cases hb_ev : b % 2 = 0
        · exact ⟨1, by omega, fun h => by omega, fun _ => Or.inl ⟨ha_odd, hb_ev, rfl⟩⟩
        · have hb_odd : b % 2 = 1 := by omega
          cases hδh : δ.head? with
          | none =>
            have hδnil : δ = [] := List.head?_eq_none_iff.1 hδh
            exact ⟨0, Nat.zero_le _, fun _ => Or.inr (Or.inl hδnil), fun hi => by omega⟩
          | some c =>
            fin_cases c
            · -- δ starts with 0
              have hδh0 : δ.head? = some 0 := by simpa using hδh
              have hδne : δ ≠ [] := by intro h; rw [h] at hδh0; simp at hδh0
              cases hδl : δ.getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.1 hδl) hδne
              | some d =>
                fin_cases d
                · exact ⟨1, by omega, fun h => by omega, fun _ => Or.inr (Or.inl ⟨ha_odd, hb_odd, by simpa using hδh0, rfl, by simpa using hδl⟩)⟩
                · -- δ starts with 0 and ends with 1 -> by halts_of_no_test contrapositive, some t ∈ ts satisfies δ!
                  have hδl1 : δ.getLast? = some 1 := by simpa using hδl
                  have hex : ∃ t ∈ ts, Sat t δ := by
                    by_contra hnone
                    push_neg at hnone
                    exact hnohalt (halts_of_no_test M x0 δ hδh0 hδl1 hnone)
                  obtain ⟨t, ht_mem, hsat⟩ := hex
                  obtain ⟨idx, hidx, hteq⟩ := List.getElem_of_mem ht_mem
                  refine ⟨idx + 1, by omega, fun h => by omega, fun _ => ?_⟩
                  right; right
                  refine ⟨ha_odd, hb_odd, by simpa using hδh0, by simpa using hδl1, ?_⟩
                  simpa [show idx + 1 - 1 = idx by omega, hteq] using hsat
            · exact ⟨0, Nat.zero_le _, fun _ => Or.inr (Or.inr (by simpa using hδh)), fun hi => by omega⟩
    obtain ⟨i, hi_le, hi0_spec, hipos_spec⟩ := hchoose_i
    -- Helper data for row F (row 9): θ(h0) ++ qF_mid ++ [0] <+: δ ++ w
    have hH0_val_eq : (if i = 0 ∧ a % 2 = 1 then ([1] : List (Fin 2)) else []) =
        (if 0 = i ∧ a % 2 = 1 then [1] else []) := by simp [eq_comm]
    have hF_ex : ∃ qF0 qF : List (Fin 2),
        (if 0 = i ∧ a % 2 = 1 then ([1] : List (Fin 2)) else []) ++ qF0 ++ [0] ++ qF = δ ++ w := by
      by_cases hc : 0 = i ∧ a % 2 = 1
      · simp only [hc, and_self, ↓reduceIte]
        have hδ_ok : δ = [] ∨ δ.head? = some 1 := by
          rcases hi0_spec hc.1.symm with h | h | h
          · omega
          · exact Or.inl h
          · exact Or.inr h
        have ha_pos : 1 ≤ a := by omega
        have hw_head : w.head? = some 1 := by
          obtain ⟨t, ht⟩ := hw_a
          have := congrArg List.head? ht
          rw [show a = (a - 1) + 1 by omega, List.replicate_succ] at this
          simpa using this.symm
        have hdw_head : (δ ++ w).head? = some 1 := by
          rcases hδ_ok with hnil | h1
          · simp [hnil, hw_head]
          · rw [List.head?_append_of_ne_nil _ (by intro h; rw [h] at h1; simp at h1), h1]
        cases hdw : δ ++ w with
        | nil => rw [hdw] at hdw_head; simp at hdw_head
        | cons b rest =>
          rw [hdw] at hdw_head; simp at hdw_head; subst hdw_head
          have h0rest : (0 : Fin 2) ∈ rest := by
            have : (0 : Fin 2) ∈ δ ++ w := List.mem_append_right _ h0w
            rw [hdw] at this
            exact (List.mem_cons.1 this).resolve_left (by decide)
          obtain ⟨p0, r0, hp0⟩ := prefix_ones_zero_of_mem_zero h0rest
          refine ⟨p0, r0, ?_⟩
          simpa [List.append_assoc] using congrArg (1 :: ·) hp0
      · simp only [hc, ↓reduceIte, List.nil_append]
        obtain ⟨p0, r0, hp0⟩ := prefix_ones_zero_of_mem_zero h0w
        exact ⟨δ ++ p0, r0, by simpa [List.append_assoc] using congrArg (δ ++ ·) hp0⟩
    obtain ⟨qF0, qF, hF_eq⟩ := hF_ex
    -- Helper data for S1, S2, S3, T3, T4, T5, C0
    -- Per-row left/right star witnesses absorbing the FULL tail/head of σ(r)!
    let Hσ := (List.range (n + 1)).flatMap (fun k => σ (vH k))
    let Jσ := (List.range (n + 1)).flatMap (fun k => σ (vJ k))
    let HJσ := (List.range (n + 1)).flatMap (fun k => σ (vH k) ++ σ (vJ k))
    let HJrevσ := (List.range (n + 1)).reverse.flatMap (fun k => σ (vH k) ++ σ (vJ k))
    let exprAt (ti ei : ℕ) : Pattern 2 :=
      match ts[ti - 1]? with
      | none => []
      | some t => (testExprs ti t)[ei]?.getD []
    have h01_S1 : [0, 1] <:+: σ (vStar 0 0) ++ [0] ++ σ vA ++ σ vz ++ (w ++ w ++ w ++ w) ++ [1] ++ σ (vStar 0 1) := by
      have h := infix_zero_one_of_mem_one (u := σ vA ++ σ vz ++ (w ++ w ++ w ++ w) ++ [1]) (by simp)
      obtain ⟨p0, q0, hpq⟩ := h
      exact ⟨σ (vStar 0 0) ++ p0, q0 ++ σ (vStar 0 1), by
        have := congrArg (fun l => σ (vStar 0 0) ++ l ++ σ (vStar 0 1)) hpq
        simpa [List.append_assoc] using this⟩
    have h01_S2 : [0, 1] <:+: σ (vStar 1 0) ++ [0] ++ (w ++ w ++ w ++ w) ++ σ vz ++ σ vB ++ [1] ++ σ (vStar 1 1) := by
      have h := infix_zero_one_of_mem_one (u := w ++ w ++ w ++ w ++ σ vz ++ σ vB ++ [1]) (by simp)
      obtain ⟨p0, q0, hpq⟩ := h
      exact ⟨σ (vStar 1 0) ++ p0, q0 ++ σ (vStar 1 1), by
        have := congrArg (fun l => σ (vStar 1 0) ++ l ++ σ (vStar 1 1)) hpq
        simpa [List.append_assoc] using this⟩
    have h10_C0 : [1, 0] <:+: σ (vStar 8 0) ++ [1] ++ w ++ δ ++ δ ++ δ ++ δ ++ [0] ++ σ (vStar 8 1) := by
      have h := infix_one_zero_of_mem_zero (u := w ++ δ ++ δ ++ δ ++ δ ++ [0]) (by simp)
      obtain ⟨p0, q0, hpq⟩ := h
      exact ⟨σ (vStar 8 0) ++ p0, q0 ++ σ (vStar 8 1), by
        have := congrArg (fun l => σ (vStar 8 0) ++ l ++ σ (vStar 8 1)) hpq
        simpa [List.append_assoc] using this⟩
    have h10_w : a % 2 = 1 → b % 2 = 1 → [1, 0] <:+: w := by
      intro ha1 hb1
      have hw_head : w.head? = some 1 := by
        obtain ⟨t, ht⟩ := hw_a
        have := congrArg List.head? ht
        rw [show a = (a - 1) + 1 by omega, List.replicate_succ] at this
        simpa using this.symm
      cases hw' : w with
      | nil => exact absurd hw' hw_ne
      | cons c cs =>
        rw [hw'] at hw_head; simp at hw_head; subst hw_head
        have h0cs : (0 : Fin 2) ∈ cs := by
          rw [hw'] at h0w; exact (List.mem_cons.1 h0w).resolve_left (by decide)
        exact infix_one_zero_of_mem_zero h0cs
    have hHJ_inf : (if a % 2 = 1 then ([1] : List (Fin 2)) else []) ++
        (if b % 2 = 1 then ([0] : List (Fin 2)) else []) <:+: w := by
      by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1
      · simp only [ha1, hb1, ↓reduceIte]; exact h10_w ha1 hb1
      · simp only [ha1, hb1, ↓reduceIte, List.append_nil]; exact (List.singleton_infix_iff 1 w).2 h1w
      · simp only [ha1, hb1, ↓reduceIte, List.nil_append]; exact (List.singleton_infix_iff 0 w).2 h0w
      · simp only [ha1, hb1, ↓reduceIte, List.nil_append]; exact List.nil_infix
    obtain ⟨pS1, qS1, hS1_eq⟩ := h01_S1
    obtain ⟨pS2, qS2, hS2_eq⟩ := h01_S2
    obtain ⟨pT3, qT3, hT3_eq⟩ := hHJ_inf
    obtain ⟨pC0, qC0, hC0_eq⟩ := h10_C0
    obtain ⟨qT1, hT1_eq⟩ := hw_a
    obtain ⟨pT2, hT2_eq⟩ := hw_b
    obtain ⟨qC5, hC5_eq⟩ := hw_p
    let evalG (k u : ℕ) (isN : Bool) : List (Fin 2) :=
      match htm : ts[k - 1]? with
      | none => []
      | some t =>
        if h : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
            Sat t δ ∧ Sum.inr u ∈ t.body then
          have hwf : bodyWF t.body := buildTests_wf M S t (List.mem_of_getElem? htm)
          have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2.2.2.2.2.1))
          have hinf := sat_unary_infix hwf h.2.2.2.2.2.2 hs.2.2.2
          if isN then Classical.choose (Classical.choose_spec hinf) else Classical.choose hinf
        else
          if isN then [] else δ
    let base (v : ℕ) : List (Fin 2) :=
      if v = vx then []
      else if v = vd then []
      else if v = vA then []
      else if v = vB then []
      else if v = vR then List.replicate (a / 2) 1
      else if v = vT then List.replicate (b / 2) 0
      else if v = vF then qF0
      else
        let pv := Nat.unpair v
        if pv.1 = 1 then
          if pv.2 % 2 = 0 then
            if pv.2 / 2 = i ∧ a % 2 = 1 then [1] else []
          else
            if pv.2 / 2 = i ∧ b % 2 = 1 then [0] else []
        else if pv.1 = 3 then
          let q := Nat.unpair pv.2
          let k := q.1
          let side := q.2
          match ts[k - 1]? with
          | none => []
          | some t =>
            if k = i then
              if h : a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧ Sat t δ then
                let s := h.2.2.2.2
                if side = 0 then Classical.choose s
                else Classical.choose (Classical.choose_spec s)
              else if a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 0 then
                if side = 0 then δ.dropLast else []
              else
                if side = 0 then δ else []
            else
              if side = 0 then (if t.hasL then δ else [])
              else (if t.hasL then [] else δ)
        else if pv.1 = 4 then
          let q := Nat.unpair pv.2
          let k := q.1
          let u := q.2
          match ts[k - 1]? with
          | none => []
          | some t =>
            if h : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧ Sat t δ then
              Classical.choose (Classical.choose_spec (Classical.choose_spec h.2.2.2.2.2)) u
            else []
        else if pv.1 = 5 then
          let q := Nat.unpair pv.2
          if q.2 % 2 = 0 then List.replicate p 0 else List.replicate b 0
        else if pv.1 = 6 then
          let q := Nat.unpair pv.2
          evalG q.1 (q.2 / 2) (decide (q.2 % 2 = 1))
        else []
    let sL (ri : ℕ) : List (Fin 2) :=
      if ri = 0 then pS1
      else if ri = 1 then pS2
      else if ri = 2 then []
      else if ri = 4 then σ (vStar 4 0) ++ [1] ++ σ vT ++ σ vT ++ Jσ ++ pT2
      else if ri = 5 then σ (vStar 5 0) ++ pT3
      else if ri = 6 then σ (vStar 6 0) ++ pT3
      else if ri = 7 then σ (vStar 7 0) ++ pT3
      else if ri = 8 then pC0
      else
        let y := (Nat.unpair ri).2
        let ti := (Nat.unpair y).1
        let ei := (Nat.unpair y).2 / 3
        σ (vStar ri 0) ++ [1] ++ σ (vW ti ei) ++ subst σ (exprAt ti ei) ++ pT2
    let sR (ri : ℕ) : List (Fin 2) :=
      if ri = 0 then qS1
      else if ri = 1 then qS2
      else if ri = 2 then σ (vStar 2 0) ++ σ vA ++ σ vz ++ σ vB ++ σ (vStar 2 1)
      else if ri = 3 then qT1 ++ Hσ ++ σ vR ++ σ vR ++ [0] ++ σ (vStar 3 1)
      else if ri = 5 then qT3 ++ Hσ ++ Jσ ++ σ (vStar 5 1)
      else if ri = 6 then qT3 ++ HJσ ++ σ (vStar 6 1)
      else if ri = 7 then qT3 ++ HJrevσ ++ σ (vStar 7 1)
      else if ri = 8 then qC0
      else if ri = 9 then qF ++ σ (vH 0) ++ σ vF ++ [0] ++ σ (vStar 9 1)
      else
        let y := (Nat.unpair ri).2
        let ti := (Nat.unpair y).1
        let ei := (Nat.unpair y).2 / 3
        let k := (Nat.unpair y).2 % 3
        if k = 0 then qC5 ++ subst σ (exprAt ti ei) ++ σ (vU ti ei) ++ [1] ++ σ (vStar ri 1)
        else qC5 ++ σ (vU ti ei) ++ [1] ++ σ (vStar ri 1)
    let θ := withStars base sL sR
    -- Basic variable evaluations for θ (via withStars_base + surgical if_pos/if_neg — never unfold sL/sR/evalG!)
    have hθx : θ vx = [] := by
      rw [show θ vx = base vx from withStars_base base sL sR (by simp [vx])]
      simp only [base, ↓reduceIte]
    have hθd : θ vd = [] := by
      rw [show θ vd = base vd from withStars_base base sL sR (by simp [vd])]
      simp only [base, if_neg (by simp [vd, vx, Nat.pair_eq_pair] : vd ≠ vx), ↓reduceIte]
    have hθA : θ vA = [] := by
      rw [show θ vA = base vA from withStars_base base sL sR (by simp [vA])]
      simp only [base, if_neg (by simp [vA, vx, Nat.pair_eq_pair] : vA ≠ vx),
        if_neg (by simp [vA, vd, Nat.pair_eq_pair] : vA ≠ vd), ↓reduceIte]
    have hθB : θ vB = [] := by
      rw [show θ vB = base vB from withStars_base base sL sR (by simp [vB])]
      simp only [base, if_neg (by simp [vB, vx, Nat.pair_eq_pair] : vB ≠ vx),
        if_neg (by simp [vB, vd, Nat.pair_eq_pair] : vB ≠ vd),
        if_neg (by simp [vB, vA, Nat.pair_eq_pair] : vB ≠ vA), ↓reduceIte]
    have hθR : θ vR = List.replicate (a / 2) 1 := by
      rw [show θ vR = base vR from withStars_base base sL sR (by simp [vR])]
      simp only [base, if_neg (by simp [vR, vx, Nat.pair_eq_pair] : vR ≠ vx),
        if_neg (by simp [vR, vd, Nat.pair_eq_pair] : vR ≠ vd),
        if_neg (by simp [vR, vA, Nat.pair_eq_pair] : vR ≠ vA),
        if_neg (by simp [vR, vB, Nat.pair_eq_pair] : vR ≠ vB), ↓reduceIte]
    have hθT : θ vT = List.replicate (b / 2) 0 := by
      rw [show θ vT = base vT from withStars_base base sL sR (by simp [vT])]
      simp only [base, if_neg (by simp [vT, vx, Nat.pair_eq_pair] : vT ≠ vx),
        if_neg (by simp [vT, vd, Nat.pair_eq_pair] : vT ≠ vd),
        if_neg (by simp [vT, vA, Nat.pair_eq_pair] : vT ≠ vA),
        if_neg (by simp [vT, vB, Nat.pair_eq_pair] : vT ≠ vB),
        if_neg (by simp [vT, vR, Nat.pair_eq_pair] : vT ≠ vR), ↓reduceIte]
    have hθF : θ vF = qF0 := by
      rw [show θ vF = base vF from withStars_base base sL sR (by simp [vF])]
      simp only [base, if_neg (by simp [vF, vx, Nat.pair_eq_pair] : vF ≠ vx),
        if_neg (by simp [vF, vd, Nat.pair_eq_pair] : vF ≠ vd),
        if_neg (by simp [vF, vA, Nat.pair_eq_pair] : vF ≠ vA),
        if_neg (by simp [vF, vB, Nat.pair_eq_pair] : vF ≠ vB),
        if_neg (by simp [vF, vR, Nat.pair_eq_pair] : vF ≠ vR),
        if_neg (by simp [vF, vT, Nat.pair_eq_pair] : vF ≠ vT), ↓reduceIte]
    have hθH (k : ℕ) : θ (vH k) = if k = i ∧ a % 2 = 1 then [1] else [] := by
      rw [show θ (vH k) = base (vH k) from withStars_base base sL sR (by simp [vH])]
      simp only [base, if_neg (by simp [vH, vx, Nat.pair_eq_pair] : vH k ≠ vx),
        if_neg (by simp [vH, vd, Nat.pair_eq_pair] : vH k ≠ vd),
        if_neg (by simp [vH, vA, Nat.pair_eq_pair] : vH k ≠ vA),
        if_neg (by simp [vH, vB, Nat.pair_eq_pair] : vH k ≠ vB),
        if_neg (by simp [vH, vR, Nat.pair_eq_pair] : vH k ≠ vR),
        if_neg (by simp [vH, vT, Nat.pair_eq_pair] : vH k ≠ vT),
        if_neg (by simp [vH, vF, Nat.pair_eq_pair] : vH k ≠ vF)]
      simp only [vH, Nat.unpair_pair, ↓reduceIte, show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega]
    have hθJ (k : ℕ) : θ (vJ k) = if k = i ∧ b % 2 = 1 then [0] else [] := by
      rw [show θ (vJ k) = base (vJ k) from withStars_base base sL sR (by simp [vJ])]
      simp only [base, if_neg (by simp [vJ, vx, Nat.pair_eq_pair] : vJ k ≠ vx),
        if_neg (by simp [vJ, vd, Nat.pair_eq_pair] : vJ k ≠ vd),
        if_neg (by simp [vJ, vA, Nat.pair_eq_pair] : vJ k ≠ vA),
        if_neg (by simp [vJ, vB, Nat.pair_eq_pair] : vJ k ≠ vB),
        if_neg (by simp [vJ, vR, Nat.pair_eq_pair] : vJ k ≠ vR),
        if_neg (by simp [vJ, vT, Nat.pair_eq_pair] : vJ k ≠ vT),
        if_neg (by simp [vJ, vF, Nat.pair_eq_pair] : vJ k ≠ vF)]
      simp only [vJ, Nat.unpair_pair, ↓reduceIte, show ¬ ((2 * k + 1) % 2 = 0) by omega, show (2 * k + 1) / 2 = k by omega]
    have hθU (ti ei : ℕ) : θ (vU ti ei) = List.replicate p 0 := by
      rw [show θ (vU ti ei) = base (vU ti ei) from withStars_base base sL sR (by simp [vU])]
      simp only [base, if_neg (by simp [vU, vx, Nat.pair_eq_pair] : vU ti ei ≠ vx),
        if_neg (by simp [vU, vd, Nat.pair_eq_pair] : vU ti ei ≠ vd),
        if_neg (by simp [vU, vA, Nat.pair_eq_pair] : vU ti ei ≠ vA),
        if_neg (by simp [vU, vB, Nat.pair_eq_pair] : vU ti ei ≠ vB),
        if_neg (by simp [vU, vR, Nat.pair_eq_pair] : vU ti ei ≠ vR),
        if_neg (by simp [vU, vT, Nat.pair_eq_pair] : vU ti ei ≠ vT),
        if_neg (by simp [vU, vF, Nat.pair_eq_pair] : vU ti ei ≠ vF)]
      simp only [vU, Nat.unpair_pair, if_neg (by decide : (5 : ℕ) ≠ 1),
        if_neg (by decide : (5 : ℕ) ≠ 3), if_neg (by decide : (5 : ℕ) ≠ 4),
        ↓reduceIte, show (2 * ei) % 2 = 0 by omega]
    have hθW (ti ei : ℕ) : θ (vW ti ei) = List.replicate b 0 := by
      rw [show θ (vW ti ei) = base (vW ti ei) from withStars_base base sL sR (by simp [vW])]
      simp only [base, if_neg (by simp [vW, vx, Nat.pair_eq_pair] : vW ti ei ≠ vx),
        if_neg (by simp [vW, vd, Nat.pair_eq_pair] : vW ti ei ≠ vd),
        if_neg (by simp [vW, vA, Nat.pair_eq_pair] : vW ti ei ≠ vA),
        if_neg (by simp [vW, vB, Nat.pair_eq_pair] : vW ti ei ≠ vB),
        if_neg (by simp [vW, vR, Nat.pair_eq_pair] : vW ti ei ≠ vR),
        if_neg (by simp [vW, vT, Nat.pair_eq_pair] : vW ti ei ≠ vT),
        if_neg (by simp [vW, vF, Nat.pair_eq_pair] : vW ti ei ≠ vF)]
      simp only [vW, Nat.unpair_pair, if_neg (by decide : (5 : ℕ) ≠ 1),
        if_neg (by decide : (5 : ℕ) ≠ 3), if_neg (by decide : (5 : ℕ) ≠ 4),
        ↓reduceIte, show ¬ ((2 * ei + 1) % 2 = 0) by omega]
    have hflat_H : (List.range (n + 1)).flatMap (fun k => θ (vH k)) =
        if a % 2 = 1 then [1] else [] := by
      have haux (ls : List ℕ) (hnd : ls.Nodup) (hmem : i ∈ ls) :
          ls.flatMap (fun k => if k = i ∧ a % 2 = 1 then ([1] : List (Fin 2)) else []) =
          if a % 2 = 1 then [1] else [] := by
        induction ls with
        | nil => simp at hmem
        | cons x xs ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.flatMap_cons]
          by_cases hx : x = i
          · subst hx
            have hnil : xs.flatMap (fun k => if k = x ∧ a % 2 = 1 then ([1] : List (Fin 2)) else []) = [] :=
              List.flatMap_eq_nil_iff.2 fun k hk => by
                have hne : k ≠ x := fun he => hnd.1 (he ▸ hk)
                simp [hne]
            simp [hnil]
          · simp only [hx, false_and, ↓reduceIte, List.nil_append]
            exact ih hnd.2 ((List.mem_cons.1 hmem).resolve_left (Ne.symm hx))
      simpa [hθH] using haux (List.range (n + 1)) List.nodup_range (List.mem_range.2 (by omega))
    have hflat_J : (List.range (n + 1)).flatMap (fun k => θ (vJ k)) =
        if b % 2 = 1 then [0] else [] := by
      have haux (ls : List ℕ) (hnd : ls.Nodup) (hmem : i ∈ ls) :
          ls.flatMap (fun k => if k = i ∧ b % 2 = 1 then ([0] : List (Fin 2)) else []) =
          if b % 2 = 1 then [0] else [] := by
        induction ls with
        | nil => simp at hmem
        | cons x xs ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.flatMap_cons]
          by_cases hx : x = i
          · subst hx
            have hnil : xs.flatMap (fun k => if k = x ∧ b % 2 = 1 then ([0] : List (Fin 2)) else []) = [] :=
              List.flatMap_eq_nil_iff.2 fun k hk => by
                have hne : k ≠ x := fun he => hnd.1 (he ▸ hk)
                simp [hne]
            simp [hnil]
          · simp only [hx, false_and, ↓reduceIte, List.nil_append]
            exact ih hnd.2 ((List.mem_cons.1 hmem).resolve_left (Ne.symm hx))
      simpa [hθJ] using haux (List.range (n + 1)) List.nodup_range (List.mem_range.2 (by omega))
    have hflat_HJ (ls : List ℕ) (hnd : ls.Nodup) (hmem : i ∈ ls) :
        ls.flatMap (fun k => θ (vH k) ++ θ (vJ k)) =
        (if a % 2 = 1 then [1] else []) ++ (if b % 2 = 1 then [0] else []) := by
      induction ls with
      | nil => simp at hmem
      | cons x xs ih =>
        simp only [List.nodup_cons] at hnd
        simp only [List.flatMap_cons, hθH, hθJ]
        by_cases hx : x = i
        · subst hx
          have hnil : xs.flatMap (fun k => (if k = x ∧ a % 2 = 1 then ([1] : List (Fin 2)) else []) ++
              (if k = x ∧ b % 2 = 1 then [0] else [])) = [] :=
            List.flatMap_eq_nil_iff.2 fun k hk => by
              have hne : k ≠ x := fun he => hnd.1 (he ▸ hk)
              simp [hne]
          simp [hnil]
        · simp only [hx, false_and, ↓reduceIte, List.append_nil, List.nil_append]
          simpa only [hθH, hθJ] using ih hnd.2 ((List.mem_cons.1 hmem).resolve_left (Ne.symm hx))
    -- Prove subst θ e = δ for every e ∈ testExprs (idx + 1) ts[idx]!
    have he_eq : ∀ (idx : ℕ) (hidx : idx < n) (e : Pattern 2),
        e ∈ testExprs (idx + 1) (ts[idx]'hidx) → subst θ e = δ := by
      intro idx hidx e he
      set k := idx + 1
      set t := ts[idx]'hidx
      have htm : ts[k - 1]? = some t := by
        simp [k, List.getElem?_eq_getElem hidx, t]
      have hθCtx (side : ℕ) : θ (vCtx k side) =
          if k = i then
            if h : a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧ Sat t δ then
              if side = 0 then Classical.choose h.2.2.2.2
              else Classical.choose (Classical.choose_spec h.2.2.2.2)
            else if a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 0 then
              if side = 0 then δ.dropLast else []
            else
              if side = 0 then δ else []
          else
            if side = 0 then (if t.hasL then δ else [])
            else (if t.hasL then [] else δ) := by
        rw [show θ (vCtx k side) = base (vCtx k side) from withStars_base base sL sR (by simp [vCtx])]
        simp only [base, if_neg (by simp [vCtx, vx, Nat.pair_eq_pair] : vCtx k side ≠ vx),
          if_neg (by simp [vCtx, vd, Nat.pair_eq_pair] : vCtx k side ≠ vd),
          if_neg (by simp [vCtx, vA, Nat.pair_eq_pair] : vCtx k side ≠ vA),
          if_neg (by simp [vCtx, vB, Nat.pair_eq_pair] : vCtx k side ≠ vB),
          if_neg (by simp [vCtx, vR, Nat.pair_eq_pair] : vCtx k side ≠ vR),
          if_neg (by simp [vCtx, vT, Nat.pair_eq_pair] : vCtx k side ≠ vT),
          if_neg (by simp [vCtx, vF, Nat.pair_eq_pair] : vCtx k side ≠ vF)]
        simp only [vCtx, Nat.unpair_pair, if_neg (by decide : (3 : ℕ) ≠ 1), ↓reduceIte, htm]
      have hθUvar (u : ℕ) : θ (vUvar k u) =
          if h : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧ Sat t δ then
            Classical.choose (Classical.choose_spec (Classical.choose_spec h.2.2.2.2.2)) u
          else [] := by
        rw [show θ (vUvar k u) = base (vUvar k u) from withStars_base base sL sR (by simp [vUvar])]
        have hunp : Nat.unpair (vUvar k u) = (4, Nat.pair k u) := Nat.unpair_pair _ _
        have hq : Nat.unpair (Nat.pair k u) = (k, u) := Nat.unpair_pair _ _
        simp only [base]
        rw [if_neg (by simp [vUvar, vx, Nat.pair_eq_pair]), if_neg (by simp [vUvar, vd, Nat.pair_eq_pair]),
          if_neg (by simp [vUvar, vA, Nat.pair_eq_pair]), if_neg (by simp [vUvar, vB, Nat.pair_eq_pair]),
          if_neg (by simp [vUvar, vR, Nat.pair_eq_pair]), if_neg (by simp [vUvar, vT, Nat.pair_eq_pair]),
          if_neg (by simp [vUvar, vF, Nat.pair_eq_pair])]
        simp only [hunp, hq, if_neg (by decide : (4 : ℕ) ≠ 1),
          if_neg (by decide : (4 : ℕ) ≠ 3), ↓reduceIte]
        rw [htm]
      have hθG (u : ℕ) : θ (vG k u) =
          if h : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
              Sat t δ ∧ Sum.inr u ∈ t.body then
            Classical.choose (sat_unary_infix (buildTests_wf M S t (List.getElem_mem hidx)) h.2.2.2.2.2.2
              (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2.2.2.2.2.1))).2.2.2)
          else δ := by
        have hstep : θ (vG k u) = evalG k u false := by
          rw [show θ (vG k u) = base (vG k u) from withStars_base base sL sR (by simp [vG])]
          have hunp : Nat.unpair (vG k u) = (6, Nat.pair k (2 * u)) := Nat.unpair_pair _ _
          have hq : Nat.unpair (Nat.pair k (2 * u)) = (k, 2 * u) := Nat.unpair_pair _ _
          simp only [base]
          rw [if_neg (by simp [vG, vx, Nat.pair_eq_pair]), if_neg (by simp [vG, vd, Nat.pair_eq_pair]),
            if_neg (by simp [vG, vA, Nat.pair_eq_pair]), if_neg (by simp [vG, vB, Nat.pair_eq_pair]),
            if_neg (by simp [vG, vR, Nat.pair_eq_pair]), if_neg (by simp [vG, vT, Nat.pair_eq_pair]),
            if_neg (by simp [vG, vF, Nat.pair_eq_pair])]
          simp only [hunp, hq, if_neg (by decide : (6 : ℕ) ≠ 1), if_neg (by decide : (6 : ℕ) ≠ 3),
            if_neg (by decide : (6 : ℕ) ≠ 4), if_neg (by decide : (6 : ℕ) ≠ 5), ↓reduceIte,
            show (2 * u) / 2 = u by omega, decide_eq_false (by omega : ¬ (2 * u) % 2 = 1)]
        rw [hstep]
        dsimp only [evalG]
        split <;> rename_i hsp
        · cases htm.symm.trans hsp
        · have ht_eq : _ = t := Option.some.inj (hsp.symm.trans htm)
          subst ht_eq
          by_cases hc : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
              Sat t δ ∧ Sum.inr u ∈ t.body
          · simp only [dif_pos hc, Bool.false_eq_true, ↓reduceIte]
          · simp only [dif_neg hc, Bool.false_eq_true, ↓reduceIte]
      have hθN (u : ℕ) : θ (vN k u) =
          if h : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
              Sat t δ ∧ Sum.inr u ∈ t.body then
            Classical.choose (Classical.choose_spec (sat_unary_infix (buildTests_wf M S t (List.getElem_mem hidx)) h.2.2.2.2.2.2
              (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2.2.2.2.2.1))).2.2.2))
          else [] := by
        have hstep : θ (vN k u) = evalG k u true := by
          rw [show θ (vN k u) = base (vN k u) from withStars_base base sL sR (by simp [vN])]
          have hunp : Nat.unpair (vN k u) = (6, Nat.pair k (2 * u + 1)) := Nat.unpair_pair _ _
          have hq : Nat.unpair (Nat.pair k (2 * u + 1)) = (k, 2 * u + 1) := Nat.unpair_pair _ _
          simp only [base]
          rw [if_neg (by simp [vN, vx, Nat.pair_eq_pair]), if_neg (by simp [vN, vd, Nat.pair_eq_pair]),
            if_neg (by simp [vN, vA, Nat.pair_eq_pair]), if_neg (by simp [vN, vB, Nat.pair_eq_pair]),
            if_neg (by simp [vN, vR, Nat.pair_eq_pair]), if_neg (by simp [vN, vT, Nat.pair_eq_pair]),
            if_neg (by simp [vN, vF, Nat.pair_eq_pair])]
          simp only [hunp, hq, if_neg (by decide : (6 : ℕ) ≠ 1), if_neg (by decide : (6 : ℕ) ≠ 3),
            if_neg (by decide : (6 : ℕ) ≠ 4), if_neg (by decide : (6 : ℕ) ≠ 5), ↓reduceIte,
            show (2 * u + 1) / 2 = u by omega, decide_eq_true (by omega : (2 * u + 1) % 2 = 1)]
        rw [hstep]
        dsimp only [evalG]
        split <;> rename_i hsp
        · cases htm.symm.trans hsp
        · have ht_eq : _ = t := Option.some.inj (hsp.symm.trans htm)
          subst ht_eq
          by_cases hc : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
              Sat t δ ∧ Sum.inr u ∈ t.body
          · simp only [dif_pos hc, ↓reduceIte]
          · simp only [dif_neg hc, ↓reduceIte]
      simp only [testExprs, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at he
      by_cases hki : k = i
      · rcases hipos_spec (by omega : 1 ≤ i) with ⟨ha1, hb0, hi1⟩ | ⟨ha1, hb1, hδ0, hi1, hδl0⟩ | ⟨ha1, hb1, hδ0, hδl1, hsat⟩
        · -- a odd, b even, i = 1, t = t1
          have hidx0 : idx = 0 := by omega
          subst hidx0
          have ht_eq : t = t1 := by simpa [t] using ht0_eq
          rcases he with rfl | ⟨u, hu, _⟩
          · rw [ht_eq, patOfTest]
            simp only [t1, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, subst, List.flatMap_cons, List.flatMap_nil,
              Sum.elim_inr, List.append_nil]
            have hct0 := hθCtx 0
            rw [show k = 1 by omega] at hct0
            rw [hct0, hθJ]
            rw [if_pos (show (1 : ℕ) = i by omega), dif_neg (by intro h; exact absurd h.2.1 (by omega))]
            rw [if_neg (by intro h; exact absurd h.2.1 (by omega))]
            rw [if_pos (rfl : (0 : ℕ) = 0), if_neg (by intro h; exact absurd h.2 (by omega))]
            simp only [List.append_nil]
          · simp [ht_eq, t1, unaryOccs] at hu
        · -- a odd, b odd, δ starts & ends with 0, i = 1, t = t1
          have hidx0 : idx = 0 := by omega
          subst hidx0
          have ht_eq : t = t1 := by simpa [t] using ht0_eq
          have hδne : δ ≠ [] := by intro h; rw [h] at hδl0; simp at hδl0
          have hlast : δ.getLast hδne = 0 := by
            rw [List.getLast?_eq_getLast hδne] at hδl0; exact Option.some.inj hδl0
          rcases he with rfl | ⟨u, hu, _⟩
          · rw [ht_eq, patOfTest]
            simp only [t1, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, subst, List.flatMap_cons, List.flatMap_nil,
              Sum.elim_inr, List.append_nil]
            have hct0 := hθCtx 0
            rw [show k = 1 by omega] at hct0
            rw [hct0, hθJ]
            rw [if_pos (show (1 : ℕ) = i by omega)]
            rw [dif_neg (by intro h; rw [h.2.2.2.1] at hδl0; cases hδl0)]
            rw [if_pos ⟨ha1, hb1, hδ0, hδl0⟩, if_pos (rfl : (0 : ℕ) = 0)]
            rw [if_pos ⟨show (1 : ℕ) = i by omega, hb1⟩]
            have hdl := List.dropLast_append_getLast hδne
            rw [hlast] at hdl; exact hdl
          · simp [ht_eq, t1, unaryOccs] at hu
        · -- Sat t δ!
          have hidx_eq : i - 1 = idx := by omega
          have hsat' : Sat t δ := by simpa [t, hidx_eq] using hsat
          have hcond : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧ Sat t δ :=
            ⟨hki, ha1, hb1, hδ0, hδl1, hsat'⟩
          let pref := Classical.choose hsat'
          let suff := Classical.choose (Classical.choose_spec hsat')
          let σu := Classical.choose (Classical.choose_spec (Classical.choose_spec hsat'))
          obtain ⟨hL0, hR0, h1s, hseq⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsat'))
          rcases he with rfl | ⟨u, hu, rfl | rfl⟩
          · unfold patOfTest
            simp only [subst_append]
            have hL : subst θ (if t.hasL then [Sum.inr (vCtx k 0)] else []) = pref := by
              cases hh : t.hasL
              · simp only [Bool.false_eq_true, ↓reduceIte, subst, List.flatMap_nil]
                exact (hL0 hh).symm
              · simp only [↓reduceIte, subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr, List.append_nil]
                rw [hθCtx 0, if_pos hki, dif_pos ⟨ha1, hb1, hδ0, hδl1, hsat'⟩, if_pos rfl]
            have hR : subst θ (if t.hasR then [Sum.inr (vCtx k 1)] else []) = suff := by
              cases hh : t.hasR
              · simp only [Bool.false_eq_true, ↓reduceIte, subst, List.flatMap_nil]
                exact (hR0 hh).symm
              · simp only [↓reduceIte, subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr, List.append_nil]
                rw [hθCtx 1, if_pos hki, dif_pos ⟨ha1, hb1, hδ0, hδl1, hsat'⟩, if_neg (by decide)]
            have hM : subst θ (t.body.map fun s => match s with
                | Sum.inl 0 => Sum.inr (vJ k)
                | Sum.inl 1 => Sum.inr (vH k)
                | Sum.inr u => Sum.inr (vUvar k u)) = subst σu t.body := by
              have haux (bs : List (Fin 2 ⊕ ℕ)) :
                  subst θ (bs.map fun s => match s with
                    | Sum.inl 0 => Sum.inr (vJ k)
                    | Sum.inl 1 => Sum.inr (vH k)
                    | Sum.inr u => Sum.inr (vUvar k u)) = subst σu bs := by
                induction bs with
                | nil => rfl
                | cons s r ih =>
                  rw [List.map_cons, subst, List.flatMap_cons, subst, List.flatMap_cons]
                  refine congrArg₂ (· ++ ·) ?_ ih
                  cases s with
                  | inl c =>
                    fin_cases c
                    · simp only [Sum.elim_inl, Sum.elim_inr, hθJ, hki, hb1, and_self, ↓reduceIte]; rfl
                    · simp only [Sum.elim_inl, Sum.elim_inr, hθH, hki, ha1, and_self, ↓reduceIte]; rfl
                  | inr u =>
                    simp only [Sum.elim_inr, hθUvar, dif_pos hcond]; rfl
              exact haux t.body
            rw [hL, hR]
            have hM' : ∀ (f : Fin 2 ⊕ ℕ → Fin 2 ⊕ ℕ),
                (∀ s, f s = match s with | Sum.inl 0 => Sum.inr (vJ k) | Sum.inl 1 => Sum.inr (vH k) | Sum.inr u => Sum.inr (vUvar k u)) →
                subst θ (t.body.map f) = subst σu t.body := by
              intro f hf; rw [List.map_congr_left fun s _ => hf s]; exact hM
            rw [hM' _ (fun s => by cases s with | inl c => fin_cases c <;> rfl | inr u => rfl)]
            exact hseq
          · have humem : Sum.inr u ∈ t.body := by
              simp only [unaryOccs, List.mem_filterMap] at hu
              obtain ⟨s, hs, hsu⟩ := hu
              cases s with
              | inl _ => cases hsu
              | inr u' => simp at hsu; subst hsu; exact hs
            have hc7 : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
                Sat t δ ∧ Sum.inr u ∈ t.body := ⟨hki, ha1, hb1, hδ0, hδl1, hsat', humem⟩
            have hgn := Classical.choose_spec (Classical.choose_spec (sat_unary_infix
              (buildTests_wf M S t (List.getElem_mem hidx)) humem hseq))
            have hcomm : Classical.choose (Classical.choose_spec (Classical.choose_spec hsat')) u ++ [1] =
                [1] ++ Classical.choose (Classical.choose_spec (Classical.choose_spec hsat')) u :=
              isAllOnes_comm (h1s u)
            simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr, List.append_nil]
            rw [hθG u, dif_pos hc7, hθUvar u, dif_pos hcond, hθH k, if_pos ⟨hki, ha1⟩, hθN u, dif_pos hc7]
            rw [show ∀ x y z : List (Fin 2), x ++ (y ++ ([1] ++ z)) = x ++ ((y ++ [1]) ++ z) by
                intros; simp only [List.append_assoc]]
            rw [hcomm]
            simpa only [List.append_assoc] using hgn
          · have humem : Sum.inr u ∈ t.body := by
              simp only [unaryOccs, List.mem_filterMap] at hu
              obtain ⟨s, hs, hsu⟩ := hu
              cases s with
              | inl _ => cases hsu
              | inr u' => simp at hsu; subst hsu; exact hs
            have hc7 : k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
                Sat t δ ∧ Sum.inr u ∈ t.body := ⟨hki, ha1, hb1, hδ0, hδl1, hsat', humem⟩
            have hgn := Classical.choose_spec (Classical.choose_spec (sat_unary_infix
              (buildTests_wf M S t (List.getElem_mem hidx)) humem hseq))
            simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr, List.append_nil]
            rw [hθG u, dif_pos hc7, hθH k, if_pos ⟨hki, ha1⟩, hθUvar u, dif_pos hcond, hθN u, dif_pos hc7]
            simpa only [List.append_assoc] using hgn
      · -- k ≠ i: erase all letters and unary vars, give one context var δ
        have hnot7 (u : ℕ) : ¬ (k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
            Sat t δ ∧ Sum.inr u ∈ t.body) := fun h => hki h.1
        have hnot6 : ¬ (k = i ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ δ.head? = some 0 ∧ δ.getLast? = some 1 ∧
            Sat t δ) := fun h => hki h.1
        rcases he with rfl | ⟨u, _, rfl | rfl⟩
        · have hM : subst θ (t.body.map fun s => match s with
              | Sum.inl 0 => Sum.inr (vJ k)
              | Sum.inl 1 => Sum.inr (vH k)
              | Sum.inr u => Sum.inr (vUvar k u)) = [] := by
            have haux (bs : List (Fin 2 ⊕ ℕ)) :
                subst θ (bs.map fun s => match s with
                  | Sum.inl 0 => Sum.inr (vJ k)
                  | Sum.inl 1 => Sum.inr (vH k)
                  | Sum.inr u => Sum.inr (vUvar k u)) = [] := by
              induction bs with
              | nil => rfl
              | cons s r ih =>
                rw [List.map_cons, subst, List.flatMap_cons]
                change _ ++ subst θ _ = []
                rw [ih, List.append_nil]
                cases s with
                | inl c => fin_cases c <;> simp [hθJ, hθH, hki]
                | inr u => simp [hθUvar, hnot6]
            exact haux t.body
          have hctx := buildTests_hasCtx (List.getElem_mem hidx)
          unfold patOfTest
          simp only [subst_append]
          have hM' : ∀ (f : Fin 2 ⊕ ℕ → Fin 2 ⊕ ℕ),
              (∀ s, f s = match s with | Sum.inl 0 => Sum.inr (vJ k) | Sum.inl 1 => Sum.inr (vH k) | Sum.inr u => Sum.inr (vUvar k u)) →
              subst θ (t.body.map f) = [] := by
            intro f hf; rw [List.map_congr_left fun s _ => hf s]; exact hM
          rw [hM' _ (fun s => by cases s with | inl c => fin_cases c <;> rfl | inr u => rfl)]
          simp only [List.append_nil]
          cases hhL : t.hasL <;> cases hhR : t.hasR
          · simp [t, hhL, hhR] at hctx
          · simp only [Bool.false_eq_true, ↓reduceIte, subst, List.flatMap_nil, List.flatMap_cons,
              Sum.elim_inr, List.append_nil, List.nil_append]
            rw [hθCtx 1, if_neg hki, if_neg (show ¬ ((1 : ℕ) = 0) by decide), hhL]; simp
          · simp only [Bool.false_eq_true, ↓reduceIte, subst, List.flatMap_nil, List.flatMap_cons,
              Sum.elim_inr, List.append_nil]
            rw [hθCtx 0, if_neg hki, if_pos rfl, hhL]; simp
          · simp only [↓reduceIte, subst, List.flatMap_nil, List.flatMap_cons,
              Sum.elim_inr, List.append_nil]
            rw [hθCtx 0, hθCtx 1, if_neg hki, if_neg hki, if_pos rfl, if_neg (show ¬ ((1 : ℕ) = 0) by decide)]
            simp only [hhL, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr, List.append_nil]
          rw [hθG u, dif_neg (hnot7 u), hθUvar u, dif_neg hnot6, hθH k, if_neg (fun h => hki h.1), hθN u, dif_neg (hnot7 u)]
          simp
        · simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr, List.append_nil]
          rw [hθG u, dif_neg (hnot7 u), hθH k, if_neg (fun h => hki h.1), hθUvar u, dif_neg hnot6, hθN u, dif_neg (hnot7 u)]
          simp
    -- Check every single row!
    have hstarL (ri : ℕ) : θ (vStar ri 0) = sL ri := withStars_star0 base sL sR ri
    have hstarR (ri : ℕ) : θ (vStar ri 1) = sR ri := withStars_star1 base sL sR ri
    apply hrow_match_of_all θ
    intro r hr
    unfold rows allRowsP at hr
    rcases List.mem_append.1 hr with hswsel | hgrp
    · rcases List.mem_append.1 hswsel with hsw | hsel
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
        rcases hsw with rfl | rfl | rfl
        · have hdz : delZ [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vz, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] =
              [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] := by
            simp [delZ, vx, vz, vA, vStar, Nat.pair_eq_pair]
          rw [hdz]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, hstarL, hstarR, hθx, hθA, sL, sR, ↓reduceIte]
          simpa [w, List.append_assoc] using hS1_eq
        · have hdz : delZ [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vz, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] =
              [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] := by
            simp [delZ, vx, vz, vB, vStar, Nat.pair_eq_pair]
          rw [hdz]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, hstarL, hstarR, hθx, hθB, sL, sR,
            show ¬ (1 = 0) by omega, ↓reduceIte]
          simpa [w, List.append_assoc] using hS2_eq
        · have hdz : delZ [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vz, Sum.inr vB, Sum.inr (vStar 2 1)] =
              [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vB, Sum.inr (vStar 2 1)] := by
            simp [delZ, vz, vA, vB, vStar, Nat.pair_eq_pair]
          rw [hdz]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inr,
            List.append_nil, hstarL, hstarR, hθA, hθB, sL, sR,
            show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
          simp [List.append_assoc]
      · have hnoz : Sum.inr vz ∉ r := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsel
          rcases hsel with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [vx, vz, vd, vR, vT, vF, vH, vJ, vStar, Nat.pair_eq_pair]
        rw [subst_delZ_eq_of_no_z hnoz]
        have hsub_map (f : ℕ → ℕ) (τ : ℕ → List (Fin 2)) (ls : List ℕ) :
            subst τ (ls.map fun k => Sum.inr (f k)) = ls.flatMap (fun k => τ (f k)) := by
          induction ls with
          | nil => rfl
          | cons a t ih =>
            rw [List.map_cons, subst, List.flatMap_cons, List.flatMap_cons]
            exact congrArg (τ (f a) ++ ·) ih
        have hsub_HJ (τ : ℕ → List (Fin 2)) (ls : List ℕ) :
            subst τ (ls.flatMap fun k => [Sum.inr (vH k), Sum.inr (vJ k)]) =
              ls.flatMap (fun k => τ (vH k) ++ τ (vJ k)) := by
          induction ls with
          | nil => rfl
          | cons a t ih =>
            rw [List.flatMap_cons, List.flatMap_cons, subst_append, ih]
            simp [subst]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsel
        rcases hsel with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · -- T1
          simp only [subst_append, hsub_map, show ts.length = n from rfl, hflat_H]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl,
            Sum.elim_inr, List.append_nil, hθx, hθR, hstarR, sR,
            show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, ↓reduceIte]
          have hrep_a : (if a % 2 = 1 then ([1] : List (Fin 2)) else []) ++
              List.replicate (a / 2) 1 ++ List.replicate (a / 2) 1 = List.replicate a 1 := by
            by_cases ha1 : a % 2 = 1
            · simp only [ha1, ↓reduceIte]
              have : 1 + a / 2 + a / 2 = a := by omega
              rw [show ([1] : List (Fin 2)) = List.replicate 1 1 from rfl,
                ← List.replicate_add, ← List.replicate_add, this]
            · simp only [ha1, ↓reduceIte, List.nil_append, ← List.replicate_add]
              rw [show a / 2 + a / 2 = a by omega]
          have h1 := congrArg (· ++ Hσ ++ σ vR ++ σ vR ++ [0] ++ σ (vStar 3 1)) hT1_eq
          simp only [List.nil_append, ← List.append_assoc, hrep_a]
          simpa only [Hσ, List.append_assoc, List.cons_append, List.nil_append] using h1
        · -- T2
          simp only [subst_append, hsub_map, show ts.length = n from rfl, hflat_J]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl,
            Sum.elim_inr, List.append_nil, hθx, hθT, hstarL, sL,
            show ¬ (4 = 0) by omega, show ¬ (4 = 1) by omega, show ¬ (4 = 2) by omega, ↓reduceIte]
          have hrep_b : List.replicate (b / 2) 0 ++ List.replicate (b / 2) 0 ++
              (if b % 2 = 1 then ([0] : List (Fin 2)) else []) = List.replicate b 0 := by
            by_cases hb1 : b % 2 = 1
            · simp only [hb1, ↓reduceIte]
              have : b / 2 + b / 2 + 1 = b := by omega
              rw [show ([0] : List (Fin 2)) = List.replicate 1 0 from rfl,
                ← List.replicate_add, ← List.replicate_add, this]
            · simp only [hb1, ↓reduceIte, List.append_nil, ← List.replicate_add]
              rw [show b / 2 + b / 2 = b by omega]
          have h2 := congrArg (σ (vStar 4 0) ++ [1] ++ σ vT ++ σ vT ++ Jσ ++ ·) hT2_eq
          simp only [List.append_assoc]
          rw [show List.replicate (b / 2) 0 ++ (List.replicate (b / 2) 0 ++
                (if b % 2 = 1 then ([0] : List (Fin 2)) else [])) = List.replicate b 0 by
            rw [← List.append_assoc]; exact hrep_b]
          simpa only [Jσ, List.append_assoc, List.cons_append, List.nil_append] using h2
        · -- T3
          simp only [subst_append, hsub_map, show ts.length = n from rfl, hflat_H, hflat_J]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl,
            Sum.elim_inr, List.append_nil, hθx, hstarL, hstarR, sL, sR,
            show ¬ (5 = 0) by omega, show ¬ (5 = 1) by omega,
            show ¬ (5 = 2) by omega, show ¬ (5 = 3) by omega, show ¬ (5 = 4) by omega, ↓reduceIte]
          have h3 := congrArg (fun l => σ (vStar 5 0) ++ l ++ Hσ ++ Jσ ++ σ (vStar 5 1)) hT3_eq
          simpa only [Hσ, Jσ, List.append_assoc, List.cons_append, List.nil_append] using h3
        · -- T4
          simp only [subst_append, hsub_HJ, show ts.length = n from rfl,
            hflat_HJ (List.range (n + 1)) List.nodup_range (List.mem_range.2 (by omega))]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl,
            Sum.elim_inr, List.append_nil, hθx, hstarL, hstarR, sL, sR,
            show ¬ (6 = 0) by omega, show ¬ (6 = 1) by omega, show ¬ (6 = 2) by omega,
            show ¬ (6 = 3) by omega, show ¬ (6 = 4) by omega, show ¬ (6 = 5) by omega, ↓reduceIte]
          have h4 := congrArg (fun l => σ (vStar 6 0) ++ l ++ HJσ ++ σ (vStar 6 1)) hT3_eq
          simpa only [HJσ, List.append_assoc, List.cons_append, List.nil_append] using h4
        · -- T5
          simp only [subst_append, hsub_HJ, show ts.length = n from rfl,
            hflat_HJ (List.range (n + 1)).reverse (List.nodup_reverse.2 List.nodup_range)
              (List.mem_reverse.2 (List.mem_range.2 (by omega)))]
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl,
            Sum.elim_inr, List.append_nil, hθx, hstarL, hstarR, sL, sR,
            show ¬ (7 = 0) by omega, show ¬ (7 = 1) by omega, show ¬ (7 = 2) by omega,
            show ¬ (7 = 3) by omega, show ¬ (7 = 4) by omega, show ¬ (7 = 5) by omega,
            show ¬ (7 = 6) by omega, ↓reduceIte]
          have h5 := congrArg (fun l => σ (vStar 7 0) ++ l ++ HJrevσ ++ σ (vStar 7 1)) hT3_eq
          simpa only [HJrevσ, List.append_assoc, List.cons_append, List.nil_append] using h5
        · -- C0
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, hθx, hθd, hstarL, hstarR, sL, sR,
            show ¬ (8 = 0) by omega, show ¬ (8 = 1) by omega, show ¬ (8 = 2) by omega,
            show ¬ (8 = 3) by omega, show ¬ (8 = 4) by omega, show ¬ (8 = 5) by omega,
            show ¬ (8 = 6) by omega, show ¬ (8 = 7) by omega, ↓reduceIte]
          simpa [w, δ, List.append_assoc] using hC0_eq
        · -- F
          simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, hθx, hθd, hθH, hθF, hstarR, sR,
            show ¬ (9 = 0) by omega, show ¬ (9 = 1) by omega, show ¬ (9 = 2) by omega,
            show ¬ (9 = 3) by omega, show ¬ (9 = 4) by omega, show ¬ (9 = 5) by omega,
            show ¬ (9 = 6) by omega, show ¬ (9 = 7) by omega, show ¬ (9 = 8) by omega, ↓reduceIte]
          have h9 := congrArg (· ++ σ (vH 0) ++ σ vF ++ [0] ++ σ (vStar 9 1)) hF_eq
          simpa only [w, δ, List.append_assoc, List.cons_append, List.nil_append] using h9
    · -- Group rows C1, C3, C5
      simp only [List.mem_flatMap, List.mem_range] at hgrp
      obtain ⟨idx, hidx, hgrp⟩ := hgrp
      rw [List.getElem?_eq_getElem hidx] at hgrp
      simp only [List.mem_flatMap, List.mem_range] at hgrp
      obtain ⟨ei, hei, hgrp⟩ := hgrp
      rw [List.getElem?_eq_getElem hei] at hgrp
      set t := ts[idx]'hidx
      set e := (testExprs (idx + 1) t)[ei]'hei
      have he_sub : subst θ e = δ := he_eq idx hidx e (List.getElem_mem hei)
      have hexpr : exprAt (idx + 1) ei = e := by
        simp [exprAt, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hei, t, e]
      have hnoz_e : Sum.inr vz ∉ e := fun h => no_z_in_testExprs (idx + 1) t e (List.getElem_mem hei) _ h rfl
      have hnoz_grp : Sum.inr vz ∉ r :=
        no_z_in_grps ts (idx + 1) ei e (fun s hs he => hnoz_e (he ▸ hs)) r hgrp
      rw [subst_delZ_eq_of_no_z hnoz_grp]
      simp only [groupRows, List.mem_cons, List.not_mem_nil, or_false] at hgrp
      have hgt (k : ℕ) : 9 < Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + k)) := nat_pair_10_gt_9 _
      rcases hgrp with rfl | rfl | rfl
      · -- C1
        set ri := Nat.pair 10 (Nat.pair (idx + 1) (3 * ei))
        have hri_gt : 9 < ri := by simpa [ri] using hgt 0
        have hunp : (Nat.unpair ri).2 = Nat.pair (idx + 1) (3 * ei) := by simp [ri]
        have hsR_eq : sR ri = qC5 ++ subst σ e ++ σ (vU (idx + 1) ei) ++ [1] ++ σ (vStar ri 1) := by
          simp only [sR, show ¬ (ri = 0) by omega, show ¬ (ri = 1) by omega, show ¬ (ri = 2) by omega,
            show ¬ (ri = 3) by omega, show ¬ (ri = 5) by omega, show ¬ (ri = 6) by omega,
            show ¬ (ri = 7) by omega, show ¬ (ri = 8) by omega, show ¬ (ri = 9) by omega,
            ↓reduceIte, hunp, Nat.unpair_pair,
            show (3 * ei) / 3 = ei by omega, show (3 * ei) % 3 = 0 by omega, hexpr]
        simp only [subst_append, he_sub]
        have hθ1 : subst θ [Sum.inr vd, Sum.inr vx] = θ vd ++ θ vx := by simp [subst]
        have hθ2 : subst θ [Sum.inr (vU (idx + 1) ei), Sum.inl 1, Sum.inr (vStar ri 1)] =
            θ (vU (idx + 1) ei) ++ [1] ++ θ (vStar ri 1) := by simp [subst, List.append_assoc]
        have hσ1 : subst σ [Sum.inr vd, Sum.inr vx] = δ ++ w := by simp [subst, w, δ]
        have hσ2 : subst σ [Sum.inr (vU (idx + 1) ei), Sum.inl 1, Sum.inr (vStar ri 1)] =
            σ (vU (idx + 1) ei) ++ [1] ++ σ (vStar ri 1) := by simp [subst, List.append_assoc]
        rw [hθ1, hθ2, hσ1, hσ2, hθx, hθd, hθU, hstarR, hsR_eq]
        have hc := congrArg (fun l => δ ++ l ++ subst σ e ++ σ (vU (idx + 1) ei) ++ [1] ++ σ (vStar ri 1)) hC5_eq
        simpa only [w, δ, List.append_assoc, List.cons_append, List.nil_append] using hc
      · -- C3
        set ri := Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 1))
        have hri_gt : 9 < ri := hgt 1
        have hunp : (Nat.unpair ri).2 = Nat.pair (idx + 1) (3 * ei + 1) := by simp [ri]
        have hsL_eq : sL ri = σ (vStar ri 0) ++ [1] ++ σ (vW (idx + 1) ei) ++ subst σ e ++ pT2 := by
          simp only [sL, show ¬ (ri = 0) by omega, show ¬ (ri = 1) by omega, show ¬ (ri = 2) by omega,
            show ¬ (ri = 4) by omega, show ¬ (ri = 5) by omega, show ¬ (ri = 6) by omega,
            show ¬ (ri = 7) by omega, show ¬ (ri = 8) by omega, ↓reduceIte, hunp, Nat.unpair_pair,
            show (3 * ei + 1) / 3 = ei by omega, hexpr]
        simp only [subst_append, he_sub]
        have hθ1 : subst θ [Sum.inr (vStar ri 0), Sum.inl 1, Sum.inr (vW (idx + 1) ei)] =
            θ (vStar ri 0) ++ [1] ++ θ (vW (idx + 1) ei) := by simp [subst, List.append_assoc]
        have hθ2 : subst θ [Sum.inr vx, Sum.inr vd] = θ vx ++ θ vd := by simp [subst]
        have hσ1 : subst σ [Sum.inr (vStar ri 0), Sum.inl 1, Sum.inr (vW (idx + 1) ei)] =
            σ (vStar ri 0) ++ [1] ++ σ (vW (idx + 1) ei) := by simp [subst, List.append_assoc]
        have hσ2 : subst σ [Sum.inr vx, Sum.inr vd] = w ++ δ := by simp [subst, w, δ]
        rw [hθ1, hθ2, hσ1, hσ2, hθx, hθd, hθW, hstarL, hsL_eq]
        have hc := congrArg (fun l => σ (vStar ri 0) ++ [1] ++ σ (vW (idx + 1) ei) ++ subst σ e ++ l ++ δ) hT2_eq
        simpa only [w, δ, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hc
      · -- C5
        set ri := Nat.pair 10 (Nat.pair (idx + 1) (3 * ei + 2))
        have hri_gt : 9 < ri := hgt 2
        have hunp : (Nat.unpair ri).2 = Nat.pair (idx + 1) (3 * ei + 2) := by simp [ri]
        have hsR_eq : sR ri = qC5 ++ σ (vU (idx + 1) ei) ++ [1] ++ σ (vStar ri 1) := by
          simp only [sR, show ¬ (ri = 0) by omega, show ¬ (ri = 1) by omega, show ¬ (ri = 2) by omega,
            show ¬ (ri = 3) by omega, show ¬ (ri = 5) by omega, show ¬ (ri = 6) by omega,
            show ¬ (ri = 7) by omega, show ¬ (ri = 8) by omega, show ¬ (ri = 9) by omega,
            ↓reduceIte, hunp, Nat.unpair_pair,
            show (3 * ei + 2) / 3 = ei by omega, show (3 * ei + 2) % 3 = 2 by omega,
            show ¬ (2 = 0) by omega]
        simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl,
          Sum.elim_inr, List.append_nil, hθx, hθU, hstarR, hsR_eq]
        have hc := congrArg (fun l => l ++ σ (vU (idx + 1) ei) ++ [1] ++ σ (vStar ri 1)) hC5_eq
        simpa [w, List.append_assoc] using hc
  · -- Case 1: w is all zeros (¬ 1 ∈ w) or all ones (¬ 0 ∈ w)
    have hcases : (1 : Fin 2) ∉ w ∨ (0 : Fin 2) ∉ w := by
      by_contra h; push Not at h; exact hboth ⟨h.2, h.1⟩
    rcases hcases with hno1 | hno0
    · -- w = 0^k (k ≥ 0)
      have hw_rep : w = List.replicate w.length 0 := by
        have haux : ∀ u : List (Fin 2), (1 : Fin 2) ∉ u → u = List.replicate u.length 0 := by
          intro u hu
          induction u with
          | nil => rfl
          | cons c cs ih =>
            have hc : c = 0 := fin2_ne_one (fun h1 => hu (h1 ▸ by simp))
            subst hc
            rw [List.length_cons, List.replicate_succ]
            exact congrArg (0 :: ·) (ih (fun h1 => hu (List.mem_cons_of_mem _ h1)))
        exact haux w hno1
      have hS2_inf : [0] ++ (w ++ w ++ w ++ w) ++ [1] <:+:
          σ (vStar 1 0) ++ [0] ++ (w ++ w ++ w ++ w) ++ σ vz ++ σ vB ++ [1] ++ σ (vStar 1 1) := by
        have h := infix_zeros_one_of_mem_one (a := 1 + 4 * w.length) (u := σ vz ++ σ vB ++ [1]) (by simp)
        have hL : List.replicate (1 + 4 * w.length) (0 : Fin 2) = [0] ++ (w ++ w ++ w ++ w) := by
          conv_rhs => rw [hw_rep]
          simp only [show ([0] : List (Fin 2)) = List.replicate 1 0 from rfl, ← List.replicate_add]
          rw [show 1 + 4 * w.length = 1 + (w.length + w.length + w.length + w.length) by omega]
        rw [hL] at h
        obtain ⟨p0, q0, hpq⟩ := h
        exact ⟨σ (vStar 1 0) ++ p0, q0 ++ σ (vStar 1 1), by
          have := congrArg (fun l => σ (vStar 1 0) ++ l ++ σ (vStar 1 1)) hpq
          simpa only [List.append_assoc] using this⟩
      obtain ⟨pS2, qS2, hS2_eq⟩ := hS2_inf
      let θ : ℕ → List (Fin 2) := fun v =>
        if v = vA then σ vA ++ σ vz
        else if v = vB then []
        else if v = vStar 1 0 then pS2
        else if v = vStar 1 1 then qS2
        else if v = vStar 2 1 then σ vB ++ σ (vStar 2 1)
        else σ v
      apply hrow_match_of_all θ
      intro r hr
      unfold rows allRowsP at hr
      rcases List.mem_append.1 hr with hswsel | hgrp
      · rcases List.mem_append.1 hswsel with hsw | hsel
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
          rcases hsw with rfl | rfl | rfl
          · have hdz : delZ [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vz, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] =
                [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] := by
              simp [delZ, vx, vz, vA, vStar, Nat.pair_eq_pair]
            rw [hdz]
            simp [subst, θ, vx, vz, vA, vB, vStar, Nat.pair_eq_pair, List.append_assoc]
          · have hdz : delZ [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vz, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] =
                [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] := by
              simp [delZ, vx, vz, vB, vStar, Nat.pair_eq_pair]
            rw [hdz]
            simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil]
            rw [show θ (vStar 1 0) = pS2 by simp [θ, vA, vB, vStar, Nat.pair_eq_pair],
              show θ (vStar 1 1) = qS2 by simp [θ, vA, vB, vStar, Nat.pair_eq_pair],
              show θ vx = w by simp [θ, vx, vA, vB, vStar, Nat.pair_eq_pair, w],
              show θ vB = [] by simp [θ, vA, vB, vStar, Nat.pair_eq_pair]]
            simpa only [w, List.append_assoc, List.cons_append, List.nil_append] using hS2_eq
          · have hdz : delZ [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vz, Sum.inr vB, Sum.inr (vStar 2 1)] =
                [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vB, Sum.inr (vStar 2 1)] := by
              simp [delZ, vz, vA, vB, vStar, Nat.pair_eq_pair]
            rw [hdz]
            simp [subst, θ, vx, vz, vA, vB, vStar, Nat.pair_eq_pair, List.append_assoc]
        · have hmem3 : r ∈ (allRowsP ts).drop 3 := by
            have hsw3 : ∀ (x0 x1 x2 : Pattern 2) (xs : List (Pattern 2)),
                ([x0, x1, x2] ++ xs).drop 3 = xs := fun _ _ _ _ => rfl
            unfold allRowsP
            rw [List.append_assoc, hsw3]
            exact List.mem_append_left _ hsel
          rw [subst_delZ_eq_of_no_z (no_z_in_row_of_ge3 ts r hmem3)]
          obtain ⟨hA, hB, _, _, h10, h11, _, h21⟩ := no_switch_vars_in_drop3 ts r hmem3
          refine subst_eq_of_eq_on fun v hv => ?_
          have hvA : v ≠ vA := fun he => hA (he ▸ hv)
          have hvB : v ≠ vB := fun he => hB (he ▸ hv)
          have hv10 : v ≠ vStar 1 0 := fun he => h10 (he ▸ hv)
          have hv11 : v ≠ vStar 1 1 := fun he => h11 (he ▸ hv)
          have hv21 : v ≠ vStar 2 1 := fun he => h21 (he ▸ hv)
          simp [θ, hvA, hvB, hv10, hv11, hv21]
      · have hmem3 : r ∈ (allRowsP ts).drop 3 := by
          have hsw3 : ∀ (x0 x1 x2 : Pattern 2) (xs : List (Pattern 2)),
              ([x0, x1, x2] ++ xs).drop 3 = xs := fun _ _ _ _ => rfl
          unfold allRowsP
          rw [List.append_assoc, hsw3]
          exact List.mem_append_right _ hgrp
        rw [subst_delZ_eq_of_no_z (no_z_in_row_of_ge3 ts r hmem3)]
        obtain ⟨hA, hB, _, _, h10, h11, _, h21⟩ := no_switch_vars_in_drop3 ts r hmem3
        refine subst_eq_of_eq_on fun v hv => ?_
        have hvA : v ≠ vA := fun he => hA (he ▸ hv)
        have hvB : v ≠ vB := fun he => hB (he ▸ hv)
        have hv10 : v ≠ vStar 1 0 := fun he => h10 (he ▸ hv)
        have hv11 : v ≠ vStar 1 1 := fun he => h11 (he ▸ hv)
        have hv21 : v ≠ vStar 2 1 := fun he => h21 (he ▸ hv)
        simp [θ, hvA, hvB, hv10, hv11, hv21]
    · -- w = 1^k (k ≥ 0)
      have hw_rep : w = List.replicate w.length 1 := by
        have haux : ∀ u : List (Fin 2), (0 : Fin 2) ∉ u → u = List.replicate u.length 1 := by
          intro u hu
          induction u with
          | nil => rfl
          | cons c cs ih =>
            have hc : c = 1 := fin2_ne_zero (fun h0 => hu (h0 ▸ by simp))
            subst hc
            rw [List.length_cons, List.replicate_succ]
            exact congrArg (1 :: ·) (ih (fun h0 => hu (List.mem_cons_of_mem _ h0)))
        exact haux w hno0
      have hS1_inf : [0] ++ (w ++ w ++ w ++ w) ++ [1] <:+:
          σ (vStar 0 0) ++ [0] ++ σ vA ++ σ vz ++ (w ++ w ++ w ++ w) ++ [1] ++ σ (vStar 0 1) := by
        have h := infix_zero_ones_of_mem_zero (a := 4 * w.length + 1) (u := [0] ++ σ vA ++ σ vz) (by simp)
        have hR : List.replicate (4 * w.length + 1) (1 : Fin 2) = (w ++ w ++ w ++ w) ++ [1] := by
          conv_rhs => rw [hw_rep]
          simp only [show ([1] : List (Fin 2)) = List.replicate 1 1 from rfl, ← List.replicate_add]
          rw [show 4 * w.length + 1 = w.length + w.length + w.length + w.length + 1 by omega]
        rw [hR] at h
        obtain ⟨p0, q0, hpq⟩ := h
        exact ⟨σ (vStar 0 0) ++ p0, q0 ++ σ (vStar 0 1), by
          have := congrArg (fun l => σ (vStar 0 0) ++ l ++ σ (vStar 0 1)) hpq
          simpa only [List.append_assoc] using this⟩
      obtain ⟨pS1, qS1, hS1_eq⟩ := hS1_inf
      let θ : ℕ → List (Fin 2) := fun v =>
        if v = vA then []
        else if v = vB then σ vz ++ σ vB
        else if v = vStar 0 0 then pS1
        else if v = vStar 0 1 then qS1
        else if v = vStar 2 0 then σ (vStar 2 0) ++ σ vA
        else σ v
      apply hrow_match_of_all θ
      intro r hr
      unfold rows allRowsP at hr
      rcases List.mem_append.1 hr with hswsel | hgrp
      · rcases List.mem_append.1 hswsel with hsw | hsel
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsw
          rcases hsw with rfl | rfl | rfl
          · have hdz : delZ [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vz, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] =
                [Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)] := by
              simp [delZ, vx, vz, vA, vStar, Nat.pair_eq_pair]
            rw [hdz]
            simp only [subst, List.flatMap_cons, List.flatMap_nil, Sum.elim_inl, Sum.elim_inr, List.append_nil]
            rw [show θ (vStar 0 0) = pS1 by simp [θ, vA, vB, vStar, Nat.pair_eq_pair],
              show θ (vStar 0 1) = qS1 by simp [θ, vA, vB, vStar, Nat.pair_eq_pair],
              show θ vx = w by simp [θ, vx, vA, vB, vStar, Nat.pair_eq_pair, w],
              show θ vA = [] by simp [θ, vA, vB, vStar, Nat.pair_eq_pair]]
            simpa only [w, List.append_assoc, List.cons_append, List.nil_append] using hS1_eq
          · have hdz : delZ [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vz, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] =
                [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)] := by
              simp [delZ, vx, vz, vB, vStar, Nat.pair_eq_pair]
            rw [hdz]
            simp [subst, θ, vx, vz, vA, vB, vStar, Nat.pair_eq_pair, List.append_assoc]
          · have hdz : delZ [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vz, Sum.inr vB, Sum.inr (vStar 2 1)] =
                [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vB, Sum.inr (vStar 2 1)] := by
              simp [delZ, vz, vA, vB, vStar, Nat.pair_eq_pair]
            rw [hdz]
            simp [subst, θ, vx, vz, vA, vB, vStar, Nat.pair_eq_pair, List.append_assoc]
        · have hmem3 : r ∈ (allRowsP ts).drop 3 := by
            have hsw3 : ∀ (x0 x1 x2 : Pattern 2) (xs : List (Pattern 2)),
                ([x0, x1, x2] ++ xs).drop 3 = xs := fun _ _ _ _ => rfl
            unfold allRowsP
            rw [List.append_assoc, hsw3]
            exact List.mem_append_left _ hsel
          rw [subst_delZ_eq_of_no_z (no_z_in_row_of_ge3 ts r hmem3)]
          obtain ⟨hA, hB, h00, h01, _, _, h20, _⟩ := no_switch_vars_in_drop3 ts r hmem3
          refine subst_eq_of_eq_on fun v hv => ?_
          have hvA : v ≠ vA := fun he => hA (he ▸ hv)
          have hvB : v ≠ vB := fun he => hB (he ▸ hv)
          have hv00 : v ≠ vStar 0 0 := fun he => h00 (he ▸ hv)
          have hv01 : v ≠ vStar 0 1 := fun he => h01 (he ▸ hv)
          have hv20 : v ≠ vStar 2 0 := fun he => h20 (he ▸ hv)
          simp [θ, hvA, hvB, hv00, hv01, hv20]
      · have hmem3 : r ∈ (allRowsP ts).drop 3 := by
          have hsw3 : ∀ (x0 x1 x2 : Pattern 2) (xs : List (Pattern 2)),
              ([x0, x1, x2] ++ xs).drop 3 = xs := fun _ _ _ _ => rfl
          unfold allRowsP
          rw [List.append_assoc, hsw3]
          exact List.mem_append_right _ hgrp
        rw [subst_delZ_eq_of_no_z (no_z_in_row_of_ge3 ts r hmem3)]
        obtain ⟨hA, hB, h00, h01, _, _, h20, _⟩ := no_switch_vars_in_drop3 ts r hmem3
        refine subst_eq_of_eq_on fun v hv => ?_
        have hvA : v ≠ vA := fun he => hA (he ▸ hv)
        have hvB : v ≠ vB := fun he => hB (he ▸ hv)
        have hv00 : v ≠ vStar 0 0 := fun he => h00 (he ▸ hv)
        have hv01 : v ≠ vStar 0 1 := fun he => h01 (he ▸ hv)
        have hv20 : v ≠ vStar 2 0 := fun he => h20 (he ▸ hv)
        simp [θ, hvA, hvB, hv00, hv01, hv20]

/-! #### `Primrec` instances and `OMA.disproof` -/

def testEquiv : Bool × Bool × Pattern 2 ≃ Test where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun t := (t.hasL, t.hasR, t.body)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

instance : Primcodable Test :=
  Primcodable.ofEquiv (Bool × Bool × Pattern 2) testEquiv.symm

lemma primrec_test_mk : Primrec (fun p : Bool × Bool × Pattern 2 => Test.mk p.1 p.2.1 p.2.2) :=
  Primrec.of_equiv (e := testEquiv.symm) |>.comp Primrec.id |> fun _ =>
    (Primrec.of_equiv_symm (e := testEquiv.symm))

lemma primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have heq : (List.sum : List ℕ → ℕ) = fun l => l.foldl (· + ·) 0 := by
    funext l
    have hacc (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a + xs.sum := by
      induction xs generalizing a with
      | nil => simp
      | cons x xs ih => simp [List.foldl_cons, ih, Nat.add_assoc]
    simpa using (hacc l 0).symm
  rw [heq]
  exact Primrec.list_foldl Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

lemma primrec_list_replicate {α : Type*} [Primcodable α] (a : α) :
    Primrec (fun n : ℕ => List.replicate n a) := by
  have heq : (fun n : ℕ => List.replicate n a) =
      fun n => (fun l : List α => a :: l)^[n] [] := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [Function.iterate_succ_apply', List.replicate_succ, ih]
  rw [heq]
  exact Primrec.nat_iterate Primrec.id (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂

lemma primrec_list_filter {α : Type*} [Primcodable α] (p : α → Bool) (hp : Primrec p) :
    Primrec (fun l : List α => l.filter p) := by
  have heq : (fun l : List α => l.filter p) =
      fun l => l.flatMap (fun x => if p x = true then [x] else []) := by
    funext l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.flatMap_cons, ih]
      split_ifs <;> simp
  rw [heq]
  exact Primrec.list_flatMap Primrec.id
    (Primrec.ite (Primrec.eq.comp (hp.comp Primrec.snd) (Primrec.const true))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.const [])).to₂

lemma primrec_testsI : Primrec testsI := by
  unfold testsI
  have hlen : Primrec (fun S : List (Fin 2) => List.range S.length) :=
    Primrec.list_range.comp Primrec.list_length
  have hstep : Primrec (fun p : List (Fin 2) × ℕ =>
      Test.mk false true ((p.1.take p.2).map Sum.inl ++
        [Sum.inl (match p.1[p.2]? with | some 0 => (1 : Fin 2) | _ => 0)])) := by
    have hmap : Primrec (fun p : List (Fin 2) × ℕ => ((p.1.take p.2).map Sum.inl : Pattern 2)) :=
      Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst)
        (Primrec.sumInl.comp Primrec.snd).to₂
    have hbit : Primrec (fun p : List (Fin 2) × ℕ =>
        match p.1[p.2]? with | some 0 => (1 : Fin 2) | _ => 0) :=
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.const (0 : Fin 2))
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (0 : Fin 2)))
          (Primrec.const (1 : Fin 2)) (Primrec.const (0 : Fin 2))).to₂).of_eq
        fun ⟨l, n⟩ => by cases l[n]? with | none => rfl | some c => fin_cases c <;> rfl
    have hbody : Primrec (fun p : List (Fin 2) × ℕ =>
        (p.1.take p.2).map Sum.inl ++
          [Sum.inl (match p.1[p.2]? with | some 0 => (1 : Fin 2) | _ => 0)] : List (Fin 2) × ℕ → Pattern 2) :=
      Primrec.list_append.comp hmap
        (Primrec.list_cons.comp (Primrec.sumInl.comp hbit) (Primrec.const ([] : Pattern 2)))
    exact (Primrec.of_equiv_symm (e := testEquiv.symm)).comp
      (Primrec.pair (Primrec.const false) (Primrec.pair (Primrec.const true) hbody))
  exact Primrec.list_map hlen hstep.to₂

lemma primrec_testsII : Primrec testsII := by
  unfold testsII
  have hlen : Primrec (fun S : List (Fin 2) => List.range S.length) :=
    Primrec.list_range.comp Primrec.list_length
  have hstep : Primrec (fun p : List (Fin 2) × ℕ =>
      Test.mk true false ((p.1.take (p.2 + 1)).map Sum.inl)) := by
    have hbody : Primrec (fun p : List (Fin 2) × ℕ => ((p.1.take (p.2 + 1)).map Sum.inl : Pattern 2)) :=
      Primrec.list_map (Primrec.list_take.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)
        (Primrec.sumInl.comp Primrec.snd).to₂
    exact (Primrec.of_equiv_symm (e := testEquiv.symm)).comp
      (Primrec.pair (Primrec.const true) (Primrec.pair (Primrec.const false) hbody))
  exact Primrec.list_map hlen hstep.to₂

lemma primrec_buildTests_const (M : List CM.Instr) : Primrec (buildTests M) := by
  unfold buildTests
  exact Primrec.list_cons.comp (Primrec.const t1)
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp primrec_testsI primrec_testsII)
        (Primrec.const (testsIII M.length)))
      (Primrec.const (testsIV M)))

lemma primrec_test_unpair : Primrec (fun t : Test => (t.hasL, t.hasR, t.body)) :=
  Primrec.of_equiv (e := testEquiv.symm)

lemma primrec_nat_pair : Primrec₂ Nat.pair :=
  Primrec₂.natPair

lemma primrec_patOfTest : Primrec₂ patOfTest := by
  unfold patOfTest
  have hL : Primrec₂ (fun (ti : ℕ) (t : Test) => if t.hasL then [Sum.inr (vCtx ti 0)] else []) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (primrec_test_unpair.comp Primrec.snd)) (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 3)
        (primrec_nat_pair.comp Primrec.fst (Primrec.const 0)))) (Primrec.const ([] : Pattern 2)))
      (Primrec.const ([] : Pattern 2))).to₂
  have hR : Primrec₂ (fun (ti : ℕ) (t : Test) => if t.hasR then [Sum.inr (vCtx ti 1)] else []) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp (primrec_test_unpair.comp Primrec.snd))) (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 3)
        (primrec_nat_pair.comp Primrec.fst (Primrec.const 1)))) (Primrec.const ([] : Pattern 2)))
      (Primrec.const ([] : Pattern 2))).to₂
  have hM : Primrec₂ (fun (ti : ℕ) (t : Test) =>
      t.body.map fun s : Fin 2 ⊕ ℕ => (match s with
        | Sum.inl 0 => Sum.inr (vJ ti)
        | Sum.inl 1 => Sum.inr (vH ti)
        | Sum.inr u => Sum.inr (vUvar ti u) : Fin 2 ⊕ ℕ)) := by
    have hleft : Primrec (fun q : (ℕ × Test) × Fin 2 =>
        if q.2 = 0 then (Sum.inr (vJ q.1.1) : Fin 2 ⊕ ℕ) else Sum.inr (vH q.1.1)) :=
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (0 : Fin 2)))
        (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 1)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)) (Primrec.const 1))))
        (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 1)
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))))
    have hright : Primrec (fun q : (ℕ × Test) × ℕ => (Sum.inr (vUvar q.1.1 q.2) : Fin 2 ⊕ ℕ)) :=
      Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 4)
        (primrec_nat_pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    have hleft2 : Primrec₂ (fun (a : (ℕ × Test) × (Fin 2 ⊕ ℕ)) (c : Fin 2) =>
        if c = 0 then (Sum.inr (vJ a.1.1) : Fin 2 ⊕ ℕ) else Sum.inr (vH a.1.1)) :=
      (hleft.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
    have hright2 : Primrec₂ (fun (a : (ℕ × Test) × (Fin 2 ⊕ ℕ)) (u : ℕ) =>
        (Sum.inr (vUvar a.1.1 u) : Fin 2 ⊕ ℕ)) :=
      (hright.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
    have hf : Primrec (fun q : (ℕ × Test) × (Fin 2 ⊕ ℕ) => (match q.2 with
        | Sum.inl 0 => Sum.inr (vJ q.1.1)
        | Sum.inl 1 => Sum.inr (vH q.1.1)
        | Sum.inr u => Sum.inr (vUvar q.1.1 u) : Fin 2 ⊕ ℕ)) :=
      (Primrec.sumCasesOn (α := (ℕ × Test) × (Fin 2 ⊕ ℕ)) (β := Fin 2) (γ := ℕ) (σ := Fin 2 ⊕ ℕ)
        Primrec.snd hleft2 hright2).of_eq
        fun ⟨⟨ti, _⟩, s⟩ => by cases s with | inl c => fin_cases c <;> rfl | inr u => rfl
    exact (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp (primrec_test_unpair.comp Primrec.snd))) hf.to₂).to₂
  have hLM : Primrec (fun p : ℕ × Test => (if p.2.hasL then [Sum.inr (vCtx p.1 0)] else []) ++
      p.2.body.map (fun s : Fin 2 ⊕ ℕ => (match s with
        | Sum.inl 0 => Sum.inr (vJ p.1)
        | Sum.inl 1 => Sum.inr (vH p.1)
        | Sum.inr u => Sum.inr (vUvar p.1 u) : Fin 2 ⊕ ℕ))) :=
    Primrec.list_append.comp hL hM
  exact (Primrec.list_append.comp hLM hR).to₂

lemma primrec_testExprs : Primrec₂ testExprs := by
  unfold testExprs
  have hbody : Primrec (fun p : ℕ × Test => p.2.body) :=
    Primrec.snd.comp (Primrec.snd.comp (primrec_test_unpair.comp Primrec.snd))
  have hu : Primrec (fun p : ℕ × Test => unaryOccs p.2.body) := by
    have heq : (fun p : ℕ × Test => unaryOccs p.2.body) =
        fun p => p.2.body.filterMap (fun s : Fin 2 ⊕ ℕ => Sum.casesOn (motive := fun _ => Option ℕ) s (fun _ => none) some) := by
      funext p; unfold unaryOccs; congr 1; funext s; cases s <;> rfl
    rw [heq]
    have hfm : Primrec (fun q : (ℕ × Test) × (Fin 2 ⊕ ℕ) =>
        Sum.casesOn (motive := fun _ => Option ℕ) q.2 (fun _ => none) some) :=
      Primrec.sumCasesOn (α := (ℕ × Test) × (Fin 2 ⊕ ℕ)) (β := Fin 2) (γ := ℕ) (σ := Option ℕ)
        Primrec.snd (Primrec.const (none : Option ℕ)).to₂ (Primrec.option_some.comp Primrec.snd).to₂
    exact Primrec.listFilterMap hbody hfm.to₂
  have hpair : Primrec₂ (fun (p : ℕ × Test) (u : ℕ) =>
      ([[Sum.inr (vG p.1 u), Sum.inr (vUvar p.1 u), Sum.inr (vH p.1), Sum.inr (vN p.1 u)],
        [Sum.inr (vG p.1 u), Sum.inr (vH p.1), Sum.inr (vUvar p.1 u), Sum.inr (vN p.1 u)]] : List (Pattern 2))) := by
    have hpG : Primrec (fun q : (ℕ × Test) × ℕ => (Sum.inr (vG q.1.1 q.2) : Fin 2 ⊕ ℕ)) :=
      Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 6)
        (primrec_nat_pair.comp (Primrec.fst.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
    have hpN : Primrec (fun q : (ℕ × Test) × ℕ => (Sum.inr (vN q.1.1 q.2) : Fin 2 ⊕ ℕ)) :=
      Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 6)
        (primrec_nat_pair.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))))
    have hpU : Primrec (fun q : (ℕ × Test) × ℕ => (Sum.inr (vUvar q.1.1 q.2) : Fin 2 ⊕ ℕ)) :=
      Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 4)
        (primrec_nat_pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
    have hpH : Primrec (fun q : (ℕ × Test) × ℕ => (Sum.inr (vH q.1.1) : Fin 2 ⊕ ℕ)) :=
      Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 1)
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst)))
    have hl1 : Primrec (fun q : (ℕ × Test) × ℕ => ([Sum.inr (vG q.1.1 q.2), Sum.inr (vUvar q.1.1 q.2), Sum.inr (vH q.1.1), Sum.inr (vN q.1.1 q.2)] : Pattern 2)) :=
      Primrec.list_cons.comp hpG (Primrec.list_cons.comp hpU (Primrec.list_cons.comp hpH (Primrec.list_cons.comp hpN (Primrec.const ([] : Pattern 2)))))
    have hl2 : Primrec (fun q : (ℕ × Test) × ℕ => ([Sum.inr (vG q.1.1 q.2), Sum.inr (vH q.1.1), Sum.inr (vUvar q.1.1 q.2), Sum.inr (vN q.1.1 q.2)] : Pattern 2)) :=
      Primrec.list_cons.comp hpG (Primrec.list_cons.comp hpH (Primrec.list_cons.comp hpU (Primrec.list_cons.comp hpN (Primrec.const ([] : Pattern 2)))))
    exact (Primrec.list_cons.comp hl1 (Primrec.list_cons.comp hl2 (Primrec.const ([] : List (Pattern 2))))).to₂
  exact (Primrec.list_cons.comp primrec_patOfTest (Primrec.list_flatMap hu hpair)).to₂

lemma primrec_groupRows : Primrec (fun q : (ℕ × ℕ) × Pattern 2 => groupRows q.1.1 q.1.2 q.2) := by
  unfold groupRows
  have hti : Primrec (fun q : (ℕ × ℕ) × Pattern 2 => q.1.1) := Primrec.fst.comp Primrec.fst
  have hei : Primrec (fun q : (ℕ × ℕ) × Pattern 2 => q.1.2) := Primrec.snd.comp Primrec.fst
  have he : Primrec (fun q : (ℕ × ℕ) × Pattern 2 => q.2) := Primrec.snd
  have hst (k side : ℕ) : Primrec (fun q : (ℕ × ℕ) × Pattern 2 =>
      (Sum.inr (vStar (Nat.pair 10 (Nat.pair q.1.1 (3 * q.1.2 + k))) side) : Fin 2 ⊕ ℕ)) :=
    Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 2)
      (primrec_nat_pair.comp (primrec_nat_pair.comp (Primrec.const 10)
        (primrec_nat_pair.comp hti (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hei) (Primrec.const k))))
        (Primrec.const side)))
  have hU : Primrec (fun q : (ℕ × ℕ) × Pattern 2 => (Sum.inr (vU q.1.1 q.1.2) : Fin 2 ⊕ ℕ)) :=
    Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 5)
      (primrec_nat_pair.comp hti (Primrec.nat_mul.comp (Primrec.const 2) hei)))
  have hW : Primrec (fun q : (ℕ × ℕ) × Pattern 2 => (Sum.inr (vW q.1.1 q.1.2) : Fin 2 ⊕ ℕ)) :=
    Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 5)
      (primrec_nat_pair.comp hti (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hei) (Primrec.const 1))))
  have hr1 := Primrec.list_append.comp (Primrec.const [Sum.inr vd, Sum.inr vx])
    (Primrec.list_append.comp he (Primrec.list_cons.comp hU (Primrec.list_cons.comp (Primrec.const (Sum.inl 1)) (Primrec.list_cons.comp (hst 0 1) (Primrec.const [])))))
  have hr2 := Primrec.list_append.comp
    (Primrec.list_cons.comp (hst 1 0) (Primrec.list_cons.comp (Primrec.const (Sum.inl 1)) (Primrec.list_cons.comp hW (Primrec.const []))))
    (Primrec.list_append.comp he (Primrec.const [Sum.inr vx, Sum.inr vd]))
  have hr3 := Primrec.list_cons.comp (Primrec.const (Sum.inr vx))
    (Primrec.list_cons.comp hU (Primrec.list_cons.comp (Primrec.const (Sum.inl 1)) (Primrec.list_cons.comp (hst 2 1) (Primrec.const []))))
  exact Primrec.list_cons.comp hr1 (Primrec.list_cons.comp hr2 (Primrec.list_cons.comp hr3 (Primrec.const [])))

lemma primrec_allRowsP : Primrec allRowsP := by
  unfold allRowsP
  have hlen : Primrec (fun ts : List Test => ts.length + 1) := Primrec.succ.comp Primrec.list_length
  have hrange : Primrec (fun ts : List Test => List.range (ts.length + 1)) :=
    Primrec.list_range.comp hlen
  have hH : Primrec (fun ts : List Test => (List.range (ts.length + 1)).map (fun i => (Sum.inr (vH i) : Fin 2 ⊕ ℕ))) :=
    Primrec.list_map hrange (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to₂
  have hJ : Primrec (fun ts : List Test => (List.range (ts.length + 1)).map (fun i => (Sum.inr (vJ i) : Fin 2 ⊕ ℕ))) :=
    Primrec.list_map hrange (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 1)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)))).to₂
  have hpairHJ : Primrec₂ (fun (_ : List Test) (i : ℕ) => [(Sum.inr (vH i) : Fin 2 ⊕ ℕ), Sum.inr (vJ i)]) :=
    (Primrec.list_cons.comp (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
      (Primrec.list_cons.comp (Primrec.sumInr.comp (primrec_nat_pair.comp (Primrec.const 1)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))))
        (Primrec.const []))).to₂
  have hHJ := Primrec.list_flatMap hrange hpairHJ
  have hHJrev := Primrec.list_flatMap (Primrec.list_reverse.comp hrange) hpairHJ
  have hsw : Primrec (fun _ : List Test =>
      ([[Sum.inr (vStar 0 0), Sum.inl 0, Sum.inr vA, Sum.inr vz, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inl 1, Sum.inr (vStar 0 1)],
        [Sum.inr (vStar 1 0), Sum.inl 0, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vx, Sum.inr vz, Sum.inr vB, Sum.inl 1, Sum.inr (vStar 1 1)],
        [Sum.inr (vStar 2 0), Sum.inr vA, Sum.inr vz, Sum.inr vB, Sum.inr (vStar 2 1)]] : List (Pattern 2))) :=
    Primrec.const _
  have hs0 := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [Sum.inr vx]) hH)
    (Primrec.const [Sum.inr vR, Sum.inr vR, Sum.inl 0, Sum.inr (vStar 3 1)])
  have hs1 := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [Sum.inr (vStar 4 0), Sum.inl 1, Sum.inr vT, Sum.inr vT]) hJ)
    (Primrec.const [Sum.inr vx])
  have hs2 := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const [Sum.inr (vStar 5 0), Sum.inr vx]) hH) hJ)
    (Primrec.const [Sum.inr (vStar 5 1)])
  have hs3 := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [Sum.inr (vStar 6 0), Sum.inr vx]) hHJ)
    (Primrec.const [Sum.inr (vStar 6 1)])
  have hs4 := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const [Sum.inr (vStar 7 0), Sum.inr vx]) hHJrev)
    (Primrec.const [Sum.inr (vStar 7 1)])
  have hsel := Primrec.list_cons.comp hs0 (Primrec.list_cons.comp hs1 (Primrec.list_cons.comp hs2
    (Primrec.list_cons.comp hs3 (Primrec.list_cons.comp hs4 (Primrec.const
      ([[Sum.inr (vStar 8 0), Sum.inl 1, Sum.inr vx, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inr vd, Sum.inl 0, Sum.inr (vStar 8 1)],
        [Sum.inr vd, Sum.inr vx, Sum.inr (vH 0), Sum.inr vF, Sum.inl 0, Sum.inr (vStar 9 1)]] : List (Pattern 2)))))))
  have hgrps : Primrec (fun ts : List Test =>
      (List.range ts.length).flatMap fun idx =>
        match ts[idx]? with
        | none => []
        | some t =>
          let es := testExprs (idx + 1) t
          (List.range es.length).flatMap fun ei =>
            match es[ei]? with
            | none => []
            | some e => groupRows (idx + 1) ei e) := by
    have hinner : Primrec (fun q : ((List Test × ℕ) × Test) × ℕ =>
        match (testExprs (q.1.1.2 + 1) q.1.2)[q.2]? with
        | none => ([] : List (Pattern 2))
        | some e => groupRows (q.1.1.2 + 1) q.2 e) :=
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp
          (primrec_testExprs.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd)
        (Primrec.const ([] : List (Pattern 2)))
        (primrec_groupRows.comp (Primrec.pair
          (Primrec.pair
            (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd)).to₂).of_eq
        fun ⟨⟨⟨ts, idx⟩, t⟩, ei⟩ => by cases (testExprs (idx + 1) t)[ei]? <;> rfl
    have hmid : Primrec (fun r : (List Test × ℕ) × Test =>
        (List.range (testExprs (r.1.2 + 1) r.2).length).flatMap fun ei =>
          match (testExprs (r.1.2 + 1) r.2)[ei]? with
          | none => ([] : List (Pattern 2))
          | some e => groupRows (r.1.2 + 1) ei e) :=
      Primrec.list_flatMap
        (Primrec.list_range.comp (Primrec.list_length.comp
          (primrec_testExprs.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
        hinner.to₂
    have houter : Primrec (fun p : List Test × ℕ =>
        match p.1[p.2]? with
        | none => ([] : List (Pattern 2))
        | some t =>
          let es := testExprs (p.2 + 1) t
          (List.range es.length).flatMap fun ei =>
            match es[ei]? with
            | none => []
            | some e => groupRows (p.2 + 1) ei e) :=
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.const ([] : List (Pattern 2)))
        hmid.to₂).of_eq fun ⟨ts, idx⟩ => by cases ts[idx]? <;> rfl
    exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) houter.to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp hsw hsel) hgrps

lemma primrec_buildP_const (M : List CM.Instr) : Primrec (buildP M) := by
  unfold buildP
  have hrows : Primrec (fun S : List (Fin 2) => allRowsP (buildTests M S)) :=
    primrec_allRowsP.comp (primrec_buildTests_const M)
  have htot : Primrec (fun S : List (Fin 2) => totalLen (allRowsP (buildTests M S))) := by
    unfold totalLen
    exact primrec_list_sum.comp (Primrec.list_map hrows (Primrec.list_length.comp Primrec.snd).to₂)
  have hlam : Primrec (fun S : List (Fin 2) => (M.length + 4) * totalLen (allRowsP (buildTests M S)) + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const (M.length + 4)) htot)
  have hsep : Primrec (fun lam : ℕ => sepPat lam) := by
    unfold sepPat
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [Sum.inl 1]) (primrec_list_replicate (Sum.inl 0)))
      (Primrec.const [Sum.inl 1])
  exact Primrec.list_append.comp
    (Primrec.list_flatMap hrows (Primrec.list_append.comp (hsep.comp (hlam.comp Primrec.fst)) Primrec.snd).to₂)
    (hsep.comp hlam)

lemma primrec_buildQ_const (M : List CM.Instr) : Primrec (buildQ M) := by
  unfold buildQ delZ
  exact (primrec_list_filter (fun s : Fin 2 ⊕ ℕ => decide (s ≠ Sum.inr vz))
    (PrimrecPred.decide ((Primrec.eq.comp Primrec.id (Primrec.const (Sum.inr vz))).not))).comp (primrec_buildP_const M)

noncomputable def S_word (e : ℕ) : List (Fin 2) :=
  List.replicate (UnivCM.M_univ.length + 4) 0 ++ [1] ++
    encCfg UnivCM.M_univ.length ⟨UnivCM.entry0, fun j => if j = 0 then UnivCM.enc5Input e else 0⟩ ++ [0]

lemma primrec_S_word : Primrec S_word := by
  unfold S_word encCfg
  have henc := UnivCM.primrec_enc5Input
  refine Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.const (List.replicate (UnivCM.M_univ.length + 4) 0 ++ [1]))
      ?_)
    (Primrec.const [0])
  have h1 : Primrec (fun _ : ℕ => List.replicate (min UnivCM.entry0 UnivCM.M_univ.length + 1) (0 : Fin 2)) :=
    Primrec.const _
  have h2 : Primrec (fun e : ℕ => List.replicate (UnivCM.enc5Input e + 1) (1 : Fin 2)) :=
    (primrec_list_replicate (1 : Fin 2)).comp (Primrec.succ.comp henc)
  have htail : Primrec (fun _ : ℕ =>
      List.replicate (UnivCM.M_univ.length + 2) (0 : Fin 2) ++
      List.replicate 1 1 ++ List.replicate (UnivCM.M_univ.length + 2) 0 ++
      List.replicate 1 1 ++ List.replicate (UnivCM.M_univ.length + 2) 0 ++
      List.replicate 1 1 ++ List.replicate (UnivCM.M_univ.length + 2) 0 ++
      List.replicate 1 1) := Primrec.const _
  have heq : (fun e : ℕ =>
      List.replicate (min UnivCM.entry0 UnivCM.M_univ.length + 1) (0 : Fin 2) ++
      List.replicate ((if (0 : CM.Cnt) = 0 then UnivCM.enc5Input e else 0) + 1) 1 ++
      List.replicate (UnivCM.M_univ.length + 2) 0 ++
      List.replicate ((if (1 : CM.Cnt) = 0 then UnivCM.enc5Input e else 0) + 1) 1 ++
      List.replicate (UnivCM.M_univ.length + 2) 0 ++
      List.replicate ((if (2 : CM.Cnt) = 0 then UnivCM.enc5Input e else 0) + 1) 1 ++
      List.replicate (UnivCM.M_univ.length + 2) 0 ++
      List.replicate ((if (3 : CM.Cnt) = 0 then UnivCM.enc5Input e else 0) + 1) 1 ++
      List.replicate (UnivCM.M_univ.length + 2) 0 ++
      List.replicate ((if (4 : CM.Cnt) = 0 then UnivCM.enc5Input e else 0) + 1) 1) =
    (fun e : ℕ =>
      List.replicate (min UnivCM.entry0 UnivCM.M_univ.length + 1) (0 : Fin 2) ++
      List.replicate (UnivCM.enc5Input e + 1) 1 ++
      (List.replicate (UnivCM.M_univ.length + 2) 0 ++
        List.replicate 1 1 ++ List.replicate (UnivCM.M_univ.length + 2) 0 ++
        List.replicate 1 1 ++ List.replicate (UnivCM.M_univ.length + 2) 0 ++
        List.replicate 1 1 ++ List.replicate (UnivCM.M_univ.length + 2) 0 ++
        List.replicate 1 1)) := by
    funext e; simp [List.append_assoc]
  exact heq ▸ Primrec.list_append.comp (Primrec.list_append.comp h1 h2) htail

lemma not_eq_comp_dec (M : List CM.Instr) (f : ℕ → List (Fin 2)) (hf : Primrec f)
    (hdec : ComputablePred fun p : Pattern 2 × Pattern 2 => ELang p.1 = ELang p.2) :
    ComputablePred fun e : ℕ => ¬ (ELang (buildP M (f e)) = ELang (buildQ M (f e))) := by
  let g : ℕ → Pattern 2 × Pattern 2 := fun e => (buildP M (f e), buildQ M (f e))
  have hg : Computable g :=
    (((primrec_buildP_const M).comp hf).pair ((primrec_buildQ_const M).comp hf)).to_comp
  obtain ⟨hd, hc⟩ := hdec
  have hc' : Computable (fun e : ℕ => @decide (ELang (g e).1 = ELang (g e).2) (hd (g e))) :=
    Computable.comp (f := fun p : Pattern 2 × Pattern 2 => @decide (ELang p.1 = ELang p.2) (hd p))
      (g := g) hc hg
  refine ⟨fun e => @instDecidableNot _ (hd (g e)),
    (Primrec.not.to_comp.comp hc').of_eq fun e => by
      dsimp only [Function.comp_def]
      cases hd (g e) <;> simp [g]⟩

end EpFinal

end ErasingPatternDisproof

open OMA.S_erasing_pattern_language_equivalence ErasingPatternDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_erasing_pattern_language_equivalence.main) := by
  intro hmain
  have hnot := EpFinal.not_eq_comp_dec UnivCM.M_univ EpFinal.S_word EpFinal.primrec_S_word
    (hmain 2 (le_refl 2))
  have hiff : ∀ e : ℕ,
      (¬ (ELang (SwitchRows.buildP UnivCM.M_univ (EpFinal.S_word e)) =
          ELang (SwitchRows.buildQ UnivCM.M_univ (EpFinal.S_word e)))) ↔
      (UnivCM.univFn e).Dom := by
    intro e
    have hS : EpFinal.S_word e =
        List.replicate (UnivCM.M_univ.length + 4) 0 ++ [1] ++
          Graham.encCfg UnivCM.M_univ.length (UnivCM.initCfg e) ++ [0] := rfl
    rw [← UnivCM.univ_halts_iff e]
    constructor
    · intro hne
      by_contra hnh
      apply hne
      rw [hS]
      exact Set.Subset.antisymm (EpFinal.prop6_subset UnivCM.M_univ (UnivCM.initCfg e) hnh)
        (EpFinal.lang_Q_subset_P UnivCM.M_univ _)
    · intro hh heq
      rw [hS] at heq
      exact EpFinal.prop7_not_subset UnivCM.M_univ (UnivCM.initCfg e) hh (by rw [heq])
  have hhalt : ComputablePred (fun e : ℕ => (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0).Dom) := by
    have : (fun e : ℕ => ¬ (ELang (SwitchRows.buildP UnivCM.M_univ (EpFinal.S_word e)) =
        ELang (SwitchRows.buildQ UnivCM.M_univ (EpFinal.S_word e)))) =
      (fun e : ℕ => (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0).Dom) :=
      funext fun e => propext (hiff e)
    rw [← this]; exact hnot
  have hcode : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    obtain ⟨hd, hc⟩ := hhalt
    refine ⟨fun c => by simpa [Denumerable.ofNat_encode] using hd (Encodable.encode c),
      (hc.comp Computable.encode).of_eq fun c => by simp [Denumerable.ofNat_encode]⟩
  exact ComputablePred.halting_problem 0 hcode

