import OMAStatements.S_wp1m_baaabaaa_aaba

/-!
# Termination of Adian's prefix-rewriting system for `baaabaaa = aaba`

Self-contained kernel-verified proof using a 6-component lexicographic measure on a
greedy left-to-right prefix parser with prefix liveness tracking and finite-state
abstraction certificates for the 7 strict-decrease and 2 length-decrease rules.
-/

namespace Wp1mProof
open OMA.S_wp1m_baaabaaa_aaba

/-- The 12 non-empty prefixes of `u = baaabaaa` and `v = aaba`. -/
inductive Sym : Type
  | sa | sb | sA | sB | sC | sD | sE | sF | sG | sH | sU | sV
  deriving DecidableEq, Repr

/-- Word representation of each `Sym`. -/
def fromSym : Sym → List Bool
  | .sa => [false]
  | .sb => [true]
  | .sA => [false, false]
  | .sB => [true, false]
  | .sC => [false, false, true]
  | .sD => [true, false, false]
  | .sE => [true, false, false, false]
  | .sF => [true, false, false, false, true]
  | .sG => [true, false, false, false, true, false]
  | .sH => [true, false, false, false, true, false, false]
  | .sU => [true, false, false, false, true, false, false, false]
  | .sV => [false, false, true, false]

/-- Partial inverse of `fromSym`. -/
def toSym? : List Bool → Option Sym
  | [false] => some .sa
  | [true] => some .sb
  | [false, false] => some .sA
  | [true, false] => some .sB
  | [false, false, true] => some .sC
  | [true, false, false] => some .sD
  | [true, false, false, false] => some .sE
  | [true, false, false, false, true] => some .sF
  | [true, false, false, false, true, false] => some .sG
  | [true, false, false, false, true, false, false] => some .sH
  | [true, false, false, false, true, false, false, false] => some .sU
  | [false, false, true, false] => some .sV
  | _ => none

lemma toSym?_fromSym (s : Sym) : toSym? (fromSym s) = some s := by
  cases s <;> rfl

lemma fromSym_of_toSym? {p : List Bool} {s : Sym} (h : toSym? p = some s) : fromSym s = p := by
  unfold toSym? at h
  split at h <;> simp_all [fromSym] <;> cases h <;> rfl

lemma toSym?_u : toSym? u = some .sU := rfl
lemma toSym?_v : toSym? v = some .sV := rfl

lemma toSym?_some_of_P {p : List Bool} (hp : P p) : ∃ s, toSym? p = some s := by
  rcases hp with ⟨hne, hpref | hpref⟩
  · rcases hpref with ⟨t, ht⟩
    match p, ht with
    | [], _ => exact absurd rfl hne
    | [x1], ht =>
      have : x1 = true := by cases x1 <;> simp [u, b, a] at ht ⊢
      exact ⟨.sb, by simp [this, toSym?]⟩
    | [x1, x2], ht =>
      simp [u, b, a] at ht
      exact ⟨.sB, by simp [ht, toSym?]⟩
    | [x1, x2, x3], ht =>
      simp [u, b, a] at ht
      exact ⟨.sD, by simp [ht, toSym?]⟩
    | [x1, x2, x3, x4], ht =>
      simp [u, b, a] at ht
      exact ⟨.sE, by simp [ht, toSym?]⟩
    | [x1, x2, x3, x4, x5], ht =>
      simp [u, b, a] at ht
      exact ⟨.sF, by simp [ht, toSym?]⟩
    | [x1, x2, x3, x4, x5, x6], ht =>
      simp [u, b, a] at ht
      exact ⟨.sG, by simp [ht, toSym?]⟩
    | [x1, x2, x3, x4, x5, x6, x7], ht =>
      simp [u, b, a] at ht
      exact ⟨.sH, by simp [ht, toSym?]⟩
    | [x1, x2, x3, x4, x5, x6, x7, x8], ht =>
      simp [u, b, a] at ht
      exact ⟨.sU, by simp [ht, toSym?]⟩
    | _::_::_::_::_::_::_::_::_::_, ht =>
      have := congrArg List.length ht; simp [u] at this
  · rcases hpref with ⟨t, ht⟩
    match p, ht with
    | [], _ => exact absurd rfl hne
    | [x1], ht =>
      simp [v, b, a] at ht
      exact ⟨.sa, by simp [ht, toSym?]⟩
    | [x1, x2], ht =>
      simp [v, b, a] at ht
      exact ⟨.sA, by simp [ht, toSym?]⟩
    | [x1, x2, x3], ht =>
      simp [v, b, a] at ht
      exact ⟨.sC, by simp [ht, toSym?]⟩
    | [x1, x2, x3, x4], ht =>
      simp [v, b, a] at ht
      exact ⟨.sV, by simp [ht, toSym?]⟩
    | _::_::_::_::_::_, ht =>
      have := congrArg List.length ht; simp [v] at this

lemma P_fromSym (s : Sym) : P (fromSym s) := by
  cases s
  · exact ⟨by simp [fromSym], Or.inr ⟨[false, true, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[false, false, false, true, false, false, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inr ⟨[true, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[false, false, true, false, false, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inr ⟨[false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[false, true, false, false, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[true, false, false, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[false, false, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[false, false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[false], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inl ⟨[], rfl⟩⟩
  · exact ⟨by simp [fromSym], Or.inr ⟨[], rfl⟩⟩

def isUV : Sym → Bool
  | .sU | .sV => true
  | _ => false

def isAE : Sym → Bool
  | .sA | .sE => true
  | _ => false

def isEFGH : Sym → Bool
  | .sE | .sF | .sG | .sH => true
  | _ => false

def isReset : Sym → Bool
  | .sa | .sb | .sC | .sD | .sF | .sH => true
  | _ => false

def weight : Sym → ℕ
  | .sA | .sa | .sB => 0
  | .sD | .sE | .sG => 1
  | .sb | .sC | .sH | .sU | .sV => 2
  | .sF => 3

def stepM (s : Sym) (m : ℕ) : ℕ :=
  if s = .sA then 4 * m
  else if isReset s then 1
  else m

lemma stepM_pos (s : Sym) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ stepM s m := by
  unfold stepM; split_ifs <;> omega

lemma stepM_mono (s : Sym) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : stepM s m₁ ≤ stepM s m₂ := by
  unfold stepM; split_ifs <;> omega

def singleSym (x : Bool) : Sym := if x then .sb else .sa

/-- One step of greedy prefix absorption: `(emitted?, nextState)`. -/
def nextSym (s : Sym) (x : Bool) : Option Sym × Sym :=
  match s, x with
  | .sa, false => (none, .sA)
  | .sb, false => (none, .sB)
  | .sA, true => (none, .sC)
  | .sB, false => (none, .sD)
  | .sC, false => (none, .sV)
  | .sD, false => (none, .sE)
  | .sE, true => (none, .sF)
  | .sF, false => (none, .sG)
  | .sG, false => (none, .sH)
  | .sH, false => (none, .sU)
  | s, x => (some s, singleSym x)

lemma nextSym_none_iff (s : Sym) (x : Bool) :
    (nextSym s x).1 = none ↔ ∃ s', toSym? (fromSym s ++ [x]) = some s' ∧ (nextSym s x).2 = s' := by
  cases s <;> cases x <;> simp [nextSym, fromSym, toSym?]

lemma nextSym_some_iff (s : Sym) (x : Bool) :
    (∃ e, (nextSym s x).1 = some e) ↔ toSym? (fromSym s ++ [x]) = none := by
  cases s <;> cases x <;> simp [nextSym, fromSym, toSym?]

lemma nextSym_none_spec {s s' : Sym} {x : Bool}
    (h : toSym? (fromSym s ++ [x]) = some s') : nextSym s x = (none, s') := by
  cases s <;> cases x <;> simp [fromSym, toSym?, nextSym] at h ⊢ <;> subst h <;> rfl

lemma nextSym_some_spec {s : Sym} {x : Bool}
    (h : toSym? (fromSym s ++ [x]) = none) : nextSym s x = (some s, singleSym x) := by
  cases s <;> cases x <;> simp [fromSym, toSym?, nextSym, singleSym] at h ⊢

lemma toSym?_singleton (x : Bool) : toSym? [x] = some (singleSym x) := by
  cases x <;> rfl

/-- Token in the parsed word: `none` is an inert `q_p` (`p ∉ P`). -/
abbrev Tok := Option (Sym × Bool)

def flush : Option (Sym × Bool) → List Tok
  | none => []
  | some p => [some p]

/-- Greedy left-to-right parser preserving liveness of `q_p` prefixes. -/
def parseAux : Option (Sym × Bool) → List Letter → List Tok
  | cur, [] => flush cur
  | cur, .inr p :: rest =>
    match toSym? p with
    | none => flush cur ++ none :: parseAux none rest
    | some s => flush cur ++ parseAux (some (s, true)) rest
  | none, .inl x :: rest => parseAux (some (singleSym x, false)) rest
  | some (s, lv), .inl x :: rest =>
    match nextSym s x with
    | (none, s') => parseAux (some (s', lv)) rest
    | (some e, s') => some (e, lv) :: parseAux (some (s', if isUV s then false else lv)) rest

def parse (w : List Letter) : List Tok := parseAux none w

/-- Terminal-feeding helper for a live or dead state `cur = (s, lv)`. -/
def feedTerm : Sym × Bool → List Bool → List Tok × (Sym × Bool)
  | st, [] => ([], st)
  | (s, lv), x :: xs =>
    match nextSym s x with
    | (none, s') => feedTerm (s', lv) xs
    | (some e, s') =>
      let (em, fin) := feedTerm (s', if isUV s then false else lv) xs
      (some (e, lv) :: em, fin)

lemma parseAux_map_inl_append (st : Sym × Bool) (ts : List Bool) (rest : List Letter) :
    parseAux (some st) (ts.map .inl ++ rest) =
      (feedTerm st ts).1 ++ parseAux (some (feedTerm st ts).2) rest := by
  induction ts generalizing st with
  | nil => simp [feedTerm]
  | cons x xs ih =>
    rcases st with ⟨s, lv⟩
    simp only [List.map_cons, List.cons_append, parseAux, feedTerm]
    cases h : nextSym s x with
    | mk o s' =>
      cases o with
      | none => simp [h, ih]
      | some e => simp [h, ih]

/-- Split a list of `Letter` into its maximal leading run of `.inl` terminals and remainder. -/
def splitTerms : List Letter → List Bool × List Letter
  | .inl x :: rest =>
    let (ts, r) := splitTerms rest
    (x :: ts, r)
  | rest => ([], rest)

lemma splitTerms_spec (t : List Letter) :
    t = (splitTerms t).1.map .inl ++ (splitTerms t).2 ∧
    ((splitTerms t).2 = [] ∨ ∃ p r, (splitTerms t).2 = .inr p :: r) := by
  induction t with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons c rest ih =>
    cases c with
    | inl x =>
      simp only [splitTerms, List.map_cons, List.cons_append]
      exact ⟨congrArg (Sum.inl x :: ·) ih.1, ih.2⟩
    | inr p =>
      exact ⟨rfl, Or.inr ⟨p, rest, rfl⟩⟩

lemma parseAux_some_inr_tail (st : Sym × Bool) {r : List Letter}
    (hr : r = [] ∨ ∃ p t, r = .inr p :: t) :
    parseAux (some st) r = some st :: parseAux none r := by
  rcases hr with rfl | ⟨p, t, rfl⟩
  · simp [parseAux, flush]
  · simp only [parseAux, flush]
    cases toSym? p <;> simp

/-- `parseAux none (s ++ rest)` splits at the last pending state after `s`. -/
def endState : Option (Sym × Bool) → List Letter → List Tok × Option (Sym × Bool)
  | cur, [] => ([], cur)
  | cur, .inr p :: rest =>
    match toSym? p with
    | none =>
      let (em, fin) := endState none rest
      (flush cur ++ none :: em, fin)
    | some s =>
      let (em, fin) := endState (some (s, true)) rest
      (flush cur ++ em, fin)
  | none, .inl x :: rest => endState (some (singleSym x, false)) rest
  | some (s, lv), .inl x :: rest =>
    match nextSym s x with
    | (none, s') => endState (some (s', lv)) rest
    | (some e, s') =>
      let (em, fin) := endState (some (s', if isUV s then false else lv)) rest
      (some (e, lv) :: em, fin)

lemma parseAux_append (cur : Option (Sym × Bool)) (s t : List Letter) :
    parseAux cur (s ++ t) = (endState cur s).1 ++ parseAux (endState cur s).2 t := by
  induction s generalizing cur with
  | nil => simp [endState]
  | cons c rest ih =>
    cases c with
    | inr p =>
      simp only [List.cons_append, parseAux, endState]
      cases toSym? p with
      | none => simp [ih]
      | some sp => simp [ih]
    | inl x =>
      cases cur with
      | none => simp [parseAux, endState, ih]
      | some st =>
        rcases st with ⟨sp, lv⟩
        simp only [List.cons_append, parseAux, endState]
        cases h : nextSym sp x with
        | mk o s' =>
          cases o with
          | none => simp [h, ih]
          | some e => simp [h, ih]

/-- First measure: weighted sum with multiplier `m`. -/
def phi1Aux : ℕ → List Tok → ℕ × ℕ
  | m, [] => (0, m)
  | m, none :: ts => phi1Aux 1 ts
  | m, some (s, _) :: ts =>
    let (acc, m') := phi1Aux (stepM s m) ts
    (m * weight s + acc, m')

def phi1 (ts : List Tok) : ℕ := (phi1Aux 1 ts).1

lemma phi1Aux_append (m : ℕ) (l₁ l₂ : List Tok) :
    phi1Aux m (l₁ ++ l₂) =
      ((phi1Aux m l₁).1 + (phi1Aux (phi1Aux m l₁).2 l₂).1,
       (phi1Aux (phi1Aux m l₁).2 l₂).2) := by
  induction l₁ generalizing m with
  | nil => simp [phi1Aux]
  | cons t ts ih =>
    cases t with
    | none => simp [phi1Aux, ih]
    | some p =>
      rcases p with ⟨s, lv⟩
      simp only [List.cons_append, phi1Aux, ih]
      ext <;> simp [Nat.add_assoc]

lemma phi1Aux_mono_snd (l : List Tok) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (phi1Aux m₁ l).2 ≤ (phi1Aux m₂ l).2 := by
  induction l generalizing m₁ m₂ with
  | nil => exact h
  | cons t ts ih =>
    cases t with
    | none => exact le_refl _
    | some p => exact ih (stepM_mono p.1 h)

lemma phi1Aux_mono_fst (l : List Tok) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (phi1Aux m₁ l).1 ≤ (phi1Aux m₂ l).1 := by
  induction l generalizing m₁ m₂ with
  | nil => exact le_refl _
  | cons t ts ih =>
    cases t with
    | none => exact le_refl _
    | some p =>
      simp only [phi1Aux]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (ih (stepM_mono p.1 h))

/-- Helper: is the previous token an `A` or `E`? -/
def tokAE : Tok → Bool
  | some (s, _) => isAE s
  | none => false

def bonus (pAE : Bool) (s : Sym) (lv : Bool) : ℕ :=
  if lv then
    if (s = .sU ∧ pAE) ∨ (s = .sV ∧ ¬ pAE) then 1 else 0
  else 0

def countEFGH : List Tok → ℕ
  | [] => 0
  | none :: ts => countEFGH ts
  | some (s, _) :: ts => (if isEFGH s then 1 else 0) + countEFGH ts

lemma countEFGH_append (l₁ l₂ : List Tok) :
    countEFGH (l₁ ++ l₂) = countEFGH l₁ + countEFGH l₂ := by
  induction l₁ with
  | nil => simp [countEFGH]
  | cons t ts ih =>
    cases t <;> simp [countEFGH, ih] <;> omega

def countLiveUV : List Tok → ℕ
  | [] => 0
  | none :: ts => countLiveUV ts
  | some (s, lv) :: ts => (if isUV s && lv then 1 else 0) + countLiveUV ts

lemma countLiveUV_append (l₁ l₂ : List Tok) :
    countLiveUV (l₁ ++ l₂) = countLiveUV l₁ + countLiveUV l₂ := by
  induction l₁ with
  | nil => simp [countLiveUV]
  | cons t ts ih =>
    cases t <;> simp [countLiveUV, ih] <;> omega

def phi2Aux (idx : ℕ) (pAE : Bool) : List Tok → ℕ
  | [] => 0
  | none :: ts => phi2Aux (idx + 1) false ts
  | some (s, lv) :: ts =>
    (if isUV s then 4 * idx + bonus pAE s lv else 0) + phi2Aux (idx + 1) (isAE s) ts

def phi2 (ts : List Tok) : ℕ := phi2Aux 0 false ts

lemma phi2Aux_append (idx : ℕ) (pAE : Bool) (l₁ l₂ : List Tok) :
    phi2Aux idx pAE (l₁ ++ l₂) =
      phi2Aux idx pAE l₁ + phi2Aux (idx + l₁.length) (l₁.foldl (fun _ t => tokAE t) pAE) l₂ := by
  induction l₁ generalizing idx pAE with
  | nil => simp [phi2Aux]
  | cons t ts ih =>
    cases t with
    | none =>
      simp only [List.cons_append, phi2Aux, List.length_cons, List.foldl_cons, tokAE, ih]
      rw [show idx + 1 + ts.length = idx + (ts.length + 1) by omega]
    | some p =>
      rcases p with ⟨s, lv⟩
      simp only [List.cons_append, phi2Aux, List.length_cons, List.foldl_cons, tokAE, ih,
        Nat.add_assoc]
      rw [show idx + (1 + ts.length) = idx + (ts.length + 1) by omega]

lemma phi2Aux_bonus_diff (idx : ℕ) (p₁ p₂ : Bool) (l : List Tok) :
    phi2Aux idx p₁ l ≤ phi2Aux idx p₂ l + 1 := by
  cases l with
  | nil => simp [phi2Aux]
  | cons t ts =>
    cases t with
    | none => simp [phi2Aux]
    | some p =>
      rcases p with ⟨s, lv⟩
      simp only [phi2Aux]
      cases s <;> cases lv <;> cases p₁ <;> cases p₂ <;> simp [bonus, isUV] <;> omega

lemma phi2Aux_congr_tail (idx : ℕ) {p₁ p₂ : Bool} (h : p₁ = p₂) (l : List Tok) :
    phi2Aux idx p₁ l = phi2Aux idx p₂ l := by rw [h]

def countTerm : List Letter → ℕ
  | [] => 0
  | .inl _ :: rest => 1 + countTerm rest
  | .inr _ :: rest => countTerm rest

lemma countTerm_append (l₁ l₂ : List Letter) :
    countTerm (l₁ ++ l₂) = countTerm l₁ + countTerm l₂ := by
  induction l₁ with
  | nil => simp [countTerm]
  | cons c cs ih => cases c <;> simp [countTerm, ih] <;> omega

/-- The 6-component lexicographic termination measure. -/
def Meas (w : List Letter) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (phi1 (parse w),
    toLex ((parse w).length,
      toLex (countEFGH (parse w),
        toLex (phi2 (parse w),
          toLex (countLiveUV (parse w), countTerm w)))))

/-- Helper: strict decrease in the 6-tuple from explicit field comparisons. -/
lemma meas_lt {w w' : List Letter}
    (h : phi1 (parse w') < phi1 (parse w) ∨
      (phi1 (parse w') = phi1 (parse w) ∧
        ((parse w').length < (parse w).length ∨
          ((parse w').length = (parse w).length ∧
            (countEFGH (parse w') < countEFGH (parse w) ∨
              (countEFGH (parse w') = countEFGH (parse w) ∧
                (phi2 (parse w') < phi2 (parse w) ∨
                  (phi2 (parse w') = phi2 (parse w) ∧
                    (countLiveUV (parse w') < countLiveUV (parse w) ∨
                      (countLiveUV (parse w') = countLiveUV (parse w) ∧
                        countTerm w' < countTerm w)))))))))) :
    Meas w' < Meas w := by
  simp only [Meas]
  rcases h with h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4 | ⟨h4, h5 | ⟨h5, h6⟩⟩⟩⟩⟩
  · exact Prod.Lex.left _ _ h1
  · rw [h1]; exact Prod.Lex.right _ (Prod.Lex.left _ _ h2)
  · rw [h1, h2]; exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h3))
  · rw [h1, h2, h3]; exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h4)))
  · rw [h1, h2, h3, h4]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h5))))
  · rw [h1, h2, h3, h4, h5]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h6))))

/-- Convenience: combining prefix, middle, and suffix for `meas_lt`. -/
lemma combine_lt {w w' : List Letter} {pref tailL tailR : List Tok} {midL midR : List Tok}
    (hL : parse w = pref ++ midL ++ tailL)
    (hR : parse w' = pref ++ midR ++ tailR)
    (h_tail_len : tailR.length = tailL.length)
    (h_tail_efgh : countEFGH tailR = countEFGH tailL)
    (h_tail_luv : countLiveUV tailR = countLiveUV tailL)
    (h_tail_phi1 : ∀ mL mR, mR ≤ mL → (phi1Aux mR tailR).1 ≤ (phi1Aux mL tailL).1)
    (h_mid_m : (phi1Aux (phi1Aux 1 pref).2 midR).2 ≤ (phi1Aux (phi1Aux 1 pref).2 midL).2)
    (h_mid :
      (phi1Aux (phi1Aux 1 pref).2 midR).1 < (phi1Aux (phi1Aux 1 pref).2 midL).1 ∨
      ((phi1Aux (phi1Aux 1 pref).2 midR).1 = (phi1Aux (phi1Aux 1 pref).2 midL).1 ∧
        (midR.length < midL.length ∨
          (midR.length = midL.length ∧
            (countEFGH midR < countEFGH midL ∨
              (countEFGH midR = countEFGH midL ∧
                (∀ idx pAE,
                  phi2Aux idx pAE midR + 1 < phi2Aux idx pAE midL ∨
                  (phi2Aux idx pAE midR < phi2Aux idx pAE midL ∧
                    midR.foldl (fun _ t => tokAE t) pAE = midL.foldl (fun _ t => tokAE t) pAE) ∨
                  (phi2Aux idx pAE midR = phi2Aux idx pAE midL ∧
                    midR.foldl (fun _ t => tokAE t) pAE = midL.foldl (fun _ t => tokAE t) pAE ∧
                    countLiveUV midR < countLiveUV midL))))))))
    (h_tail_phi2 : ∀ idx p₁ p₂, phi2Aux idx p₁ tailR ≤ phi2Aux idx p₂ tailL + 1)
    (h_tail_phi2_eq : ∀ idx p, phi2Aux idx p tailR = phi2Aux idx p tailL) :
    Meas w' < Meas w := by
  apply meas_lt
  set m0 := (phi1Aux 1 pref).2
  set p1 := (phi1Aux 1 pref).1
  have hpL : phi1 (parse w) = p1 + (phi1Aux m0 midL).1 + (phi1Aux (phi1Aux m0 midL).2 tailL).1 := by
    simp [phi1, hL, phi1Aux_append, List.append_assoc, p1, m0, Nat.add_assoc]
  have hpR : phi1 (parse w') = p1 + (phi1Aux m0 midR).1 + (phi1Aux (phi1Aux m0 midR).2 tailR).1 := by
    simp [phi1, hR, phi1Aux_append, List.append_assoc, p1, m0, Nat.add_assoc]
  have ht1 : (phi1Aux (phi1Aux m0 midR).2 tailR).1 ≤ (phi1Aux (phi1Aux m0 midL).2 tailL).1 :=
    h_tail_phi1 _ _ h_mid_m
  rcases h_mid with hm1 | ⟨hm1, hml | ⟨hml, hme | ⟨hme, hmp⟩⟩⟩
  · left; rw [hpL, hpR]; omega
  · by_cases heq1 : phi1 (parse w') = phi1 (parse w)
    · right; refine ⟨heq1, Or.inl ?_⟩
      simp [hL, hR, h_tail_len]; omega
    · left; rw [hpL, hpR] at heq1 ⊢; omega
  · by_cases heq1 : phi1 (parse w') = phi1 (parse w)
    · right; refine ⟨heq1, Or.inr ⟨by simp [hL, hR, hml, h_tail_len], Or.inl ?_⟩⟩
      simp [hL, hR, countEFGH_append, h_tail_efgh]; omega
    · left; rw [hpL, hpR] at heq1 ⊢; omega
  · by_cases heq1 : phi1 (parse w') = phi1 (parse w)
    · right; refine ⟨heq1, Or.inr ⟨by simp [hL, hR, hml, h_tail_len],
        Or.inr ⟨by simp [hL, hR, countEFGH_append, hme, h_tail_efgh], ?_⟩⟩⟩
      set idx := pref.length
      set pAE := pref.foldl (fun _ t => tokAE t) false
      have hp2L : phi2 (parse w) = phi2Aux 0 false pref + phi2Aux idx pAE midL +
          phi2Aux (idx + midL.length) (midL.foldl (fun _ t => tokAE t) pAE) tailL := by
        simp [phi2, hL, phi2Aux_append, List.append_assoc, idx, pAE, Nat.add_assoc]
      have hp2R : phi2 (parse w') = phi2Aux 0 false pref + phi2Aux idx pAE midR +
          phi2Aux (idx + midR.length) (midR.foldl (fun _ t => tokAE t) pAE) tailR := by
        simp [phi2, hR, phi2Aux_append, List.append_assoc, idx, pAE, Nat.add_assoc]
      rcases hmp idx pAE with hlt2 | ⟨hlt2, hae⟩ | ⟨heq2, hae, hluv⟩
      · left; rw [hp2L, hp2R, hml]
        have := h_tail_phi2 (idx + midL.length)
          (midR.foldl (fun _ t => tokAE t) pAE) (midL.foldl (fun _ t => tokAE t) pAE)
        omega
      · left; rw [hp2L, hp2R, hml, hae, h_tail_phi2_eq]; omega
      · right; refine ⟨by rw [hp2L, hp2R, hml, heq2, hae, h_tail_phi2_eq], Or.inl ?_⟩
        simp [hL, hR, countLiveUV_append, h_tail_luv]; omega
    · left; rw [hpL, hpR] at heq1 ⊢; omega

/-! ### Finite-state certificates for `step34_live` -/

/-- Exact abstract state for `phi1` comparison across terminal strings. -/
abbrev P1State := Sym × Sym × ℕ × ℤ

def stepP1 (st : P1State) (x : Bool) : Option P1State :=
  let (sL, sR, r, q) := st
  let (eL, nL) := nextSym sL x
  let (eR, nR) := nextSym sR x
  let wL : ℤ := match eL with | none => 0 | some e => (r * weight e : ℕ)
  let wR : ℤ := match eR with | none => 0 | some e => (weight e : ℕ)
  let nq := q + wL - wR
  match eR with
  | some er =>
    if isReset er then
      if nq < 0 then none
      else
        let nr :=
          match eL with
          | some el => if isReset el then 1 else if r ≥ 4 ∨ el = .sA then 4 else 1
          | none => if r ≥ 4 then 4 else 1
        some (nL, nR, nr, min nq 4)
    else
      match eL with
      | some el =>
        if isReset el then none
        else
          let ml := if el = .sA then 4 else 1
          let mr := if er = .sA then 4 else 1
          if r * ml < mr then none
          else some (nL, nR, min 4 ((r * ml) / mr), min 4 (nq / mr))
      | none =>
        let mr := if er = .sA then 4 else 1
        if r < mr then none
        else some (nL, nR, min 4 (r / mr), min 4 (nq / mr))
  | none =>
    match eL with
    | some el =>
      if isReset el then none
      else
        let ml := if el = .sA then 4 else 1
        some (nL, nR, min 4 (r * ml), min nq 4)
    | none => some (nL, nR, r, min nq 4)

def flushP1Ok (strict : Bool) (st : P1State) : Bool :=
  let (sL, sR, r, q) := st
  let fq : ℤ := q + (r * weight sL : ℕ) - (weight sR : ℕ)
  let mOk : Bool :=
    if isReset sR then true
    else if isReset sL then false
    else r * (if sL = .sA then 4 else 1) ≥ (if sR = .sA then 4 else 1)
  mOk && (if strict then fq ≥ 1 else fq ≥ 0)

def strict7States : List P1State :=
  [(.sA, .sE, 1, 2), (.sA, .sE, 1, 4), (.sA, .sU, 1, 4), (.sB, .sV, 4, 4),
   (.sC, .sF, 1, 2), (.sC, .sF, 1, 4), (.sC, .sb, 1, 2), (.sD, .sa, 4, 2),
   (.sE, .sA, 4, 2), (.sF, .sC, 4, 2), (.sG, .sV, 4, 2), (.sH, .sa, 4, 0),
   (.sU, .sA, 4, 0), (.sU, .sB, 1, 0), (.sV, .sA, 4, (-4)), (.sV, .sB, 1, 2),
   (.sV, .sG, 1, 2), (.sV, .sG, 1, 4), (.sa, .sD, 1, 2), (.sa, .sD, 1, 4),
   (.sa, .sH, 1, 4), (.sa, .sa, 1, 1), (.sa, .sa, 1, 2), (.sa, .sa, 4, 1),
   (.sa, .sa, 4, 2), (.sa, .sa, 4, 3), (.sb, .sC, 4, 4), (.sb, .sb, 1, 1),
   (.sb, .sb, 1, 2), (.sb, .sb, 1, 3), (.sb, .sb, 1, 4), (.sb, .sb, 4, 2),
   (.sb, .sb, 4, 4), (.sB, .sG, 1, 3), (.sD, .sH, 1, 3), (.sE, .sU, 1, 3),
   (.sF, .sb, 1, 1), (.sG, .sB, 1, 1), (.sH, .sD, 1, 1), (.sU, .sE, 1, 1),
   (.sb, .sF, 1, 3)]

lemma strict7_flush_ok {sL sR : Sym} {r : ℕ} {q : ℤ} (h : (sL, sR, r, q) ∈ strict7States) :
    flushP1Ok true (sL, sR, r, q) = true := by
  simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide

lemma strict7_step_ok {sL sR : Sym} {r : ℕ} {q : ℤ} (h : (sL, sR, r, q) ∈ strict7States) (x : Bool) :
    ∃ st', stepP1 (sL, sR, r, q) x = some st' ∧
      ((st'.1 = st'.2.1 ∧ 1 ≤ st'.2.2.1 ∧ 1 ≤ st'.2.2.2) ∨ st' ∈ strict7States) := by
  simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sF, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sF, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sD, .sa, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sG, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sG, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sB, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sE, .sA, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sa, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sF, .sC, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sG, .sV, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sH, .sa, 4, 0), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 4, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sU, .sA, 4, 0), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sa, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sC, 4, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sD, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sa, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sC, 4, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sD, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sH, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sH, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sE, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sE, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sU, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 4, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 4, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sV, 4, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 4, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 4, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 4), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sD, .sH, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sE, .sU, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sa, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sF, .sb, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sG, .sB, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sH, .sD, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sU, .sE, 1, 1), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sa, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sF, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sB, .sG, 1, 3), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2), by dsimp only [stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩

/-- Helper: soundness of `phi1Aux` bound represented by `P1State`. -/
def P1Rel (sL sR : Sym) (r : ℕ) (q : ℤ) (mL mR dL dR : ℕ) : Prop :=
  1 ≤ mR ∧ r * mR ≤ mL ∧ (dR : ℤ) + q * (mR : ℤ) ≤ (dL : ℤ)

lemma stepP1_sound {sL sR : Sym} {r : ℕ} {q : ℤ} {mL mR dL dR : ℕ} {x : Bool}
    {st' : P1State} (hrel : P1Rel sL sR r q mL mR dL dR) (hmL1 : 1 ≤ mL)
    (hstep : stepP1 (sL, sR, r, q) x = some st') :
    let (eL, nL) := nextSym sL x
    let (eR, nR) := nextSym sR x
    let mL' := match eL with | none => mL | some e => stepM e mL
    let mR' := match eR with | none => mR | some e => stepM e mR
    let dL' := match eL with | none => dL | some e => dL + mL * weight e
    let dR' := match eR with | none => dR | some e => dR + mR * weight e
    st'.1 = nL ∧ st'.2.1 = nR ∧ P1Rel nL nR st'.2.2.1 st'.2.2.2 mL' mR' dL' dR' := by
  rcases hrel with ⟨hmR1, hmLR, hd⟩
  dsimp only [stepP1] at hstep
  have hmRZ : (1 : ℤ) ≤ (mR : ℤ) := by omega
  have hmLRZ : (r : ℤ) * (mR : ℤ) ≤ (mL : ℤ) := by exact_mod_cast hmLR
  cases hL : nextSym sL x with
  | mk eL nL =>
    cases hR : nextSym sR x with
    | mk eR nR =>
      simp only [hL, hR] at hstep ⊢
      cases eR with
      | none =>
        cases eL with
        | none =>
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨rfl, rfl, hmR1, hmLR, ?_⟩
          have hmin : min (q + 0 - 0) 4 ≤ q := by omega
          nlinarith
        | some el =>
          dsimp only at hstep
          by_cases hrl : isReset el = true
          · rw [if_pos hrl] at hstep; cases hstep
          · rw [if_neg hrl] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
            refine ⟨rfl, rfl, hmR1, ?_, ?_⟩
            · simp only [stepM, hrl, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true]
              by_cases hA : el = .sA
              · simp [hA]
                have h1 : min 4 (r * 4) ≤ r * 4 := Nat.min_le_right _ _
                nlinarith
              · simp [hA]
                exact le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) hmLR
            · push_cast
              have hmin : min (q + (r : ℤ) * (weight el : ℤ) - 0) 4 ≤ q + (r : ℤ) * (weight el : ℤ) := by omega
              have hwl : (0 : ℤ) ≤ (weight el : ℤ) := by omega
              nlinarith
      | some er =>
        cases eL with
        | none =>
          dsimp only at hstep
          by_cases hrr : isReset er = true
          · rw [if_pos hrr] at hstep
            by_cases hneg : q + 0 - (weight er : ℤ) < 0
            · rw [if_pos hneg] at hstep; cases hstep
            · rw [if_neg hneg] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              have hstepR : stepM er mR = 1 := by unfold stepM; cases er <;> simp [isReset] at hrr ⊢
              dsimp only
              refine ⟨rfl, rfl, by rw [hstepR], ?_, ?_⟩
              · rw [hstepR, mul_one]; split_ifs with h4 <;> nlinarith
              · rw [hstepR]; push_cast
                have hmin : min (q + 0 - (weight er : ℤ)) 4 ≤ q - (weight er : ℤ) := by omega
                have hpos : 0 ≤ min (q + 0 - (weight er : ℤ)) 4 := by omega
                nlinarith
          · rw [if_neg hrr] at hstep
            set mr := if er = .sA then 4 else 1 with hmr_def
            by_cases hlt : r < mr
            · rw [if_pos hlt] at hstep; cases hstep
            · rw [if_neg hlt] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              have hstepR : stepM er mR = mr * mR := by
                by_cases hA : er = .sA <;> simp [stepM, hrr, hA, hmr_def]
              have hmr_pos : 0 < mr := by by_cases hA : er = .sA <;> simp [hmr_def, hA]
              dsimp only
              refine ⟨rfl, rfl, by rw [hstepR]; nlinarith, ?_, ?_⟩
              · rw [hstepR]
                have h1 : min 4 (r / mr) ≤ r / mr := Nat.min_le_right _ _
                have h2 : (r / mr) * mr ≤ r := Nat.div_mul_le_self r mr
                nlinarith
              · rw [hstepR]; push_cast
                have hmrZ : (0 : ℤ) < (mr : ℤ) := by omega
                have h1 : min 4 ((q + 0 - (weight er : ℤ)) / (mr : ℤ)) ≤
                    (q + 0 - (weight er : ℤ)) / (mr : ℤ) := min_le_right _ _
                have h2 : ((q + 0 - (weight er : ℤ)) / (mr : ℤ)) * (mr : ℤ) ≤
                    q + 0 - (weight er : ℤ) := Int.ediv_mul_le _ (by omega)
                have h3 : min 4 ((q + 0 - (weight er : ℤ)) / (mr : ℤ)) * (mr : ℤ) ≤
                    q - (weight er : ℤ) := by nlinarith
                nlinarith
        | some el =>
          dsimp only at hstep
          by_cases hrr : isReset er = true
          · rw [if_pos hrr] at hstep
            by_cases hneg : q + ↑(r * weight el) - ↑(weight er) < 0
            · rw [if_pos hneg] at hstep; cases hstep
            · rw [if_neg hneg] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              have hstepR : stepM er mR = 1 := by unfold stepM; cases er <;> simp [isReset] at hrr ⊢
              dsimp only
              refine ⟨rfl, rfl, by rw [hstepR], ?_, ?_⟩
              · rw [hstepR, mul_one]
                by_cases hrl : isReset el = true
                · rw [if_pos hrl]; exact stepM_pos el hmL1
                · rw [if_neg hrl]
                  have hstepL : stepM el mL = (if el = .sA then 4 else 1) * mL := by
                    by_cases hA : el = .sA <;> simp [stepM, hrl, hA]
                  rw [hstepL]
                  by_cases hcond : r ≥ 4 ∨ el = .sA
                  · rw [if_pos hcond]
                    rcases hcond with h4 | hA
                    · have : 1 ≤ (if el = .sA then 4 else 1) := by split_ifs <;> omega
                      nlinarith
                    · simp [hA]; omega
                  · rw [if_neg hcond]
                    have : 1 ≤ (if el = .sA then 4 else 1) := by split_ifs <;> omega
                    nlinarith
              · rw [hstepR]; push_cast
                have hwl : (0 : ℤ) ≤ (weight el : ℤ) := by omega
                have hmin : min (q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ)) 4 ≤
                    q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ) := by omega
                have hpos : 0 ≤ min (q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ)) 4 := by omega
                nlinarith
          · rw [if_neg hrr] at hstep
            by_cases hrl : isReset el = true
            · rw [if_pos hrl] at hstep; cases hstep
            · rw [if_neg hrl] at hstep
              set ml := if el = .sA then 4 else 1 with hml_def
              set mr := if er = .sA then 4 else 1 with hmr_def
              by_cases hlt : r * ml < mr
              · rw [if_pos hlt] at hstep; cases hstep
              · rw [if_neg hlt] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
                have hstepL : stepM el mL = ml * mL := by
                  by_cases hA : el = .sA <;> simp [stepM, hrl, hA, hml_def]
                have hstepR : stepM er mR = mr * mR := by
                  by_cases hA : er = .sA <;> simp [stepM, hrr, hA, hmr_def]
                have hmr_pos : 0 < mr := by by_cases hA : er = .sA <;> simp [hmr_def, hA]
                dsimp only
                refine ⟨rfl, rfl, by rw [hstepR]; nlinarith, ?_, ?_⟩
                · rw [hstepL, hstepR]
                  have h1 : min 4 ((r * ml) / mr) ≤ (r * ml) / mr := Nat.min_le_right _ _
                  have h2 : ((r * ml) / mr) * mr ≤ r * ml := Nat.div_mul_le_self _ _
                  nlinarith
                · rw [hstepR]; push_cast
                  have hmrZ : (0 : ℤ) < (mr : ℤ) := by omega
                  have hwl : (0 : ℤ) ≤ (weight el : ℤ) := by omega
                  have h1 : min 4 ((q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ)) / (mr : ℤ)) ≤
                      (q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ)) / (mr : ℤ) := min_le_right _ _
                  have h2 : ((q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ)) / (mr : ℤ)) * (mr : ℤ) ≤
                      q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ) := Int.ediv_mul_le _ (by omega)
                  have h3 : min 4 ((q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ)) / (mr : ℤ)) * (mr : ℤ) ≤
                      q + (r : ℤ) * (weight el : ℤ) - (weight er : ℤ) := by nlinarith
                  nlinarith

/-- Soundness of `flushP1Ok`. -/
lemma flushP1Ok_sound {strict : Bool} {sL sR : Sym} {r : ℕ} {q : ℤ} {mL mR dL dR : ℕ}
    (hrel : P1Rel sL sR r q mL mR dL dR) (hmL1 : 1 ≤ mL)
    (hok : flushP1Ok strict (sL, sR, r, q) = true) :
    stepM sR mR ≤ stepM sL mL ∧
    (if strict then dR + mR * weight sR < dL + mL * weight sL
     else dR + mR * weight sR ≤ dL + mL * weight sL) := by
  rcases hrel with ⟨hmR1, hmLR, hd⟩
  simp only [flushP1Ok, Bool.and_eq_true] at hok
  rcases hok with ⟨hmOk, hfq⟩
  constructor
  · by_cases hrr : isReset sR = true
    · have : stepM sR mR = 1 := by unfold stepM; cases sR <;> simp [isReset] at hrr ⊢
      rw [this]; exact stepM_pos sL hmL1
    · simp only [hrr, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true] at hmOk
      by_cases hrl : isReset sL = true
      · simp [hrl] at hmOk
      · simp only [hrl, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, decide_eq_true_eq] at hmOk
        have hL : stepM sL mL = (if sL = .sA then 4 else 1) * mL := by
          by_cases hA : sL = .sA <;> simp [stepM, hrl, hA]
        have hR : stepM sR mR = (if sR = .sA then 4 else 1) * mR := by
          by_cases hA : sR = .sA <;> simp [stepM, hrr, hA]
        rw [hL, hR]; by_cases hA : sL = .sA <;> by_cases hB : sR = .sA <;> simp only [hA, hB, ↓reduceIte] at hmOk ⊢ <;> nlinarith
  · have hmRZ : (1 : ℤ) ≤ (mR : ℤ) := by omega
    have hmLRZ : (r : ℤ) * (mR : ℤ) ≤ (mL : ℤ) := by exact_mod_cast hmLR
    have hwl : (0 : ℤ) ≤ (weight sL : ℤ) := by omega
    have h1 : (dR : ℤ) + (mR : ℤ) * (weight sR : ℤ) +
        (q + (r : ℤ) * (weight sL : ℤ) - (weight sR : ℤ)) * (mR : ℤ) ≤
        (dL : ℤ) + (mL : ℤ) * (weight sL : ℤ) := by
      have hmul : ((r : ℤ) * (mR : ℤ)) * (weight sL : ℤ) ≤ (mL : ℤ) * (weight sL : ℤ) :=
        mul_le_mul_of_nonneg_right hmLRZ hwl
      linarith
    cases strict with
    | false =>
      simp only [reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, decide_eq_true_eq] at hfq ⊢
      push_cast at hfq
      have h2 : (dR : ℤ) + (mR : ℤ) * (weight sR : ℤ) ≤ (dL : ℤ) + (mL : ℤ) * (weight sL : ℤ) := by nlinarith
      exact_mod_cast h2
    | true =>
      simp only [↓reduceIte, decide_eq_true_eq] at hfq ⊢
      push_cast at hfq
      have h2 : (dR : ℤ) + (mR : ℤ) * (weight sR : ℤ) < (dL : ℤ) + (mL : ℤ) * (weight sL : ℤ) := by nlinarith
      exact_mod_cast h2

/-- Exact soundness of `phi1Aux` when `feedTerm` syncs (`sL = sR`) with `q ≥ 1`. -/
lemma feedTerm_phi1_strict_of_sync {s : Sym} {lvL lvR : Bool} {mL mR dL dR : ℕ}
    (ts : List Bool) (hmL : mR ≤ mL) (hd : dR < dL) :
    let (emL, finL) := feedTerm (s, lvL) ts
    let (emR, finR) := feedTerm (s, lvR) ts
    let fL := emL ++ [some finL]
    let fR := emR ++ [some finR]
    (phi1Aux mR fR).2 ≤ (phi1Aux mL fL).2 ∧
    dR + (phi1Aux mR fR).1 < dL + (phi1Aux mL fL).1 := by
  induction ts generalizing s lvL lvR mL mR dL dR with
  | nil =>
    simp only [feedTerm, List.nil_append, phi1Aux]
    refine ⟨stepM_mono s hmL, ?_⟩
    have := Nat.mul_le_mul_right (weight s) hmL
    omega
  | cons x xs ih =>
    simp only [feedTerm]
    cases h : nextSym s x with
    | mk o s' =>
      cases o with
      | none => exact ih hmL hd
      | some e =>
        simp only [List.cons_append, phi1Aux]
        have hm' := stepM_mono e hmL
        have hd' : dR + mR * weight e < dL + mL * weight e := by
          have := Nat.mul_le_mul_right (weight e) hmL; omega
        have := ih (s := s') (lvL := if isUV s then false else lvL)
          (lvR := if isUV s then false else lvR) hm' hd'
        simp only [Nat.add_assoc] at this ⊢
        exact this

/-- Key theorem for the 7 strict rules (`aU, bU, AV, CU, DU, FU, HU`):
    for every `ts : List Bool`, `phi1` strictly decreases and `mR' ≤ mL'`. -/
lemma strict7_feed_sound {sL sR : Sym} {r : ℕ} {q : ℤ} {lvL lvR : Bool} {mL mR dL dR : ℕ}
    (ts : List Bool) (hst : (sL, sR, r, q) ∈ strict7States)
    (hrel : P1Rel sL sR r q mL mR dL dR) (hmL1 : 1 ≤ mL) :
    let (emL, finL) := feedTerm (sL, lvL) ts
    let (emR, finR) := feedTerm (sR, lvR) ts
    let fL := emL ++ [some finL]
    let fR := emR ++ [some finR]
    (phi1Aux mR fR).2 ≤ (phi1Aux mL fL).2 ∧
    dR + (phi1Aux mR fR).1 < dL + (phi1Aux mL fL).1 := by
  induction ts generalizing sL sR r q lvL lvR mL mR dL dR with
  | nil =>
    have ⟨hm, hlt⟩ := flushP1Ok_sound hrel hmL1 (strict7_flush_ok hst)
    simp only [feedTerm, List.nil_append, phi1Aux, Nat.add_zero]
    exact ⟨hm, by simpa using hlt⟩
  | cons x xs ih =>
    obtain ⟨⟨st1, st2, r', q'⟩, hs, hnext⟩ := strict7_step_ok hst x
    have hsnd := stepP1_sound hrel hmL1 hs
    simp only [feedTerm]
    cases hL : nextSym sL x with
    | mk oL nL =>
      cases hR : nextSym sR x with
      | mk oR nR =>
        have hmL'1 : 1 ≤ match oL with | none => mL | some e => stepM e mL := by
          cases oL with | none => exact hmL1 | some e => exact stepM_pos e hmL1
        simp only [hL, hR] at hsnd
        rcases hsnd with ⟨rfl, rfl, hrel'⟩
        cases oL <;> cases oR <;> simp only [List.cons_append, phi1Aux, Nat.add_assoc] at hrel' hmL'1 ⊢
        · rcases hnext with ⟨hsync, hr1, hq1⟩ | hmem
          · dsimp only at hsync hr1 hq1; subst hsync
            have hmge : mR ≤ mL := by
              have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right mR hr1; rw [one_mul] at h2; omega
            have hdlt : dR < dL := by
              have h1 := hrel'.2.2; have h2 := hrel'.1
              have h3 : (1 : ℤ) ≤ q' * (mR : ℤ) := by nlinarith
              exact_mod_cast (by linarith : (dR : ℤ) < (dL : ℤ))
            exact feedTerm_phi1_strict_of_sync (s := st1) (lvL := lvL) (lvR := lvR) xs hmge hdlt
          · have hc := ih (lvL := lvL) (lvR := lvR) hmem hrel' hmL'1; dsimp only at hc; exact hc
        · rename_i eR
          rcases hnext with ⟨hsync, hr1, hq1⟩ | hmem
          · dsimp only at hsync hr1 hq1; subst hsync
            have hmge : stepM eR mR ≤ mL := by
              have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right (stepM eR mR) hr1; rw [one_mul] at h2; omega
            have hdlt : dR + mR * weight eR < dL := by
              have h1 := hrel'.2.2; have h2 := hrel'.1
              have h3 : (1 : ℤ) ≤ q' * (stepM eR mR : ℤ) := by nlinarith
              exact_mod_cast (by push_cast at h1 ⊢; linarith : ((dR + mR * weight eR : ℕ) : ℤ) < (dL : ℤ))
            have hc := feedTerm_phi1_strict_of_sync (s := st1) (lvL := lvL) (lvR := if isUV sR then false else lvR) xs hmge hdlt
            dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact hc
          · have hc := ih (lvL := lvL) (lvR := if isUV sR then false else lvR) hmem hrel' hmL'1
            dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact hc
        · rename_i eL
          rcases hnext with ⟨hsync, hr1, hq1⟩ | hmem
          · dsimp only at hsync hr1 hq1; subst hsync
            have hmge : mR ≤ stepM eL mL := by
              have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right mR hr1; rw [one_mul] at h2; omega
            have hdlt : dR < dL + mL * weight eL := by
              have h1 := hrel'.2.2; have h2 := hrel'.1
              have h3 : (1 : ℤ) ≤ q' * (mR : ℤ) := by nlinarith
              exact_mod_cast (by push_cast at h1 ⊢; linarith : (dR : ℤ) < ((dL + mL * weight eL : ℕ) : ℤ))
            have hc := feedTerm_phi1_strict_of_sync (s := st1) (lvL := if isUV sL then false else lvL) (lvR := lvR) xs hmge hdlt
            dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact hc
          · have hc := ih (lvL := if isUV sL then false else lvL) (lvR := lvR) hmem hrel' hmL'1
            dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact hc
        · rename_i eL eR
          rcases hnext with ⟨hsync, hr1, hq1⟩ | hmem
          · dsimp only at hsync hr1 hq1; subst hsync
            have hmge : stepM eR mR ≤ stepM eL mL := by
              have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right (stepM eR mR) hr1; rw [one_mul] at h2; omega
            have hdlt : dR + mR * weight eR < dL + mL * weight eL := by
              have h1 := hrel'.2.2; have h2 := hrel'.1
              have h3 : (1 : ℤ) ≤ q' * (stepM eR mR : ℤ) := by nlinarith
              exact_mod_cast (by push_cast at h1 ⊢; linarith : ((dR + mR * weight eR : ℕ) : ℤ) < ((dL + mL * weight eL : ℕ) : ℤ))
            have hc := feedTerm_phi1_strict_of_sync (s := st1) (lvL := if isUV sL then false else lvL) (lvR := if isUV sR then false else lvR) xs hmge hdlt
            dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact hc
          · have hc := ih (lvL := if isUV sL then false else lvL) (lvR := if isUV sR then false else lvR) hmem hrel' hmL'1
            dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact hc

/-! ### Main certificate for `BU` and `GU` (after `'a'`) -/

abbrev BState := Sym × Sym × ℕ × ℤ × ℕ

def buStates : List BState :=
  [(.sA, .sE, 1, 1, 1), (.sA, .sE, 1, 2, 2), (.sA, .sE, 1, 3, 2), (.sA, .sE, 1, 4, 2),
   (.sA, .sU, 1, 2, 2), (.sA, .sU, 1, 3, 2), (.sA, .sU, 1, 4, 2),
   (.sC, .sF, 1, 1, 1), (.sC, .sF, 1, 2, 2), (.sC, .sF, 1, 3, 2), (.sC, .sF, 1, 4, 2),
   (.sC, .sb, 1, 0, 1), (.sC, .sb, 1, 1, 1), (.sC, .sb, 1, 2, 1),
   (.sU, .sG, 1, 0, 1),
   (.sV, .sB, 1, 0, 1), (.sV, .sB, 1, 1, 1), (.sV, .sB, 1, 2, 1),
   (.sV, .sG, 1, 1, 1), (.sV, .sG, 1, 2, 2), (.sV, .sG, 1, 3, 2), (.sV, .sG, 1, 4, 2),
   (.sa, .sD, 1, 1, 1), (.sa, .sD, 1, 2, 2), (.sa, .sD, 1, 3, 2), (.sa, .sD, 1, 4, 2),
   (.sa, .sH, 1, 2, 2), (.sa, .sH, 1, 3, 2), (.sa, .sH, 1, 4, 2),
   (.sa, .sa, 4, 0, 1), (.sa, .sa, 4, 1, 2), (.sa, .sa, 4, 2, 2), (.sa, .sa, 4, 3, 2),
   (.sb, .sb, 1, 0, 1), (.sb, .sb, 1, 1, 1), (.sb, .sb, 1, 1, 2),
   (.sb, .sb, 1, 2, 1), (.sb, .sb, 1, 2, 2), (.sb, .sb, 1, 3, 1),
   (.sb, .sb, 1, 3, 2), (.sb, .sb, 1, 4, 1), (.sb, .sb, 1, 4, 2)]

def stepB (st : BState) (x : Bool) : Option BState :=
  let (sL, sR, r, q, dl) := st
  match stepP1 (sL, sR, r, q) x with
  | none => none
  | some (nL, nR, nr, nq) =>
    let dL := match (nextSym sL x).1 with | none => 0 | some _ => 1
    let dR := match (nextSym sR x).1 with | none => 0 | some _ => 1
    let ndl : ℤ := (dl : ℤ) + dL - dR
    if ndl < 1 then none else some (nL, nR, nr, nq, min 2 ndl.toNat)

lemma bu_flush_ok {sL sR : Sym} {r : ℕ} {q : ℤ} {dl : ℕ} (h : (sL, sR, r, q, dl) ∈ buStates) :
    flushP1Ok false (sL, sR, r, q) = true := by
  simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide
  · dsimp only [flushP1Ok, isReset, weight]; decide

lemma bu_step_ok {sL sR : Sym} {r : ℕ} {q : ℤ} {dl : ℕ} (h : (sL, sR, r, q, dl) ∈ buStates) (x : Bool) :
    ∃ st', stepB (sL, sR, r, q, dl) x = some st' ∧
      ((st'.1 = st'.2.1 ∧ 1 ≤ st'.2.2.1 ∧ 0 ≤ st'.2.2.2.1 ∧ 1 ≤ st'.2.2.2.2) ∨ st' ∈ buStates) := by
  simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sF, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sF, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sF, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sF, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 0, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sb, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sb, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sa, .sa, 4, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sC, .sb, 1, 2, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
  · cases x
    · exact ⟨(.sV, .sG, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sG, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sG, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sG, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sB, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sB, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sV, .sB, 1, 2, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sH, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sD, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sD, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 3, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sD, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sH, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sH, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sH, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sa, .sH, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sE, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sE, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sE, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sE, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sU, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 0, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sU, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sU, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inr (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true])⟩
    · exact ⟨(.sb, .sb, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 4, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 4, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 4, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sA, .sA, 4, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 0, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 1, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 1, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 2, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 2, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 2, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 3, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 3, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 3, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 4, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 4, 1), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
  · cases x
    · exact ⟨(.sB, .sB, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩
    · exact ⟨(.sb, .sb, 1, 4, 2), by dsimp only [stepB, stepP1, nextSym, singleSym, isReset, weight]; decide, Or.inl (by simp)⟩

lemma feedTerm_phi1_ge_and_len_gt_of_sync {s : Sym} {lvL lvR : Bool} {mL mR dL dR lL lR : ℕ}
    (ts : List Bool) (hmL : mR ≤ mL) (hd : dR ≤ dL) (hl : lR < lL) :
    let (emL, finL) := feedTerm (s, lvL) ts
    let (emR, finR) := feedTerm (s, lvR) ts
    let fL := emL ++ [some finL]
    let fR := emR ++ [some finR]
    (phi1Aux mR fR).2 ≤ (phi1Aux mL fL).2 ∧
    dR + (phi1Aux mR fR).1 ≤ dL + (phi1Aux mL fL).1 ∧
    lR + fR.length < lL + fL.length := by
  induction ts generalizing s lvL lvR mL mR dL dR lL lR with
  | nil =>
    simp only [feedTerm, List.nil_append, phi1Aux, List.length_singleton]
    refine ⟨stepM_mono s hmL, ?_, by omega⟩
    have := Nat.mul_le_mul_right (weight s) hmL; omega
  | cons x xs ih =>
    simp only [feedTerm]
    cases h : nextSym s x with
    | mk o s' =>
      cases o with
      | none => exact ih hmL hd hl
      | some e =>
        simp only [List.cons_append, phi1Aux, List.length_cons]
        have hm' := stepM_mono e hmL
        have hd' : dR + mR * weight e ≤ dL + mL * weight e := by
          have := Nat.mul_le_mul_right (weight e) hmL; omega
        have := ih (s := s') (lvL := if isUV s then false else lvL)
          (lvR := if isUV s then false else lvR) (lL := lL + 1) (lR := lR + 1) hm' hd' (by omega)
        simp only [Nat.add_assoc] at this ⊢
        refine ⟨this.1, this.2.1, by simp only [List.length_append, List.length_cons, List.length_singleton] at this ⊢; omega⟩

lemma bu_dl_pos {sL sR : Sym} {r : ℕ} {q : ℤ} {dl : ℕ} (h : (sL, sR, r, q, dl) ∈ buStates) :
    1 ≤ dl := by
  simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> omega

lemma bu_feed_sound {sL sR : Sym} {r : ℕ} {q : ℤ} {dl : ℕ} {lvL lvR : Bool}
    {mL mR dL dR lL lR : ℕ} (ts : List Bool)
    (hst : (sL, sR, r, q, dl) ∈ buStates)
    (hrel : P1Rel sL sR r q mL mR dL dR) (hmL1 : 1 ≤ mL) (hdl : lR + dl ≤ lL) :
    let (emL, finL) := feedTerm (sL, lvL) ts
    let (emR, finR) := feedTerm (sR, lvR) ts
    let fL := emL ++ [some finL]
    let fR := emR ++ [some finR]
    (phi1Aux mR fR).2 ≤ (phi1Aux mL fL).2 ∧
    dR + (phi1Aux mR fR).1 ≤ dL + (phi1Aux mL fL).1 ∧
    lR + fR.length < lL + fL.length := by
  induction ts generalizing sL sR r q dl lvL lvR mL mR dL dR lL lR with
  | nil =>
    have ⟨hm, hle⟩ := flushP1Ok_sound hrel hmL1 (bu_flush_ok hst)
    have hdlp := bu_dl_pos hst
    simp only [feedTerm, List.nil_append, phi1Aux, Nat.add_zero, List.length_singleton]
    exact ⟨hm, by simpa using hle, by omega⟩
  | cons x xs ih =>
    obtain ⟨⟨st1, st2, r', q', dl'⟩, hb, hnext⟩ := bu_step_ok hst x
    dsimp only [stepB] at hb
    cases hs : stepP1 (sL, sR, r, q) x with
    | none => simp [hs] at hb
    | some sp =>
      rcases sp with ⟨sp1, sp2, sr, sq⟩
      simp only [hs] at hb
      split_ifs at hb with hneg
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hsnd := stepP1_sound hrel hmL1 hs
      simp only [feedTerm]
      cases hL : nextSym sL x with
      | mk oL nL =>
        cases hR : nextSym sR x with
        | mk oR nR =>
          have hmL'1 : 1 ≤ match oL with | none => mL | some e => stepM e mL := by
            cases oL with | none => exact hmL1 | some e => exact stepM_pos e hmL1
          simp only [hL, hR] at hsnd
          rcases hsnd with ⟨rfl, rfl, hrel'⟩
          cases oL <;> cases oR <;> simp only [hL, hR] at hneg <;>
          simp only [List.cons_append, phi1Aux, List.length_cons, Nat.add_assoc] at hrel' hmL'1 ⊢
          · rcases hnext with ⟨hsync, hr1, hq0, hdl1⟩ | hmem
            · dsimp only at hsync hr1 hq0 hdl1; subst hsync
              simp only [hL, hR] at hdl1
              have hmge : mR ≤ mL := by
                have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right mR hr1; rw [one_mul] at h2; omega
              have hdle : dR ≤ dL := by
                have h1 := hrel'.2.2; have h2 := hrel'.1
                have h3 : (0 : ℤ) ≤ sq * (mR : ℤ) := mul_nonneg hq0 (by omega)
                exact_mod_cast (by linarith : (dR : ℤ) ≤ (dL : ℤ))
              have hc := feedTerm_phi1_ge_and_len_gt_of_sync (s := sp1) (lvL := lvL) (lvR := lvR) (lL := lL) (lR := lR) xs hmge hdle (by omega)
              dsimp only at hc; exact ⟨hc.1, hc.2.1, hc.2.2⟩
            · simp only [hL, hR] at hmem
              have hc := ih (lvL := lvL) (lvR := lvR) (lL := lL) (lR := lR) hmem hrel' hmL'1 (by omega)
              dsimp only at hc; exact ⟨hc.1, hc.2.1, hc.2.2⟩
          · rename_i eR
            rcases hnext with ⟨hsync, hr1, hq0, hdl1⟩ | hmem
            · dsimp only at hsync hr1 hq0 hdl1; subst hsync
              simp only [hL, hR] at hdl1
              have hmge : stepM eR mR ≤ mL := by
                have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right (stepM eR mR) hr1; rw [one_mul] at h2; omega
              have hdle : dR + mR * weight eR ≤ dL := by
                have h1 := hrel'.2.2; have h2 := hrel'.1
                have h3 : (0 : ℤ) ≤ sq * (stepM eR mR : ℤ) := mul_nonneg hq0 (by omega)
                exact_mod_cast (by push_cast at h1 ⊢; linarith : ((dR + mR * weight eR : ℕ) : ℤ) ≤ (dL : ℤ))
              have hc := feedTerm_phi1_ge_and_len_gt_of_sync (s := sp1) (lvL := lvL) (lvR := if isUV sR then false else lvR) (lL := lL) (lR := lR + 1) xs hmge hdle (by omega)
              dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact ⟨hc.1, hc.2.1, by omega⟩
            · simp only [hL, hR] at hmem
              have hc := ih (lvL := lvL) (lvR := if isUV sR then false else lvR) (lL := lL) (lR := lR + 1) hmem hrel' hmL'1 (by omega)
              dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact ⟨hc.1, hc.2.1, by omega⟩
          · rename_i eL
            rcases hnext with ⟨hsync, hr1, hq0, hdl1⟩ | hmem
            · dsimp only at hsync hr1 hq0 hdl1; subst hsync
              simp only [hL, hR] at hdl1
              have hmge : mR ≤ stepM eL mL := by
                have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right mR hr1; rw [one_mul] at h2; omega
              have hdle : dR ≤ dL + mL * weight eL := by
                have h1 := hrel'.2.2; have h2 := hrel'.1
                have h3 : (0 : ℤ) ≤ sq * (mR : ℤ) := mul_nonneg hq0 (by omega)
                exact_mod_cast (by push_cast at h1 ⊢; linarith : (dR : ℤ) ≤ ((dL + mL * weight eL : ℕ) : ℤ))
              have hc := feedTerm_phi1_ge_and_len_gt_of_sync (s := sp1) (lvL := if isUV sL then false else lvL) (lvR := lvR) (lL := lL + 1) (lR := lR) xs hmge hdle (by omega)
              dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact ⟨hc.1, hc.2.1, by omega⟩
            · simp only [hL, hR] at hmem
              have hc := ih (lvL := if isUV sL then false else lvL) (lvR := lvR) (lL := lL + 1) (lR := lR) hmem hrel' hmL'1 (by omega)
              dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact ⟨hc.1, hc.2.1, by omega⟩
          · rename_i eL eR
            rcases hnext with ⟨hsync, hr1, hq0, hdl1⟩ | hmem
            · dsimp only at hsync hr1 hq0 hdl1; subst hsync
              simp only [hL, hR] at hdl1
              have hmge : stepM eR mR ≤ stepM eL mL := by
                have h1 := hrel'.2.1; have h2 := Nat.mul_le_mul_right (stepM eR mR) hr1; rw [one_mul] at h2; omega
              have hdle : dR + mR * weight eR ≤ dL + mL * weight eL := by
                have h1 := hrel'.2.2; have h2 := hrel'.1
                have h3 : (0 : ℤ) ≤ sq * (stepM eR mR : ℤ) := mul_nonneg hq0 (by omega)
                exact_mod_cast (by push_cast at h1 ⊢; linarith : ((dR + mR * weight eR : ℕ) : ℤ) ≤ ((dL + mL * weight eL : ℕ) : ℤ))
              have hc := feedTerm_phi1_ge_and_len_gt_of_sync (s := sp1) (lvL := if isUV sL then false else lvL) (lvR := if isUV sR then false else lvR) (lL := lL + 1) (lR := lR + 1) xs hmge hdle (by omega)
              dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact ⟨hc.1, hc.2.1, by omega⟩
            · simp only [hL, hR] at hmem
              have hc := ih (lvL := if isUV sL then false else lvL) (lvR := if isUV sR then false else lvR) (lL := lL + 1) (lR := lR + 1) hmem hrel' hmL'1 (by omega)
              dsimp only at hc; simp only [Nat.add_assoc] at hc ⊢; exact ⟨hc.1, hc.2.1, by omega⟩

/-! ### Top-level proof for `Step` -/

lemma toSym?_append_rule1 {p : List Bool} {x : Bool} {s : Sym}
    (hs : toSym? p = some s) (hp : P (p ++ [x])) :
    ∃ s', toSym? (p ++ [x]) = some s' ∧ nextSym s x = (none, s') := by
  rcases toSym?_some_of_P hp with ⟨s', hs'⟩
  have hfp := fromSym_of_toSym? hs
  exact ⟨s', hs', nextSym_none_spec (by rw [hfp]; exact hs')⟩

lemma toSym?_append_rule2 {p : List Bool} {x : Bool} {s : Sym}
    (hs : toSym? p = some s) (hnp : ¬ P (p ++ [x])) :
    nextSym s x = (some s, singleSym x) := by
  have hfp := fromSym_of_toSym? hs
  have hnone : toSym? (fromSym s ++ [x]) = none := by
    rw [hfp]
    cases ht : toSym? (p ++ [x]) with
    | none => rfl
    | some s' => exact absurd (fromSym_of_toSym? ht ▸ P_fromSym s') hnp
  exact nextSym_some_spec hnone

/-- Exact step decrease for Rule 1 and Rule 2. -/
lemma step12_lt {s t l r : List Letter}
    (h12 : (∃ p x, P p ∧ P (p ++ [x]) ∧ l = [.inr p, .inl x] ∧ r = [.inr (p ++ [x])]) ∨
           (∃ p x, P p ∧ ¬ P (p ++ [x]) ∧ p ≠ u ∧ p ≠ v ∧
             l = [.inr p, .inl x] ∧ r = [.inr p, .inr [x]])) :
    Meas (s ++ r ++ t) < Meas (s ++ l ++ t) := by
  apply meas_lt
  have hparse : parse (s ++ r ++ t) = parse (s ++ l ++ t) := by
    have hsplitL : parse (s ++ l ++ t) = (endState none s).1 ++ parseAux (endState none s).2 (l ++ t) := by
      rw [parse, List.append_assoc, parseAux_append]
    have hsplitR : parse (s ++ r ++ t) = (endState none s).1 ++ parseAux (endState none s).2 (r ++ t) := by
      rw [parse, List.append_assoc, parseAux_append]
    rw [hsplitL, hsplitR]
    congr 1
    rcases h12 with ⟨p, x, hp, hpx, rfl, rfl⟩ | ⟨p, x, hp, hnpx, hpu, hpv, rfl, rfl⟩
    · rcases toSym?_some_of_P hp with ⟨sp, hsp⟩
      rcases toSym?_append_rule1 hsp hpx with ⟨sp', hsp', hns⟩
      cases (endState none s).2 <;>
        simp only [List.singleton_append, List.cons_append, parseAux, hsp, hsp', hns, flush]
    · rcases toSym?_some_of_P hp with ⟨sp, hsp⟩
      have hns := toSym?_append_rule2 hsp hnpx
      have hsing := toSym?_singleton x
      have hnpuv : isUV sp = false := by
        have hfp := fromSym_of_toSym? hsp
        cases sp <;> try rfl
        · exact absurd (by rw [← hfp]; rfl) hpu
        · exact absurd (by rw [← hfp]; rfl) hpv
      cases (endState none s).2 <;>
        simp only [List.cons_append, List.nil_append, parseAux, hsp, hns, hsing, hnpuv, flush, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true]
  have hct : countTerm (s ++ r ++ t) < countTerm (s ++ l ++ t) := by
    rcases h12 with ⟨p, x, _, _, rfl, rfl⟩ | ⟨p, x, _, _, _, _, rfl, rfl⟩ <;>
      simp [countTerm_append, countTerm] <;> omega
  exact Or.inr ⟨by rw [hparse], Or.inr ⟨by rw [hparse], Or.inr ⟨by rw [hparse],
    Or.inr ⟨by rw [hparse], Or.inr ⟨by rw [hparse], hct⟩⟩⟩⟩⟩

lemma parseAux_some_uv (X : Sym) (lv : Bool) (huv : isUV X = true) (t : List Letter) :
    parseAux (some (X, lv)) t = some (X, lv) :: parseAux none t := by
  cases t with
  | nil => simp [parseAux, flush]
  | cons c rest =>
    cases c with
    | inr p =>
      simp only [parseAux, flush]
      cases toSym? p <;> simp
    | inl x =>
      have hns : nextSym X x = (some X, singleSym x) := by
        cases X <;> cases x <;> simp [isUV, nextSym, singleSym] at huv ⊢
      simp [parseAux, hns, huv]

lemma endState_snd_pos_of_none (s : List Letter) :
    1 ≤ (phi1Aux 1 (endState none s).1).2 := by
  have haux : ∀ (cur : Option (Sym × Bool)) (m : ℕ) (l : List Letter),
      1 ≤ m → 1 ≤ (phi1Aux m (endState cur l).1).2 := by
    intro cur m l hm
    induction l generalizing cur m with
    | nil => exact hm
    | cons c rest ih =>
      cases c with
      | inr p =>
        simp only [endState]
        cases toSym? p with
        | none =>
          simp only [phi1Aux_append, phi1Aux]
          exact ih none 1 (le_refl 1)
        | some sp =>
          cases cur with
          | none => simp [flush]; exact ih _ m hm
          | some st => simp [flush, phi1Aux]; exact ih _ (stepM st.1 m) (stepM_pos st.1 hm)
      | inl x =>
        cases cur with
        | none => simp [endState]; exact ih _ m hm
        | some st =>
          rcases st with ⟨sp, lv⟩
          simp only [endState]
          cases h : nextSym sp x with
          | mk o s' =>
            cases o with
            | none => exact ih _ m hm
            | some e => simp [phi1Aux]; exact ih _ (stepM e m) (stepM_pos e hm)
  exact haux none 1 s (le_refl 1)

/-- Helper for dead `Rule 3` / `Rule 4` (preceded by none, wall, `U`, or `V`). -/
lemma step34_dead_lt {s t : List Letter} {X : Sym} {exp : List Bool}
    (hX : (X = .sU ∧ exp = v) ∨ (X = .sV ∧ exp = u))
    (hend : (endState none s).2 = none ∨
            ∃ q lv, (endState none s).2 = some (q, lv) ∧ isUV q = true) :
    Meas (s ++ exp.map .inl ++ t) < Meas (s ++ [.inr (fromSym X)] ++ t) := by
  set pref := (endState none s).1 ++ flush (endState none s).2
  set tail := parseAux none t
  have hL : parse (s ++ [.inr (fromSym X)] ++ t) = pref ++ [some (X, true)] ++ tail := by
    rw [parse, List.append_assoc, parseAux_append]
    have hts : toSym? (fromSym X) = some X := toSym?_fromSym X
    simp only [List.singleton_append, parseAux, hts, parseAux_some_uv X true (by
      rcases hX with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl), pref, tail, List.append_assoc, List.singleton_append]
  have hR : parse (s ++ exp.map .inl ++ t) =
      pref ++ [some (if X = .sU then .sV else .sU, false)] ++ tail := by
    rw [parse, List.append_assoc, parseAux_append]
    rcases hend with hnone | ⟨q, lv, hq, huv⟩
    · simp only [pref, tail, hnone, flush, List.append_nil, List.append_assoc, List.singleton_append]
      rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [parseAux, v, a, b, singleSym, nextSym, isUV, parseAux_some_uv .sV false rfl]
      · simp [parseAux, u, a, b, singleSym, nextSym, isUV, parseAux_some_uv .sU false rfl]
    · simp only [pref, tail, hq, flush, List.append_assoc, List.singleton_append]
      rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases q <;> simp [isUV] at huv
        · simp [parseAux, v, a, b, singleSym, nextSym, isUV, parseAux_some_uv .sV false rfl]
        · simp [parseAux, v, a, b, singleSym, nextSym, isUV, parseAux_some_uv .sV false rfl]
      · cases q <;> simp [isUV] at huv
        · simp [parseAux, u, a, b, singleSym, nextSym, isUV, parseAux_some_uv .sU false rfl]
        · simp [parseAux, u, a, b, singleSym, nextSym, isUV, parseAux_some_uv .sU false rfl]
  have hpAE : pref.foldl (fun _ tok => tokAE tok) false = false := by
    have hfold_gen : ∀ (cur : Option (Sym × Bool)) (b0 : Bool) (l : List Letter),
        (endState cur l).2 = none →
        (cur = none → b0 = false) →
        (endState cur l).1.foldl (fun _ tok => tokAE tok) b0 = false := by
      intro cur b0 l
      induction l generalizing cur b0 with
      | nil =>
        intro h hb; simp only [endState] at h ⊢; exact hb h
      | cons c rest ih =>
        cases c with
        | inr p =>
          simp only [endState]
          cases toSym? p with
          | none =>
            intro h _
            rw [List.foldl_append, List.foldl_cons]
            exact ih none false h (fun _ => rfl)
          | some sp =>
            intro h _
            rw [List.foldl_append]
            exact ih (some (sp, true)) ((flush cur).foldl (fun _ tok => tokAE tok) b0) h (by
              intro hcon; cases hcon)
        | inl x =>
          cases cur with
          | none =>
            intro h _
            exact ih (some (singleSym x, false)) b0 h (fun hcon => by cases hcon)
          | some st =>
            rcases st with ⟨sp, lv⟩
            simp only [endState]
            cases hx : nextSym sp x with
            | mk o s' =>
              cases o with
              | none =>
                intro h _
                exact ih (some (s', lv)) b0 h (fun hcon => by cases hcon)
              | some e =>
                intro h _
                simp only [List.foldl_cons]
                exact ih (some (s', if isUV sp then false else lv)) (isAE e) h (fun hcon => by cases hcon)
    rcases hend with hnone | ⟨q, lv, hq, huv⟩
    · simp only [pref, hnone, flush, List.append_nil]
      exact hfold_gen none false s hnone (fun _ => rfl)
    · simp only [pref, hq, flush, List.foldl_append, List.foldl_cons, List.foldl_nil, tokAE]
      cases q <;> simp [isUV, isAE] at huv ⊢
  apply meas_lt
  have h1 : phi1 (parse (s ++ exp.map .inl ++ t)) = phi1 (parse (s ++ [.inr (fromSym X)] ++ t)) := by
    rw [hL, hR]
    rcases hX with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [phi1, phi1Aux_append, phi1Aux, weight, stepM, isReset]
  have h2 : (parse (s ++ exp.map .inl ++ t)).length = (parse (s ++ [.inr (fromSym X)] ++ t)).length := by
    rw [hL, hR]; simp
  have h3 : countEFGH (parse (s ++ exp.map .inl ++ t)) = countEFGH (parse (s ++ [.inr (fromSym X)] ++ t)) := by
    rw [hL, hR]
    rcases hX with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [countEFGH_append, countEFGH, isEFGH]
  right; refine ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, ?_⟩⟩⟩
  rcases hX with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · right
    refine ⟨?_, Or.inl (by rw [hL, hR]; simp [countLiveUV_append, countLiveUV, isUV])⟩
    rw [hL, hR]
    simp only [if_true, phi2, phi2Aux_append, List.length_append, List.length_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hpAE]
    simp [phi2Aux, isUV, bonus, tokAE, isAE]
  · left
    rw [hL, hR]
    simp only [reduceCtorEq, if_false, phi2, phi2Aux_append, List.length_append, List.length_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hpAE]
    simp [phi2Aux, isUV, bonus, tokAE, isAE]


/-- Sync helper for `EV` `u ++ true :: ts'`: equal `phi1`, equal `m`, strictly smaller `len`. -/
lemma feedTerm_phi1_eq_and_len_lt_of_sync {s : Sym} {lvL lvR : Bool} {m d lL lR : ℕ}
    (ts : List Bool) (hl : lR < lL) :
    let (emL, finL) := feedTerm (s, lvL) ts
    let (emR, finR) := feedTerm (s, lvR) ts
    let fL := emL ++ [some finL]
    let fR := emR ++ [some finR]
    (phi1Aux m fR).2 = (phi1Aux m fL).2 ∧
    d + (phi1Aux m fR).1 = d + (phi1Aux m fL).1 ∧
    lR + fR.length < lL + fL.length := by
  induction ts generalizing s lvL lvR m d lL lR with
  | nil =>
    simp only [feedTerm, List.nil_append, phi1Aux, List.length_singleton]
    exact ⟨trivial, trivial, by omega⟩
  | cons x xs ih =>
    simp only [feedTerm]
    cases h : nextSym s x with
    | mk o s' =>
      cases o with
      | none => exact ih hl
      | some e =>
        simp only [List.cons_append, phi1Aux, List.length_cons]
        have hc := ih (s := s') (lvL := if isUV s then false else lvL)
          (lvR := if isUV s then false else lvR) (m := stepM e m)
          (d := d + m * weight e) (lL := lL + 1) (lR := lR + 1) (by omega)
        simp only [Nat.add_assoc] at hc ⊢
        exact ⟨hc.1, hc.2.1, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega⟩

/-- Sync helper for `EV` Mode B: equal `phi1`, equal `m`, equal `len`, strictly smaller `countEFGH`. -/
lemma feedTerm_phi1_eq_len_eq_efgh_lt_of_sync {s : Sym} {lvL lvR : Bool} {m d l eL eR : ℕ}
    (ts : List Bool) (he : eR < eL) :
    let (emL, finL) := feedTerm (s, lvL) ts
    let (emR, finR) := feedTerm (s, lvR) ts
    let fL := emL ++ [some finL]
    let fR := emR ++ [some finR]
    (phi1Aux m fR).2 = (phi1Aux m fL).2 ∧
    d + (phi1Aux m fR).1 = d + (phi1Aux m fL).1 ∧
    l + fR.length = l + fL.length ∧
    eR + countEFGH fR < eL + countEFGH fL := by
  induction ts generalizing s lvL lvR m d l eL eR with
  | nil =>
    simp only [feedTerm, List.nil_append, phi1Aux, List.length_singleton, countEFGH]
    exact ⟨trivial, trivial, trivial, by omega⟩
  | cons x xs ih =>
    simp only [feedTerm]
    cases h : nextSym s x with
    | mk o s' =>
      cases o with
      | none => exact ih he
      | some e =>
        simp only [List.cons_append, phi1Aux, List.length_cons, countEFGH]
        have hc := ih (s := s') (lvL := if isUV s then false else lvL)
          (lvR := if isUV s then false else lvR) (m := stepM e m)
          (d := d + m * weight e) (l := l + 1)
          (eL := eL + if isEFGH e then 1 else 0) (eR := eR + if isEFGH e then 1 else 0) (by omega)
        simp only [Nat.add_assoc] at hc ⊢
        exact ⟨hc.1, hc.2.1, by simp only [List.length_append, List.length_singleton] at hc ⊢; omega, by omega⟩

/-- The 8-state periodic automaton for `EV` on `u ++ true :: ts'`. -/
def evPair : Bool → Fin 4 → Sym × Sym
  | false, 0 => (.sb, .sF)
  | false, 1 => (.sB, .sG)
  | false, 2 => (.sD, .sH)
  | false, 3 => (.sE, .sU)
  | true, 0 => (.sF, .sb)
  | true, 1 => (.sG, .sB)
  | true, 2 => (.sH, .sD)
  | true, 3 => (.sU, .sE)

lemma ev_mode_sound (mode : Bool) (k : Fin 4) (ts : List Bool)
    {m dL dR lL lR eL eR idx p2L p2R : ℕ}
    (hm : 1 ≤ m)
    (hd : if mode then dL + m = dR else dL = dR + m)
    (hl : if mode then lL = lR else lL = lR + 1)
    (he : eL = eR + 1)
    (hp2 : if mode then p2R + 7 ≤ p2L + 4 * (idx + lL) else p2R + 7 ≤ p2L) :
    let (sL, sR) := evPair mode k
    let (emL, finL) := feedTerm (sL, false) ts
    let (emR, finR) := feedTerm (sR, false) ts
    let fL := emL ++ [some finL]
    let fR := emR ++ [some finR]
    (phi1Aux m fR).2 = (phi1Aux m fL).2 ∧
    dR + (phi1Aux m fR).1 = dL + (phi1Aux m fL).1 ∧
    (lR + fR.length < lL + fL.length ∨
     (lR + fR.length = lL + fL.length ∧
      (eR + countEFGH fR < eL + countEFGH fL ∨
       (eR + countEFGH fR = eL + countEFGH fL ∧
        p2R + phi2Aux (idx + lR) false fR + 1 < p2L + phi2Aux (idx + lL) false fL)))) := by
  induction ts generalizing mode k m dL dR lL lR eL eR p2L p2R with
  | nil =>
    cases mode <;> fin_cases k <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hd hl hp2 <;>
      simp only [evPair, feedTerm, List.nil_append, phi1Aux, weight, stepM, isReset,
        reduceCtorEq, Bool.false_eq_true, ↓reduceIte, List.length_singleton, countEFGH, isEFGH] <;>
      exact ⟨by trivial, by omega, by first | left; omega | (right; exact ⟨by omega, Or.inl (by omega)⟩) | (right; exact ⟨by omega, Or.inr ⟨by omega, by simp [phi2Aux, isUV, bonus]; omega⟩⟩)⟩
  | cons x xs ih =>
    cases mode <;> fin_cases k <;> cases x <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hd hl hp2 <;>
      simp only [evPair, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self,
        Bool.false_eq_true, ↓reduceIte, List.cons_append, phi1Aux, weight, stepM, isReset,
        List.length_cons, countEFGH, isEFGH, phi2Aux, bonus, isAE]
    -- Mode A (false)
    · exact ih false 1 hm hd hl he hp2
    · have hc := feedTerm_phi1_eq_and_len_lt_of_sync (s := .sb) (lvL := false) (lvR := false)
        (m := 1) (d := dL + m * 2) (lL := lL + 1) (lR := lR + 1) xs (by omega)
      dsimp only at hc
      refine ⟨trivial, ?_, Or.inl (by simp only [List.length_append, List.length_singleton] at hc ⊢; omega)⟩
      have h2 := hc.2.1; omega
    · exact ih false 2 hm hd hl he hp2
    · have hc := feedTerm_phi1_eq_and_len_lt_of_sync (s := .sb) (lvL := false) (lvR := false)
        (m := m) (d := dL) (lL := lL + 1) (lR := lR + 1) xs (by omega)
      dsimp only at hc
      refine ⟨trivial, ?_, Or.inl (by simp only [List.length_append, List.length_singleton] at hc ⊢; omega)⟩
      have h2 := hc.2.1; omega
    · exact ih false 3 hm hd hl he hp2
    · have hc := feedTerm_phi1_eq_and_len_lt_of_sync (s := .sb) (lvL := false) (lvR := false)
        (m := 1) (d := dL + m) (lL := lL + 1) (lR := lR + 1) xs (by omega)
      dsimp only at hc
      refine ⟨trivial, ?_, Or.inl (by simp only [List.length_append, List.length_singleton] at hc ⊢; omega)⟩
      have h2 := hc.2.1; omega
    · have hc := feedTerm_phi1_eq_and_len_lt_of_sync (s := .sa) (lvL := false) (lvR := false)
        (m := m) (d := dL + m) (lL := lL + 1) (lR := lR + 1) xs (by omega)
      dsimp only at hc
      refine ⟨trivial, ?_, Or.inl (by simp only [List.length_append, List.length_singleton] at hc ⊢; omega)⟩
      have h2 := hc.2.1; omega
    · have hc := ih true 0 (m := m) (dL := dL) (dR := dR + m * 2) (lL := lL) (lR := lR + 1)
        (eL := eL) (eR := eR) (p2L := p2L) (p2R := p2R + 4 * (idx + lR))
        hm (by simp only [↓reduceIte]; omega) (by simp only [↓reduceIte]; omega) he (by simp only [↓reduceIte]; omega)
      dsimp only [evPair] at hc
      refine ⟨hc.1, by have h2 := hc.2.1; omega, ?_⟩
      rcases hc.2.2 with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
      · left; simp only [List.length_append, List.length_singleton] at h ⊢; omega
      · right; exact ⟨by simp only [List.length_append, List.length_singleton] at h1 ⊢; omega, Or.inl (by omega)⟩
      · right; exact ⟨by simp only [List.length_append, List.length_singleton] at h1 ⊢; omega,
          Or.inr ⟨by omega, by rw [show idx + (lR + 1) = idx + lR + 1 by omega] at h3; omega⟩⟩
    -- Mode B (true)
    · exact ih true 1 hm hd hl he hp2
    · have hc := feedTerm_phi1_eq_len_eq_efgh_lt_of_sync (s := .sb) (lvL := false) (lvR := false)
        (m := 1) (d := dL + m * 3) (l := lL + 1) (eL := eL + 1) (eR := eR) xs (by omega)
      dsimp only at hc
      refine ⟨trivial, ?_, Or.inr ⟨by simp only [List.length_append, List.length_singleton] at hc ⊢; omega, Or.inl (by have := hc.2.2.2; omega)⟩⟩
      have h2 := hc.2.1; omega
    · exact ih true 2 hm hd hl he hp2
    · have hc := feedTerm_phi1_eq_len_eq_efgh_lt_of_sync (s := .sb) (lvL := false) (lvR := false)
        (m := m) (d := dL + m) (l := lL + 1) (eL := eL + 1) (eR := eR) xs (by omega)
      dsimp only at hc
      refine ⟨trivial, ?_, Or.inr ⟨by simp only [List.length_append, List.length_singleton] at hc ⊢; omega, Or.inl (by have := hc.2.2.2; omega)⟩⟩
      have h2 := hc.2.1; omega
    · exact ih true 3 hm hd hl he hp2
    · have hc := feedTerm_phi1_eq_len_eq_efgh_lt_of_sync (s := .sb) (lvL := false) (lvR := false)
        (m := 1) (d := dL + m * 2) (l := lL + 1) (eL := eL + 1) (eR := eR) xs (by omega)
      dsimp only at hc
      refine ⟨trivial, ?_, Or.inr ⟨by simp only [List.length_append, List.length_singleton] at hc ⊢; omega, Or.inl (by have := hc.2.2.2; omega)⟩⟩
      have h2 := hc.2.1; omega
    · have hsync_p2 : ∀ (s0 : Sym) (zs : List Bool) (j : ℕ) (p1 p2 : Bool),
          phi2Aux j p1 ((feedTerm (s0, false) zs).1 ++ [some (feedTerm (s0, false) zs).2]) =
          phi2Aux j p2 ((feedTerm (s0, false) zs).1 ++ [some (feedTerm (s0, false) zs).2]) := by
        intro s0 zs
        induction zs generalizing s0 with
        | nil => intro j p1 p2; simp [feedTerm, phi2Aux, bonus]
        | cons z zs' ihz =>
          intro j p1 p2
          simp only [feedTerm]
          cases nextSym s0 z with
          | mk oz sz =>
            cases oz with
            | none => exact ihz sz j p1 p2
            | some ez => simp [List.cons_append, phi2Aux, bonus]
      refine ⟨trivial, by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩⟩
      have hsp := hsync_p2 .sa xs (idx + lL + 1) false true
      rw [hl] at hp2 hsp ⊢
      omega
    · have hc := ih false 0 (m := m) (dL := dL + m * 2) (dR := dR) (lL := lL + 1) (lR := lR)
        (eL := eL) (eR := eR) (p2L := p2L + 4 * (idx + lL)) (p2R := p2R)
        hm (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) he (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      dsimp only [evPair] at hc
      refine ⟨hc.1, by have h2 := hc.2.1; omega, ?_⟩
      rcases hc.2.2 with h | ⟨h1, h2 | ⟨h2, h3⟩⟩
      · left; simp only [List.length_append, List.length_singleton] at h ⊢; omega
      · right; exact ⟨by simp only [List.length_append, List.length_singleton] at h1 ⊢; omega, Or.inl (by omega)⟩
      · right; exact ⟨by simp only [List.length_append, List.length_singleton] at h1 ⊢; omega,
          Or.inr ⟨by omega, by rw [show idx + (lL + 1) = idx + lL + 1 by omega] at h3; omega⟩⟩

/-- Helper for live `Rule 3` / `Rule 4` (preceded by `some (p, lv)` with `isUV p = false`). -/
lemma step34_live_lt {s t : List Letter} {p X : Sym} {lv : Bool} {exp : List Bool}
    (hX : (X = .sU ∧ exp = v) ∨ (X = .sV ∧ exp = u))
    (hpuv : isUV p = false)
    (hend : (endState none s).2 = some (p, lv)) :
    Meas (s ++ exp.map .inl ++ t) < Meas (s ++ [.inr (fromSym X)] ++ t) := by
  have ⟨ht_eq, hr_hd⟩ := splitTerms_spec t
  set ts := (splitTerms t).1
  clear_value ts
  set r := (splitTerms t).2
  set pref := (endState none s).1
  set tail := parseAux none r
  have hL : parse (s ++ [.inr (fromSym X)] ++ t) =
      pref ++ (some (p, lv) :: (feedTerm (X, true) ts).1 ++ [some (feedTerm (X, true) ts).2]) ++ tail := by
    have h1 : parse (s ++ [.inr (fromSym X)] ++ t) =
        pref ++ parseAux (some (p, lv)) ([.inr (fromSym X)] ++ (ts.map .inl ++ r)) := by
      rw [parse, List.append_assoc, parseAux_append, hend, ht_eq, List.singleton_append]
    rw [h1]
    simp only [List.singleton_append, parseAux, toSym?_fromSym, flush, parseAux_map_inl_append,
      parseAux_some_inr_tail _ hr_hd, List.append_assoc, List.cons_append, List.nil_append, tail]
  have hR : parse (s ++ exp.map .inl ++ t) =
      pref ++ ((feedTerm (p, lv) (exp ++ ts)).1 ++ [some (feedTerm (p, lv) (exp ++ ts)).2]) ++ tail := by
    have h1 : parse (s ++ exp.map .inl ++ t) =
        pref ++ parseAux (some (p, lv)) ((exp ++ ts).map .inl ++ r) := by
      rw [parse, List.append_assoc, parseAux_append, hend, ht_eq, List.map_append, List.append_assoc]
    rw [h1, parseAux_map_inl_append, parseAux_some_inr_tail _ hr_hd]
    simp only [List.append_assoc, List.cons_append, List.nil_append, tail]
  set m0 := (phi1Aux 1 pref).2
  have hm0 : 1 ≤ m0 := endState_snd_pos_of_none s
  have tie1 : ∀ (X' : Sym), isUV X' = true → weight X' = weight X →
      feedTerm (p, lv) (exp ++ ts) =
        (let (em, fin) := feedTerm (X', lv) ts
         (some (p, lv) :: em, fin)) →
      (X = .sV ∧ X' = .sU ∧ isAE p = false) ∨ (X = .sU ∧ X' = .sV ∧ isAE p = true) →
      Meas (s ++ exp.map .inl ++ t) < Meas (s ++ [.inr (fromSym X)] ++ t) := by
    intro X' hX'uv hwX hfeed hcase
    have hXuv : isUV X = true := by rcases hX with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    cases ts with
    | nil =>
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm) ?_ ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      · rw [hfeed]; rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
          simp [feedTerm, phi1Aux, stepM, isReset]
      · right
        refine ⟨by rw [hfeed]; simp [feedTerm, phi1Aux, hwX],
          Or.inr ⟨by rw [hfeed]; simp [feedTerm],
            Or.inr ⟨by rw [hfeed]; rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
              simp [feedTerm, countEFGH, isEFGH], ?_⟩⟩⟩
        intro idx pAE
        rw [hfeed]
        rcases hcase with ⟨rfl, rfl, hpae⟩ | ⟨rfl, rfl, hpae⟩
        · right; left
          refine ⟨by simp [feedTerm, phi2Aux, isUV, bonus, hpae],
                  by simp [feedTerm, tokAE, isAE]⟩
        · right; left
          refine ⟨by simp [feedTerm, phi2Aux, isUV, bonus, hpae],
                  by simp [feedTerm, tokAE, isAE]⟩
    | cons x xs =>
      have hL1 : feedTerm (X, true) (x :: xs) =
          let (em, fin) := feedTerm (singleSym x, false) xs
          (some (X, true) :: em, fin) := by
        cases X <;> cases x <;> simp [isUV, feedTerm, nextSym, singleSym] at hXuv ⊢
      have hR1 : feedTerm (X', lv) (x :: xs) =
          let (em, fin) := feedTerm (singleSym x, false) xs
          (some (X', lv) :: em, fin) := by
        cases X' <;> cases x <;> simp [isUV, feedTerm, nextSym, singleSym] at hX'uv ⊢
      set t' := (feedTerm (singleSym x, false) xs).1 ++ [some (feedTerm (singleSym x, false) xs).2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym X)] ++ t) = pref ++ [some (p, lv), some (X, true)] ++ t' := by
        rw [hL, hL1]; simp [t', List.append_assoc]
      have hR' : parse (s ++ exp.map .inl ++ t) = pref ++ [some (p, lv), some (X', lv)] ++ t' := by
        rw [hR, hfeed, hR1]; simp [t', List.append_assoc]
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst t' hm) ?_ ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ t') (fun _ _ => rfl)
      · rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp [phi1Aux, stepM, isReset]
      · right
        refine ⟨by simp [phi1Aux, hwX], Or.inr ⟨rfl,
          Or.inr ⟨by rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> simp [countEFGH, isEFGH], ?_⟩⟩⟩
        intro idx pAE
        rcases hcase with ⟨rfl, rfl, hpae⟩ | ⟨rfl, rfl, hpae⟩
        · right; left
          exact ⟨by simp [phi2Aux, isUV, hpae, bonus], by simp [tokAE, isAE]⟩
        · right; left
          exact ⟨by simp [phi2Aux, isUV, hpae, bonus], by simp [tokAE, isAE]⟩
  have strictRule : ∀ (sL sR : Sym) (r0 : ℕ) (q0 : ℤ) (emL emR : List Tok) (lvR : Bool),
      (sL, sR, r0, q0) ∈ strict7States →
      feedTerm (p, lv) (exp ++ ts) = (emR ++ (feedTerm (sR, lvR) ts).1, (feedTerm (sR, lvR) ts).2) →
      some (p, lv) :: (feedTerm (X, true) ts).1 = emL ++ (feedTerm (sL, true) ts).1 →
      (feedTerm (X, true) ts).2 = (feedTerm (sL, true) ts).2 →
      P1Rel sL sR r0 q0 (phi1Aux m0 emL).2 (phi1Aux m0 emR).2
        (phi1Aux m0 emL).1 (phi1Aux m0 emR).1 →
      Meas (s ++ exp.map .inl ++ t) < Meas (s ++ [.inr (fromSym X)] ++ t) := by
    intro sL sR r0 q0 emL emR lvR hmem hfeedR hfeedL hfinL hrel
    have ⟨hm, hlt⟩ := strict7_feed_sound (lvL := true) (lvR := lvR) ts hmem hrel
      (by
        have h1 : ∀ (l : List Tok) (m : ℕ), 1 ≤ m → 1 ≤ (phi1Aux m l).2 := by
          intro l m hm
          induction l generalizing m with
          | nil => exact hm
          | cons tok rest ih =>
            cases tok with
            | none => exact ih 1 (le_refl 1)
            | some q => exact ih (stepM q.1 m) (stepM_pos q.1 hm)
        exact h1 emL m0 hm0)
    refine combine_lt hL hR rfl rfl rfl
      (fun _ _ hm' => phi1Aux_mono_fst tail hm') ?_ (Or.inl ?_)
      (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
    · have hL_eq : phi1Aux m0 (emL ++ (feedTerm (sL, true) ts).1 ++ [some (feedTerm (sL, true) ts).2]) =
          ((phi1Aux m0 emL).1 + (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, true) ts).1 ++ [some (feedTerm (sL, true) ts).2])).1,
           (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, true) ts).1 ++ [some (feedTerm (sL, true) ts).2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      have hR_eq : phi1Aux m0 (emR ++ (feedTerm (sR, lvR) ts).1 ++ [some (feedTerm (sR, lvR) ts).2]) =
          ((phi1Aux m0 emR).1 + (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts).1 ++ [some (feedTerm (sR, lvR) ts).2])).1,
           (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts).1 ++ [some (feedTerm (sR, lvR) ts).2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      rw [hfeedR, hfeedL, hfinL, show (phi1Aux 1 pref).2 = m0 from rfl, hL_eq, hR_eq]
      exact hm
    · have hL_eq : phi1Aux m0 (emL ++ (feedTerm (sL, true) ts).1 ++ [some (feedTerm (sL, true) ts).2]) =
          ((phi1Aux m0 emL).1 + (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, true) ts).1 ++ [some (feedTerm (sL, true) ts).2])).1,
           (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, true) ts).1 ++ [some (feedTerm (sL, true) ts).2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      have hR_eq : phi1Aux m0 (emR ++ (feedTerm (sR, lvR) ts).1 ++ [some (feedTerm (sR, lvR) ts).2]) =
          ((phi1Aux m0 emR).1 + (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts).1 ++ [some (feedTerm (sR, lvR) ts).2])).1,
           (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts).1 ++ [some (feedTerm (sR, lvR) ts).2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      rw [hfeedR, hfeedL, hfinL, show (phi1Aux 1 pref).2 = m0 from rfl, hL_eq, hR_eq]
      exact hlt
  have buRule : ∀ (ts' : List Bool) (sL sR : Sym) (r0 : ℕ) (q0 : ℤ) (dl0 : ℕ)
      (emL emR : List Tok) (lvL lvR : Bool),
      (sL, sR, r0, q0, dl0) ∈ buStates →
      feedTerm (p, lv) (exp ++ ts) = (emR ++ (feedTerm (sR, lvR) ts').1, (feedTerm (sR, lvR) ts').2) →
      some (p, lv) :: (feedTerm (X, true) ts).1 = emL ++ (feedTerm (sL, lvL) ts').1 →
      (feedTerm (X, true) ts).2 = (feedTerm (sL, lvL) ts').2 →
      P1Rel sL sR r0 q0 (phi1Aux m0 emL).2 (phi1Aux m0 emR).2
        (phi1Aux m0 emL).1 (phi1Aux m0 emR).1 →
      emR.length + dl0 ≤ emL.length →
      Meas (s ++ exp.map .inl ++ t) < Meas (s ++ [.inr (fromSym X)] ++ t) := by
    intro ts' sL sR r0 q0 dl0 emL emR lvL lvR hmem hfeedR hfeedL hfinL hrel hdl
    have ⟨hm, hle, hll⟩ := bu_feed_sound (lvL := lvL) (lvR := lvR) ts' hmem hrel
      (by
        have h1 : ∀ (l : List Tok) (m : ℕ), 1 ≤ m → 1 ≤ (phi1Aux m l).2 := by
          intro l m hm
          induction l generalizing m with
          | nil => exact hm
          | cons tok rest ih =>
            cases tok with
            | none => exact ih 1 (le_refl 1)
            | some q => exact ih (stepM q.1 m) (stepM_pos q.1 hm)
        exact h1 emL m0 hm0) hdl
    refine combine_lt hL hR rfl rfl rfl
      (fun _ _ hm' => phi1Aux_mono_fst tail hm') ?_ ?_
      (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
    · have hL_eq : phi1Aux m0 (emL ++ (feedTerm (sL, lvL) ts').1 ++ [some (feedTerm (sL, lvL) ts').2]) =
          ((phi1Aux m0 emL).1 + (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, lvL) ts').1 ++ [some (feedTerm (sL, lvL) ts').2])).1,
           (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, lvL) ts').1 ++ [some (feedTerm (sL, lvL) ts').2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      have hR_eq : phi1Aux m0 (emR ++ (feedTerm (sR, lvR) ts').1 ++ [some (feedTerm (sR, lvR) ts').2]) =
          ((phi1Aux m0 emR).1 + (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts').1 ++ [some (feedTerm (sR, lvR) ts').2])).1,
           (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts').1 ++ [some (feedTerm (sR, lvR) ts').2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      rw [hfeedR, hfeedL, hfinL, show (phi1Aux 1 pref).2 = m0 from rfl, hL_eq, hR_eq]
      exact hm
    · have hL_eq : phi1Aux m0 (emL ++ (feedTerm (sL, lvL) ts').1 ++ [some (feedTerm (sL, lvL) ts').2]) =
          ((phi1Aux m0 emL).1 + (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, lvL) ts').1 ++ [some (feedTerm (sL, lvL) ts').2])).1,
           (phi1Aux (phi1Aux m0 emL).2 ((feedTerm (sL, lvL) ts').1 ++ [some (feedTerm (sL, lvL) ts').2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      have hR_eq : phi1Aux m0 (emR ++ (feedTerm (sR, lvR) ts').1 ++ [some (feedTerm (sR, lvR) ts').2]) =
          ((phi1Aux m0 emR).1 + (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts').1 ++ [some (feedTerm (sR, lvR) ts').2])).1,
           (phi1Aux (phi1Aux m0 emR).2 ((feedTerm (sR, lvR) ts').1 ++ [some (feedTerm (sR, lvR) ts').2])).2) := by
        rw [List.append_assoc, phi1Aux_append]
      rw [hfeedR, hfeedL, hfinL, show (phi1Aux 1 pref).2 = m0 from rfl, hL_eq, hR_eq]
      by_cases heq : (phi1Aux m0 emR).1 + (phi1Aux (phi1Aux m0 emR).2
          ((feedTerm (sR, lvR) ts').1 ++ [some (feedTerm (sR, lvR) ts').2])).1 =
          (phi1Aux m0 emL).1 + (phi1Aux (phi1Aux m0 emL).2
          ((feedTerm (sL, lvL) ts').1 ++ [some (feedTerm (sL, lvL) ts').2])).1
      · exact Or.inr ⟨heq, Or.inl (by simpa only [List.append_assoc, List.length_append] using hll)⟩
      · exact Or.inl (by omega)
  have hfeed_append : ∀ (st : Sym × Bool) (l₁ l₂ : List Bool),
      feedTerm st (l₁ ++ l₂) =
        let (em₁, mid) := feedTerm st l₁
        let (em₂, fin) := feedTerm mid l₂
        (em₁ ++ em₂, fin) := by
    intro st l₁ l₂
    induction l₁ generalizing st with
    | nil => simp [feedTerm]
    | cons x xs ih =>
      rcases st with ⟨sp, lvs⟩
      simp only [List.cons_append, feedTerm]
      cases nextSym sp x with
      | mk o s' => cases o with | none => exact ih _ | some e => simp [ih]
  cases p <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [isUV] at hpuv
  · exact strictRule .sU .sB 1 0 [some (.sa, lv)] [some (.sA, lv), some (.sa, lv)] lv
      (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, weight]; try omega⟩
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact strictRule .sU .sB 1 0 [some (.sb, lv)] [some (.sD, lv)] lv
      (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, weight]; try omega⟩
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact tie1 .sV rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inr ⟨rfl, rfl, rfl⟩)
  · exact strictRule .sV .sA 4 (-4) [some (.sA, lv)] [some (.sV, lv), some (.sV, false)] false
      (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux, stepM, isReset]; exact hm0,
       by simp [phi1Aux, stepM, isReset]; try omega,
       by simp [phi1Aux, weight, stepM, isReset]; try omega⟩
  · exact buRule ts .sU .sG 1 0 1 [some (.sB, lv)] [] true lv
      (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux]; exact hm0, by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, weight]⟩
      (by simp)
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact strictRule .sU .sB 1 0 [some (.sC, lv)] [some (.sV, lv), some (.sa, false)] false
      (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, weight]; try omega⟩
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact strictRule .sU .sB 1 0 [some (.sD, lv)] [some (.sE, lv), some (.sa, lv)] lv
      (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, weight]; try omega⟩
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact tie1 .sV rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inr ⟨rfl, rfl, rfl⟩)
  · have hEV : ∀ ts', feedTerm (.sE, lv) (u ++ ts') =
        (let (em, fin) := feedTerm (.sE, false) ts'
         (some (.sU, lv) :: em, fin)) := fun ts' => by
      rw [hfeed_append]; simp only [u, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]
    match hts_eq : ts with
    | [] =>
      rw [hts_eq] at hL hR
      have hR0 : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sE, false)] ++ tail := by
        rw [hR, hEV []]; simp [feedTerm, List.append_assoc]
      have hL0 : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true)] ++ tail := by
        rw [hL]; simp [feedTerm, List.append_assoc]
      refine combine_lt hL0 hR0 rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨rfl, Or.inr ⟨by simp [countEFGH, isEFGH], ?_⟩⟩⟩
      intro idx pAE; left
      cases lv <;> cases pAE <;> simp [phi2Aux, isUV, bonus, isAE] <;> omega
    | false :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sa, false) ts').1 ++ [some (feedTerm (.sa, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sE, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨rfl, Or.inr ⟨by simp [countEFGH, isEFGH], ?_⟩⟩⟩
      intro idx pAE; left
      cases lv <;> cases pAE <;> simp [phi2Aux, isUV, bonus, isAE] <;> omega
    | [true] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega, Or.inl ?_⟩
      rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil]; try omega
    | true :: true :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sb, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sF, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega, Or.inl (by simp)⟩
    | [true, false] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega, Or.inl ?_⟩
      rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil]; try omega
    | true :: false :: true :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sB, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sG, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega, Or.inl (by simp)⟩
    | [true, false, false] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega, Or.inl ?_⟩
      rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil]; try omega
    | true :: false :: false :: true :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sD, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sH, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega, Or.inl (by simp)⟩
    | [true, false, false, false] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega, Or.inl ?_⟩
      rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil]; try omega
    | true :: false :: false :: false :: false :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sa, false) ts').1 ++ [some (feedTerm (.sa, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sE, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sU, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega, Or.inl (by simp)⟩
    | [true, false, false, false, true] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil], Or.inl ?_⟩⟩
      simp [hEV, feedTerm, nextSym, singleSym, isUV, countEFGH, isEFGH]
    | true :: false :: false :: false :: true :: true :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sF, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sU, false), some (.sb, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by simp, Or.inl (by simp [countEFGH, isEFGH])⟩⟩
    | [true, false, false, false, true, false] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil], Or.inl ?_⟩⟩
      simp [hEV, feedTerm, nextSym, singleSym, isUV, countEFGH, isEFGH]
    | true :: false :: false :: false :: true :: false :: true :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sG, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sU, false), some (.sB, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by simp, Or.inl (by simp [countEFGH, isEFGH])⟩⟩
    | [true, false, false, false, true, false, false] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil], Or.inl ?_⟩⟩
      simp [hEV, feedTerm, nextSym, singleSym, isUV, countEFGH, isEFGH]
    | true :: false :: false :: false :: true :: false :: false :: true :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sH, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sU, false), some (.sD, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by simp, Or.inl (by simp [countEFGH, isEFGH])⟩⟩
    | [true, false, false, false, true, false, false, false] =>
      rw [hts_eq] at hL hR
      refine combine_lt hL hR rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, stepM, isReset]; try exact le_rfl) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      right; refine ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, List.length_cons, List.length_nil]; try omega,
          Or.inr ⟨by rw [hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, countEFGH, isEFGH], ?_⟩⟩⟩
      intro idx pAE; left
      cases lv <;> cases pAE <;> rw [hEV] <;> simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append, phi2Aux, bonus, isAE] <;> omega
    | true :: false :: false :: false :: true :: false :: false :: false :: false :: ts' =>
      rw [hts_eq] at hL hR
      set tail' := (feedTerm (.sa, false) ts').1 ++ [some (feedTerm (.sa, false) ts').2] ++ tail
      have hL' : parse (s ++ [.inr (fromSym .sV)] ++ t) = pref ++ [some (.sE, lv), some (.sV, true), some (.sU, false)] ++ tail' := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      have hR' : parse (s ++ u.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sU, false), some (.sE, false)] ++ tail' := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
      refine combine_lt hL' hR' rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail' hm)
        (by simp [phi1Aux, stepM, isReset]) ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
      right; refine ⟨by simp [phi1Aux, weight, stepM, isReset]; omega,
        Or.inr ⟨by simp, Or.inr ⟨by simp [countEFGH, isEFGH], ?_⟩⟩⟩
      intro idx pAE; left
      cases lv <;> cases pAE <;> simp [phi2Aux, isUV, bonus, isAE] <;> omega
    | true :: false :: false :: false :: true :: false :: false :: false :: true :: ts' =>
      rw [hts_eq] at hL hR
      have hL_ev : parse (s ++ [.inr (fromSym .sV)] ++ t) =
          pref ++ ([some (.sE, lv), some (.sV, true), some (.sU, false)] ++
            ((feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2])) ++ tail := by
        rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append]
      have hR_ev : parse (s ++ u.map .inl ++ t) =
          pref ++ ([some (.sU, lv), some (.sU, false)] ++
            ((feedTerm (.sF, false) ts').1 ++ [some (feedTerm (.sF, false) ts').2])) ++ tail := by
        rw [hR, hEV]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append]
      have hmidL_p1 : phi1Aux m0 ([some (.sE, lv), some (.sV, true), some (.sU, false)] ++
            ((feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2])) =
          (m0 * 5 + (phi1Aux m0 ((feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2])).1,
           (phi1Aux m0 ((feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2])).2) := by
        rw [phi1Aux_append]; simp only [phi1Aux, weight, stepM, isReset, reduceCtorEq, ↓reduceIte]
        congr 1; ring
      have hmidR_p1 : phi1Aux m0 ([some (.sU, lv), some (.sU, false)] ++
            ((feedTerm (.sF, false) ts').1 ++ [some (feedTerm (.sF, false) ts').2])) =
          (m0 * 4 + (phi1Aux m0 ((feedTerm (.sF, false) ts').1 ++ [some (feedTerm (.sF, false) ts').2])).1,
           (phi1Aux m0 ((feedTerm (.sF, false) ts').1 ++ [some (feedTerm (.sF, false) ts').2])).2) := by
        rw [phi1Aux_append]; simp only [phi1Aux, weight, stepM, isReset, reduceCtorEq, ↓reduceIte]
        congr 1; ring
      have hc := ev_mode_sound false 0 ts' (m := m0) (dL := m0 * 5) (dR := m0 * 4)
        (lL := 3) (lR := 2) (eL := 1) (eR := 0) (idx := pref.length)
        (p2L := 8 * pref.length + 12) (p2R := 8 * pref.length + 5)
        hm0 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) rfl rfl (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      dsimp only [evPair] at hc
      refine combine_lt hL_ev hR_ev rfl rfl rfl
        (fun _ _ hm' => phi1Aux_mono_fst tail hm') ?_ ?_
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      · rw [show (phi1Aux 1 pref).2 = m0 from rfl, hmidL_p1, hmidR_p1]; exact le_of_eq hc.1
      · right; refine ⟨?_, ?_⟩
        · rw [show (phi1Aux 1 pref).2 = m0 from rfl, hmidL_p1, hmidR_p1]; exact hc.2.1
        · rcases hc.2.2 with hlen | ⟨hlen, hefgh | ⟨hefgh, hp2⟩⟩
          · left; simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          · right; refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega, Or.inl ?_⟩
            simp only [countEFGH_append, countEFGH, isEFGH, reduceCtorEq, ↓reduceIte] at hefgh ⊢; omega
          · right; refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega,
              Or.inr ⟨by simp only [countEFGH_append, countEFGH, isEFGH, reduceCtorEq, ↓reduceIte] at hefgh ⊢; omega, ?_⟩⟩
            intro idx pAE; left
            have hp2L_eq : phi2Aux idx pAE ([some (.sE, lv), some (.sV, true), some (.sU, false)] ++
                ((feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2])) =
              8 * idx + 12 + phi2Aux (idx + 3) false ((feedTerm (.sb, false) ts').1 ++ [some (feedTerm (.sb, false) ts').2]) := by
              rw [phi2Aux_append]; simp [phi2Aux, isUV, bonus, isAE, tokAE]; omega
            have hp2R_eq : phi2Aux idx pAE ([some (.sU, lv), some (.sU, false)] ++
                ((feedTerm (.sF, false) ts').1 ++ [some (feedTerm (.sF, false) ts').2])) ≤
              8 * idx + 5 + phi2Aux (idx + 2) false ((feedTerm (.sF, false) ts').1 ++ [some (feedTerm (.sF, false) ts').2]) := by
              rw [phi2Aux_append]; cases lv <;> cases pAE <;> simp [phi2Aux, isUV, bonus, isAE, tokAE] <;> omega
            have hc2 := ev_mode_sound false 0 ts' (m := m0) (dL := m0 * 5) (dR := m0 * 4)
              (lL := 3) (lR := 2) (eL := 1) (eR := 0) (idx := idx)
              (p2L := 8 * idx + 12) (p2R := 8 * idx + 5)
              hm0 (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) rfl rfl (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
            dsimp only [evPair] at hc2
            rcases hc2.2.2 with h2l | ⟨_, h2e | ⟨_, h2p⟩⟩
            · omega
            · omega
            · omega
  · exact strictRule .sU .sB 1 0 [some (.sF, lv)] [some (.sH, lv)] lv
      (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, weight]; try omega⟩
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)
  · have hGU : ∀ ts', feedTerm (.sG, lv) (v ++ ts') =
        (let (em, fin) := feedTerm (.sB, false) ts'
         (some (.sU, lv) :: em, fin)) := fun ts' => by
      rw [hfeed_append]; simp only [v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]
    cases ts with
    | nil =>
      have hR0 : parse (s ++ v.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sB, false)] ++ tail := by
        rw [hR, hGU []]; simp [feedTerm, List.append_assoc]
      have hL0 : parse (s ++ [.inr (fromSym .sU)] ++ t) = pref ++ [some (.sG, lv), some (.sU, true)] ++ tail := by
        rw [hL]; simp [feedTerm, List.append_assoc]
      refine combine_lt hL0 hR0 rfl rfl rfl
        (fun _ _ hm => phi1Aux_mono_fst tail hm)
        (by simp [phi1Aux, stepM, isReset]) (Or.inl ?_)
        (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail) (fun _ _ => rfl)
      simp [phi1Aux, weight, stepM, isReset]; omega
    | cons x xs =>
      cases x with
      | true =>
        set tail' := (feedTerm (.sb, false) xs).1 ++ [some (feedTerm (.sb, false) xs).2] ++ tail
        have hL' : parse (s ++ [.inr (fromSym .sU)] ++ t) = pref ++ [some (.sG, lv), some (.sU, true)] ++ tail' := by
          rw [hL]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
        have hR' : parse (s ++ v.map .inl ++ t) = pref ++ [some (.sU, lv), some (.sB, false)] ++ tail' := by
          rw [hR, hGU]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_assoc, List.cons_append, List.nil_append, tail']
        refine combine_lt hL' hR' rfl rfl rfl
          (fun _ _ hm => phi1Aux_mono_fst tail' hm)
          (by simp [phi1Aux, stepM, isReset]) (Or.inl ?_)
          (fun idx p₁ p₂ => phi2Aux_bonus_diff idx p₁ p₂ tail') (fun _ _ => rfl)
        simp [phi1Aux, weight, stepM, isReset]; omega
      | false =>
        exact buRule xs .sa .sD 1 1 1 [some (.sG, lv), some (.sU, true)] [some (.sU, lv)] false false
          (by simp only [buStates, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hGU]; simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append]) (by simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append]) (by simp only [feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.cons_append, List.nil_append])
          ⟨by simp [phi1Aux, stepM, isReset]; exact hm0,
           by simp [phi1Aux, stepM, isReset]; try omega,
           by simp [phi1Aux, weight, stepM, isReset]; try omega⟩
          (by simp)
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact strictRule .sU .sB 1 0 [some (.sH, lv)] [some (.sU, lv), some (.sa, false)] false
      (by simp only [strict7States, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]) (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) rfl rfl
      ⟨by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, stepM, isReset], by simp [phi1Aux, weight]; try omega⟩
  · exact tie1 .sU rfl rfl (by rw [hfeed_append]; simp only [u, v, a, b, feedTerm, nextSym, singleSym, isUV, reduceCtorEq, eq_self, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, not_true_eq_false, not_false_eq_true, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, List.append_nil, List.cons_append, List.nil_append]) (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Main theorem: Adian's rewriting system for `baaabaaa = aaba` terminates. -/
theorem main_wf : WellFounded (fun w' w => Step w w') := by
  refine Subrelation.wf (r := fun w' w => Meas w' < Meas w) ?_ (InvImage.wf Meas wellFounded_lt)
  intro w' w ⟨s, t, l, r, hrule, hw, hw'⟩
  subst hw hw'
  rcases hrule with h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact step12_lt (Or.inl h1)
  · exact step12_lt (Or.inr h2)
  · cases hend : (endState none s).2 with
    | none => exact step34_dead_lt (Or.inl ⟨rfl, rfl⟩) (Or.inl hend)
    | some st =>
      rcases st with ⟨p, lv⟩
      cases huv : isUV p with
      | true => exact step34_dead_lt (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨p, lv, hend, huv⟩)
      | false => exact step34_live_lt (Or.inl ⟨rfl, rfl⟩) huv hend
  · cases hend : (endState none s).2 with
    | none => exact step34_dead_lt (Or.inr ⟨rfl, rfl⟩) (Or.inl hend)
    | some st =>
      rcases st with ⟨p, lv⟩
      cases huv : isUV p with
      | true => exact step34_dead_lt (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨p, lv, hend, huv⟩)
      | false => exact step34_live_lt (Or.inr ⟨rfl, rfl⟩) huv hend

end Wp1mProof

/-- Adian's rewriting system for `baaabaaa = aaba` terminates. -/
theorem OMA.solution : type_of% @OMA.S_wp1m_baaabaaa_aaba.main :=
  Wp1mProof.main_wf
