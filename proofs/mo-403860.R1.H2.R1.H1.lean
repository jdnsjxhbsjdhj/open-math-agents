import OMAReductions.R_mo_403860_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_403860_R1_H2_R1_H1

namespace LocalBitstring

open Computability Turing

class BitstringEncoding (α : Type*) extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

namespace ComplexityTheory

def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩

end ComplexityTheory

end LocalBitstring

namespace PolyTimeLib

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)

private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)

private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ

private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)

private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt

private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)

private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))

private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst

private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]

lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]

lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]

lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega

lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega

private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))

private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt

private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse

private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]

theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, flip_bind_some]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  isPolyTime_comp (isPolyTime_pair hc (isPolyTime_pair ht he)) isPolyTime_select

private abbrev singletonTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]

theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private abbrev appendTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool

private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ

private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks

private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)

private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)

private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt

private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩

private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)

@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other

private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)

private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other

private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)

private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []

private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)

private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]

private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]

private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]

private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]

private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]

private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]

private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]

private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]

private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _

private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, flip_bind_some]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega

theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, flip_bind_some]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩

private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh⟩
  have hh' : IsPolyTime h := ⟨Mh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (isPolyTime_comp hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1

theorem isPolyTime_filter {α : Type} [BitstringEncoding α]
    {p : α → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun xs : List α => xs.filter p) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) :=
    isPolyTime_flatMap (isPolyTime_ite hp isPolyTime_singleton (isPolyTime_const []))
  have heq : (fun xs : List α => xs.flatMap (fun a => if p a then [a] else [])) = List.filter p := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      cases p a <;> simp
  exact heq ▸ h1

private lemma foldl_append_mapPair {α β : Type} (a : α) (xs : List β) (acc : List (α × β)) :
    xs.foldl (fun b g => b ++ [(a, g)]) acc = acc ++ xs.map (fun g => (a, g)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih => simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc,
      List.singleton_append]

theorem isPolyTime_distribRight {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
  let B : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)
  have hStep : IsPolyTime (fun q : (α × List (α × β)) × β => q.1.2 ++ [(q.1.1, q.2)]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : List (α × β))) hStep B ?_
  · have heq : (fun p : α × List β => p.2.foldl (fun b g => b ++ [(p.1, g)]) []) =
        (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
      funext ⟨a, xs⟩; rw [foldl_append_mapPair, List.nil_append]
    exact heq ▸ hFold
  · intro a done rem
    rw [foldl_append_mapPair, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hA_le : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum : ∀ sub : List β, (∀ g ∈ sub, (bitEncode g).length ≤ N) →
        (bitEncode (sub.map (fun g => (a, g)))).length ≤ sub.length * (6 * N + 3) := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_pair,
          List.length_append, length_delimit]
        have hmul : (g :: sub).length * (6 * N + 3) = sub.length * (6 * N + 3) + (6 * N + 3) := by
          rw [List.length_cons]; ring
        rw [hmul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done (fun g hg =>
      le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le)
    have hmul : done.length * (6 * N + 3) ≤ N * (6 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hbound hmul

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs

private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h

lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl

private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega

lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm

private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih

lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)

private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega

private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h

private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]

private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])

lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm

lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega

lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega

lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega

private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring

private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]

private lemma encodeNat_pos_decomp {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = List.replicate (padicValNat 2 n) false ++ encodeNat (n.divMaxPow 2) ∧
      ∃ tail, encodeNat (n.divMaxPow 2) = true :: tail := by
  let v := padicValNat 2 n
  let u := n.divMaxPow 2
  have hfac : 2 ^ v * u = n := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfac; exact hn hfac.symm
  have hodd : ¬ 2 ∣ u := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hn
  have hne : encodeNat u ≠ [] := encodeNat_ne_nil_of_pos hu0
  cases hEu : encodeNat u with
  | nil => exact absurd hEu hne
  | cons b tail =>
    have hb_val : b.toNat + 2 * ofBitsLE tail = u := by
      rw [← ofBitsLE, ← hEu, ofBitsLE_encodeNat]
    have hb_true : b = true := by
      cases b
      · exfalso; apply hodd; refine ⟨ofBitsLE tail, ?_⟩; simp at hb_val; omega
      · rfl
    subst hb_true
    have hulast : (true :: tail).getLast? = some true := by
      have h1 := (encodeNat_canonical u).resolve_left hne
      rwa [hEu] at h1
    refine ⟨?_, tail, rfl⟩
    apply encodeNat_eq_of_ofBitsLE
    · right
      rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hulast
    · rw [ofBitsLE_replicate_false_append, ofBitsLE, hb_val]
      exact hfac

private lemma encodeNat_divMaxPow2 (n : ℕ) :
    encodeNat (n.divMaxPow 2) = (encodeNat n).dropWhile (!·) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeNat_zero]
  · obtain ⟨hdec, tail, htail⟩ := encodeNat_pos_decomp hn
    rw [hdec, htail]
    induction (padicValNat 2 n) with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      dsimp only [List.dropWhile]
      exact ih

private lemma encodeNat_ones (m : ℕ) : encodeNat (2 ^ m - 1) = List.replicate m true := by
  apply encodeNat_eq_of_ofBitsLE
  · cases m with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, getLast?_cons_nonempty _ (by simp)]
        exact ih
  · induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, ofBitsLE, Bool.toNat_true, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys

private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)

private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec

private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]

private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)

private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega

theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)

private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, bitEncode_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, List.cons_append, List.nil_append,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl

theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := encodeNat n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0

private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]

private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega

private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)

theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    isPolyTime_comp (isPolyTime_pair hAcc2 hAddA) isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp

private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys

private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))

private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]

theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma foldl_add_eq_sum (xs : List ℕ) (acc : ℕ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 + q.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· + ·) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep B ?_
    intro a done rem
    rw [foldl_add_eq_sum, zero_add, bitEncode_nat_eq]
    let N := (bitEncode (a, done ++ rem)).length
    apply encodeNat_length_le_of_lt_two_pow
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum_le : ∀ sub : List ℕ, (∀ g ∈ sub, g < 2 ^ N) → sub.sum ≤ sub.length * 2 ^ N := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons g sub ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have helem : ∀ g ∈ done, g < 2 ^ N := by
      intro g hg
      have hg_len : (encodeNat g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le
      have hg_lt := ofBitsLE_lt_two_pow (encodeNat g)
      rw [ofBitsLE_encodeNat] at hg_lt
      exact lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hg_len)
    have h1 : done.sum ≤ done.length * 2 ^ N := hsum_le done helem
    have h2 : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
    have h3 : done.length * 2 ^ N < 2 ^ N * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide : 0 < 2))
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact lt_of_le_of_lt h1 h3
  have hPair : IsPolyTime (fun xs : List ℕ => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp hPair hFold
  have heq : (fun xs : List ℕ => xs.foldl (· + ·) 0) = List.sum := by
    funext xs; rw [foldl_add_eq_sum, zero_add]
  exact heq ▸ hComp

theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1


theorem tm2CompPoly {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L : List Bool := ea x
    let Y : List Bool := eb (f x)
    let Z : List Bool := ec (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

end PolyTimeLib

namespace PolyTimeRatLib

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators
open PolyTimeLib

theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout

theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout

theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).map g) :=
    isPolyTime_comp h2 (isPolyTime_map hg)
  have heq : (fun x => ((f x).map fun b => (x, b)).map g) =
      (fun x => (f x).map fun b => g (x, b)) := by
    funext x; simp
  exact heq ▸ h3

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := isPolyTime_pair isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    isPolyTime_comp h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).flatMap h) :=
    isPolyTime_comp h2 (isPolyTime_flatMap hh)
  have heq : (fun x => ((f x).map fun b => (x, b)).flatMap h) =
      (fun x => (f x).flatMap fun b => h (x, b)) := by
    funext x; simp [List.flatMap_map]
  exact heq ▸ h3

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1

theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    isPolyTime_comp
      (isPolyTime_pair isPolyTime_leNat
        (isPolyTime_comp (isPolyTime_pair isPolyTime_snd isPolyTime_fst) isPolyTime_leNat))
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1

lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega


private lemma foldl_indices_spec {α : Type*} (xs : List α) (k : ℕ) (acc : List ℕ) :
    xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (acc, k) =
      (acc ++ (List.range xs.length).map (k + ·), k + xs.length) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Function.comp_def, Nat.add_zero]
    refine Prod.ext ?_ (by omega)
    have hmap : List.map (fun x => k + 1 + x) (List.range xs.length) =
        List.map ((fun x => k + x) ∘ Nat.succ) (List.range xs.length) :=
      List.map_congr_left fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap]
    rfl

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith

theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have hAcc : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.1 ++ [q.1.2.2]) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hK : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.2 + 1) :=
    isPolyTime_comp
      (f := fun q : (Bool × (List ℕ × ℕ)) × α => (q.1.2.2, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hStep := isPolyTime_pair hAcc hK
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : List ℕ), (0 : ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hfold_eq : done.foldl (fun b _ => (b.1 ++ [b.2], b.2 + 1)) (([] : List ℕ), (0 : ℕ)) =
        done.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ)) := rfl
    rw [hfold_eq, foldl_indices_spec, List.nil_append, zero_add]
    have heq_map : (List.range done.length).map (0 + ·) = List.range done.length := by
      simp
    rw [heq_map]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrange := bitEncode_range_len done.length N hdone_len
    have hlen_k : (encodeNat done.length).length ≤ N := by
      have hlt : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
      exact encodeNat_length_le_of_lt_two_pow done.length N hlt
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    have hmul : done.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun xs : List α => (false, xs)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_id
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1))
        (([] : List ℕ), (0 : ℕ))).1) =
      (fun xs : List α => List.range xs.length) := by
    funext xs; rw [foldl_indices_spec]; simp
  exact heq ▸ hComp

private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']

private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst))
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp

end PolyTimeRatLib

namespace RawBridge

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition
open PolyTimeLib

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_listBool_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

lemma bitEncode_listBool_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, bitEncode_listBool_cons, ih]

lemma bitEncode_listBool_len (xs : List Bool) :
    (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [bitEncode_listBool_cons, List.length_cons, ih]; omega

private abbrev wrapTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch Option.isSome
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto fun _ => 0)))
          (.load (fun _ => none) (.goto fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch Option.isSome
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto fun _ => 1)))))
          (.load (fun _ => none) .halt))

private abbrev mkWrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : wrapTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma wrap_p0 (xs acc : List Bool) :
    (flip bind wrapTM.step)^[xs.length + 1] (some (mkWrapCfg (some 0) xs acc)) =
      some (mkWrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc) =
        some (mkWrapCfg (some 0) xs (b :: acc)) := by
      change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[xs.length + 1] (wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma wrap_p1 (zs acc : List Bool) :
    (flip bind wrapTM.step)^[zs.length + 1] (some (mkWrapCfg (some 1) acc zs)) =
      some (mkWrapCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, bitEncode_listBool_nil,
      List.nil_append]
    change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 1) acc (b :: zs)) =
        some (mkWrapCfg (some 1) (true :: b :: false :: acc) zs) := by
      change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[zs.length + 1] (wrapTM.step (mkWrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc), List.reverse_cons, bitEncode_listBool_append,
      List.append_assoc]
    rfl

theorem wrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool → List Bool) id) := by
  refine ⟨{
    tm := wrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime wrapTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode xs)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList wrapTM xs = mkWrapCfg (some 0) xs [] := by
    dsimp [initList, mkWrapCfg, wrapTM]
  have hhalt : mkWrapCfg none (bitEncode xs) [] = haltList wrapTM (bitEncode xs) := by
    dsimp [haltList, mkWrapCfg, wrapTM]
  have hp0 := wrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := wrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans wrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev unwrapTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool × Option Bool
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o1 => (o1, v.2))
        (.pop 0 (fun v o2 => (v.1, o2))
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.1.isSome)
              (.push 1 (fun v => v.2.getD false)
                (.load (fun _ => (none, none)) (.goto fun _ => 0)))
              (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => 1)))
          (.load (fun _ => (none, none)) .halt))

private abbrev mkUnwrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : unwrapTM.Cfg :=
  ⟨l, (none, none), fun i => if i = 0 then s0 else s1⟩

private lemma unwrap_p0 (xs acc : List Bool) :
    (flip bind unwrapTM.step)^[xs.length + 1] (some (mkUnwrapCfg (some 0) (bitEncode xs) acc)) =
      some (mkUnwrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, bitEncode_listBool_nil]
    change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc) =
        some (mkUnwrapCfg (some 0) (bitEncode xs) (b :: acc)) := by
      rw [bitEncode_listBool_cons]
      change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[xs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma unwrap_p1 (zs acc : List Bool) :
    (flip bind unwrapTM.step)^[zs.length + 1] (some (mkUnwrapCfg (some 1) acc zs)) =
      some (mkUnwrapCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs)) =
        some (mkUnwrapCfg (some 1) (b :: acc) zs) := by
      change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[zs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

theorem unwrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (id : List Bool → List Bool) id) := by
  refine ⟨{
    tm := unwrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime unwrapTM (List.map (Equiv.refl Bool).invFun (bitEncode xs))
    (some (List.map (Equiv.refl Bool).invFun xs))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode xs).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unwrapTM (bitEncode xs) = mkUnwrapCfg (some 0) (bitEncode xs) [] := by
    dsimp [initList, mkUnwrapCfg, unwrapTM]
  have hhalt : mkUnwrapCfg none xs [] = haltList unwrapTM xs := by
    dsimp [haltList, mkUnwrapCfg, unwrapTM]
  have hp0 := unwrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := unwrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans unwrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen := bitEncode_listBool_len xs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem isPolyTime_of_raw {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) : IsPolyTime f := by
  have h1 := tm2CompPoly unwrapTM_poly hf
  have h2 := tm2CompPoly h1 wrapTM_poly
  exact h2

theorem raw_of_isPolyTime {f : List Bool → List Bool}
    (hf : IsPolyTime f) : Nonempty (TM2ComputableInPolyTime id id f) := by
  have h1 := tm2CompPoly wrapTM_poly hf
  have h2 := tm2CompPoly h1 unwrapTM_poly
  exact h2

end RawBridge


namespace PrepAlgo

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing PolyTimeLib PolyTimeRatLib RawBridge

/-! Convenience combinators -/

private lemma pt_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_fst

private lemma pt_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_snd

private lemma pt_not {α : Type} [BitstringEncoding α] {a : α → Bool}
    (ha : IsPolyTime a) : IsPolyTime (fun x => !(a x)) :=
  isPolyTime_comp (β := Bool) ha isPolyTime_not

private lemma pt_and {α : Type} [BitstringEncoding α] {a b : α → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x && b x) :=
  isPolyTime_comp (β := Bool × Bool) (isPolyTime_pair ha hb) isPolyTime_and

private lemma pt_or {α : Type} [BitstringEncoding α] {a b : α → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x || b x) :=
  isPolyTime_comp (β := Bool × Bool) (isPolyTime_pair ha hb) isPolyTime_or

private lemma pt_addNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x + b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_addNat

private lemma pt_mulNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x * b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_mulNat

private lemma pt_leNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x ≤ b x)) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_leNat

private lemma pt_ltNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x + 1 ≤ b x)) :=
  pt_leNat (pt_addNat ha (isPolyTime_const (1 : ℕ))) hb

private lemma pt_eqNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x = b x)) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_eqNat

private lemma pt_getD {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (d : β)
    {f : α → List β} {i : α → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) :
    IsPolyTime (fun x => (f x)[i x]?.getD d) :=
  isPolyTime_comp (β := List β × ℕ) (isPolyTime_pair hf hi) (isPolyTime_listGetD d)

private lemma pt_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a b : α → List β} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x ++ b x) :=
  isPolyTime_comp (β := List β × List β) (isPolyTime_pair ha hb) isPolyTime_append

private lemma pt_singleton {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α → β} (ha : IsPolyTime a) : IsPolyTime (fun x => [a x]) :=
  isPolyTime_comp (β := β) ha isPolyTime_singleton

private lemma pt_listLength {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α → List β} (ha : IsPolyTime a) : IsPolyTime (fun x => (a x).length) :=
  isPolyTime_comp (β := List β) ha isPolyTime_listLength

private lemma pt_listIndices {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α → List β} (ha : IsPolyTime a) : IsPolyTime (fun x => List.range (a x).length) :=
  isPolyTime_comp (β := List β) ha isPolyTime_listIndices

private lemma isPolyTime_filterCtx {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (f x).filter fun b => p (x, b)) := by
  have h1 : IsPolyTime (fun x => (f x).flatMap fun b => if p (x, b) then [b] else []) :=
    isPolyTime_flatMapCtx hf (isPolyTime_ite hp (pt_singleton isPolyTime_snd) (isPolyTime_const []))
  have heq : (fun x => (f x).flatMap fun b => if p (x, b) then [b] else []) =
      (fun x => (f x).filter fun b => p (x, b)) := by
    funext x
    induction (f x) with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.filter_cons, ih]
      cases p (x, a) <;> simp
  exact heq ▸ h1

/-! Bitstring length bound helpers -/

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p : α × β) :
    (bitEncode p.1).length ≤ (bitEncode p).length := by
  rcases p with ⟨a, b⟩
  simp only [bitEncode_pair_len]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p : α × β) :
    (bitEncode p.2).length ≤ (bitEncode p).length := by
  rcases p with ⟨a, b⟩
  simp only [bitEncode_pair_len]; omega

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

/-! Component 1: Input parsing -/

def outSeven : List Bool :=
  [false,
   true, true, true, true, false,
   true, true, true, true, false,
   true, true, true, true,
   true, true, false, true,
   true, true, true, false,
   true, false, false, true]

abbrev ParseSt := (ℕ × List Bool) × (List Bool × List Bool)

def parseStep (st : ParseSt) (b : Bool) : ParseSt :=
  let ph := st.1.1
  let ll := st.1.2
  let rl := st.2.1
  let fl := st.2.2
  let ph' :=
    if decide (ph = 0) then (if b then 0 else 1)
    else if decide (ph = 1) then (if b then 1 else 2)
    else 2
  let ll' := if decide (ph = 0) && b then ll ++ [true] else ll
  let rl' := if decide (ph = 1) && b then rl ++ [true] else rl
  let fl' := if !decide (ph = 0) && !decide (ph = 1) then fl ++ [b] else fl
  ((ph', ll'), (rl', fl'))

def parseInput (inp : List Bool) : (List Bool × List Bool) × List Bool :=
  let st := inp.foldl parseStep ((0, []), ([], []))
  ((st.1.2, st.2.1), st.2.2)

private lemma parseStep_inv (st : ParseSt) (b : Bool) (hph : st.1.1 ≤ 2) :
    (parseStep st b).1.1 ≤ 2 ∧
    (parseStep st b).1.2.length + (parseStep st b).2.1.length + (parseStep st b).2.2.length ≤
      st.1.2.length + st.2.1.length + st.2.2.length + 1 := by
  rcases st with ⟨⟨ph, ll⟩, ⟨rl, fl⟩⟩
  dsimp only [parseStep]
  by_cases h0 : ph = 0
  · subst h0; cases b <;> first | (simp; done) | (simp; omega)
  · by_cases h1 : ph = 1
    · subst h1; cases b <;> first | (simp; done) | (simp; omega)
    · cases b <;> first | (simp [h0, h1]; done) | (simp [h0, h1]; omega)

private lemma foldl_parseStep_inv (bs : List Bool) (st : ParseSt) (hph : st.1.1 ≤ 2) :
    (bs.foldl parseStep st).1.1 ≤ 2 ∧
    (bs.foldl parseStep st).1.2.length + (bs.foldl parseStep st).2.1.length +
      (bs.foldl parseStep st).2.2.length ≤
      st.1.2.length + st.2.1.length + st.2.2.length + bs.length := by
  induction bs generalizing st with
  | nil => simp [hph]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := parseStep_inv st b hph
    have h2 := ih (parseStep st b) h1.1
    exact ⟨h2.1, by omega⟩

theorem isPolyTime_parseInput : IsPolyTime parseInput := by
  let Q := (Bool × ParseSt) × Bool
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hSt := pt_snd (pt_fst hQ)
  have hPh := pt_fst (pt_fst hSt)
  have hLl := pt_snd (pt_fst hSt)
  have hRl := pt_fst (pt_snd hSt)
  have hFl := pt_snd (pt_snd hSt)
  have hB := pt_snd hQ
  have hEq0 := pt_eqNat hPh (isPolyTime_const (0 : ℕ))
  have hEq1 := pt_eqNat hPh (isPolyTime_const (1 : ℕ))
  have hPh' : IsPolyTime (fun q : Q =>
      if decide (q.1.2.1.1 = 0) then (if q.2 then 0 else 1)
      else if decide (q.1.2.1.1 = 1) then (if q.2 then 1 else 2) else 2) :=
    isPolyTime_ite hEq0
      (isPolyTime_ite hB (isPolyTime_const (0 : ℕ)) (isPolyTime_const (1 : ℕ)))
      (isPolyTime_ite hEq1
        (isPolyTime_ite hB (isPolyTime_const (1 : ℕ)) (isPolyTime_const (2 : ℕ)))
        (isPolyTime_const (2 : ℕ)))
  have hLl' := isPolyTime_ite (pt_and hEq0 hB)
    (pt_append hLl (isPolyTime_const [true])) hLl
  have hRl' := isPolyTime_ite (pt_and hEq1 hB)
    (pt_append hRl (isPolyTime_const [true])) hRl
  have hFl' := isPolyTime_ite (pt_and (pt_not hEq0) (pt_not hEq1))
    (pt_append hFl (pt_singleton hB)) hFl
  have hStep : IsPolyTime (fun q : Q => parseStep q.1.2 q.2) :=
    isPolyTime_pair (isPolyTime_pair hPh' hLl') (isPolyTime_pair hRl' hFl')
  let B : Polynomial ℕ := Polynomial.C 20 * Polynomial.X + Polynomial.C 40
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st b => parseStep st b) (((0 : ℕ), ([] : List Bool)), (([] : List Bool), ([] : List Bool)))) := by
    refine isPolyTime_foldlCtx
      (isPolyTime_const (((0 : ℕ), ([] : List Bool)), (([] : List Bool), ([] : List Bool))))
      hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hinv := foldl_parseStep_inv done (((0 : ℕ), []), ([], [])) (by decide)
    have hdone : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le (a, done ++ rem)
      dsimp only [N] at *; omega
    set res := done.foldl parseStep (((0 : ℕ), []), ([], []))
    change (bitEncode res).length ≤ B.eval N
    have hph_len : (encodeNat res.1.1).length ≤ 2 :=
      encodeNat_length_le_of_lt_two_pow _ 2 (by omega)
    rcases res with ⟨⟨ph, ll⟩, ⟨rl, fl⟩⟩
    simp only [List.length_nil, add_zero, zero_add] at hinv
    simp only [bitEncode_pair_len, bitEncode_nat_eq, bitEncode_listBool_len,
      B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only at hph_len hinv
    omega
  have hId : IsPolyTime (fun inp : List Bool => inp) := isPolyTime_id
  have hRun : IsPolyTime (fun inp : List Bool =>
      inp.foldl parseStep (((0 : ℕ), ([] : List Bool)), (([] : List Bool), ([] : List Bool)))) :=
    isPolyTime_comp (β := Bool × List Bool) (isPolyTime_pair (isPolyTime_const false) hId) hFold
  exact isPolyTime_pair (isPolyTime_pair (pt_snd (pt_fst hRun)) (pt_fst (pt_snd hRun)))
    (pt_snd (pt_snd hRun))

/-! Component 2: Matrix indexing and Warshall transitive closure -/

def matGet (n : ℕ) (flat : List Bool) (i j : ℕ) : Bool :=
  flat[i * n + j]?.getD false

private lemma pt_matGet {α : Type} [BitstringEncoding α]
    {fn : α → ℕ} {ff : α → List Bool} {fi fj : α → ℕ}
    (hn : IsPolyTime fn) (hf : IsPolyTime ff) (hi : IsPolyTime fi) (hj : IsPolyTime fj) :
    IsPolyTime (fun x => matGet (fn x) (ff x) (fi x) (fj x)) :=
  pt_getD false hf (pt_addNat (pt_mulNat hi hn) hj)

abbrev GraphCtx := (ℕ × List ℕ) × List Bool

def warshallInit (g : GraphCtx) : List Bool :=
  let n := g.1.1
  let rng := g.1.2
  let flatA := g.2
  rng.flatMap fun i => rng.map fun j => !decide (i = j) && matGet n flatA i j

def warshallStep (nr : ℕ × List ℕ) (R : List Bool) (k : ℕ) : List Bool :=
  let n := nr.1
  let rng := nr.2
  rng.flatMap fun i => rng.map fun j =>
    matGet n R i j || (matGet n R i k && matGet n R k j)

lemma flatMap_map_length {α β γ : Type*} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map fun y => f x y).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

lemma warshallInit_length (g : GraphCtx) : (warshallInit g).length = g.1.2.length * g.1.2.length :=
  flatMap_map_length _ _ _

lemma warshallStep_length (nr : ℕ × List ℕ) (R : List Bool) (k : ℕ) :
    (warshallStep nr R k).length = nr.2.length * nr.2.length :=
  flatMap_map_length _ _ _

private lemma foldl_warshallStep_length (nr : ℕ × List ℕ) (xs : List ℕ) (R : List Bool)
    (hlen : R.length = nr.2.length * nr.2.length) :
    (xs.foldl (warshallStep nr) R).length = nr.2.length * nr.2.length := by
  induction xs generalizing R with
  | nil => exact hlen
  | cons k xs ih =>
    simp only [List.foldl_cons]
    exact ih (warshallStep nr R k) (warshallStep_length nr R k)

def warshall (g : GraphCtx) : List Bool :=
  g.1.2.foldl (warshallStep g.1) (warshallInit g)

def hasCycle (g : GraphCtx) : Bool :=
  let Rn := warshall g
  g.1.2.foldl (fun acc i => acc || matGet g.1.1 Rn i i) false

theorem isPolyTime_warshall : IsPolyTime warshall := by
  have hGId : IsPolyTime (fun g : GraphCtx => g) := isPolyTime_id
  have hInit : IsPolyTime warshallInit := by
    have hGIId : IsPolyTime (fun q : GraphCtx × ℕ => q) := isPolyTime_id
    have hQ : IsPolyTime (fun q : (GraphCtx × ℕ) × ℕ => q) := isPolyTime_id
    have hG := pt_fst (pt_fst hQ)
    have hI := pt_snd (pt_fst hQ)
    have hJ := pt_snd hQ
    have hInner := pt_and (pt_not (pt_eqNat hI hJ)) (pt_matGet (pt_fst (pt_fst hG)) (pt_snd hG) hI hJ)
    have hMid := isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hGIId))) hInner
    exact isPolyTime_flatMapCtx (pt_snd (pt_fst hGId)) hMid
  have hStep : IsPolyTime (fun q : (GraphCtx × List Bool) × ℕ => warshallStep q.1.1.1 q.1.2 q.2) := by
    have hB0 : IsPolyTime (fun q : (GraphCtx × List Bool) × ℕ => q) := isPolyTime_id
    have hB1 : IsPolyTime (fun q : ((GraphCtx × List Bool) × ℕ) × ℕ => q) := isPolyTime_id
    have hQ : IsPolyTime (fun q : (((GraphCtx × List Bool) × ℕ) × ℕ) × ℕ => q) := isPolyTime_id
    have hBase := pt_fst (pt_fst hQ)
    have hN := pt_fst (pt_fst (pt_fst (pt_fst hBase)))
    have hR := pt_snd (pt_fst hBase)
    have hK := pt_snd hBase
    have hI := pt_snd (pt_fst hQ)
    have hJ := pt_snd hQ
    have hInner := pt_or (pt_matGet hN hR hI hJ) (pt_and (pt_matGet hN hR hI hK) (pt_matGet hN hR hK hJ))
    have hMid := isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst (pt_fst (pt_fst hB1))))) hInner
    exact isPolyTime_flatMapCtx (pt_snd (pt_fst (pt_fst (pt_fst hB0)))) hMid
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X * Polynomial.X
  have hFold : IsPolyTime (fun p : GraphCtx × List ℕ =>
      p.2.foldl (warshallStep p.1.1) (warshallInit p.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro g done rem
    let N := (bitEncode (g, done ++ rem)).length
    have hlen := foldl_warshallStep_length g.1 done (warshallInit g) (warshallInit_length g)
    have hrng : g.1.2.length ≤ N := by
      have s0 := list_length_le_bitEncode_length g.1.2
      have s1 := bitEncode_snd_le g.1
      have s2 := bitEncode_fst_le g
      have s3 := bitEncode_fst_le (g, done ++ rem)
      dsimp only [N] at *; omega
    change (bitEncode (done.foldl (warshallStep g.1) (warshallInit g))).length ≤ B.eval N
    rw [bitEncode_listBool_len, hlen]
    have hsq : g.1.2.length * g.1.2.length ≤ N * N := Nat.mul_le_mul hrng hrng
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  exact isPolyTime_comp (β := GraphCtx × List ℕ) (isPolyTime_pair hGId (pt_snd (pt_fst hGId))) hFold

theorem isPolyTime_hasCycle : IsPolyTime hasCycle := by
  let A := GraphCtx × List Bool
  let Q := (A × Bool) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hA := pt_fst (pt_fst hQ)
  have hN := pt_fst (pt_fst (pt_fst hA))
  have hRn := pt_snd hA
  have hAcc := pt_snd (pt_fst hQ)
  have hI := pt_snd hQ
  have hStep : IsPolyTime (fun q : Q => q.1.2 || matGet q.1.1.1.1.1 q.1.1.2 q.2 q.2) :=
    pt_or hAcc (pt_matGet hN hRn hI hI)
  let B : Polynomial ℕ := Polynomial.C 1
  have hFold : IsPolyTime (fun p : A × List ℕ =>
      p.2.foldl (fun acc i => acc || matGet p.1.1.1.1 p.1.2 i i) false) := by
    refine isPolyTime_foldlCtx (isPolyTime_const false) hStep B ?_
    intro a done rem
    simp [bitEncode_bool_len, B]
  have hGId : IsPolyTime (fun g : GraphCtx => g) := isPolyTime_id
  have hPrep : IsPolyTime (fun g : GraphCtx => ((g, warshall g), g.1.2)) :=
    isPolyTime_pair (isPolyTime_pair hGId isPolyTime_warshall) (pt_snd (pt_fst hGId))
  exact isPolyTime_comp (β := A × List ℕ) hPrep hFold

/-! Component 3: SCC pruning -/

def keepList (g : GraphCtx) : List ℕ :=
  let Rn := warshall g
  g.1.2.filter fun i => matGet g.1.1 Rn i i

def pruneFlat (g : GraphCtx) : List Bool :=
  let Rn := warshall g
  let keep := keepList g
  keep.flatMap fun u => keep.map fun v =>
    decide (u = v) || (matGet g.1.1 g.2 u v && matGet g.1.1 Rn v u)

theorem isPolyTime_keepList : IsPolyTime keepList := by
  have hGId : IsPolyTime (fun g : GraphCtx => g) := isPolyTime_id
  have hPrep : IsPolyTime (fun g : GraphCtx => (g, warshall g)) :=
    isPolyTime_pair hGId isPolyTime_warshall
  have hA : IsPolyTime (fun a : GraphCtx × List Bool => a) := isPolyTime_id
  have hQ : IsPolyTime (fun q : (GraphCtx × List Bool) × ℕ => q) := isPolyTime_id
  have hFilt : IsPolyTime (fun a : GraphCtx × List Bool =>
      a.1.1.2.filter fun i => matGet a.1.1.1 a.2 i i) :=
    isPolyTime_filterCtx (pt_snd (pt_fst (pt_fst hA)))
      (pt_matGet (pt_fst (pt_fst (pt_fst (pt_fst hQ)))) (pt_snd (pt_fst hQ)) (pt_snd hQ) (pt_snd hQ))
  exact isPolyTime_comp (β := GraphCtx × List Bool) hPrep hFilt

theorem isPolyTime_pruneFlat : IsPolyTime pruneFlat := by
  have hGId : IsPolyTime (fun g : GraphCtx => g) := isPolyTime_id
  let A := (GraphCtx × List Bool) × List ℕ
  have hPrep : IsPolyTime (fun g : GraphCtx => ((g, warshall g), keepList g)) :=
    isPolyTime_pair (isPolyTime_pair hGId isPolyTime_warshall) isPolyTime_keepList
  have hA : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hAU : IsPolyTime (fun q : A × ℕ => q) := isPolyTime_id
  have hQ : IsPolyTime (fun q : (A × ℕ) × ℕ => q) := isPolyTime_id
  have hBase := pt_fst (pt_fst hQ)
  have hG := pt_fst (pt_fst hBase)
  have hN := pt_fst (pt_fst hG)
  have hFlat := pt_snd hG
  have hRn := pt_snd (pt_fst hBase)
  have hU := pt_snd (pt_fst hQ)
  have hV := pt_snd hQ
  have hInner := pt_or (pt_eqNat hU hV)
    (pt_and (pt_matGet hN hFlat hU hV) (pt_matGet hN hRn hV hU))
  have hMid := isPolyTime_mapCtx (pt_snd (pt_fst hAU)) hInner
  have hOut := isPolyTime_flatMapCtx (pt_snd hA) hMid
  exact isPolyTime_comp (β := A) hPrep hOut

/-! Component 4: Diagonal minor cycle test and unit-minor search -/

def minorHasCycle (p : GraphCtx × ℕ) : Bool :=
  let m := p.1.1.1
  let rngM := p.1.1.2
  let flatA' := p.1.2
  let k := p.2
  let idx := rngM.filter fun i => !decide (i = k)
  let flatM := idx.flatMap fun i => idx.map fun j => matGet m flatA' i j
  hasCycle ((idx.length, List.range idx.length), flatM)

theorem isPolyTime_minorHasCycle : IsPolyTime minorHasCycle := by
  let P := GraphCtx × ℕ
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hPI : IsPolyTime (fun q : P × ℕ => q) := isPolyTime_id
  have hIdx : IsPolyTime (fun p : P => p.1.1.2.filter fun i => !decide (i = p.2)) :=
    isPolyTime_filterCtx (pt_snd (pt_fst (pt_fst hP)))
      (pt_not (pt_eqNat (pt_snd hPI) (pt_snd (pt_fst hPI))))
  let A := P × List ℕ
  have hPrep : IsPolyTime (fun p : P => (p, p.1.1.2.filter fun i => !decide (i = p.2))) :=
    isPolyTime_pair hP hIdx
  have hA : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hAU : IsPolyTime (fun q : A × ℕ => q) := isPolyTime_id
  have hQ : IsPolyTime (fun q : (A × ℕ) × ℕ => q) := isPolyTime_id
  have hG := pt_fst (pt_fst (pt_fst (pt_fst hQ)))
  have hInner := pt_matGet (pt_fst (pt_fst hG)) (pt_snd hG) (pt_snd (pt_fst hQ)) (pt_snd hQ)
  have hMid := isPolyTime_mapCtx (pt_snd (pt_fst hAU)) hInner
  have hFlatM := isPolyTime_flatMapCtx (pt_snd hA) hMid
  have hGraph : IsPolyTime (fun a : A => ((a.2.length, List.range a.2.length),
      a.2.flatMap fun i => a.2.map fun j => matGet a.1.1.1.1 a.1.1.2 i j)) :=
    isPolyTime_pair (isPolyTime_pair (pt_listLength (pt_snd hA)) (pt_listIndices (pt_snd hA))) hFlatM
  exact isPolyTime_comp (β := A) hPrep (isPolyTime_comp (β := GraphCtx) hGraph isPolyTime_hasCycle)

def findUnitMinorStep (g : GraphCtx) (acc k : ℕ) : ℕ :=
  if decide (acc = g.1.1) then
    if decide (k + 1 ≤ g.1.1) && !minorHasCycle (g, k) then k else acc
  else acc

def findUnitMinor (g : GraphCtx) : ℕ :=
  g.1.2.foldl (findUnitMinorStep g) g.1.1

private lemma foldl_findUnitMinorStep_le (g : GraphCtx) (xs : List ℕ) (acc : ℕ)
    (hacc : acc ≤ g.1.1) :
    xs.foldl (findUnitMinorStep g) acc ≤ g.1.1 := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons k xs ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold findUnitMinorStep
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    · exact hacc
    · exact hacc

theorem isPolyTime_findUnitMinor : IsPolyTime findUnitMinor := by
  let Q := (GraphCtx × ℕ) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hG := pt_fst (pt_fst hQ)
  have hM := pt_fst (pt_fst hG)
  have hAcc := pt_snd (pt_fst hQ)
  have hK := pt_snd hQ
  have hCyc := isPolyTime_comp (β := GraphCtx × ℕ) (isPolyTime_pair hG hK) isPolyTime_minorHasCycle
  have hStep : IsPolyTime (fun q : Q => findUnitMinorStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite (pt_eqNat hAcc hM)
      (isPolyTime_ite (pt_and (pt_ltNat hK hM) (pt_not hCyc)) hK hAcc)
      hAcc
  let B : Polynomial ℕ := Polynomial.X
  have hFold : IsPolyTime (fun p : GraphCtx × List ℕ =>
      p.2.foldl (findUnitMinorStep p.1) p.1.1.1) := by
    refine isPolyTime_foldlCtx (pt_fst (pt_fst isPolyTime_id)) hStep B ?_
    intro g done rem
    change (bitEncode (done.foldl (findUnitMinorStep g) g.1.1)).length ≤
      B.eval (bitEncode (g, done ++ rem)).length
    have hle := foldl_findUnitMinorStep_le g done g.1.1 (le_refl _)
    have h1 : (encodeNat (done.foldl (findUnitMinorStep g) g.1.1)).length ≤ (encodeNat g.1.1).length :=
      encodeNat_length_mono hle
    have h2 := bitEncode_fst_le g.1
    have h3 := bitEncode_fst_le g
    have h4 := bitEncode_fst_le (g, done ++ rem)
    simp only [B, Polynomial.eval_X, bitEncode_nat_eq] at *
    omega
  have hGId : IsPolyTime (fun g : GraphCtx => g) := isPolyTime_id
  exact isPolyTime_comp (β := GraphCtx × List ℕ) (isPolyTime_pair hGId (pt_snd (pt_fst hGId))) hFold

/-! Component 5: Diagonal-edge duplication gadget -/

def dupFlat (p : (GraphCtx × List ℕ) × ℕ) : List Bool :=
  let m := p.1.1.1.1
  let flatA' := p.1.1.2
  let rngP1 := p.1.2
  let k0 := p.2
  rngP1.flatMap fun i => rngP1.map fun j =>
    if decide (i + 1 ≤ m) && decide (j + 1 ≤ m) then matGet m flatA' i j
    else (decide (i = m) && decide (j = m)) ||
         (decide (i = m) && decide (j = k0)) ||
         (decide (i = k0) && decide (j = m))

theorem isPolyTime_dupFlat : IsPolyTime dupFlat := by
  let P := (GraphCtx × List ℕ) × ℕ
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hPI : IsPolyTime (fun q : P × ℕ => q) := isPolyTime_id
  have hQ : IsPolyTime (fun q : (P × ℕ) × ℕ => q) := isPolyTime_id
  have hBase := pt_fst (pt_fst hQ)
  have hG := pt_fst (pt_fst hBase)
  have hM := pt_fst (pt_fst hG)
  have hFlat := pt_snd hG
  have hK0 := pt_snd hBase
  have hI := pt_snd (pt_fst hQ)
  have hJ := pt_snd hQ
  have hInner :=
    isPolyTime_ite (pt_and (pt_ltNat hI hM) (pt_ltNat hJ hM))
      (pt_matGet hM hFlat hI hJ)
      (pt_or (pt_or (pt_and (pt_eqNat hI hM) (pt_eqNat hJ hM))
                    (pt_and (pt_eqNat hI hM) (pt_eqNat hJ hK0)))
             (pt_and (pt_eqNat hI hK0) (pt_eqNat hJ hM)))
  have hMid := isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hPI))) hInner
  exact isPolyTime_flatMapCtx (pt_snd (pt_fst hP)) hMid

/-! Component 6: Complete `prep` function and polytime theorem -/

def prepBody (p : (List Bool × List Bool) × List Bool) : List Bool :=
  let lList := p.1.1
  let flatA := p.2
  let n := lList.length
  let rng := List.range lList.length
  let g : GraphCtx := ((n, rng), flatA)
  let keep := keepList g
  let flatA' := pruneFlat g
  let mList := keep.map fun _ => true
  let m := mList.length
  let rngM := List.range mList.length
  let g' : GraphCtx := ((m, rngM), flatA')
  let k0 := findUnitMinor g'
  let m1List := mList ++ [true]
  let rngP1 := List.range m1List.length
  if !decide (k0 = m) then
    [false] ++ m1List ++ [false] ++ m1List ++ [false] ++ dupFlat ((g', rngP1), k0)
  else if decide (m = 3) then
    outSeven
  else
    [true] ++ mList ++ [false] ++ mList ++ [false] ++ flatA'

def prep (inp : List Bool) : List Bool :=
  prepBody (parseInput inp)

theorem isPolyTime_prep : IsPolyTime prep := by
  let P := (List Bool × List Bool) × List Bool
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hLList := pt_fst (pt_fst hP)
  have hFlatA := pt_snd hP
  have hN := pt_listLength hLList
  have hRng := pt_listIndices hLList
  have hG : IsPolyTime (fun p : P => ((p.1.1.length, List.range p.1.1.length), p.2)) :=
    isPolyTime_pair (isPolyTime_pair hN hRng) hFlatA
  have hKeep := isPolyTime_comp hG isPolyTime_keepList
  have hFlatA' := isPolyTime_comp hG isPolyTime_pruneFlat
  have hMList : IsPolyTime (fun p : P => (keepList ((p.1.1.length, List.range p.1.1.length), p.2)).map fun _ => true) :=
    isPolyTime_comp hKeep (isPolyTime_map (isPolyTime_const true))
  have hM := pt_listLength hMList
  have hRngM := pt_listIndices hMList
  have hG' : IsPolyTime (fun p : P =>
      (((((keepList ((p.1.1.length, List.range p.1.1.length), p.2)).map fun _ => true).length),
        List.range ((keepList ((p.1.1.length, List.range p.1.1.length), p.2)).map fun _ => true).length),
       pruneFlat ((p.1.1.length, List.range p.1.1.length), p.2))) :=
    isPolyTime_pair (isPolyTime_pair hM hRngM) hFlatA'
  have hK0 := isPolyTime_comp hG' isPolyTime_findUnitMinor
  have hM1List := pt_append hMList (isPolyTime_const [true])
  have hRngP1 := pt_listIndices hM1List
  have hDupFlat := isPolyTime_comp (β := (GraphCtx × List ℕ) × ℕ)
    (isPolyTime_pair (isPolyTime_pair hG' hRngP1) hK0) isPolyTime_dupFlat
  have hOutDup :=
    pt_append
      (pt_append
        (pt_append
          (pt_append
            (pt_append (isPolyTime_const [false]) hM1List)
            (isPolyTime_const [false]))
          hM1List)
        (isPolyTime_const [false]))
      hDupFlat
  have hOutPass :=
    pt_append
      (pt_append
        (pt_append
          (pt_append
            (pt_append (isPolyTime_const [true]) hMList)
            (isPolyTime_const [false]))
          hMList)
        (isPolyTime_const [false]))
      hFlatA'
  have hBody : IsPolyTime prepBody :=
    isPolyTime_ite (pt_not (pt_eqNat hK0 hM)) hOutDup
      (isPolyTime_ite (pt_eqNat hM (isPolyTime_const (3 : ℕ))) (isPolyTime_const outSeven) hOutPass)
  exact isPolyTime_comp (β := P) isPolyTime_parseInput hBody

theorem tm2_prep : Nonempty (TM2ComputableInPolyTime id id prep) :=
  raw_of_isPolyTime isPolyTime_prep

end PrepAlgo

namespace PrepMath

open OMA.S_mo_403860 PrepAlgo

/-! Section 1: Encoding, Parsing, Matrix Flattening, and Base Cases -/

def flatOf {l r : ℕ} (A : Fin l → Fin r → Bool) : List Bool :=
  (List.ofFn fun i : Fin l => List.ofFn (A i)).flatten

lemma encode_eq {l r : ℕ} (A : Fin l → Fin r → Bool) :
    encode A = List.replicate l true ++ [false] ++ List.replicate r true ++ [false] ++ flatOf A := rfl

private lemma foldl_parseStep_rep_true_p0 (k : ℕ) (ll rl fl : List Bool) :
    (List.replicate k true).foldl parseStep ((0, ll), (rl, fl)) =
      ((0, ll ++ List.replicate k true), (rl, fl)) := by
  induction k generalizing ll with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep : parseStep ((0, ll), (rl, fl)) true = ((0, ll ++ [true]), (rl, fl)) := rfl
    rw [hstep, ih]
    simp [List.append_assoc]

private lemma foldl_parseStep_rep_true_p1 (k : ℕ) (ll rl fl : List Bool) :
    (List.replicate k true).foldl parseStep ((1, ll), (rl, fl)) =
      ((1, ll), (rl ++ List.replicate k true, fl)) := by
  induction k generalizing rl with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep : parseStep ((1, ll), (rl, fl)) true = ((1, ll), (rl ++ [true], fl)) := rfl
    rw [hstep, ih]
    simp [List.append_assoc]

private lemma foldl_parseStep_p2 (bs : List Bool) (ll rl fl : List Bool) :
    bs.foldl parseStep ((2, ll), (rl, fl)) = ((2, ll), (rl, fl ++ bs)) := by
  induction bs generalizing fl with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons]
    have hstep : parseStep ((2, ll), (rl, fl)) b = ((2, ll), (rl, fl ++ [b])) := rfl
    rw [hstep, ih]
    simp [List.append_assoc]

lemma parseInput_encode {l r : ℕ} (A : Fin l → Fin r → Bool) :
    parseInput (encode A) = ((List.replicate l true, List.replicate r true), flatOf A) := by
  unfold parseInput
  rw [encode_eq]
  simp only [List.foldl_append, foldl_parseStep_rep_true_p0, List.nil_append]
  have h1 : [false].foldl parseStep ((0, List.replicate l true), ([], [])) =
      ((1, List.replicate l true), ([], [])) := rfl
  rw [h1, foldl_parseStep_rep_true_p1, List.nil_append]
  have h2 : [false].foldl parseStep ((1, List.replicate l true), (List.replicate r true, [])) =
      ((2, List.replicate l true), (List.replicate r true, [])) := rfl
  rw [h2, foldl_parseStep_p2, List.nil_append]

lemma flatten_ofFn_getElem? {α : Type*} {m n : ℕ} (f : Fin m → List α)
    (hlen : ∀ i, (f i).length = n) (i : Fin m) (j : Fin n) :
    (List.ofFn f).flatten[i.1 * n + j.1]? = (f i)[j.1]? := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getElem?_append_left (by rw [hlen 0]; exact j.2)]
    | succ k =>
      simp only [Fin.val_succ]
      have hge : (f 0).length ≤ (k.1 + 1) * n + j.1 := by
        rw [hlen 0]; nlinarith
      rw [List.getElem?_append_right hge, hlen 0]
      have hsub : (k.1 + 1) * n + j.1 - n = k.1 * n + j.1 := by
        have : (k.1 + 1) * n = k.1 * n + n := by ring
        omega
      rw [hsub]
      exact ih (fun t => f t.succ) (fun t => hlen t.succ) k

lemma matGet_flatOf {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    matGet n (flatOf A) i.1 j.1 = A i j := by
  unfold matGet flatOf
  rw [flatten_ofFn_getElem? (fun r : Fin n => List.ofFn (A r)) (fun r => by simp) i j]
  simp

lemma map_range_eq_ofFn {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.1) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma map_eq_ofFn {α β : Type*} (xs : List α) (f : α → β) :
    xs.map f = List.ofFn (fun i : Fin xs.length => f xs[i.1]) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

lemma flatMap_map_eq_flatOf (xs : List ℕ) (f : ℕ → ℕ → Bool) :
    (xs.flatMap fun u => xs.map fun v => f u v) =
      flatOf (fun (a b : Fin xs.length) => f xs[a.1] xs[b.1]) := by
  rw [flatMap_eq_flatten_map]
  unfold flatOf
  congr 1
  rw [map_eq_ofFn]
  congr 1
  funext a
  exact map_eq_ofFn xs (fun v => f xs[a.1] v)

lemma flatMap_map_range_eq_flatOf {n : ℕ} (f : ℕ → ℕ → Bool) :
    ((List.range n).flatMap fun i => (List.range n).map fun j => f i j) =
      flatOf (fun (i j : Fin n) => f i.1 j.1) := by
  rw [flatMap_eq_flatten_map]
  unfold flatOf
  congr 1
  rw [map_range_eq_ofFn]
  congr 1
  funext i
  exact map_range_eq_ofFn n (fun j => f i.1 j)

lemma matGet_flatMap_map_range {n : ℕ} (f : ℕ → ℕ → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    matGet n ((List.range n).flatMap fun r => (List.range n).map fun c => f r c) i j = f i j := by
  rw [flatMap_map_range_eq_flatOf]
  exact matGet_flatOf (fun (r c : Fin n) => f r.1 c.1) ⟨i, hi⟩ ⟨j, hj⟩

lemma map_const_true {α : Type*} (xs : List α) :
    xs.map (fun _ => true) = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [List.replicate_succ, ih]

/-! Base-case 4x4 matrix with 7 matchings -/

def matSeven : Fin 4 → Fin 4 → Bool := fun i j =>
  match i.1, j.1 with
  | 0, 0 => true  | 0, 1 => true  | 0, 2 => true  | 0, 3 => true
  | 1, 0 => true  | 1, 1 => true  | 1, 2 => false | 1, 3 => true
  | 2, 0 => true  | 2, 1 => true  | 2, 2 => true  | 2, 3 => false
  | 3, 0 => true  | 3, 1 => false | 3, 2 => false | 3, 3 => true
  | _, _ => false

lemma outSeven_eq : outSeven = false :: encode matSeven := by decide

private def validTuple4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2.1
  let d := t.2.2.2
  !decide (a = b) && !decide (a = c) && !decide (a = d) &&
  !decide (b = c) && !decide (b = d) && !decide (c = d) &&
  matSeven 0 a && matSeven 1 b && matSeven 2 c && matSeven 3 d

lemma matchings_matSeven : matchings matSeven = 7 := by
  unfold matchings
  let S := {t : Fin 4 × Fin 4 × Fin 4 × Fin 4 // validTuple4 t = true}
  have heq : {e : Fin 4 ≃ Fin 4 // ∀ i, matSeven i (e i) = true} ≃ S :=
    { toFun := fun ⟨e, he⟩ =>
        ⟨(e 0, e 1, e 2, e 3), by
          simp only [validTuple4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, he 0⟩, he 1⟩, he 2⟩, he 3⟩
          all_goals intro h; have := e.injective h; contradiction⟩
      invFun := fun ⟨t, ht⟩ =>
        let f : Fin 4 → Fin 4 := fun i =>
          match i with
          | ⟨0, _⟩ => t.1
          | ⟨1, _⟩ => t.2.1
          | ⟨2, _⟩ => t.2.2.1
          | ⟨3, _⟩ => t.2.2.2
        have hparts : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
            t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
            matSeven 0 t.1 = true ∧ matSeven 1 t.2.1 = true ∧
            matSeven 2 t.2.2.1 = true ∧ matSeven 3 t.2.2.2 = true := by
          simp only [validTuple4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
          rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        have hinj : Function.Injective f := by
          intro i j hij
          have h1 := hparts.1
          have h2 := hparts.2.1
          have h3 := hparts.2.2.1
          have h4 := hparts.2.2.2.1
          have h5 := hparts.2.2.2.2.1
          have h6 := hparts.2.2.2.2.2.1
          fin_cases i <;> fin_cases j <;> simp only [f] at hij
          all_goals first
            | rfl
            | exact False.elim (h1 hij) | exact False.elim (h1 hij.symm)
            | exact False.elim (h2 hij) | exact False.elim (h2 hij.symm)
            | exact False.elim (h3 hij) | exact False.elim (h3 hij.symm)
            | exact False.elim (h4 hij) | exact False.elim (h4 hij.symm)
            | exact False.elim (h5 hij) | exact False.elim (h5 hij.symm)
            | exact False.elim (h6 hij) | exact False.elim (h6 hij.symm)
        ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), by
          intro i
          change matSeven i (f i) = true
          fin_cases i
          · exact hparts.2.2.2.2.2.2.1
          · exact hparts.2.2.2.2.2.2.2.1
          · exact hparts.2.2.2.2.2.2.2.2.1
          · exact hparts.2.2.2.2.2.2.2.2.2⟩
      left_inv := fun ⟨e, _⟩ => by
        apply Subtype.ext
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, b, c, d⟩, _⟩ => by
        apply Subtype.ext; rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

lemma matchings_le_one_of_le_one {n : ℕ} (A : Fin n → Fin n → Bool) (hn : n ≤ 1) :
    matchings A ≤ 1 := by
  unfold matchings
  rw [Nat.card_eq_fintype_card]
  have hsub : Subsingleton (Fin n ≃ Fin n) := by
    refine ⟨fun e₁ e₂ => Equiv.ext fun i => Fin.ext ?_⟩
    have := i.2; have := (e₁ i).2; have := (e₂ i).2; omega
  have hsub' : Subsingleton {e : Fin n ≃ Fin n // ∀ i, A i (e i) = true} :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  exact Fintype.card_le_one_iff_subsingleton.mpr hsub'

/-! Section 2: Warshall Transitive Closure & Cycle/Walk Lemmas -/

section WarshallProof

variable {n : ℕ} (A : Fin n → Fin n → Bool)

private def offDiag (i j : Fin n) : Bool := !decide (i = j) && A i j

private def IsChainD : Fin n → List (Fin n) → Fin n → Prop
  | i, [], j => offDiag A i j = true
  | i, w :: ws, j => offDiag A i w = true ∧ IsChainD w ws j

private lemma isChainD_append {i j m : Fin n} {xs ys : List (Fin n)} :
    IsChainD A i (xs ++ m :: ys) j ↔ IsChainD A i xs m ∧ IsChainD A m ys j := by
  induction xs generalizing i with
  | nil => simp [IsChainD]
  | cons w ws ih =>
    simp only [List.cons_append, IsChainD, ih, and_assoc]

private def HasWalk (k : ℕ) (i j : Fin n) : Prop :=
  ∃ mid : List (Fin n), (∀ w ∈ mid, w.1 < k) ∧ IsChainD A i mid j

private lemma list_split_first {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    ∃ p s : List α, l = p ++ x :: s ∧ x ∉ p := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax; exact ⟨[], l, rfl, by simp⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact False.elim (hax rfl)
      · obtain ⟨p, s, rfl, hnot⟩ := ih hx'
        exact ⟨a :: p, s, rfl, by simp [Ne.symm hax, hnot]⟩

private lemma list_split_last {α : Type*} [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    ∃ p s : List α, l = p ++ x :: s ∧ x ∉ s := by
  have hx' : x ∈ l.reverse := List.mem_reverse.mpr hx
  obtain ⟨p, s, hrev, hnot⟩ := list_split_first hx'
  refine ⟨s.reverse, p.reverse, ?_, by simpa using hnot⟩
  have := congrArg List.reverse hrev
  simpa [List.reverse_append] using this

private lemma hasWalk_succ {k : ℕ} (hk : k < n) (i j : Fin n) :
    HasWalk A (k + 1) i j ↔
      HasWalk A k i j ∨ (HasWalk A k i ⟨k, hk⟩ ∧ HasWalk A k ⟨k, hk⟩ j) := by
  constructor
  · rintro ⟨mid, hlt, hch⟩
    by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ mid
    · obtain ⟨p₁, s₁, h1, hnot₁⟩ := list_split_first hmem
      obtain ⟨p₂, s₂, h2, hnot₂⟩ := list_split_last hmem
      have hch1 := (isChainD_append A).mp (h1 ▸ hch)
      have hch2 := (isChainD_append A).mp (h2 ▸ hch)
      right
      refine ⟨⟨p₁, fun w hw => ?_, hch1.1⟩, ⟨s₂, fun w hw => ?_, hch2.2⟩⟩
      · have hw_mid : w ∈ mid := by rw [h1]; exact List.mem_append_left _ hw
        have hltw := hlt w hw_mid
        have hne : w.1 ≠ k := fun heq => by
          have hwk : w = ⟨k, hk⟩ := Fin.ext heq
          exact hnot₁ (hwk ▸ hw)
        omega
      · have hw_mid : w ∈ mid := by rw [h2]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hw)
        have hltw := hlt w hw_mid
        have hne : w.1 ≠ k := fun heq => by
          have hwk : w = ⟨k, hk⟩ := Fin.ext heq
          exact hnot₂ (hwk ▸ hw)
        omega
    · left
      refine ⟨mid, fun w hw => ?_, hch⟩
      have hltw := hlt w hw
      have hne : w.1 ≠ k := fun heq => by
        have hwk : w = ⟨k, hk⟩ := Fin.ext heq
        exact hmem (hwk ▸ hw)
      omega
  · rintro (⟨mid, hlt, hch⟩ | ⟨⟨m₁, hlt₁, hch₁⟩, ⟨m₂, hlt₂, hch₂⟩⟩)
    · exact ⟨mid, fun w hw => by have := hlt w hw; omega, hch⟩
    · refine ⟨m₁ ++ ⟨k, hk⟩ :: m₂, ?_, (isChainD_append A).mpr ⟨hch₁, hch₂⟩⟩
      intro w hw
      rcases List.mem_append.mp hw with hw₁ | hw₂
      · have := hlt₁ w hw₁; omega
      · rcases List.mem_cons.mp hw₂ with rfl | hw₂'
        · exact Nat.lt_succ_self k
        · have := hlt₂ w hw₂'; omega

private lemma warshall_spec :
    let Rn := warshall ((n, List.range n), flatOf A)
    ∀ i j : Fin n, matGet n Rn i.1 j.1 = true ↔ HasWalk A n i j := by
  let g : GraphCtx := ((n, List.range n), flatOf A)
  have hinv : ∀ k ≤ n,
      ∀ i j : Fin n,
        matGet n ((List.range k).foldl (warshallStep g.1) (warshallInit g)) i.1 j.1 = true ↔
          HasWalk A k i j := by
    intro k hk
    induction k with
    | zero =>
      intro i j
      simp only [List.range_zero, List.foldl_nil, warshallInit, g]
      rw [matGet_flatMap_map_range _ i.2 j.2, matGet_flatOf]
      constructor
      · intro h
        refine ⟨[], fun _ hm => by simp at hm, ?_⟩
        simpa [IsChainD, offDiag, Fin.ext_iff] using h
      · rintro ⟨mid, hlt, hch⟩
        cases mid with
        | nil => simpa [IsChainD, offDiag, Fin.ext_iff] using hch
        | cons w _ => have := hlt w (List.mem_cons_self ..); omega
    | succ k ih =>
      intro i j
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set Rk := (List.range k).foldl (warshallStep g.1) (warshallInit g)
      have hprev := ih (by omega)
      dsimp only [warshallStep, g]
      rw [matGet_flatMap_map_range _ i.2 j.2]
      rw [Bool.or_eq_true, Bool.and_eq_true, hasWalk_succ A (by omega) i j]
      rw [hprev i j, hprev i ⟨k, by omega⟩, hprev ⟨k, by omega⟩ j]
  exact hinv n (le_refl n)

private lemma hasCycle_spec :
    hasCycle ((n, List.range n), flatOf A) = true ↔ ∃ i : Fin n, HasWalk A n i i := by
  unfold hasCycle
  set Rn := warshall ((n, List.range n), flatOf A)
  have hfold : ∀ (xs : List ℕ) (acc : Bool),
      xs.foldl (fun a i => a || matGet n Rn i i) acc = true ↔
        acc = true ∨ ∃ i ∈ xs, matGet n Rn i i = true := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | ⟨i, hi, hm⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hm⟩
      · rintro (h | ⟨i, hi, hm⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact Or.inl (Or.inr hm)
          · exact Or.inr ⟨i, hi', hm⟩
  rw [hfold]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨i, hi, hm⟩
    have hi' : i < n := List.mem_range.mp hi
    exact ⟨⟨i, hi'⟩, (warshall_spec A ⟨i, hi'⟩ ⟨i, hi'⟩).mp hm⟩
  · rintro ⟨i, hw⟩
    exact ⟨i.1, List.mem_range.mpr i.2, (warshall_spec A i i).mpr hw⟩

private lemma hasWalk_of_perm_ne {e : Fin n ≃ Fin n} (he : ∀ i, A i (e i) = true)
    {i : Fin n} (hi : e i ≠ i) :
    HasWalk A n i i ∧ HasWalk A n (e i) i := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => e^[t] i)
  have hret : ∃ m ≥ 1, e^[m] i = i := by
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    refine ⟨b - a, by omega, ?_⟩
    have hadd : a + (b - a) = b := by omega
    have hiter : e^[a] (e^[b - a] i) = e^[a] i := by
      rw [← Function.iterate_add_apply, hadd]; exact heq.symm
    exact (e.injective.iterate a) hiter
  rcases hret with ⟨m, hm1, hmi⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1' : m = 1 := by omega
    subst hm1'
    simp at hmi
    exact hi hmi
  have hstep_ne : ∀ t : ℕ, e (e^[t] i) ≠ e^[t] i := by
    intro t hfix
    have : e^[t] (e i) = e^[t] i := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; exact hfix
    exact hi ((e.injective.iterate t) this)
  have hchain : ∀ k : ℕ, ∀ x : Fin n, (∀ t ≤ k, e (e^[t] x) ≠ e^[t] x) →
      ∃ mid : List (Fin n), IsChainD A x mid (e^[k + 1] x) := by
    intro k
    induction k with
    | zero =>
      intro x hne0
      refine ⟨[], ?_⟩
      simp only [IsChainD, offDiag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨(hne0 0 (le_refl _)).symm, he x⟩
    | succ k ih =>
      intro x hnek
      obtain ⟨mid, hmid⟩ := ih (e x) (fun t ht => by
        have := hnek (t + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      refine ⟨e x :: mid, ?_, ?_⟩
      · simp only [offDiag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨(hnek 0 (by omega)).symm, he x⟩
      · rw [Function.iterate_succ_apply] at hmid
        exact hmid
  obtain ⟨mid, hmid⟩ := hchain (m - 2) (e i) (fun t _ => by
    have := hstep_ne (t + 1)
    rwa [Function.iterate_succ_apply] at this)
  have hm_eq : e^[m - 2 + 1] (e i) = i := by
    rw [← Function.iterate_succ_apply]
    have : (m - 2 + 1).succ = m := by omega
    rw [this, hmi]
  rw [hm_eq] at hmid
  have hwalk_ei : HasWalk A n (e i) i := ⟨mid, fun w _ => w.2, hmid⟩
  have hoff : offDiag A i (e i) = true := by
    simp only [offDiag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨hi.symm, he i⟩
  have hwalk_ii : HasWalk A n i i := ⟨e i :: mid, fun w _ => w.2, ⟨hoff, hmid⟩⟩
  exact ⟨hwalk_ii, hwalk_ei⟩

private lemma exists_perm_of_edge_walk (hdiag : ∀ i : Fin n, A i i = true)
    {u v : Fin n} (huv : u ≠ v) (hAuv : A u v = true) (hw : HasWalk A n v u) :
    ∃ e : Fin n ≃ Fin n, (∀ t, A t (e t) = true) ∧ e u = v := by
  classical
  rcases hw with ⟨mid0, _, hch0⟩
  have hexL : ∃ L, ∃ mid : List (Fin n), mid.length = L ∧ IsChainD A v mid u :=
    ⟨mid0.length, mid0, rfl, hch0⟩
  let L := Nat.find hexL
  obtain ⟨mid, hlen, hch⟩ := Nat.find_spec hexL
  have hmin : ∀ L' < L, ¬ ∃ mid' : List (Fin n), mid'.length = L' ∧ IsChainD A v mid' u :=
    fun L' hL' => Nat.find_min hexL hL'
  have hu_notin : u ∉ mid := by
    intro hmem
    obtain ⟨p, s, hsplit, _⟩ := list_split_first hmem
    rw [hsplit] at hch
    have h1 := (isChainD_append A).mp hch
    have hp_lt : p.length < L := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at this
      omega
    exact hmin p.length hp_lt ⟨p, rfl, h1.1⟩
  have hv_notin : v ∉ mid := by
    intro hmem
    obtain ⟨p, s, hsplit, _⟩ := list_split_first hmem
    rw [hsplit] at hch
    have h1 := (isChainD_append A).mp hch
    have hs_lt : s.length < L := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at this
      omega
    exact hmin s.length hs_lt ⟨s, rfl, h1.2⟩
  have hmid_nodup : mid.Nodup := by
    by_contra hnot
    have hdup : ∀ (l : List (Fin n)), ¬ l.Nodup →
        ∃ p a q r, l = p ++ a :: q ++ a :: r := by
      intro l
      induction l with
      | nil => intro h; exact False.elim (h List.nodup_nil)
      | cons x xs ih =>
        intro h
        rw [List.nodup_cons] at h
        push Not at h
        by_cases hx : x ∈ xs
        · obtain ⟨q, r, hsplit, _⟩ := list_split_first hx
          exact ⟨[], x, q, r, by simp [hsplit]⟩
        · obtain ⟨p, a, q, r, hsplit⟩ := ih (h hx)
          exact ⟨x :: p, a, q, r, by simp [hsplit]⟩
    obtain ⟨p, a, q, r, hsplit⟩ := hdup mid hnot
    have hsplit' : mid = p ++ a :: (q ++ a :: r) := by simpa [List.append_assoc] using hsplit
    rw [hsplit'] at hch
    have h1 := (isChainD_append A).mp hch
    have h2 := (isChainD_append A).mp h1.2
    have hshort : IsChainD A v (p ++ a :: r) u := (isChainD_append A).mpr ⟨h1.1, h2.2⟩
    have hlt : (p ++ a :: r).length < L := by
      have := congrArg List.length hsplit'
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
    exact hmin (p ++ a :: r).length hlt ⟨p ++ a :: r, rfl, hshort⟩
  let cyc : List (Fin n) := u :: v :: mid
  have hcyc_nodup : cyc.Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, hv_notin, hmid_nodup⟩
    simp [huv, hu_notin]
  have hcyc_len : 2 ≤ cyc.length := by simp [cyc]
  have hch_full : IsChainD A u (v :: mid) u := by
    refine ⟨?_, hch⟩
    simp only [offDiag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨huv, hAuv⟩
  have hcyc_edges : ∀ k (hk : k < cyc.length),
      offDiag A cyc[k] (cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = true := by
    have haux : ∀ (a : Fin n) (ws : List (Fin n)),
        IsChainD A a ws u →
        ∀ k (hk : k < (a :: ws).length),
          offDiag A (a :: ws)[k] (if h : k + 1 < (a :: ws).length then (a :: ws)[k + 1] else u) = true := by
      intro a ws
      induction ws generalizing a with
      | nil =>
        intro hch' k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        simpa [IsChainD] using hch'
      | cons w ws ih =>
        intro hch' k hk
        cases k with
        | zero => simpa [IsChainD] using hch'.1
        | succ k =>
          have hk' : k < (w :: ws).length := by simp at hk ⊢; omega
          have hrec := ih w hch'.2 k hk'
          by_cases hlt : k + 1 < (w :: ws).length
          · have hlt' : k + 1 + 1 < (a :: w :: ws).length := by simp at hlt ⊢; omega
            simpa [hlt, hlt'] using hrec
          · have hlt' : ¬ (k + 1 + 1 < (a :: w :: ws).length) := by simp at hlt ⊢; omega
            simpa [hlt, hlt'] using hrec
    intro k hk
    have h1 := haux u (v :: mid) hch_full k hk
    by_cases hlt : k + 1 < cyc.length
    · rw [dif_pos hlt] at h1
      simpa only [Nat.mod_eq_of_lt hlt] using h1
    · rw [dif_neg hlt] at h1
      have hkeq : k + 1 = cyc.length := by omega
      simpa [hkeq, Nat.mod_self, cyc] using h1
  let τ : Fin n → Fin n := fun x =>
    if hx : x ∈ cyc then
      cyc[(cyc.idxOf x + 1) % cyc.length]'(Nat.mod_lt _ (by omega))
    else x
  have hτ_mem : ∀ x ∈ cyc, τ x ∈ cyc := by
    intro x hx
    simp only [τ, dif_pos hx]
    exact List.getElem_mem _
  have hτ_inj : Function.Injective τ := by
    intro x y hxy
    by_cases hx : x ∈ cyc <;> by_cases hy : y ∈ cyc
    · simp only [τ, dif_pos hx, dif_pos hy] at hxy
      have hidx_eq : (cyc.idxOf x + 1) % cyc.length = (cyc.idxOf y + 1) % cyc.length :=
        (List.Nodup.getElem_inj_iff hcyc_nodup).mp hxy
      have hix : cyc.idxOf x < cyc.length := List.idxOf_lt_length_of_mem hx
      have hiy : cyc.idxOf y < cyc.length := List.idxOf_lt_length_of_mem hy
      have hi_eq : cyc.idxOf x = cyc.idxOf y := by
        by_cases hxlast : cyc.idxOf x + 1 = cyc.length <;>
        by_cases hylast : cyc.idxOf y + 1 = cyc.length
        · omega
        · rw [hxlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega
        · rw [hylast, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega
      have hxget := List.getElem_idxOf hix
      have hyget := List.getElem_idxOf hiy
      rw [← hxget, ← hyget]; simp [hi_eq]
    · exfalso
      have hmem := hτ_mem x hx; rw [hxy] at hmem; simp only [τ, dif_neg hy] at hmem; exact hy hmem
    · exfalso
      have hmem := hτ_mem y hy; rw [← hxy] at hmem; simp only [τ, dif_neg hx] at hmem; exact hx hmem
    · simp only [τ, dif_neg hx, dif_neg hy] at hxy; exact hxy
  let e : Fin n ≃ Fin n := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨e, ?_, ?_⟩
  · intro x
    change A x (τ x) = true
    by_cases hx : x ∈ cyc
    · simp only [τ, dif_pos hx]
      have hix : cyc.idxOf x < cyc.length := List.idxOf_lt_length_of_mem hx
      have hed := hcyc_edges (cyc.idxOf x) hix
      rw [List.getElem_idxOf hix] at hed
      simp only [offDiag, Bool.and_eq_true] at hed
      exact hed.2
    · simp only [τ, dif_neg hx]; exact hdiag x
  · change τ u = v
    have hu_mem : u ∈ cyc := List.mem_cons_self ..
    simp only [τ, dif_pos hu_mem]
    have hidx0 : cyc.idxOf u = 0 := by simp [cyc]
    simp [hidx0, cyc]

private lemma exists_perm_move_of_hasWalk (hdiag : ∀ i : Fin n, A i i = true)
    {u : Fin n} (hw : HasWalk A n u u) :
    ∃ e : Fin n ≃ Fin n, (∀ t, A t (e t) = true) ∧ e u ≠ u := by
  rcases hw with ⟨mid, _, hch⟩
  cases mid with
  | nil => simp [IsChainD, offDiag] at hch
  | cons v rest =>
    rcases hch with ⟨huv, hrest⟩
    simp only [offDiag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at huv
    obtain ⟨e, heA, heu⟩ := exists_perm_of_edge_walk A hdiag huv.1 huv.2 ⟨rest, fun w _ => w.2, hrest⟩
    exact ⟨e, heA, by rw [heu]; exact Ne.symm huv.1⟩

private lemma matchings_eq_one_of_no_cycle (hdiag : ∀ i : Fin n, A i i = true)
    (hno : hasCycle ((n, List.range n), flatOf A) = false) :
    matchings A = 1 := by
  have hnoWalk : ∀ i : Fin n, ¬ HasWalk A n i i := by
    intro i hw
    have hc := (hasCycle_spec A).mpr ⟨i, hw⟩
    rw [hno] at hc; cases hc
  unfold matchings
  have hU : Unique {e : Fin n ≃ Fin n // ∀ i, A i (e i) = true} :=
    { default := ⟨Equiv.refl _, hdiag⟩
      uniq := by
        rintro ⟨e, he⟩
        apply Subtype.ext
        by_contra hne
        have hex : ∃ i : Fin n, e i ≠ i := by
          by_contra hall
          push Not at hall
          exact hne (Equiv.ext hall)
        rcases hex with ⟨i, hi⟩
        exact hnoWalk i (hasWalk_of_perm_ne A he hi).1 }
  exact @Nat.card_unique _ ⟨hU.default⟩ ⟨fun a b => (hU.uniq a).trans (hU.uniq b).symm⟩

private lemma two_le_matchings_of_has_cycle (hdiag : ∀ i : Fin n, A i i = true)
    (hyes : hasCycle ((n, List.range n), flatOf A) = true) :
    2 ≤ matchings A := by
  obtain ⟨u, hw⟩ := (hasCycle_spec A).mp hyes
  obtain ⟨e, heA, heu⟩ := exists_perm_move_of_hasWalk A hdiag hw
  let M := {e : Fin n ≃ Fin n // ∀ i, A i (e i) = true}
  let m1 : M := ⟨Equiv.refl _, hdiag⟩
  let m2 : M := ⟨e, heA⟩
  have hne12 : m1 ≠ m2 := by
    intro h
    have := congrArg (fun x : M => x.1 u) h
    exact heu this.symm
  unfold matchings
  rw [Nat.card_eq_fintype_card]
  have hsub : ({m1, m2} : Finset M) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne12, Finset.card_univ] at hcard
  exact hcard

end WarshallProof

/-! Section 3: SCC Pruning Correctness -/

section PruneProof

variable {n : ℕ} (A : Fin n → Fin n → Bool)

private def keepOf : List ℕ :=
  keepList ((n, List.range n), flatOf A)

private lemma keepOf_lt {u : ℕ} (hu : u ∈ keepOf A) : u < n := by
  unfold keepOf keepList at hu
  exact List.mem_range.mp (List.mem_filter.mp hu).1

private lemma keepOf_nodup : (keepOf A).Nodup := by
  unfold keepOf keepList
  exact List.Nodup.filter _ List.nodup_range

private lemma mem_keepOf_iff (i : Fin n) : i.1 ∈ keepOf A ↔ HasWalk A n i i := by
  unfold keepOf keepList
  rw [List.mem_filter]
  simp only [List.mem_range, i.2, true_and]
  exact warshall_spec A i i

private def idxKeep (a : Fin (keepOf A).length) : Fin n :=
  ⟨(keepOf A)[a.1], keepOf_lt A (List.getElem_mem a.2)⟩

private lemma idxKeep_injective : Function.Injective (idxKeep A) := by
  intro a b hab
  have hval : (keepOf A)[a.1] = (keepOf A)[b.1] := congrArg Fin.val hab
  exact Fin.ext ((List.Nodup.getElem_inj_iff (keepOf_nodup A)).mp hval)

private def prunedMat : Fin (keepOf A).length → Fin (keepOf A).length → Bool :=
  fun a b =>
    decide (a = b) ||
      (A (idxKeep A a) (idxKeep A b) &&
        matGet n (warshall ((n, List.range n), flatOf A)) (idxKeep A b).1 (idxKeep A a).1)

private lemma prunedMat_diag (a : Fin (keepOf A).length) : prunedMat A a a = true := by
  simp [prunedMat]

private lemma pruneFlat_eq_flatOf :
    pruneFlat ((n, List.range n), flatOf A) = flatOf (prunedMat A) := by
  unfold pruneFlat
  change ((keepOf A).flatMap fun u => (keepOf A).map fun v =>
      decide (u = v) ||
        (matGet n (flatOf A) u v && matGet n (warshall ((n, List.range n), flatOf A)) v u)) =
    flatOf (prunedMat A)
  rw [flatMap_map_eq_flatOf]
  congr 1
  funext a b
  unfold prunedMat
  have h1 : decide ((keepOf A)[a.1] = (keepOf A)[b.1]) = decide (a = b) := by
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (keepOf A)[a.1] ≠ (keepOf A)[b.1] := fun h =>
        hab (Fin.ext ((List.Nodup.getElem_inj_iff (keepOf_nodup A)).mp h))
      simp [hab, hne]
  have h2 : matGet n (flatOf A) (keepOf A)[a.1] (keepOf A)[b.1] = A (idxKeep A a) (idxKeep A b) :=
    matGet_flatOf A (idxKeep A a) (idxKeep A b)
  rw [h1, h2]
  rfl

private lemma perm_keep_closed (e : Fin n ≃ Fin n) (he : ∀ i, A i (e i) = true)
    (i : Fin n) (hi : i.1 ∈ keepOf A) : (e i).1 ∈ keepOf A := by
  have hfix : ∀ x : Fin n, x.1 ∉ keepOf A → e x = x := by
    intro x hx
    by_contra hne
    exact hx ((mem_keepOf_iff A x).mpr (hasWalk_of_perm_ne A he hne).1)
  by_contra hnot
  have h1 := hfix (e i) hnot
  have h2 : e i = i := e.injective h1
  rw [h2] at hnot
  exact hnot hi

private def restrictPermFun (e : Fin n ≃ Fin n) (he : ∀ i, A i (e i) = true)
    (a : Fin (keepOf A).length) : Fin (keepOf A).length :=
  ⟨(keepOf A).idxOf (e (idxKeep A a)).1,
    List.idxOf_lt_length_of_mem (perm_keep_closed A e he (idxKeep A a) (List.getElem_mem a.2))⟩

private lemma restrictPermFun_val (e : Fin n ≃ Fin n) (he : ∀ i, A i (e i) = true)
    (a : Fin (keepOf A).length) :
    idxKeep A (restrictPermFun A e he a) = e (idxKeep A a) := by
  apply Fin.ext
  unfold idxKeep restrictPermFun
  dsimp only
  exact List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (perm_keep_closed A e he (idxKeep A a) (List.getElem_mem a.2)))

private noncomputable def restrictPerm (e : Fin n ≃ Fin n) (he : ∀ i, A i (e i) = true) :
    {e' : Fin (keepOf A).length ≃ Fin (keepOf A).length // ∀ a, prunedMat A a (e' a) = true} := by
  have hτ_inj : Function.Injective (restrictPermFun A e he) := by
    intro a b hab
    have h1 : idxKeep A (restrictPermFun A e he a) = idxKeep A (restrictPermFun A e he b) :=
      congrArg (idxKeep A) hab
    rw [restrictPermFun_val, restrictPermFun_val] at h1
    exact idxKeep_injective A (e.injective h1)
  refine ⟨Equiv.ofBijective (restrictPermFun A e he) (Finite.injective_iff_bijective.mp hτ_inj), ?_⟩
  intro a
  change prunedMat A a (restrictPermFun A e he a) = true
  unfold prunedMat
  by_cases ha : a = restrictPermFun A e he a
  · rw [decide_eq_true ha]; rfl
  · simp only [ha, decide_false, Bool.false_or, Bool.and_eq_true]
    rw [restrictPermFun_val]
    refine ⟨he (idxKeep A a), ?_⟩
    rw [warshall_spec A (e (idxKeep A a)) (idxKeep A a)]
    have hne : e (idxKeep A a) ≠ idxKeep A a := by
      intro heq
      apply ha
      apply idxKeep_injective A
      rw [restrictPermFun_val, heq]
    exact (hasWalk_of_perm_ne A he hne).2

private lemma restrictPerm_apply (e : Fin n ≃ Fin n) (he : ∀ i, A i (e i) = true)
    (a : Fin (keepOf A).length) :
    idxKeep A ((restrictPerm A e he).1 a) = e (idxKeep A a) :=
  restrictPermFun_val A e he a

private noncomputable def extendPerm (hdiag : ∀ i : Fin n, A i i = true)
    (e' : Fin (keepOf A).length ≃ Fin (keepOf A).length)
    (he' : ∀ a, prunedMat A a (e' a) = true) :
    {e : Fin n ≃ Fin n // ∀ i, A i (e i) = true} := by
  let τ : Fin n → Fin n := fun i =>
    if hi : i.1 ∈ keepOf A then
      idxKeep A (e' ⟨(keepOf A).idxOf i.1, List.idxOf_lt_length_of_mem hi⟩)
    else i
  have hτ_keep : ∀ i : Fin n, i.1 ∈ keepOf A → (τ i).1 ∈ keepOf A := by
    intro i hi
    simp only [τ, dif_pos hi]
    exact List.getElem_mem _
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    by_cases hi : i.1 ∈ keepOf A <;> by_cases hj : j.1 ∈ keepOf A
    · simp only [τ, dif_pos hi, dif_pos hj] at hij
      have h1 := e'.injective (idxKeep_injective A hij)
      have h2 : (keepOf A).idxOf i.1 = (keepOf A).idxOf j.1 := congrArg Fin.val h1
      have hgi := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
      have hgj := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)
      apply Fin.ext
      rw [← hgi, ← hgj]; simp [h2]
    · exfalso
      have hmem := hτ_keep i hi; rw [hij] at hmem; simp only [τ, dif_neg hj] at hmem; exact hj hmem
    · exfalso
      have hmem := hτ_keep j hj; rw [← hij] at hmem; simp only [τ, dif_neg hi] at hmem; exact hi hmem
    · simp only [τ, dif_neg hi, dif_neg hj] at hij; exact hij
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), ?_⟩
  intro i
  change A i (τ i) = true
  by_cases hi : i.1 ∈ keepOf A
  · simp only [τ, dif_pos hi]
    let a : Fin (keepOf A).length := ⟨(keepOf A).idxOf i.1, List.idxOf_lt_length_of_mem hi⟩
    have ha_eq : idxKeep A a = i := Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hi))
    change A i (idxKeep A (e' a)) = true
    have hpm := he' a
    unfold prunedMat at hpm
    by_cases hea : a = e' a
    · rw [← hea, ha_eq]; exact hdiag i
    · simp only [hea, decide_false, Bool.false_or, Bool.and_eq_true] at hpm
      rw [← ha_eq]; exact hpm.1
  · simp only [τ, dif_neg hi]; exact hdiag i

private lemma matchings_prunedMat (hdiag : ∀ i : Fin n, A i i = true) :
    matchings (prunedMat A) = matchings A := by
  unfold matchings
  refine Nat.card_congr
    { toFun := fun ⟨e', he'⟩ => extendPerm A hdiag e' he'
      invFun := fun ⟨e, he⟩ => restrictPerm A e he
      left_inv := fun ⟨e', he'⟩ => by
        apply Subtype.ext
        ext a
        have h1 := restrictPerm_apply A (extendPerm A hdiag e' he').1 (extendPerm A hdiag e' he').2 a
        have h2 : (extendPerm A hdiag e' he').1 (idxKeep A a) = idxKeep A (e' a) := by
          have ha_mem : (idxKeep A a).1 ∈ keepOf A := List.getElem_mem a.2
          change (if hi : (idxKeep A a).1 ∈ keepOf A then
            idxKeep A (e' ⟨(keepOf A).idxOf (idxKeep A a).1, List.idxOf_lt_length_of_mem hi⟩)
            else idxKeep A a) = idxKeep A (e' a)
          rw [dif_pos ha_mem]
          congr 2
          apply Fin.ext
          exact List.Nodup.idxOf_getElem (keepOf_nodup A) a.1 a.2
        rw [h2] at h1
        exact congrArg Fin.val (idxKeep_injective A h1)
      right_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        ext i
        have hfix : ∀ x : Fin n, x.1 ∉ keepOf A → e x = x := by
          intro x hx
          by_contra hne
          exact hx ((mem_keepOf_iff A x).mpr (hasWalk_of_perm_ne A he hne).1)
        change (if hi : i.1 ∈ keepOf A then
          idxKeep A ((restrictPerm A e he).1 ⟨(keepOf A).idxOf i.1, List.idxOf_lt_length_of_mem hi⟩)
          else i).1 = (e i).1
        by_cases hi : i.1 ∈ keepOf A
        · rw [dif_pos hi, restrictPerm_apply]
          have ha_eq : idxKeep A ⟨(keepOf A).idxOf i.1, List.idxOf_lt_length_of_mem hi⟩ = i :=
            Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hi))
          rw [ha_eq]
        · rw [dif_neg hi, hfix i hi] }

private lemma prunedMat_edge_covered (hdiag : ∀ i : Fin n, A i i = true)
    (a b : Fin (keepOf A).length) (hab : prunedMat A a b = true) :
    ∃ e : Fin (keepOf A).length ≃ Fin (keepOf A).length,
      (∀ t, prunedMat A t (e t) = true) ∧ e a = b := by
  by_cases heq : a = b
  · subst heq; exact ⟨Equiv.refl _, prunedMat_diag A, rfl⟩
  · unfold prunedMat at hab
    simp only [heq, decide_false, Bool.false_or, Bool.and_eq_true] at hab
    have huv : idxKeep A a ≠ idxKeep A b := fun h => heq (idxKeep_injective A h)
    have hw : HasWalk A n (idxKeep A b) (idxKeep A a) :=
      (warshall_spec A (idxKeep A b) (idxKeep A a)).mp hab.2
    obtain ⟨e, heA, heab⟩ := exists_perm_of_edge_walk A hdiag huv hab.1 hw
    let r := restrictPerm A e heA
    refine ⟨r.1, r.2, ?_⟩
    apply idxKeep_injective A
    rw [restrictPerm_apply A e heA a, heab]

private lemma prunedMat_no_forced (hdiag : ∀ i : Fin n, A i i = true)
    (a : Fin (keepOf A).length) :
    ∃ e : Fin (keepOf A).length ≃ Fin (keepOf A).length,
      (∀ t, prunedMat A t (e t) = true) ∧ e a ≠ a := by
  have hw : HasWalk A n (idxKeep A a) (idxKeep A a) :=
    (mem_keepOf_iff A (idxKeep A a)).mp (List.getElem_mem a.2)
  obtain ⟨e, heA, hene⟩ := exists_perm_move_of_hasWalk A hdiag hw
  let r := restrictPerm A e heA
  refine ⟨r.1, r.2, ?_⟩
  intro hfix
  have h1 := restrictPerm_apply A e heA a
  rw [hfix] at h1
  exact hene h1.symm

end PruneProof

/-! Section 4: Diagonal Minors, `findUnitMinor`, Duplication Gadget, and `m = 3` -/

def minorMat {m : ℕ} (A' : Fin m → Fin m → Bool) (k : Fin m) : Fin (m - 1) → Fin (m - 1) → Bool :=
  fun i j =>
    A' (if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)
       (if _ : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩)

private lemma minorMat_diag {m : ℕ} (A' : Fin m → Fin m → Bool)
    (hdiag : ∀ i, A' i i = true) (k : Fin m) (i : Fin (m - 1)) :
    minorMat A' k i i = true := by
  unfold minorMat
  split_ifs <;> exact hdiag _

private lemma filter_range_ne (m : ℕ) (k : Fin m) :
    ((List.range m).filter fun i => !decide (i = k.1)) =
      List.ofFn (fun i : Fin (m - 1) => if i.1 < k.1 then i.1 else i.1 + 1) := by
  have hsplit : List.range m =
      List.range k.1 ++ [k.1] ++ (List.range (m - 1 - k.1)).map (fun t => t + k.1 + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      rw [List.getElem_range]
      by_cases hk : i < k.1
      · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_range]
      · by_cases heq : i = k.1
        · subst heq
          rw [List.getElem_append_left (by simp),
              List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_range, List.length_singleton,
            List.getElem_map, List.getElem_range]
          omega
  rw [hsplit, List.filter_append, List.filter_append]
  have hf1 : (List.range k.1).filter (fun i => !decide (i = k.1)) = List.range k.1 := by
    apply List.filter_eq_self.mpr
    intro x hx
    have := List.mem_range.mp hx
    simp; omega
  have hf2 : ([k.1] : List ℕ).filter (fun i => !decide (i = k.1)) = [] := by simp
  have hf3 : ((List.range (m - 1 - k.1)).map (fun t => t + k.1 + 1)).filter
      (fun i => !decide (i = k.1)) = (List.range (m - 1 - k.1)).map (fun t => t + k.1 + 1) := by
    apply List.filter_eq_self.mpr
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    simp; omega
  rw [hf1, hf2, hf3, List.append_nil]
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    by_cases hk : i < k.1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_range, if_pos hk]
    · rw [List.getElem_append_right (by simp; omega), if_neg hk]
      simp only [List.length_range, List.getElem_map, List.getElem_range]
      omega

private lemma minorHasCycle_eq {m : ℕ} (A' : Fin m → Fin m → Bool) (k : Fin m) :
    minorHasCycle (((m, List.range m), flatOf A'), k.1) =
      hasCycle (((m - 1, List.range (m - 1)), flatOf (minorMat A' k))) := by
  unfold minorHasCycle
  dsimp only
  rw [filter_range_ne m k]
  simp only [List.length_ofFn]
  congr 2
  rw [flatMap_eq_flatten_map]
  unfold flatOf
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  rw [List.map_ofFn]
  congr 1
  funext j
  change matGet m (flatOf A') (if i.1 < k.1 then i.1 else i.1 + 1)
    (if j.1 < k.1 then j.1 else j.1 + 1) = minorMat A' k i j
  unfold minorMat
  split_ifs with hi hj hj2
  · exact matGet_flatOf A' ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  · exact matGet_flatOf A' ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩
  · exact matGet_flatOf A' ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩
  · exact matGet_flatOf A' ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩

private lemma findUnitMinor_spec {m : ℕ} (A' : Fin m → Fin m → Bool) :
    let g' : GraphCtx := ((m, List.range m), flatOf A')
    let k0 := findUnitMinor g'
    (∃ _hk : k0 < m, minorHasCycle (g', k0) = false) ∨
    (k0 = m ∧ ∀ k : Fin m, minorHasCycle (g', k.1) = true) := by
  let g' : GraphCtx := ((m, List.range m), flatOf A')
  have hfold : ∀ (xs : List ℕ) (acc : ℕ),
      (∀ x ∈ xs, x < m) →
      ((acc < m ∧ minorHasCycle (g', acc) = false) ∨ acc = m) →
      (∃ hk : xs.foldl (findUnitMinorStep g') acc < m,
        minorHasCycle (g', xs.foldl (findUnitMinorStep g') acc) = false) ∨
      (xs.foldl (findUnitMinorStep g') acc = m ∧ ∀ k ∈ xs, minorHasCycle (g', k) = true) := by
    intro xs
    induction xs with
    | nil =>
      intro acc _ hacc
      rcases hacc with ⟨hlt, hf⟩ | rfl
      · exact Or.inl ⟨hlt, hf⟩
      · exact Or.inr ⟨rfl, fun _ hm => by simp at hm⟩
    | cons x xs ih =>
      intro acc hxs hacc
      rw [List.foldl_cons]
      have hxlt : x < m := hxs x (List.mem_cons_self ..)
      have hxs' : ∀ y ∈ xs, y < m := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      rcases hacc with ⟨hlt, hf⟩ | hacc_eq
      · have hstep : findUnitMinorStep g' acc x = acc := by
          unfold findUnitMinorStep
          have hne : acc ≠ m := by omega
          simp [g', hne]
        rw [hstep]
        rcases ih acc hxs' (Or.inl ⟨hlt, hf⟩) with hL | ⟨heq, _⟩
        · exact Or.inl hL
        · exfalso
          have hconst : ∀ (ys : List ℕ), ys.foldl (findUnitMinorStep g') acc = acc := by
            intro ys
            induction ys with
            | nil => rfl
            | cons y ys ihy =>
              rw [List.foldl_cons]
              have hne : acc ≠ m := by omega
              have hs : findUnitMinorStep g' acc y = acc := by simp [findUnitMinorStep, g', hne]
              rw [hs]; exact ihy
          rw [hconst xs] at heq; omega
      · rw [hacc_eq]
        by_cases hmc : minorHasCycle (g', x) = false
        · have hstep : findUnitMinorStep g' m x = x := by
            unfold findUnitMinorStep
            simp [g', hxlt, hmc]
          rw [hstep]
          rcases ih x hxs' (Or.inl ⟨hxlt, hmc⟩) with hL | ⟨heq, _⟩
          · exact Or.inl hL
          · exfalso
            have hconst : ∀ (ys : List ℕ), ys.foldl (findUnitMinorStep g') x = x := by
              intro ys
              induction ys with
              | nil => rfl
              | cons y ys ihy =>
                rw [List.foldl_cons]
                have hne : x ≠ m := by omega
                have hs : findUnitMinorStep g' x y = x := by simp [findUnitMinorStep, g', hne]
                rw [hs]; exact ihy
            rw [hconst xs] at heq; omega
        · have hmcT : minorHasCycle (g', x) = true := by
            cases h : minorHasCycle (g', x) <;> simp_all
          have hstep : findUnitMinorStep g' m x = m := by
            unfold findUnitMinorStep
            simp [g', hmcT]
          rw [hstep]
          rcases ih m hxs' (Or.inr rfl) with hL | ⟨heq, hall⟩
          · exact Or.inl hL
          · right
            refine ⟨heq, fun k hk => ?_⟩
            rcases List.mem_cons.mp hk with rfl | hk'
            · exact hmcT
            · exact hall k hk'
  rcases hfold (List.range m) m (fun x hx => List.mem_range.mp hx) (Or.inr rfl) with hL | ⟨heq, hall⟩
  · exact Or.inl hL
  · exact Or.inr ⟨heq, fun k => hall k.1 (List.mem_range.mpr k.2)⟩

/-! Duplication gadget matrix and its exact matching count -/

def dupMat {m : ℕ} (A' : Fin m → Fin m → Bool) (k0 : Fin m) : Fin (m + 1) → Fin (m + 1) → Bool :=
  fun i j =>
    if hi : i.1 < m then
      if hj : j.1 < m then A' ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else decide (i.1 = k0.1)
    else
      decide (j.1 = m) || decide (j.1 = k0.1)

private lemma dupFlat_eq_flatOf {m : ℕ} (A' : Fin m → Fin m → Bool) (k0 : Fin m) :
    dupFlat ((((m, List.range m), flatOf A'), List.range (m + 1)), k0.1) = flatOf (dupMat A' k0) := by
  unfold dupFlat
  rw [flatMap_map_range_eq_flatOf]
  congr 1
  funext i j
  unfold dupMat
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · have hi1 : i.1 + 1 ≤ m := by omega
    have hj1 : j.1 + 1 ≤ m := by omega
    simp only [hi1, hj1, decide_true, Bool.and_self, ↓reduceIte, dif_pos hi, dif_pos hj]
    exact matGet_flatOf A' ⟨i.1, hi⟩ ⟨j.1, hj⟩
  · have hi1 : i.1 + 1 ≤ m := by omega
    have hjm : j.1 = m := by omega
    have him : i.1 ≠ m := by omega
    simp [hi1, hjm, him, dif_pos hi]
  · have him : i.1 = m := by omega
    have hjm : j.1 ≠ m := by omega
    simp [him, hjm]
  · have him : i.1 = m := by omega
    have hjm : j.1 = m := by omega
    simp [him, hjm]

section DupHelpers

variable {m : ℕ} (A' : Fin m → Fin m → Bool) (k0 : Fin m)

private def minorLift (i : Fin (m - 1)) : Fin m :=
  if _ : i.1 < k0.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

private lemma minorLift_ne (i : Fin (m - 1)) : minorLift k0 i ≠ k0 := by
  unfold minorLift
  split_ifs with h <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega

private lemma minorLift_inj : Function.Injective (minorLift k0) := by
  intro i j hij
  unfold minorLift at hij
  have hval := congrArg Fin.val hij
  split_ifs at hval <;> dsimp at hval <;> exact Fin.ext (by omega)

private def minorUnlift (x : Fin m) (hx : x ≠ k0) : Fin (m - 1) :=
  if _ : x.1 < k0.1 then ⟨x.1, by omega⟩
  else ⟨x.1 - 1, by
    have : x.1 ≠ k0.1 := fun h => hx (Fin.ext h)
    omega⟩

private lemma minorLift_unlift (x : Fin m) (hx : x ≠ k0) : minorLift k0 (minorUnlift k0 x hx) = x := by
  have hne : x.1 ≠ k0.1 := fun h => hx (Fin.ext h)
  unfold minorLift minorUnlift
  by_cases hlt : x.1 < k0.1
  · simp [hlt]
  · have hlt2 : ¬ (x.1 - 1 < k0.1) := by omega
    simp only [dif_neg hlt, dif_neg hlt2]
    exact Fin.ext (by dsimp; omega)

private lemma minorUnlift_lift (i : Fin (m - 1)) :
    minorUnlift k0 (minorLift k0 i) (minorLift_ne k0 i) = i := by
  apply minorLift_inj k0
  exact minorLift_unlift k0 (minorLift k0 i) (minorLift_ne k0 i)

private lemma dup_last_cases {e : Fin (m + 1) ≃ Fin (m + 1)}
    (he : ∀ i, dupMat A' k0 i (e i) = true) (hlast : e (Fin.last m) ≠ Fin.last m) :
    e (Fin.last m) = k0.castSucc ∧ e k0.castSucc = Fin.last m := by
  have helast : e (Fin.last m) = k0.castSucc := by
    have h := he (Fin.last m)
    unfold dupMat at h
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with hm | hk
    · exact False.elim (hlast (Fin.ext hm))
    · exact Fin.ext hk
  have hek0 : e k0.castSucc = Fin.last m := by
    let x := e.symm (Fin.last m)
    have hx_ne : x ≠ Fin.last m := by
      intro h
      have h1 := congrArg e h
      simp only [x, Equiv.apply_symm_apply] at h1
      exact hlast h1.symm
    have hx_lt : x.1 < m := by
      have hval : x.1 ≠ m := fun h => hx_ne (Fin.ext h)
      omega
    have h := he x
    unfold dupMat at h
    simp only [x, Equiv.apply_symm_apply, dif_pos hx_lt, Fin.val_last, lt_self_iff_false,
      ↓reduceDIte, decide_eq_true_eq] at h
    have hx_eq : x = k0.castSucc := Fin.ext h
    rw [← hx_eq]
    exact Equiv.apply_symm_apply e (Fin.last m)
  exact ⟨helast, hek0⟩

private noncomputable def dupRestrictMain (e : Fin (m + 1) ≃ Fin (m + 1))
    (he : ∀ i, dupMat A' k0 i (e i) = true) (hlast : e (Fin.last m) = Fin.last m) :
    {e1 : Fin m ≃ Fin m // ∀ i, A' i (e1 i) = true} := by
  let τ : Fin m → Fin m := fun i =>
    ⟨(e i.castSucc).1, by
      have hne : e i.castSucc ≠ Fin.last m := by
        intro h
        have h1 := congrArg Fin.val (e.injective (h.trans hlast.symm))
        simp at h1; omega
      have hval : (e i.castSucc).1 ≠ m := fun h => hne (Fin.ext h)
      omega⟩
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    have hval := congrArg Fin.val hij
    exact Fin.castSucc_inj.mp (e.injective (Fin.ext hval))
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), fun i => ?_⟩
  have h := he i.castSucc
  unfold dupMat at h
  have hi : i.castSucc.1 < m := i.2
  have hj : (e i.castSucc).1 < m := (τ i).2
  simp only [dif_pos hi, dif_pos hj] at h
  exact h

private lemma dupRestrictMain_apply (e : Fin (m + 1) ≃ Fin (m + 1))
    (he : ∀ i, dupMat A' k0 i (e i) = true) (hlast : e (Fin.last m) = Fin.last m) (i : Fin m) :
    ((dupRestrictMain A' k0 e he hlast).1 i).castSucc = e i.castSucc :=
  Fin.ext rfl

private def dupRestrictMinorFun (e : Fin (m + 1) ≃ Fin (m + 1))
    (he : ∀ i, dupMat A' k0 i (e i) = true) (hlast : e (Fin.last m) ≠ Fin.last m)
    (i : Fin (m - 1)) : Fin (m - 1) :=
  let h := dup_last_cases A' k0 he hlast
  have hy_ne_m : e (minorLift k0 i).castSucc ≠ Fin.last m := fun h1 =>
    minorLift_ne k0 i (Fin.castSucc_inj.mp (e.injective (h1.trans h.2.symm)))
  have hy_lt : (e (minorLift k0 i).castSucc).1 < m := by
    have hval : (e (minorLift k0 i).castSucc).1 ≠ m := fun h1 => hy_ne_m (Fin.ext h1)
    omega
  have hy_ne_k : (⟨(e (minorLift k0 i).castSucc).1, hy_lt⟩ : Fin m) ≠ k0 := fun h1 => by
    have hyk : e (minorLift k0 i).castSucc = k0.castSucc :=
      Fin.ext (by simpa using congrArg Fin.val h1)
    have h2 := congrArg Fin.val (e.injective (hyk.trans h.1.symm))
    simp at h2; omega
  minorUnlift k0 ⟨(e (minorLift k0 i).castSucc).1, hy_lt⟩ hy_ne_k

private lemma dupRestrictMinorFun_lift (e : Fin (m + 1) ≃ Fin (m + 1))
    (he : ∀ i, dupMat A' k0 i (e i) = true) (hlast : e (Fin.last m) ≠ Fin.last m)
    (i : Fin (m - 1)) :
    (minorLift k0 (dupRestrictMinorFun A' k0 e he hlast i)).castSucc = e (minorLift k0 i).castSucc := by
  apply Fin.ext
  unfold dupRestrictMinorFun
  dsimp only
  rw [Fin.val_castSucc, minorLift_unlift]

private noncomputable def dupRestrictMinor (e : Fin (m + 1) ≃ Fin (m + 1))
    (he : ∀ i, dupMat A' k0 i (e i) = true) (hlast : e (Fin.last m) ≠ Fin.last m) :
    {e2 : Fin (m - 1) ≃ Fin (m - 1) // ∀ i, minorMat A' k0 i (e2 i) = true} := by
  have hτ_inj : Function.Injective (dupRestrictMinorFun A' k0 e he hlast) := by
    intro i j hij
    have h1 : (minorLift k0 (dupRestrictMinorFun A' k0 e he hlast i)).castSucc =
        (minorLift k0 (dupRestrictMinorFun A' k0 e he hlast j)).castSucc := by rw [hij]
    rw [dupRestrictMinorFun_lift, dupRestrictMinorFun_lift] at h1
    exact minorLift_inj k0 (Fin.castSucc_inj.mp (e.injective h1))
  refine ⟨Equiv.ofBijective (dupRestrictMinorFun A' k0 e he hlast)
    (Finite.injective_iff_bijective.mp hτ_inj), fun i => ?_⟩
  have h := he (minorLift k0 i).castSucc
  unfold dupMat at h
  have hi : (minorLift k0 i).castSucc.1 < m := (minorLift k0 i).2
  have hj_eq := dupRestrictMinorFun_lift A' k0 e he hlast i
  have hj : (e (minorLift k0 i).castSucc).1 < m := by
    rw [← hj_eq]; exact (minorLift k0 (dupRestrictMinorFun A' k0 e he hlast i)).2
  simp only [dif_pos hi, dif_pos hj] at h
  have hidx : (⟨(e (minorLift k0 i).castSucc).1, hj⟩ : Fin m) =
      minorLift k0 (dupRestrictMinorFun A' k0 e he hlast i) :=
    Fin.ext (by simpa using congrArg Fin.val hj_eq.symm)
  rw [hidx] at h
  exact h

private lemma dupRestrictMinor_apply (e : Fin (m + 1) ≃ Fin (m + 1))
    (he : ∀ i, dupMat A' k0 i (e i) = true) (hlast : e (Fin.last m) ≠ Fin.last m) (i : Fin (m - 1)) :
    (minorLift k0 ((dupRestrictMinor A' k0 e he hlast).1 i)).castSucc = e (minorLift k0 i).castSucc :=
  dupRestrictMinorFun_lift A' k0 e he hlast i

private noncomputable def dupExtendMain (e1 : Fin m ≃ Fin m) (he1 : ∀ i, A' i (e1 i) = true) :
    {e : Fin (m + 1) ≃ Fin (m + 1) // ∀ i, dupMat A' k0 i (e i) = true} := by
  let τ : Fin (m + 1) → Fin (m + 1) := fun i =>
    if hi : i.1 < m then (e1 ⟨i.1, hi⟩).castSucc else Fin.last m
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    dsimp only [τ] at hij
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp only [dif_pos hi, dif_pos hj] at hij
      have h1 := e1.injective (Fin.castSucc_inj.mp hij)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    · simp only [dif_pos hi, dif_neg hj] at hij
      have h1 := congrArg Fin.val hij; simp at h1; omega
    · simp only [dif_neg hi, dif_pos hj] at hij
      have h1 := congrArg Fin.val hij; simp at h1; omega
    · exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), fun i => ?_⟩
  change dupMat A' k0 i (τ i) = true
  unfold dupMat
  by_cases hi : i.1 < m
  · simp only [τ, dif_pos hi, Fin.val_castSucc, (e1 ⟨i.1, hi⟩).2, ↓reduceDIte]
    exact he1 ⟨i.1, hi⟩
  · simp [τ, dif_neg hi]

private lemma dupExtendMain_castSucc (e1 : Fin m ≃ Fin m) (he1 : ∀ i, A' i (e1 i) = true) (i : Fin m) :
    (dupExtendMain A' k0 e1 he1).1 i.castSucc = (e1 i).castSucc := by
  change (if hi : i.castSucc.1 < m then (e1 ⟨i.castSucc.1, hi⟩).castSucc else Fin.last m) = _
  simp only [Fin.val_castSucc, dif_pos i.2]

private lemma dupExtendMain_last (e1 : Fin m ≃ Fin m) (he1 : ∀ i, A' i (e1 i) = true) :
    (dupExtendMain A' k0 e1 he1).1 (Fin.last m) = Fin.last m := by
  change (if hi : (Fin.last m).1 < m then _ else Fin.last m) = Fin.last m
  simp

private noncomputable def dupExtendMinor (e2 : Fin (m - 1) ≃ Fin (m - 1))
    (he2 : ∀ i, minorMat A' k0 i (e2 i) = true) :
    {e : Fin (m + 1) ≃ Fin (m + 1) // ∀ i, dupMat A' k0 i (e i) = true} := by
  let τ : Fin (m + 1) → Fin (m + 1) := fun i =>
    if hi : i.1 < m then
      if hik : (⟨i.1, hi⟩ : Fin m) = k0 then Fin.last m
      else (minorLift k0 (e2 (minorUnlift k0 ⟨i.1, hi⟩ hik))).castSucc
    else k0.castSucc
  have hτ_inj : Function.Injective τ := by
    intro i j hij
    dsimp only [τ] at hij
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp only [dif_pos hi, dif_pos hj] at hij
      by_cases hik : (⟨i.1, hi⟩ : Fin m) = k0 <;> by_cases hjk : (⟨j.1, hj⟩ : Fin m) = k0
      · have h1 := congrArg Fin.val hik; have h2 := congrArg Fin.val hjk
        dsimp at h1 h2; exact Fin.ext (by omega)
      · simp only [dif_pos hik, dif_neg hjk] at hij
        have h1 := congrArg Fin.val hij; simp at h1; omega
      · simp only [dif_neg hik, dif_pos hjk] at hij
        have h1 := congrArg Fin.val hij; simp at h1; omega
      · simp only [dif_neg hik, dif_neg hjk] at hij
        have h1 := e2.injective (minorLift_inj k0 (Fin.castSucc_inj.mp hij))
        have h2 := congrArg (minorLift k0) h1
        rw [minorLift_unlift k0 ⟨i.1, hi⟩ hik, minorLift_unlift k0 ⟨j.1, hj⟩ hjk] at h2
        exact Fin.ext (by simpa using congrArg Fin.val h2)
    · simp only [dif_pos hi, dif_neg hj] at hij
      by_cases hik : (⟨i.1, hi⟩ : Fin m) = k0
      · simp only [dif_pos hik] at hij
        have h1 := congrArg Fin.val hij; simp at h1; omega
      · simp only [dif_neg hik] at hij
        exact False.elim (minorLift_ne k0 _ (Fin.castSucc_inj.mp hij))
    · simp only [dif_neg hi, dif_pos hj] at hij
      by_cases hjk : (⟨j.1, hj⟩ : Fin m) = k0
      · simp only [dif_pos hjk] at hij
        have h1 := congrArg Fin.val hij; simp at h1; omega
      · simp only [dif_neg hjk] at hij
        exact False.elim (minorLift_ne k0 _ (Fin.castSucc_inj.mp hij.symm))
    · exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj), fun i => ?_⟩
  change dupMat A' k0 i (τ i) = true
  unfold dupMat
  by_cases hi : i.1 < m
  · by_cases hik : (⟨i.1, hi⟩ : Fin m) = k0
    · simp only [τ, dif_pos hi, dif_pos hik, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte, decide_eq_true_eq]
      exact congrArg Fin.val hik
    · simp only [τ, dif_pos hi, dif_neg hik, Fin.val_castSucc,
        (minorLift k0 (e2 (minorUnlift k0 ⟨i.1, hi⟩ hik))).2, ↓reduceDIte]
      have h := he2 (minorUnlift k0 ⟨i.1, hi⟩ hik)
      change A' (minorLift k0 (minorUnlift k0 ⟨i.1, hi⟩ hik))
        (minorLift k0 (e2 (minorUnlift k0 ⟨i.1, hi⟩ hik))) = true at h
      rw [minorLift_unlift k0 ⟨i.1, hi⟩ hik] at h
      exact h
  · simp [τ, dif_neg hi]

private lemma dupExtendMinor_last (e2 : Fin (m - 1) ≃ Fin (m - 1))
    (he2 : ∀ i, minorMat A' k0 i (e2 i) = true) :
    (dupExtendMinor A' k0 e2 he2).1 (Fin.last m) = k0.castSucc := by
  change (if hi : (Fin.last m).1 < m then _ else k0.castSucc) = k0.castSucc
  simp

private lemma dupExtendMinor_k0 (e2 : Fin (m - 1) ≃ Fin (m - 1))
    (he2 : ∀ i, minorMat A' k0 i (e2 i) = true) :
    (dupExtendMinor A' k0 e2 he2).1 k0.castSucc = Fin.last m := by
  change (if hi : k0.castSucc.1 < m then
    if hik : (⟨k0.castSucc.1, hi⟩ : Fin m) = k0 then Fin.last m else _ else _) = Fin.last m
  simp only [Fin.val_castSucc, k0.2, ↓reduceDIte]

private lemma dupExtendMinor_lift (e2 : Fin (m - 1) ≃ Fin (m - 1))
    (he2 : ∀ i, minorMat A' k0 i (e2 i) = true) (i : Fin (m - 1)) :
    (dupExtendMinor A' k0 e2 he2).1 (minorLift k0 i).castSucc = (minorLift k0 (e2 i)).castSucc := by
  change (if hi : (minorLift k0 i).castSucc.1 < m then
    if hik : (⟨(minorLift k0 i).castSucc.1, hi⟩ : Fin m) = k0 then Fin.last m
    else (minorLift k0 (e2 (minorUnlift k0 ⟨(minorLift k0 i).castSucc.1, hi⟩ hik))).castSucc
    else k0.castSucc) = _
  simp only [Fin.val_castSucc]
  rw [dif_pos (minorLift k0 i).2, dif_neg (minorLift_ne k0 i)]
  congr 1; congr 1; congr 1
  exact minorUnlift_lift k0 i

private lemma matchings_dupMat :
    matchings (dupMat A' k0) = matchings A' + matchings (minorMat A' k0) := by
  unfold matchings
  let MB := {e : Fin (m + 1) ≃ Fin (m + 1) // ∀ i, dupMat A' k0 i (e i) = true}
  let MA := {e : Fin m ≃ Fin m // ∀ i, A' i (e i) = true}
  let MM := {e : Fin (m - 1) ≃ Fin (m - 1) // ∀ i, minorMat A' k0 i (e i) = true}
  have heq : MB ≃ MA ⊕ MM :=
    { toFun := fun ⟨e, he⟩ =>
        if hlast : e (Fin.last m) = Fin.last m then
          Sum.inl (dupRestrictMain A' k0 e he hlast)
        else
          Sum.inr (dupRestrictMinor A' k0 e he hlast)
      invFun := fun s =>
        match s with
        | Sum.inl ⟨e1, he1⟩ => dupExtendMain A' k0 e1 he1
        | Sum.inr ⟨e2, he2⟩ => dupExtendMinor A' k0 e2 he2
      left_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        ext i
        by_cases hlast : e (Fin.last m) = Fin.last m
        · simp only [dif_pos hlast]
          cases i using Fin.lastCases with
          | last => rw [dupExtendMain_last, hlast]
          | cast j => rw [dupExtendMain_castSucc, dupRestrictMain_apply]
        · simp only [dif_neg hlast]
          have ⟨helast, hek0⟩ := dup_last_cases A' k0 he hlast
          cases i using Fin.lastCases with
          | last => rw [dupExtendMinor_last, helast]
          | cast j =>
            by_cases hjk : j = k0
            · subst hjk; rw [dupExtendMinor_k0, hek0]
            · have hj := minorLift_unlift k0 j hjk
              rw [← hj, dupExtendMinor_lift, dupRestrictMinor_apply]
      right_inv := fun s => by
        rcases s with ⟨e1, he1⟩ | ⟨e2, he2⟩
        · dsimp only
          rw [dif_pos (dupExtendMain_last A' k0 e1 he1)]
          congr 1; apply Subtype.ext; ext i
          have h := dupRestrictMain_apply A' k0 (dupExtendMain A' k0 e1 he1).1
            (dupExtendMain A' k0 e1 he1).2 (dupExtendMain_last A' k0 e1 he1) i
          rw [dupExtendMain_castSucc] at h
          exact congrArg Fin.val (Fin.castSucc_inj.mp h)
        · have hne : (dupExtendMinor A' k0 e2 he2).1 (Fin.last m) ≠ Fin.last m := by
            rw [dupExtendMinor_last]
            intro h; have h1 := congrArg Fin.val h; simp at h1; omega
          dsimp only
          rw [dif_neg hne]
          congr 1; apply Subtype.ext; ext i
          have h := dupRestrictMinor_apply A' k0 (dupExtendMinor A' k0 e2 he2).1
            (dupExtendMinor A' k0 e2 he2).2 hne i
          rw [dupExtendMinor_lift] at h
          exact congrArg Fin.val (minorLift_inj k0 (Fin.castSucc_inj.mp h)) }
  rw [Nat.card_congr heq, Nat.card_sum]

end DupHelpers

/-! The `m = 3` case: all 2x2 diagonal minors having >= 2 matchings forces J_3 (6 matchings) -/

private lemma matchings_three_eq_six (A' : Fin 3 → Fin 3 → Bool)
    (hdiag : ∀ i, A' i i = true)
    (hmin : ∀ k : Fin 3, 2 ≤ matchings (minorMat A' k)) :
    matchings A' = 6 := by
  have hall : ∀ i j : Fin 3, A' i j = true := by
    have hminor2 : ∀ k : Fin 3, minorMat A' k 0 1 = true ∧ minorMat A' k 1 0 = true := by
      intro k
      have h2 := hmin k
      by_contra hnot
      have hsub : Subsingleton {e : Fin 2 ≃ Fin 2 // ∀ i, minorMat A' k i (e i) = true} := by
        refine ⟨fun ⟨e1, he1⟩ ⟨e2, he2⟩ => Subtype.ext ?_⟩
        have hfix : ∀ (e : Fin 2 ≃ Fin 2), (∀ i, minorMat A' k i (e i) = true) → e = Equiv.refl _ := by
          intro e he
          have h0 : e 0 = 0 := by
            rcases Fin.eq_zero_or_eq_succ (e 0) with h0 | ⟨j, hj⟩
            · exact h0
            · have hj0 : j = 0 := Subsingleton.elim j 0
              have he0 : e 0 = 1 := by rw [hj, hj0]; rfl
              have he1' : e 1 = 0 := by
                rcases Fin.eq_zero_or_eq_succ (e 1) with h1 | ⟨j', hj'⟩
                · exact h1
                · have hj'0 : j' = 0 := Subsingleton.elim j' 0
                  have h11 : e 1 = 1 := by rw [hj', hj'0]; rfl
                  have := e.injective (he0.trans h11.symm)
                  contradiction
              have ht01 : minorMat A' k 0 1 = true := by rw [← he0]; exact he 0
              have ht10 : minorMat A' k 1 0 = true := by rw [← he1']; exact he 1
              exact False.elim (hnot ⟨ht01, ht10⟩)
          ext i
          fin_cases i
          · simp [h0]
          · rcases Fin.eq_zero_or_eq_succ (e 1) with h1 | ⟨j, hj⟩
            · have := e.injective (h0.trans h1.symm); contradiction
            · have hj0 : j = 0 := Subsingleton.elim j 0
              change (e 1).1 = 1
              rw [hj, hj0]; rfl
        dsimp only
        rw [hfix e1 he1, hfix e2 he2]
      have hle1 : matchings (minorMat A' k) ≤ 1 := by
        unfold matchings
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    intro i j
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact (hminor2 2).1
    · exact (hminor2 1).1
    · exact (hminor2 2).2
    · exact hdiag 1
    · exact (hminor2 0).1
    · exact (hminor2 1).2
    · exact (hminor2 0).2
    · exact hdiag 2
  unfold matchings
  have h1 : {e : Fin 3 ≃ Fin 3 // ∀ i, A' i (e i) = true} ≃ Equiv.Perm (Fin 3) :=
    Equiv.subtypeUnivEquiv (fun e i => hall i (e i))
  rw [Nat.card_congr h1, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

private lemma matchings_eq_six_of_eq_three {m : ℕ} (hm : m = 3) (A' : Fin m → Fin m → Bool)
    (hdiag : ∀ i, A' i i = true)
    (hmin : ∀ k : Fin m, 2 ≤ matchings (minorMat A' k)) :
    matchings A' = 6 := by
  subst hm
  exact matchings_three_eq_six A' hdiag hmin

/-! Section 5: Master Specification Theorem -/

theorem prep_spec (n : ℕ) (A : Fin n → Fin n → Bool)
    (hn : 2 ≤ n) (hdiag : ∀ i : Fin n, A i i = true) (hm2 : 2 ≤ matchings A) :
    (∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
      prep (encode A) = false :: encode B ∧ matchings B = matchings A + 1) ∨
    (∃ (m : ℕ) (A' : Fin m → Fin m → Bool),
      4 ≤ m ∧ (∀ i : Fin m, A' i i = true) ∧ 2 ≤ matchings A' ∧
      (∀ i j : Fin m, A' i j = true →
        ∃ e : Fin m ≃ Fin m, (∀ t, A' t (e t) = true) ∧ e i = j) ∧
      (∀ i : Fin m,
        ∃ e : Fin m ≃ Fin m, (∀ t, A' t (e t) = true) ∧ e i ≠ i) ∧
      (∀ k : Fin m, 2 ≤ matchings (fun (i j : Fin (m - 1)) =>
        A' (if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)
           (if _ : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩))) ∧
      prep (encode A) = true :: encode A' ∧ matchings A' = matchings A) := by
  have _ := hn
  set keep := keepOf A
  set m := keep.length
  set A' := prunedMat A
  set g' : GraphCtx := ((m, List.range m), flatOf A')
  set k0 := findUnitMinor g'
  have hA'_diag : ∀ i : Fin m, A' i i = true := prunedMat_diag A
  have hmA' : matchings A' = matchings A := matchings_prunedMat A hdiag
  have hmA'2 : 2 ≤ matchings A' := by omega
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hle1 : m ≤ 1 := by omega
    have := matchings_le_one_of_le_one A' hle1
    omega
  have hprep_unfold : prep (encode A) =
      if !decide (k0 = m) then
        [false] ++ (List.replicate m true ++ [true]) ++ [false] ++
          (List.replicate m true ++ [true]) ++ [false] ++
          dupFlat ((g', List.range (m + 1)), k0)
      else if decide (m = 3) then
        outSeven
      else
        [true] ++ List.replicate m true ++ [false] ++ List.replicate m true ++ [false] ++ flatOf A' := by
    unfold prep prepBody
    rw [parseInput_encode]
    have hlen_l : (List.replicate n true).length = n := List.length_replicate
    simp only [hlen_l]
    change (let keep0 := keepOf A
      let flatA'0 := pruneFlat ((n, List.range n), flatOf A)
      let mList := keep0.map fun _ => true
      let m0 := mList.length
      let rngM := List.range mList.length
      let g'0 : GraphCtx := ((m0, rngM), flatA'0)
      let k00 := findUnitMinor g'0
      let m1List := mList ++ [true]
      let rngP1 := List.range m1List.length
      if !decide (k00 = m0) then
        [false] ++ m1List ++ [false] ++ m1List ++ [false] ++ dupFlat ((g'0, rngP1), k00)
      else if decide (m0 = 3) then
        outSeven
      else
        [true] ++ mList ++ [false] ++ mList ++ [false] ++ flatA'0) = _
    dsimp only
    rw [pruneFlat_eq_flatOf A, map_const_true]
    simp only [List.length_replicate, List.length_append, List.length_singleton]
    rfl
  rcases findUnitMinor_spec A' with ⟨hk0_lt, hmc_false⟩ | ⟨hk0_eq, hmc_all⟩
  · left
    change k0 < m at hk0_lt
    have hne : k0 ≠ m := by omega
    let kf : Fin m := ⟨k0, hk0_lt⟩
    refine ⟨m + 1, m + 1, dupMat A' kf, ?_, ?_⟩
    · rw [hprep_unfold, if_pos (by simp [hne])]
      rw [dupFlat_eq_flatOf A' kf, encode_eq]
      have hrep : List.replicate m true ++ [true] = List.replicate (m + 1) true := by
        rw [List.replicate_succ']
      rw [hrep]
      simp [List.append_assoc]
    · rw [matchings_dupMat A' kf]
      rw [minorHasCycle_eq A' kf] at hmc_false
      have h1 : matchings (minorMat A' kf) = 1 :=
        matchings_eq_one_of_no_cycle (minorMat A' kf) (minorMat_diag A' hA'_diag kf) hmc_false
      omega
  · change k0 = m at hk0_eq
    have hmin2 : ∀ k : Fin m, 2 ≤ matchings (minorMat A' k) := by
      intro k
      have htr := hmc_all k
      rw [minorHasCycle_eq A' k] at htr
      exact two_le_matchings_of_has_cycle (minorMat A' k) (minorMat_diag A' hA'_diag k) htr
    by_cases hm3 : m = 3
    · left
      refine ⟨4, 4, matSeven, ?_, ?_⟩
      · rw [hprep_unfold, if_neg (by simp [hk0_eq]), if_pos (by simp [hm3])]
        exact outSeven_eq
      · rw [matchings_matSeven]
        have hmA'6 : matchings A' = 6 := matchings_eq_six_of_eq_three hm3 A' hA'_diag hmin2
        omega
    · right
      have hm_ne2 : m ≠ 2 := by
        intro hm2_eq
        let k00 : Fin m := ⟨0, by omega⟩
        have h2 := hmin2 k00
        have hle1 : matchings (minorMat A' k00) ≤ 1 :=
          matchings_le_one_of_le_one (minorMat A' k00) (by change m - 1 ≤ 1; omega)
        omega
      have hm4 : 4 ≤ m := by omega
      refine ⟨m, A', hm4, hA'_diag, hmA'2,
        prunedMat_edge_covered A hdiag, prunedMat_no_forced A hdiag, hmin2, ?_, hmA'⟩
      rw [hprep_unfold, if_neg (by simp [hk0_eq]), if_neg (by simp [hm3])]
      rw [encode_eq]
      simp [List.append_assoc]

end PrepMath

end OMA.P_mo_403860_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1.H1 :=
  ⟨OMA.P_mo_403860_R1_H2_R1_H1.PrepAlgo.prep,
   OMA.P_mo_403860_R1_H2_R1_H1.PrepAlgo.tm2_prep,
   OMA.P_mo_403860_R1_H2_R1_H1.PrepMath.prep_spec⟩
