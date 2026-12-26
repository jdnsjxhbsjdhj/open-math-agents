import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3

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

namespace GenFilterAlgo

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
abbrev PeelSt := List Bool × List Bool

def rowCols (p : (GraphCtx × List Bool) × ℕ) : List ℕ :=
  let g := p.1.1
  let actC := p.1.2
  let i := p.2
  g.1.2.filter fun j => actC[j]?.getD false && matGet g.1.1 g.2 i j

def unitRows (p : GraphCtx × PeelSt) : List ℕ :=
  let g := p.1
  let actR := p.2.1
  let actC := p.2.2
  g.1.2.filter fun i => actR[i]?.getD false && decide ((rowCols ((g, actC), i)).length = 1)

def peelStep (g : GraphCtx) (st : PeelSt) : PeelSt :=
  let us := unitRows (g, st)
  if decide (us.length = 0) then st
  else
    let i0 := us[0]?.getD 0
    let j0 := (rowCols ((g, st.2), i0))[0]?.getD 0
    (g.1.2.map fun i => st.1[i]?.getD false && !decide (i = i0),
     g.1.2.map fun j => st.2[j]?.getD false && !decide (j = j0))

lemma peelStep_length (g : GraphCtx) (st : PeelSt)
    (h1 : st.1.length = g.1.2.length) (h2 : st.2.length = g.1.2.length) :
    (peelStep g st).1.length = g.1.2.length ∧ (peelStep g st).2.length = g.1.2.length := by
  unfold peelStep
  dsimp only
  split_ifs <;> simp [h1, h2]

lemma foldl_peelStep_length (g : GraphCtx) (xs : List ℕ) (st : PeelSt)
    (h1 : st.1.length = g.1.2.length) (h2 : st.2.length = g.1.2.length) :
    (xs.foldl (fun s _ => peelStep g s) st).1.length = g.1.2.length ∧
    (xs.foldl (fun s _ => peelStep g s) st).2.length = g.1.2.length := by
  induction xs generalizing st with
  | nil => exact ⟨h1, h2⟩
  | cons _ xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1', h2'⟩ := peelStep_length g st h1 h2
    exact ih (peelStep g st) h1' h2'


def boolEq (a b : Bool) : Bool :=
  if a then b else !b

private lemma pt_boolEq {α : Type} [BitstringEncoding α] {a b : α → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => boolEq (a x) (b x)) :=
  isPolyTime_ite ha hb (pt_not hb)

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def allPairsOf {α : Type} (xs : List α) : List (α × α) :=
  xs.flatMap fun r => xs.map fun c => (r, c)

def allQuads (rng : List ℕ) : List Quad :=
  allPairsOf (allPairsOf rng)


abbrev Hex := Quad × (ℕ × ℕ)

def minor3IsUnit (p : GraphCtx × Hex) : Bool :=
  let g := p.1
  let r1 := p.2.1.1.1
  let r2 := p.2.1.1.2
  let c1 := p.2.1.2.1
  let c2 := p.2.1.2.2
  let r3 := p.2.2.1
  let c3 := p.2.2.2
  let actR0 := g.1.2.map fun i => !decide (i = r1) && !decide (i = r2) && !decide (i = r3)
  let actC0 := g.1.2.map fun j => !decide (j = c1) && !decide (j = c2) && !decide (j = c3)
  let stFin := g.1.2.foldl (fun st _ => peelStep g st) (actR0, actC0)
  decide ((stFin.1.filter fun b => b).length = 0)

lemma bitEncode_listNat_len_le (xs : List ℕ) (M : ℕ) (h : ∀ x ∈ xs, x ≤ M) :
    (bitEncode xs).length ≤ xs.length * (2 * (encodeNat M).length + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq, List.length_cons]
    have hx : (encodeNat x).length ≤ (encodeNat M).length :=
      encodeNat_length_mono (h x (List.mem_cons_self ..))
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    nlinarith

lemma bitEncode_listNat_len_le_N (xs : List ℕ) (M N : ℕ)
    (h : ∀ x ∈ xs, x ≤ M) (hM : (encodeNat M).length ≤ N) :
    (bitEncode xs).length ≤ xs.length * (2 * N + 1) := by
  have h1 := bitEncode_listNat_len_le xs M h
  have h2 : 2 * (encodeNat M).length + 1 ≤ 2 * N + 1 := by omega
  exact le_trans h1 (Nat.mul_le_mul_left _ h2)


def natGetCap (xs : List ℕ) (i n : ℕ) : ℕ :=
  let v := if decide (i + 1 ≤ xs.length) then xs[i]?.getD 0 else n
  if decide (v + 1 ≤ n) then v else n

lemma natGetCap_le (xs : List ℕ) (i n : ℕ) : natGetCap xs i n ≤ n := by
  unfold natGetCap
  generalize (if decide (i + 1 ≤ xs.length) then xs[i]?.getD 0 else n) = v
  dsimp only
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · exact le_refl n


private lemma pt_natGetCap {α : Type} [BitstringEncoding α]
    {fxs : α → List ℕ} {fi fn : α → ℕ}
    (hxs : IsPolyTime fxs) (hi : IsPolyTime fi) (hn : IsPolyTime fn) :
    IsPolyTime (fun x => natGetCap (fxs x) (fi x) (fn x)) := by
  have hv : IsPolyTime (fun x =>
      if decide (fi x + 1 ≤ (fxs x).length) then (fxs x)[fi x]?.getD 0 else fn x) :=
    isPolyTime_ite (pt_ltNat hi (pt_listLength hxs)) (pt_getD (0 : ℕ) hxs hi) hn
  exact isPolyTime_ite (pt_ltNat hv hn) hv hn

def findIdxStep (target defVal : ℕ) (st : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  (st.1 + 1, if decide (st.2 = defVal) && decide (x = target) then st.1 else st.2)

def findIdx (xs : List ℕ) (target defVal : ℕ) : ℕ :=
  (xs.foldl (findIdxStep target defVal) (0, defVal)).2

private lemma foldl_findIdxStep_inv (xs : List ℕ) (target defVal k res : ℕ) :
    let r := xs.foldl (findIdxStep target defVal) (k, res)
    r.1 = k + xs.length ∧ (r.2 = res ∨ (k ≤ r.2 ∧ r.2 < k + xs.length)) := by
  induction xs generalizing k res with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, findIdxStep]
    have h := ih (k + 1) (if decide (res = defVal) && decide (x = target) then k else res)
    refine ⟨by omega, ?_⟩
    rcases h.2 with heq | hrange
    · rw [heq]
      by_cases hc : res = defVal ∧ x = target
      · simp [hc]
      · have hcf : (decide (res = defVal) && decide (x = target)) = false := by
          cases h1 : decide (res = defVal) <;> cases h2 : decide (x = target) <;> simp_all
        simp [hcf]
    · right; omega

theorem isPolyTime_findIdx : IsPolyTime (fun p : (List ℕ × ℕ) × ℕ => findIdx p.1.1 p.1.2 p.2) := by
  let A := ℕ × ℕ
  let Q := (A × (ℕ × ℕ)) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hTgt := pt_fst (pt_fst (pt_fst hQ))
  have hDef := pt_snd (pt_fst (pt_fst hQ))
  have hIdx := pt_fst (pt_snd (pt_fst hQ))
  have hRes := pt_snd (pt_snd (pt_fst hQ))
  have hX := pt_snd hQ
  have hStep : IsPolyTime (fun q : Q => findIdxStep q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    isPolyTime_pair
      (pt_addNat hIdx (isPolyTime_const (1 : ℕ)))
      (isPolyTime_ite (pt_and (pt_eqNat hRes hDef) (pt_eqNat hX hTgt)) hIdx hRes)
  have hAId : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hInit : IsPolyTime (fun a : A => ((0 : ℕ), a.2)) :=
    isPolyTime_pair (isPolyTime_const (0 : ℕ)) (pt_snd hAId)
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
  have hFold : IsPolyTime (fun p : A × List ℕ =>
      p.2.foldl (fun st x => findIdxStep p.1.1 p.1.2 st x) (0, p.1.2)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hinv := foldl_findIdxStep_inv done a.1 a.2 0 a.2
    have hdone : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 := bitEncode_snd_le (a, done ++ rem)
      dsimp only [N] at *; omega
    have ha2 : (encodeNat a.2).length ≤ N := by
      have h1 := bitEncode_snd_le a
      have h2 := bitEncode_fst_le (a, done ++ rem)
      rw [bitEncode_nat_eq] at h1
      dsimp only [N] at *; omega
    set res := done.foldl (findIdxStep a.1 a.2) (0, a.2)
    change (bitEncode res).length ≤ B.eval N
    have hk_len : (encodeNat res.1).length ≤ N := by
      rw [hinv.1, zero_add]
      exact encodeNat_length_le_of_lt_two_pow _ N (lt_of_le_of_lt hdone Nat.lt_two_pow_self)
    have hr_len : (encodeNat res.2).length ≤ N := by
      rcases hinv.2 with heq | hrange
      · rw [heq]; exact ha2
      · have hlt : res.2 < N := by omega
        exact encodeNat_length_le_of_lt_two_pow _ N (lt_trans hlt Nat.lt_two_pow_self)
    rcases res with ⟨r1, r2⟩
    simp only [bitEncode_pair_len, bitEncode_nat_eq,
      B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only at hk_len hr_len
    omega
  have hPId : IsPolyTime (fun p : (List ℕ × ℕ) × ℕ => p) := isPolyTime_id
  have hPrep : IsPolyTime (fun p : (List ℕ × ℕ) × ℕ => ((p.1.2, p.2), p.1.1)) :=
    isPolyTime_pair (isPolyTime_pair (pt_snd (pt_fst hPId)) (pt_snd hPId)) (pt_fst (pt_fst hPId))
  exact pt_snd (isPolyTime_comp hPrep hFold)

private lemma pt_findIdx {α : Type} [BitstringEncoding α]
    {fxs : α → List ℕ} {ft fd : α → ℕ}
    (hxs : IsPolyTime fxs) (ht : IsPolyTime ft) (hd : IsPolyTime fd) :
    IsPolyTime (fun x => findIdx (fxs x) (ft x) (fd x)) :=
  isPolyTime_comp (β := (List ℕ × ℕ) × ℕ) (isPolyTime_pair (isPolyTime_pair hxs ht) hd) isPolyTime_findIdx

def listSet (rng xs : List ℕ) (idx val n : ℕ) : List ℕ :=
  rng.map fun i => if decide (i = idx) then val else natGetCap xs i n

lemma listSet_length (rng xs : List ℕ) (idx val n : ℕ) :
    (listSet rng xs idx val n).length = rng.length := by
  simp [listSet]

lemma listSet_mem_le (rng xs : List ℕ) (idx val n : ℕ) (hval : val ≤ n) :
    ∀ x ∈ listSet rng xs idx val n, x ≤ n := by
  intro x hx
  simp only [listSet, List.mem_map] at hx
  rcases hx with ⟨i, _, rfl⟩
  split_ifs
  · exact hval
  · exact natGetCap_le xs i n

private lemma pt_listSet {α : Type} [BitstringEncoding α]
    {fr fxs : α → List ℕ} {fi fv fn : α → ℕ}
    (hr : IsPolyTime fr) (hxs : IsPolyTime fxs)
    (hi : IsPolyTime fi) (hv : IsPolyTime fv) (hn : IsPolyTime fn) :
    IsPolyTime (fun x => listSet (fr x) (fxs x) (fi x) (fv x) (fn x)) := by
  have hId : IsPolyTime (fun q : α × ℕ => q) := isPolyTime_id
  have hA := pt_fst hId
  have hI := pt_snd hId
  have hg := isPolyTime_ite
    (pt_eqNat hI (isPolyTime_comp hA hi))
    (isPolyTime_comp hA hv)
    (pt_natGetCap (isPolyTime_comp hA hxs) hI (isPolyTime_comp hA hn))
  exact isPolyTime_mapCtx hr hg

/-! Component 3: BFS Alternating-Tree Relaxation -/

abbrev MatchCtx := (ℕ × List ℕ) × (List Bool × List ℕ)

def relaxScanStep (n : ℕ) (flatA : List Bool) (matchR parentR : List ℕ) (v acc vp : ℕ) : ℕ :=
  let pvp := natGetCap parentR vp n
  let mvp := natGetCap matchR vp n
  if decide (acc = n) && decide (pvp + 1 ≤ n) && decide (mvp + 1 ≤ n) && matGet n flatA mvp v
  then mvp else acc

lemma foldl_relaxScanStep_le (n : ℕ) (flatA : List Bool) (matchR parentR : List ℕ) (v : ℕ)
    (xs : List ℕ) (acc : ℕ) (hacc : acc ≤ n) :
    xs.foldl (relaxScanStep n flatA matchR parentR v) acc ≤ n := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons vp xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [relaxScanStep]
    split_ifs
    · exact natGetCap_le matchR vp n
    · exact hacc

def relaxEntry (ctx : MatchCtx) (parentR : List ℕ) (v : ℕ) : ℕ :=
  let n := ctx.1.1
  let rng := ctx.1.2
  let flatA := ctx.2.1
  let matchR := ctx.2.2
  let pv := natGetCap parentR v n
  if decide (pv + 1 ≤ n) then pv
  else rng.foldl (relaxScanStep n flatA matchR parentR v) n

lemma relaxEntry_le (ctx : MatchCtx) (parentR : List ℕ) (v : ℕ) :
    relaxEntry ctx parentR v ≤ ctx.1.1 := by
  dsimp only [relaxEntry]
  split_ifs
  · exact natGetCap_le parentR v ctx.1.1
  · exact foldl_relaxScanStep_le _ _ _ _ _ _ _ (le_refl _)

def relaxOnce (ctx : MatchCtx) (parentR : List ℕ) : List ℕ :=
  ctx.1.2.map fun v => relaxEntry ctx parentR v

lemma relaxOnce_length (ctx : MatchCtx) (parentR : List ℕ) :
    (relaxOnce ctx parentR).length = ctx.1.2.length := by
  simp [relaxOnce]

lemma relaxOnce_mem_le (ctx : MatchCtx) (parentR : List ℕ) :
    ∀ x ∈ relaxOnce ctx parentR, x ≤ ctx.1.1 := by
  intro x hx
  simp only [relaxOnce, List.mem_map] at hx
  rcases hx with ⟨v, _, rfl⟩
  exact relaxEntry_le ctx parentR v

theorem isPolyTime_relaxEntry :
    IsPolyTime (fun p : (MatchCtx × List ℕ) × ℕ => relaxEntry p.1.1 p.1.2 p.2) := by
  let A := (MatchCtx × List ℕ) × ℕ
  let Q := (A × ℕ) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hA := pt_fst (pt_fst hQ)
  have hCtx := pt_fst (pt_fst hA)
  have hN := pt_fst (pt_fst hCtx)
  have hFlat := pt_fst (pt_snd hCtx)
  have hMatch := pt_snd (pt_snd hCtx)
  have hPar := pt_snd (pt_fst hA)
  have hV := pt_snd hA
  have hAcc := pt_snd (pt_fst hQ)
  have hVp := pt_snd hQ
  have hPvp := pt_natGetCap hPar hVp hN
  have hMvp := pt_natGetCap hMatch hVp hN
  have hCond := pt_and (pt_and (pt_and (pt_eqNat hAcc hN) (pt_ltNat hPvp hN)) (pt_ltNat hMvp hN))
    (pt_matGet hN hFlat hMvp hV)
  have hStep : IsPolyTime (fun q : Q =>
      relaxScanStep q.1.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCond hMvp hAcc
  have hAId : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hInit : IsPolyTime (fun a : A => a.1.1.1.1) :=
    pt_fst (pt_fst (pt_fst (pt_fst hAId)))
  let B : Polynomial ℕ := Polynomial.X
  have hFold : IsPolyTime (fun p : A × List ℕ =>
      p.2.foldl (fun acc vp =>
        relaxScanStep p.1.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 acc vp) p.1.1.1.1.1) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro a done rem
    have hle := foldl_relaxScanStep_le a.1.1.1.1 a.1.1.2.1 a.1.1.2.2 a.1.2 a.2 done a.1.1.1.1 (le_refl _)
    have h1 : (encodeNat (done.foldl (relaxScanStep a.1.1.1.1 a.1.1.2.1 a.1.1.2.2 a.1.2 a.2) a.1.1.1.1)).length ≤
        (encodeNat a.1.1.1.1).length := encodeNat_length_mono hle
    have h2 : (encodeNat a.1.1.1.1).length ≤ (bitEncode (a, done ++ rem)).length := by
      have s1 := bitEncode_fst_le a.1.1.1
      have s2 := bitEncode_fst_le a.1.1
      have s3 := bitEncode_fst_le a.1
      have s4 := bitEncode_fst_le a
      have s5 := bitEncode_fst_le (a, done ++ rem)
      rw [bitEncode_nat_eq] at s1
      dsimp only at s5
      omega
    rw [bitEncode_nat_eq]
    simpa [B] using le_trans h1 h2
  have hN0 := pt_fst (pt_fst (pt_fst (pt_fst hAId)))
  have hRng0 := pt_snd (pt_fst (pt_fst (pt_fst hAId)))
  have hPar0 := pt_snd (pt_fst hAId)
  have hV0 := pt_snd hAId
  have hPv := pt_natGetCap hPar0 hV0 hN0
  have hScan := isPolyTime_comp (isPolyTime_pair hAId hRng0) hFold
  exact isPolyTime_ite (pt_ltNat hPv hN0) hPv hScan

theorem isPolyTime_relaxOnce :
    IsPolyTime (fun p : MatchCtx × List ℕ => relaxOnce p.1 p.2) := by
  have hId : IsPolyTime (fun p : MatchCtx × List ℕ => p) := isPolyTime_id
  exact isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hId))) isPolyTime_relaxEntry

def initParentR (ctx : MatchCtx) (u : ℕ) : List ℕ :=
  let n := ctx.1.1
  ctx.1.2.map fun v => if matGet n ctx.2.1 u v && decide (u + 1 ≤ n) then u else n

lemma initParentR_length (ctx : MatchCtx) (u : ℕ) :
    (initParentR ctx u).length = ctx.1.2.length := by
  simp [initParentR]

lemma initParentR_mem_le (ctx : MatchCtx) (u : ℕ) :
    ∀ x ∈ initParentR ctx u, x ≤ ctx.1.1 := by
  intro x hx
  simp only [initParentR, List.mem_map] at hx
  rcases hx with ⟨v, _, rfl⟩
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  · exact le_refl _

def buildParentR (ctx : MatchCtx) (u : ℕ) : List ℕ :=
  ctx.1.2.foldl (fun par _ => relaxOnce ctx par) (initParentR ctx u)

private lemma foldl_relaxOnce_inv (ctx : MatchCtx) (xs : List ℕ) (par : List ℕ)
    (hlen : par.length = ctx.1.2.length) (hmem : ∀ x ∈ par, x ≤ ctx.1.1) :
    (xs.foldl (fun p _ => relaxOnce ctx p) par).length = ctx.1.2.length ∧
    ∀ x ∈ xs.foldl (fun p _ => relaxOnce ctx p) par, x ≤ ctx.1.1 := by
  induction xs generalizing par with
  | nil => exact ⟨hlen, hmem⟩
  | cons _ xs ih =>
    simp only [List.foldl_cons]
    exact ih (relaxOnce ctx par) (relaxOnce_length ctx par) (relaxOnce_mem_le ctx par)

lemma buildParentR_length (ctx : MatchCtx) (u : ℕ) :
    (buildParentR ctx u).length = ctx.1.2.length :=
  (foldl_relaxOnce_inv ctx ctx.1.2 (initParentR ctx u)
    (initParentR_length ctx u) (initParentR_mem_le ctx u)).1

lemma buildParentR_mem_le (ctx : MatchCtx) (u : ℕ) :
    ∀ x ∈ buildParentR ctx u, x ≤ ctx.1.1 :=
  (foldl_relaxOnce_inv ctx ctx.1.2 (initParentR ctx u)
    (initParentR_length ctx u) (initParentR_mem_le ctx u)).2

theorem isPolyTime_buildParentR :
    IsPolyTime (fun p : MatchCtx × ℕ => buildParentR p.1 p.2) := by
  let A := MatchCtx × ℕ
  have hAId : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hInit : IsPolyTime (fun a : A => initParentR a.1 a.2) := by
    have hQ : IsPolyTime (fun q : A × ℕ => q) := isPolyTime_id
    have hCtx := pt_fst (pt_fst hQ)
    have hN := pt_fst (pt_fst hCtx)
    have hFlat := pt_fst (pt_snd hCtx)
    have hU := pt_snd (pt_fst hQ)
    have hV := pt_snd hQ
    have hg := isPolyTime_ite (pt_and (pt_matGet hN hFlat hU hV) (pt_ltNat hU hN)) hU hN
    exact isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hAId))) hg
  have hSId : IsPolyTime (fun q : (A × List ℕ) × ℕ => q) := isPolyTime_id
  have hStep : IsPolyTime (fun q : (A × List ℕ) × ℕ => relaxOnce q.1.1.1 q.1.2) :=
    isPolyTime_comp (isPolyTime_pair (pt_fst (pt_fst (pt_fst hSId))) (pt_snd (pt_fst hSId)))
      isPolyTime_relaxOnce
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.X
  have hFold : IsPolyTime (fun p : A × List ℕ =>
      p.2.foldl (fun par _ => relaxOnce p.1.1 par) (initParentR p.1.1 p.1.2)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hinv := foldl_relaxOnce_inv a.1 done (initParentR a.1 a.2)
      (initParentR_length a.1 a.2) (initParentR_mem_le a.1 a.2)
    have hrng : a.1.1.2.length ≤ N := by
      have s0 := list_length_le_bitEncode_length a.1.1.2
      have s1 := bitEncode_snd_le a.1.1
      have s2 := bitEncode_fst_le a.1
      have s3 := bitEncode_fst_le a
      have s4 := bitEncode_fst_le (a, done ++ rem)
      dsimp only [N] at *; omega
    have hn : (encodeNat a.1.1.1).length ≤ N := by
      have s1 := bitEncode_fst_le a.1.1
      have s2 := bitEncode_fst_le a.1
      have s3 := bitEncode_fst_le a
      have s4 := bitEncode_fst_le (a, done ++ rem)
      rw [bitEncode_nat_eq] at s1
      dsimp only [N] at *; omega
    have hlen := bitEncode_listNat_len_le_N _ a.1.1.1 N hinv.2 hn
    rw [hinv.1] at hlen
    have hmul : a.1.1.2.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hrng
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  exact isPolyTime_comp (isPolyTime_pair hAId (pt_snd (pt_fst (pt_fst hAId)))) hFold

/-! Component 4: Unmatched target search, path flip, outer matching loop -/

def findUnmatchedStep (n : ℕ) (matchR parentR : List ℕ) (acc v : ℕ) : ℕ :=
  if decide (acc = n) && decide (natGetCap matchR v n = n) &&
     decide (natGetCap parentR v n + 1 ≤ n) && decide (v + 1 ≤ n)
  then v else acc

lemma foldl_findUnmatchedStep_le (n : ℕ) (matchR parentR : List ℕ) (xs : List ℕ) (acc : ℕ)
    (hacc : acc ≤ n) :
    xs.foldl (findUnmatchedStep n matchR parentR) acc ≤ n := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons v xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [findUnmatchedStep]
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · exact hacc

def findUnmatched (ctx : MatchCtx) (parentR : List ℕ) : ℕ :=
  ctx.1.2.foldl (findUnmatchedStep ctx.1.1 ctx.2.2 parentR) ctx.1.1

lemma findUnmatched_le (ctx : MatchCtx) (parentR : List ℕ) :
    findUnmatched ctx parentR ≤ ctx.1.1 :=
  foldl_findUnmatchedStep_le _ _ _ _ _ (le_refl _)

theorem isPolyTime_findUnmatched :
    IsPolyTime (fun p : MatchCtx × List ℕ => findUnmatched p.1 p.2) := by
  let A := MatchCtx × List ℕ
  let Q := (A × ℕ) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hA := pt_fst (pt_fst hQ)
  have hN := pt_fst (pt_fst (pt_fst hA))
  have hMatch := pt_snd (pt_snd (pt_fst hA))
  have hPar := pt_snd hA
  have hAcc := pt_snd (pt_fst hQ)
  have hV := pt_snd hQ
  have hCond := pt_and (pt_and (pt_and (pt_eqNat hAcc hN)
    (pt_eqNat (pt_natGetCap hMatch hV hN) hN))
    (pt_ltNat (pt_natGetCap hPar hV hN) hN))
    (pt_ltNat hV hN)
  have hStep : IsPolyTime (fun q : Q => findUnmatchedStep q.1.1.1.1.1 q.1.1.1.2.2 q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCond hV hAcc
  have hAId : IsPolyTime (fun a : A => a) := isPolyTime_id
  let B : Polynomial ℕ := Polynomial.X
  have hFold : IsPolyTime (fun p : A × List ℕ =>
      p.2.foldl (findUnmatchedStep p.1.1.1.1 p.1.1.2.2 p.1.2) p.1.1.1.1) := by
    refine isPolyTime_foldlCtx (pt_fst (pt_fst (pt_fst hAId))) hStep B ?_
    intro a done rem
    have hle := foldl_findUnmatchedStep_le a.1.1.1 a.1.2.2 a.2 done a.1.1.1 (le_refl _)
    have h1 := encodeNat_length_mono hle
    have h2 : (encodeNat a.1.1.1).length ≤ (bitEncode (a, done ++ rem)).length := by
      have s1 := bitEncode_fst_le a.1.1
      have s2 := bitEncode_fst_le a.1
      have s3 := bitEncode_fst_le a
      have s4 := bitEncode_fst_le (a, done ++ rem)
      rw [bitEncode_nat_eq] at s1
      dsimp only at s4
      omega
    rw [bitEncode_nat_eq]
    simpa [B] using le_trans h1 h2
  exact isPolyTime_comp (isPolyTime_pair hAId (pt_snd (pt_fst (pt_fst hAId)))) hFold

def flipStep (ctx : MatchCtx) (parentR : List ℕ) (u : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  let n := ctx.1.1
  let rng := ctx.1.2
  let matchR := ctx.2.2
  let curV := st.1
  let matchCur := st.2
  if decide (curV = n) then (n, matchCur)
  else
    let x := natGetCap parentR curV n
    let rawNext := if decide (x = u) then n else findIdx matchR x n
    let nextV := if decide (rawNext + 1 ≤ n) then rawNext else n
    (nextV, listSet rng matchCur curV x n)

private lemma cap_le (a n : ℕ) : (if decide (a + 1 ≤ n) then a else n) ≤ n := by
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · exact le_refl n

private lemma flipStep_inv (ctx : MatchCtx) (parentR : List ℕ) (u : ℕ) (st : ℕ × List ℕ)
    (_hv : st.1 ≤ ctx.1.1) (hlen : st.2.length = ctx.1.2.length) (hmem : ∀ x ∈ st.2, x ≤ ctx.1.1) :
    (flipStep ctx parentR u st).1 ≤ ctx.1.1 ∧
    (flipStep ctx parentR u st).2.length = ctx.1.2.length ∧
    ∀ x ∈ (flipStep ctx parentR u st).2, x ≤ ctx.1.1 := by
  unfold flipStep
  by_cases h1 : decide (st.1 = ctx.1.1) = true
  · simp only [h1, ↓reduceIte]; exact ⟨le_refl _, hlen, hmem⟩
  · simp only [h1]
    exact ⟨cap_le _ _, listSet_length _ _ _ _ _, listSet_mem_le _ _ _ _ _ (natGetCap_le _ _ _)⟩

private lemma foldl_flipStep_inv (ctx : MatchCtx) (parentR : List ℕ) (u : ℕ) (xs : List ℕ)
    (st : ℕ × List ℕ) (hv : st.1 ≤ ctx.1.1) (hlen : st.2.length = ctx.1.2.length)
    (hmem : ∀ x ∈ st.2, x ≤ ctx.1.1) :
    (xs.foldl (fun s _ => flipStep ctx parentR u s) st).1 ≤ ctx.1.1 ∧
    (xs.foldl (fun s _ => flipStep ctx parentR u s) st).2.length = ctx.1.2.length ∧
    ∀ x ∈ (xs.foldl (fun s _ => flipStep ctx parentR u s) st).2, x ≤ ctx.1.1 := by
  induction xs generalizing st with
  | nil => exact ⟨hv, hlen, hmem⟩
  | cons _ xs ih =>
    simp only [List.foldl_cons]
    have h := flipStep_inv ctx parentR u st hv hlen hmem
    exact ih (flipStep ctx parentR u st) h.1 h.2.1 h.2.2

def flipPath (ctx : MatchCtx) (parentR : List ℕ) (u v0 : ℕ) : List ℕ :=
  let v0Cap := if decide (v0 + 1 ≤ ctx.1.1) then v0 else ctx.1.1
  let initM := ctx.1.2.map fun i => natGetCap ctx.2.2 i ctx.1.1
  (ctx.1.2.foldl (fun s _ => flipStep ctx parentR u s) (v0Cap, initM)).2

lemma flipPath_length (ctx : MatchCtx) (parentR : List ℕ) (u v0 : ℕ) :
    (flipPath ctx parentR u v0).length = ctx.1.2.length := by
  have h1 := cap_le v0 ctx.1.1
  have h2 : (ctx.1.2.map fun i => natGetCap ctx.2.2 i ctx.1.1).length = ctx.1.2.length := by simp
  have h3 : ∀ x ∈ ctx.1.2.map fun i => natGetCap ctx.2.2 i ctx.1.1, x ≤ ctx.1.1 := by
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact natGetCap_le _ _ _
  exact (foldl_flipStep_inv ctx parentR u ctx.1.2 _ h1 h2 h3).2.1

lemma flipPath_mem_le (ctx : MatchCtx) (parentR : List ℕ) (u v0 : ℕ) :
    ∀ x ∈ flipPath ctx parentR u v0, x ≤ ctx.1.1 := by
  have h1 := cap_le v0 ctx.1.1
  have h2 : (ctx.1.2.map fun i => natGetCap ctx.2.2 i ctx.1.1).length = ctx.1.2.length := by simp
  have h3 : ∀ x ∈ ctx.1.2.map fun i => natGetCap ctx.2.2 i ctx.1.1, x ≤ ctx.1.1 := by
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact natGetCap_le _ _ _
  exact (foldl_flipStep_inv ctx parentR u ctx.1.2 _ h1 h2 h3).2.2

theorem isPolyTime_flipPath :
    IsPolyTime (fun p : (MatchCtx × List ℕ) × (ℕ × ℕ) => flipPath p.1.1 p.1.2 p.2.1 p.2.2) := by
  let A := (MatchCtx × List ℕ) × (ℕ × ℕ)
  have hAId : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hInitV : IsPolyTime (fun a : A => if decide (a.2.2 + 1 ≤ a.1.1.1.1) then a.2.2 else a.1.1.1.1) :=
    isPolyTime_ite
      (pt_ltNat (pt_snd (pt_snd hAId)) (pt_fst (pt_fst (pt_fst (pt_fst hAId)))))
      (pt_snd (pt_snd hAId))
      (pt_fst (pt_fst (pt_fst (pt_fst hAId))))
  have hInitM : IsPolyTime (fun a : A => a.1.1.1.2.map fun i => natGetCap a.1.1.2.2 i a.1.1.1.1) := by
    have hQ : IsPolyTime (fun q : A × ℕ => q) := isPolyTime_id
    have hg := pt_natGetCap
      (pt_snd (pt_snd (pt_fst (pt_fst (pt_fst hQ)))))
      (pt_snd hQ)
      (pt_fst (pt_fst (pt_fst (pt_fst (pt_fst hQ)))))
    exact isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst (pt_fst hAId)))) hg
  have hInit := isPolyTime_pair hInitV hInitM
  let Q := (A × (ℕ × List ℕ)) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hA := pt_fst (pt_fst hQ)
  have hCtx := pt_fst (pt_fst hA)
  have hN := pt_fst (pt_fst hCtx)
  have hRng := pt_snd (pt_fst hCtx)
  have hMatch := pt_snd (pt_snd hCtx)
  have hPar := pt_snd (pt_fst hA)
  have hU := pt_fst (pt_snd hA)
  have hSt := pt_snd (pt_fst hQ)
  have hCurV := pt_fst hSt
  have hCurM := pt_snd hSt
  have hX := pt_natGetCap hPar hCurV hN
  have hRawNext := isPolyTime_ite (pt_eqNat hX hU) hN (pt_findIdx hMatch hX hN)
  have hNextV := isPolyTime_ite (pt_ltNat hRawNext hN) hRawNext hN
  have hNextM := pt_listSet hRng hCurM hCurV hX hN
  have hStep : IsPolyTime (fun q : Q => flipStep q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.2) :=
    isPolyTime_ite (pt_eqNat hCurV hN) (isPolyTime_pair hN hCurM) (isPolyTime_pair hNextV hNextM)
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : A × List ℕ =>
      p.2.foldl (fun s _ => flipStep p.1.1.1 p.1.1.2 p.1.2.1 s)
        (if decide (p.1.2.2 + 1 ≤ p.1.1.1.1.1) then p.1.2.2 else p.1.1.1.1.1,
         p.1.1.1.1.2.map fun i => natGetCap p.1.1.1.2.2 i p.1.1.1.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    set st0 : ℕ × List ℕ :=
      (if decide (a.2.2 + 1 ≤ a.1.1.1.1) then a.2.2 else a.1.1.1.1,
       a.1.1.1.2.map fun i => natGetCap a.1.1.2.2 i a.1.1.1.1)
    have hv0 : st0.1 ≤ a.1.1.1.1 := cap_le a.2.2 a.1.1.1.1
    have hm0 : st0.2.length = a.1.1.1.2.length := by simp [st0]
    have hm1 : ∀ x ∈ st0.2, x ≤ a.1.1.1.1 := by
      intro x hx; simp only [st0, List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; exact natGetCap_le _ _ _
    have hinv := foldl_flipStep_inv a.1.1 a.1.2 a.2.1 done st0 hv0 hm0 hm1
    have hn : (encodeNat a.1.1.1.1).length ≤ N := by
      have s1 := bitEncode_fst_le a.1.1.1
      have s2 := bitEncode_fst_le a.1.1
      have s3 := bitEncode_fst_le a.1
      have s4 := bitEncode_fst_le a
      have s5 := bitEncode_fst_le (a, done ++ rem)
      rw [bitEncode_nat_eq] at s1
      dsimp only [N] at *; omega
    have hrng : a.1.1.1.2.length ≤ N := by
      have s0 := list_length_le_bitEncode_length a.1.1.1.2
      have s1 := bitEncode_snd_le a.1.1.1
      have s2 := bitEncode_fst_le a.1.1
      have s3 := bitEncode_fst_le a.1
      have s4 := bitEncode_fst_le a
      have s5 := bitEncode_fst_le (a, done ++ rem)
      dsimp only [N] at *; omega
    set res := done.foldl (fun s _ => flipStep a.1.1 a.1.2 a.2.1 s) st0
    change (bitEncode res).length ≤ B.eval N
    have hlenV : (encodeNat res.1).length ≤ N := le_trans (encodeNat_length_mono hinv.1) hn
    have hlenM := bitEncode_listNat_len_le_N res.2 a.1.1.1.1 N hinv.2.2 hn
    rw [hinv.2.1] at hlenM
    have hmul : a.1.1.1.2.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ hrng
    rcases res with ⟨r1, r2⟩
    simp only [bitEncode_pair_len, bitEncode_nat_eq,
      B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only at hlenV hlenM
    nlinarith
  exact pt_snd (isPolyTime_comp (isPolyTime_pair hAId (pt_snd (pt_fst (pt_fst (pt_fst hAId))))) hFold)


def augmentStep (g : GraphCtx) (st : Bool × List ℕ) (u : ℕ) : Bool × List ℕ :=
  if !st.1 then (false, st.2)
  else
    let ctx : MatchCtx := (g.1, (g.2, st.2))
    let par := buildParentR ctx u
    let v0 := findUnmatched ctx par
    if decide (v0 = g.1.1) then (false, st.2)
    else (true, flipPath ctx par u v0)

private lemma augmentStep_inv (g : GraphCtx) (st : Bool × List ℕ) (u : ℕ)
    (hlen : st.2.length = g.1.2.length) (hmem : ∀ x ∈ st.2, x ≤ g.1.1) :
    (augmentStep g st u).2.length = g.1.2.length ∧
    ∀ x ∈ (augmentStep g st u).2, x ≤ g.1.1 := by
  dsimp only [augmentStep]
  split_ifs
  · exact ⟨hlen, hmem⟩
  · exact ⟨hlen, hmem⟩
  · exact ⟨flipPath_length _ _ _ _, flipPath_mem_le _ _ _ _⟩

private lemma foldl_augmentStep_inv (g : GraphCtx) (xs : List ℕ) (st : Bool × List ℕ)
    (hlen : st.2.length = g.1.2.length) (hmem : ∀ x ∈ st.2, x ≤ g.1.1) :
    (xs.foldl (augmentStep g) st).2.length = g.1.2.length ∧
    ∀ x ∈ (xs.foldl (augmentStep g) st).2, x ≤ g.1.1 := by
  induction xs generalizing st with
  | nil => exact ⟨hlen, hmem⟩
  | cons u xs ih =>
    simp only [List.foldl_cons]
    have h := augmentStep_inv g st u hlen hmem
    exact ih (augmentStep g st u) h.1 h.2

def findMatching (g : GraphCtx) : Bool × List ℕ :=
  g.1.2.foldl (augmentStep g) (true, g.1.2.map fun _ => g.1.1)

theorem isPolyTime_findMatching : IsPolyTime findMatching := by
  let Q := (GraphCtx × (Bool × List ℕ)) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hG := pt_fst (pt_fst hQ)
  have hN := pt_fst (pt_fst hG)
  have hSt := pt_snd (pt_fst hQ)
  have hOk := pt_fst hSt
  have hM := pt_snd hSt
  have hU := pt_snd hQ
  have hCtx : IsPolyTime (fun q : Q => (q.1.1.1, (q.1.1.2, q.1.2.2))) :=
    isPolyTime_pair (pt_fst hG) (isPolyTime_pair (pt_snd hG) hM)
  have hPar := isPolyTime_comp (isPolyTime_pair hCtx hU) isPolyTime_buildParentR
  have hV0 := isPolyTime_comp (isPolyTime_pair hCtx hPar) isPolyTime_findUnmatched
  have hFlip := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hCtx hPar) (isPolyTime_pair hU hV0))
    isPolyTime_flipPath
  have hStep : IsPolyTime (fun q : Q => augmentStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite (pt_not hOk)
      (isPolyTime_pair (isPolyTime_const false) hM)
      (isPolyTime_ite (pt_eqNat hV0 hN)
        (isPolyTime_pair (isPolyTime_const false) hM)
        (isPolyTime_pair (isPolyTime_const true) hFlip))
  have hGId : IsPolyTime (fun g : GraphCtx => g) := isPolyTime_id
  have hInit : IsPolyTime (fun g : GraphCtx => (true, g.1.2.map fun _ => g.1.1)) := by
    have hGQ : IsPolyTime (fun q : GraphCtx × ℕ => q) := isPolyTime_id
    exact isPolyTime_pair (isPolyTime_const true)
      (isPolyTime_mapCtx (γ := ℕ) (pt_snd (pt_fst hGId)) (pt_fst (pt_fst (pt_fst hGQ))))
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.X + Polynomial.C 3
  have hFold : IsPolyTime (fun p : GraphCtx × List ℕ =>
      p.2.foldl (augmentStep p.1) (true, p.1.1.2.map fun _ => p.1.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro g done rem
    let N := (bitEncode (g, done ++ rem)).length
    have hm0 : (g.1.2.map fun _ => g.1.1).length = g.1.2.length := by simp
    have hm1 : ∀ x ∈ g.1.2.map fun _ => g.1.1, x ≤ g.1.1 := by
      intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; exact le_refl _
    have hinv := foldl_augmentStep_inv g done (true, g.1.2.map fun _ => g.1.1) hm0 hm1
    have hn : (encodeNat g.1.1).length ≤ N := by
      have s1 := bitEncode_fst_le g.1
      have s2 := bitEncode_fst_le g
      have s3 := bitEncode_fst_le (g, done ++ rem)
      rw [bitEncode_nat_eq] at s1
      dsimp only [N] at *; omega
    have hrng : g.1.2.length ≤ N := by
      have s0 := list_length_le_bitEncode_length g.1.2
      have s1 := bitEncode_snd_le g.1
      have s2 := bitEncode_fst_le g
      have s3 := bitEncode_fst_le (g, done ++ rem)
      dsimp only [N] at *; omega
    set res := done.foldl (augmentStep g) (true, g.1.2.map fun _ => g.1.1)
    change (bitEncode res).length ≤ B.eval N
    have hlenM := bitEncode_listNat_len_le_N res.2 g.1.1 N hinv.2 hn
    rw [hinv.1] at hlenM
    have hmul : g.1.2.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ hrng
    rcases res with ⟨r1, r2⟩
    simp only [bitEncode_pair_len, bitEncode_bool_len,
      B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only at hlenM
    nlinarith
  exact isPolyTime_comp (β := GraphCtx × List ℕ) (isPolyTime_pair hGId (pt_snd (pt_fst hGId))) hFold

/-! Component 5: Column Permutation & Warshall Cycle Check -/


theorem isPolyTime_rowCols : IsPolyTime rowCols := by
  let P := (GraphCtx × List Bool) × ℕ
  let Q := P × ℕ
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hG := pt_fst (pt_fst (pt_fst hQ))
  have hActC := pt_snd (pt_fst (pt_fst hQ))
  have hI := pt_snd (pt_fst hQ)
  have hJ := pt_snd hQ
  have hPred := pt_and (pt_getD false hActC hJ) (pt_matGet (pt_fst (pt_fst hG)) (pt_snd hG) hI hJ)
  exact isPolyTime_filterCtx (pt_snd (pt_fst (pt_fst (pt_fst hP)))) hPred

theorem isPolyTime_unitRows : IsPolyTime unitRows := by
  let P := GraphCtx × PeelSt
  let Q := P × ℕ
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hG := pt_fst (pt_fst hQ)
  have hActR := pt_fst (pt_snd (pt_fst hQ))
  have hActC := pt_snd (pt_snd (pt_fst hQ))
  have hI := pt_snd hQ
  have hRC : IsPolyTime (fun q : Q => rowCols ((q.1.1, q.1.2.2), q.2)) :=
    isPolyTime_comp (β := (GraphCtx × List Bool) × ℕ)
      (isPolyTime_pair (isPolyTime_pair hG hActC) hI) isPolyTime_rowCols
  have hPred := pt_and (pt_getD false hActR hI)
    (pt_eqNat (pt_listLength hRC) (isPolyTime_const (1 : ℕ)))
  exact isPolyTime_filterCtx (pt_snd (pt_fst (pt_fst hP))) hPred

theorem isPolyTime_peelStep : IsPolyTime (fun p : GraphCtx × PeelSt => peelStep p.1 p.2) := by
  let P := GraphCtx × PeelSt
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hG := pt_fst hP
  have hSt := pt_snd hP
  have hActC := pt_snd hSt
  have hUs : IsPolyTime (fun p : P => unitRows p) := isPolyTime_unitRows
  have hI0 := pt_getD (0 : ℕ) hUs (isPolyTime_const (0 : ℕ))
  have hRC : IsPolyTime (fun p : P => rowCols ((p.1, p.2.2), (unitRows p)[0]?.getD 0)) :=
    isPolyTime_comp (β := (GraphCtx × List Bool) × ℕ)
      (isPolyTime_pair (isPolyTime_pair hG hActC) hI0) isPolyTime_rowCols
  have hJ0 := pt_getD (0 : ℕ) hRC (isPolyTime_const (0 : ℕ))
  let A := P × (ℕ × ℕ)
  have hA : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hAI : IsPolyTime (fun q : A × ℕ => q) := isPolyTime_id
  have hMapR : IsPolyTime (fun a : A =>
      a.1.1.1.2.map fun i => a.1.2.1[i]?.getD false && !decide (i = a.2.1)) :=
    isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst (pt_fst hA))))
      (pt_and (pt_getD false (pt_fst (pt_snd (pt_fst (pt_fst hAI)))) (pt_snd hAI))
              (pt_not (pt_eqNat (pt_snd hAI) (pt_fst (pt_snd (pt_fst hAI))))))
  have hMapC : IsPolyTime (fun a : A =>
      a.1.1.1.2.map fun j => a.1.2.2[j]?.getD false && !decide (j = a.2.2)) :=
    isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst (pt_fst hA))))
      (pt_and (pt_getD false (pt_snd (pt_snd (pt_fst (pt_fst hAI)))) (pt_snd hAI))
              (pt_not (pt_eqNat (pt_snd hAI) (pt_snd (pt_snd (pt_fst hAI))))))
  have hNext := isPolyTime_comp (β := A)
    (isPolyTime_pair hP (isPolyTime_pair hI0 hJ0)) (isPolyTime_pair hMapR hMapC)
  exact isPolyTime_ite (pt_eqNat (pt_listLength hUs) (isPolyTime_const (0 : ℕ))) hSt hNext


theorem isPolyTime_allPairsOf {α : Type} [BitstringEncoding α] :
    IsPolyTime (allPairsOf (α := α)) := by
  have hId : IsPolyTime (fun xs : List α => xs) := isPolyTime_id
  have h1 : IsPolyTime (fun q : List α × α => q) := isPolyTime_id
  have h2 : IsPolyTime (fun q : (List α × α) × α => q) := isPolyTime_id
  have hMid : IsPolyTime (fun q : List α × α => q.1.map fun c => (q.2, c)) :=
    isPolyTime_mapCtx (pt_fst h1) (isPolyTime_pair (pt_snd (pt_fst h2)) (pt_snd h2))
  exact isPolyTime_flatMapCtx hId hMid

theorem isPolyTime_allQuads : IsPolyTime allQuads :=
  isPolyTime_comp (β := List (ℕ × ℕ))
    (isPolyTime_allPairsOf (α := ℕ))
    (isPolyTime_allPairsOf (α := ℕ × ℕ))


theorem isPolyTime_minor3IsUnit : IsPolyTime minor3IsUnit := by
  let P := GraphCtx × Hex
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hPI : IsPolyTime (fun q : P × ℕ => q) := isPolyTime_id
  have hHx := pt_snd (pt_fst hPI)
  have hQd := pt_fst hHx
  have hR1 := pt_fst (pt_fst hQd)
  have hR2 := pt_snd (pt_fst hQd)
  have hC1 := pt_fst (pt_snd hQd)
  have hC2 := pt_snd (pt_snd hQd)
  have hR3 := pt_fst (pt_snd hHx)
  have hC3 := pt_snd (pt_snd hHx)
  have hI := pt_snd hPI
  have hInitR : IsPolyTime (fun p : P =>
      p.1.1.2.map fun i => !decide (i = p.2.1.1.1) && !decide (i = p.2.1.1.2) && !decide (i = p.2.2.1)) :=
    isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hP)))
      (pt_and (pt_and (pt_not (pt_eqNat hI hR1)) (pt_not (pt_eqNat hI hR2))) (pt_not (pt_eqNat hI hR3)))
  have hInitC : IsPolyTime (fun p : P =>
      p.1.1.2.map fun j => !decide (j = p.2.1.2.1) && !decide (j = p.2.1.2.2) && !decide (j = p.2.2.2)) :=
    isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hP)))
      (pt_and (pt_and (pt_not (pt_eqNat hI hC1)) (pt_not (pt_eqNat hI hC2))) (pt_not (pt_eqNat hI hC3)))
  have hInit := isPolyTime_pair hInitR hInitC
  let Q := (P × PeelSt) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hStep : IsPolyTime (fun q : Q => peelStep q.1.1.1 q.1.2) :=
    isPolyTime_comp (β := GraphCtx × PeelSt)
      (isPolyTime_pair (pt_fst (pt_fst (pt_fst hQ))) (pt_snd (pt_fst hQ)))
      isPolyTime_peelStep
  let B : Polynomial ℕ := Polynomial.C 9 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun q : P × List ℕ =>
      q.2.foldl (fun st _ => peelStep q.1.1 st)
        (q.1.1.1.2.map fun i => !decide (i = q.1.2.1.1.1) && !decide (i = q.1.2.1.1.2) && !decide (i = q.1.2.2.1),
         q.1.1.1.2.map fun j => !decide (j = q.1.2.1.2.1) && !decide (j = q.1.2.1.2.2) && !decide (j = q.1.2.2.2))) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro p done rem
    let N := (bitEncode (p, done ++ rem)).length
    have hlen := foldl_peelStep_length p.1 done
      (p.1.1.2.map fun i => !decide (i = p.2.1.1.1) && !decide (i = p.2.1.1.2) && !decide (i = p.2.2.1),
       p.1.1.2.map fun j => !decide (j = p.2.1.2.1) && !decide (j = p.2.1.2.2) && !decide (j = p.2.2.2))
      (by simp) (by simp)
    have hrng : p.1.1.2.length ≤ N := by
      have s0 := list_length_le_bitEncode_length p.1.1.2
      have s1 := bitEncode_snd_le p.1.1
      have s2 := bitEncode_fst_le p.1
      have s3 := bitEncode_fst_le p
      have s4 := bitEncode_fst_le (p, done ++ rem)
      dsimp only [N] at *; omega
    set res := done.foldl (fun st _ => peelStep p.1 st)
      (p.1.1.2.map fun i => !decide (i = p.2.1.1.1) && !decide (i = p.2.1.1.2) && !decide (i = p.2.2.1),
       p.1.1.2.map fun j => !decide (j = p.2.1.2.1) && !decide (j = p.2.1.2.2) && !decide (j = p.2.2.2))
    change (bitEncode res).length ≤ B.eval N
    rw [bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len, hlen.1, hlen.2]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hStFin := isPolyTime_comp (β := P × List ℕ)
    (isPolyTime_pair hP (pt_snd (pt_fst (pt_fst hP)))) hFold
  have hFilt := isPolyTime_comp (β := List Bool) (pt_fst hStFin)
    (isPolyTime_filter (isPolyTime_id (α := Bool)))
  exact pt_eqNat (pt_listLength hFilt) (isPolyTime_const (0 : ℕ))

def minor3Keep (rng : List ℕ) (a b c : ℕ) : List ℕ :=
  rng.filter fun x => !decide (x = a) && !decide (x = b) && !decide (x = c)

def minor3Ctx (p : GraphCtx × Hex) : GraphCtx :=
  let m := p.1.1.1
  let rng := p.1.1.2
  let flatA := p.1.2
  let r1 := p.2.1.1.1
  let r2 := p.2.1.1.2
  let c1 := p.2.1.2.1
  let c2 := p.2.1.2.2
  let r3 := p.2.2.1
  let c3 := p.2.2.2
  let rs := minor3Keep rng r1 r2 r3
  let cs := minor3Keep rng c1 c2 c3
  let flatSub := rs.flatMap fun i => cs.map fun j => matGet m flatA i j
  ((rs.length, List.range rs.length), flatSub)

def minor3IsZero (p : GraphCtx × Hex) : Bool :=
  !(findMatching (minor3Ctx p)).1

theorem isPolyTime_minor3Keep :
    IsPolyTime (fun p : List ℕ × ((ℕ × ℕ) × ℕ) => minor3Keep p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  let P := List ℕ × ((ℕ × ℕ) × ℕ)
  let Q := P × ℕ
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hX := pt_snd hQ
  have hT := pt_snd (pt_fst hQ)
  have hA := pt_fst (pt_fst hT)
  have hB := pt_snd (pt_fst hT)
  have hC := pt_snd hT
  exact isPolyTime_filterCtx (pt_fst hP)
    (pt_and (pt_and (pt_not (pt_eqNat hX hA)) (pt_not (pt_eqNat hX hB))) (pt_not (pt_eqNat hX hC)))

theorem isPolyTime_minor3Ctx : IsPolyTime minor3Ctx := by
  let P := GraphCtx × Hex
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hG := pt_fst hP
  have hRng := pt_snd (pt_fst hG)
  have hHx := pt_snd hP
  have hRs : IsPolyTime (fun p : P => minor3Keep p.1.1.2 p.2.1.1.1 p.2.1.1.2 p.2.2.1) :=
    isPolyTime_comp (β := List ℕ × ((ℕ × ℕ) × ℕ))
      (isPolyTime_pair hRng (isPolyTime_pair (pt_fst (pt_fst hHx)) (pt_fst (pt_snd hHx))))
      isPolyTime_minor3Keep
  have hCs : IsPolyTime (fun p : P => minor3Keep p.1.1.2 p.2.1.2.1 p.2.1.2.2 p.2.2.2) :=
    isPolyTime_comp (β := List ℕ × ((ℕ × ℕ) × ℕ))
      (isPolyTime_pair hRng (isPolyTime_pair (pt_snd (pt_fst hHx)) (pt_snd (pt_snd hHx))))
      isPolyTime_minor3Keep
  let A := P × (List ℕ × List ℕ)
  have hA : IsPolyTime (fun a : A => a) := isPolyTime_id
  have hAI : IsPolyTime (fun q : A × ℕ => q) := isPolyTime_id
  have hQ : IsPolyTime (fun q : (A × ℕ) × ℕ => q) := isPolyTime_id
  have hBase := pt_fst (pt_fst hQ)
  have hM := pt_fst (pt_fst (pt_fst (pt_fst hBase)))
  have hFlat := pt_snd (pt_fst (pt_fst hBase))
  have hI := pt_snd (pt_fst hQ)
  have hJ := pt_snd hQ
  have hMid := isPolyTime_mapCtx (pt_snd (pt_snd (pt_fst hAI))) (pt_matGet hM hFlat hI hJ)
  have hFlatSub := isPolyTime_comp (β := A)
    (isPolyTime_pair hP (isPolyTime_pair hRs hCs))
    (isPolyTime_flatMapCtx (pt_fst (pt_snd hA)) hMid)
  exact isPolyTime_pair (isPolyTime_pair (pt_listLength hRs) (pt_listIndices hRs)) hFlatSub

theorem isPolyTime_minor3IsZero : IsPolyTime minor3IsZero :=
  pt_not (pt_fst (isPolyTime_comp (β := GraphCtx) isPolyTime_minor3Ctx isPolyTime_findMatching))


abbrev T3Cand := Bool × Quad

def allT3Cands (rng : List ℕ) : List T3Cand :=
  (allQuads rng).map (fun q => (false, q)) ++ (allQuads rng).map (fun q => (true, q))

theorem isPolyTime_allT3Cands : IsPolyTime allT3Cands :=
  pt_append
    (isPolyTime_comp (β := List Quad) isPolyTime_allQuads
      (isPolyTime_map (isPolyTime_pair (isPolyTime_const false) isPolyTime_id)))
    (isPolyTime_comp (β := List Quad) isPolyTime_allQuads
      (isPolyTime_map (isPolyTime_pair (isPolyTime_const true) isPolyTime_id)))

def p2Algo (m : ℕ) (flatA : List Bool) (a b j k : ℕ) : ℕ :=
  (if matGet m flatA a j && matGet m flatA b k then 1 else 0) +
  (if matGet m flatA a k && matGet m flatA b j then 1 else 0)

private lemma pt_p2Algo {α : Type} [BitstringEncoding α]
    {fm : α → ℕ} {ff : α → List Bool} {fa fb fj fk : α → ℕ}
    (hm : IsPolyTime fm) (hf : IsPolyTime ff)
    (ha : IsPolyTime fa) (hb : IsPolyTime fb) (hj : IsPolyTime fj) (hk : IsPolyTime fk) :
    IsPolyTime (fun x => p2Algo (fm x) (ff x) (fa x) (fb x) (fj x) (fk x)) :=
  pt_addNat
    (isPolyTime_ite (pt_and (pt_matGet hm hf ha hj) (pt_matGet hm hf hb hk))
      (isPolyTime_const (1 : ℕ)) (isPolyTime_const (0 : ℕ)))
    (isPolyTime_ite (pt_and (pt_matGet hm hf ha hk) (pt_matGet hm hf hb hj))
      (isPolyTime_const (1 : ℕ)) (isPolyTime_const (0 : ℕ)))

def transposeFlat (p : (ℕ × List ℕ) × List Bool) : List Bool :=
  let n := p.1.1
  let rng := p.1.2
  let flat := p.2
  rng.flatMap fun i => rng.map fun j => matGet n flat j i

theorem isPolyTime_transposeFlat : IsPolyTime transposeFlat := by
  let P := (ℕ × List ℕ) × List Bool
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hPI : IsPolyTime (fun q : P × ℕ => q) := isPolyTime_id
  have hQ : IsPolyTime (fun q : (P × ℕ) × ℕ => q) := isPolyTime_id
  have hBase := pt_fst (pt_fst hQ)
  have hN := pt_fst (pt_fst hBase)
  have hFlat := pt_snd hBase
  have hI := pt_snd (pt_fst hQ)
  have hJ := pt_snd hQ
  have hMid := isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hPI))) (pt_matGet hN hFlat hJ hI)
  exact isPolyTime_flatMapCtx (pt_snd (pt_fst hP)) hMid

def g3Flat (p : (GraphCtx × List ℕ) × T3Cand) : List Bool :=
  let m := p.1.1.1.1
  let flatM := p.1.1.2
  let rngP1 := p.1.2
  let t := p.2.1
  let r1 := p.2.2.1.1
  let r2 := p.2.2.1.2
  let r3 := p.2.2.2.1
  let cp := p.2.2.2.2
  rngP1.flatMap fun i => rngP1.map fun j =>
    if decide (i + 1 ≤ m) then
      if decide (j + 1 ≤ m) then
        if (if t then decide (i = r2) else decide (i = r1) || decide (i = r3)) && decide (j = cp) then false
        else matGet m flatM i j
      else if t then decide (i = r1) || decide (i = r3) else decide (i = r2)
    else
      if decide (j + 1 ≤ m) then decide (j = cp) else true

theorem isPolyTime_g3Flat : IsPolyTime g3Flat := by
  let P := (GraphCtx × List ℕ) × T3Cand
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hPI : IsPolyTime (fun q : P × ℕ => q) := isPolyTime_id
  have hQ : IsPolyTime (fun q : (P × ℕ) × ℕ => q) := isPolyTime_id
  have hBase := pt_fst (pt_fst hQ)
  have hG := pt_fst (pt_fst hBase)
  have hM := pt_fst (pt_fst hG)
  have hFlat := pt_snd hG
  have hCand := pt_snd hBase
  have hT := pt_fst hCand
  have hQd := pt_snd hCand
  have hR1 := pt_fst (pt_fst hQd)
  have hR2 := pt_snd (pt_fst hQd)
  have hR3 := pt_fst (pt_snd hQd)
  have hCp := pt_snd (pt_snd hQd)
  have hI := pt_snd (pt_fst hQ)
  have hJ := pt_snd hQ
  have hDelRow := isPolyTime_ite hT (pt_eqNat hI hR2) (pt_or (pt_eqNat hI hR1) (pt_eqNat hI hR3))
  have hAddRow := isPolyTime_ite hT (pt_or (pt_eqNat hI hR1) (pt_eqNat hI hR3)) (pt_eqNat hI hR2)
  have hInner :=
    isPolyTime_ite (pt_ltNat hI hM)
      (isPolyTime_ite (pt_ltNat hJ hM)
        (isPolyTime_ite (pt_and hDelRow (pt_eqNat hJ hCp))
          (isPolyTime_const false)
          (pt_matGet hM hFlat hI hJ))
        hAddRow)
      (isPolyTime_ite (pt_ltNat hJ hM) (pt_eqNat hJ hCp) (isPolyTime_const true))
  have hMid := isPolyTime_mapCtx (pt_snd (pt_fst (pt_fst hPI))) hInner
  exact isPolyTime_flatMapCtx (pt_snd (pt_fst hP)) hMid

def t3BadPairs (p : GraphCtx × Quad) : List (ℕ × ℕ) :=
  let g := p.1
  let m := g.1.1
  let rng := g.1.2
  let flatA := g.2
  let r1 := p.2.1.1
  let r2 := p.2.1.2
  let r3 := p.2.2.1
  let cp := p.2.2.2
  (allPairsOf rng).filter fun jk =>
    let j := jk.1
    let k := jk.2
    let lhs := p2Algo m flatA r2 r3 j k + p2Algo m flatA r1 r2 j k
    let rhs := p2Algo m flatA r1 r3 j k
    !decide (j = cp) && !decide (k = cp) && decide (j + 1 ≤ k) &&
      !decide (lhs = rhs) &&
      !minor3IsZero (g, (((r1, r2), (cp, j)), (r3, k)))

theorem isPolyTime_t3BadPairs : IsPolyTime t3BadPairs := by
  let P := GraphCtx × Quad
  let Q := P × (ℕ × ℕ)
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hG := pt_fst (pt_fst hQ)
  have hM := pt_fst (pt_fst hG)
  have hFlat := pt_snd hG
  have hQd := pt_snd (pt_fst hQ)
  have hR1 := pt_fst (pt_fst hQd)
  have hR2 := pt_snd (pt_fst hQd)
  have hR3 := pt_fst (pt_snd hQd)
  have hCp := pt_snd (pt_snd hQd)
  have hJK := pt_snd hQ
  have hJ := pt_fst hJK
  have hK := pt_snd hJK
  have hSub : IsPolyTime (fun q : Q =>
      (q.1.1, (((q.1.2.1.1, q.1.2.1.2), (q.1.2.2.2, q.2.1)), (q.1.2.2.1, q.2.2)))) :=
    isPolyTime_pair hG
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hR1 hR2) (isPolyTime_pair hCp hJ))
        (isPolyTime_pair hR3 hK))
  have hNZ := pt_not (isPolyTime_comp (β := GraphCtx × Hex) hSub isPolyTime_minor3IsZero)
  have hLhs := pt_addNat (pt_p2Algo hM hFlat hR2 hR3 hJ hK) (pt_p2Algo hM hFlat hR1 hR2 hJ hK)
  have hRhs := pt_p2Algo hM hFlat hR1 hR3 hJ hK
  have hPred :=
    pt_and
      (pt_and
        (pt_and
          (pt_and (pt_not (pt_eqNat hJ hCp)) (pt_not (pt_eqNat hK hCp)))
          (pt_ltNat hJ hK))
        (pt_not (pt_eqNat hLhs hRhs)))
      hNZ
  exact isPolyTime_filterCtx
    (isPolyTime_comp (β := List ℕ) (pt_snd (pt_fst (pt_fst hP))) (isPolyTime_allPairsOf (α := ℕ)))
    hPred

def t3Cond (p : GraphCtx × T3Cand) : Bool :=
  let g := p.1
  let m := g.1.1
  let flatA := g.2
  let t := p.2.1
  let q := p.2.2
  let r1 := q.1.1
  let r2 := q.1.2
  let r3 := q.2.1
  let cp := q.2.2
  let bad := t3BadPairs (g, q)
  let jk0 := bad[0]?.getD (0, 0)
  let j0 := jk0.1
  let k0 := jk0.2
  let lhs0 := p2Algo m flatA r2 r3 j0 k0 + p2Algo m flatA r1 r2 j0 k0
  let rhs0 := p2Algo m flatA r1 r3 j0 k0
  !decide (r1 = r2) && !decide (r1 = r3) && !decide (r2 = r3) &&
    (if t then matGet m flatA r2 cp else matGet m flatA r1 cp && matGet m flatA r3 cp) &&
    decide (bad.length = 1) &&
    (if t then decide (lhs0 = rhs0 + 1) else decide (rhs0 = lhs0 + 1)) &&
    minor3IsUnit (g, (((r1, r2), (cp, j0)), (r3, k0)))

theorem isPolyTime_t3Cond : IsPolyTime t3Cond := by
  let P := GraphCtx × T3Cand
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hG := pt_fst hP
  have hM := pt_fst (pt_fst hG)
  have hFlat := pt_snd hG
  have hCand := pt_snd hP
  have hT := pt_fst hCand
  have hQd := pt_snd hCand
  have hR1 := pt_fst (pt_fst hQd)
  have hR2 := pt_snd (pt_fst hQd)
  have hR3 := pt_fst (pt_snd hQd)
  have hCp := pt_snd (pt_snd hQd)
  have hBad := isPolyTime_comp (β := GraphCtx × Quad) (isPolyTime_pair hG hQd) isPolyTime_t3BadPairs
  have hJK0 := pt_getD ((0, 0) : ℕ × ℕ) hBad (isPolyTime_const (0 : ℕ))
  have hJ0 := pt_fst hJK0
  have hK0 := pt_snd hJK0
  have hLhs0 := pt_addNat (pt_p2Algo hM hFlat hR2 hR3 hJ0 hK0) (pt_p2Algo hM hFlat hR1 hR2 hJ0 hK0)
  have hRhs0 := pt_p2Algo hM hFlat hR1 hR3 hJ0 hK0
  have h1 := pt_not (pt_eqNat hR1 hR2)
  have h2 := pt_not (pt_eqNat hR1 hR3)
  have h3 := pt_not (pt_eqNat hR2 hR3)
  have h4 := isPolyTime_ite hT (pt_matGet hM hFlat hR2 hCp)
    (pt_and (pt_matGet hM hFlat hR1 hCp) (pt_matGet hM hFlat hR3 hCp))
  have h5 := pt_eqNat (pt_listLength hBad) (isPolyTime_const (1 : ℕ))
  have h6 := isPolyTime_ite hT
    (pt_eqNat hLhs0 (pt_addNat hRhs0 (isPolyTime_const (1 : ℕ))))
    (pt_eqNat hRhs0 (pt_addNat hLhs0 (isPolyTime_const (1 : ℕ))))
  have hSub0 := isPolyTime_pair hG
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hR1 hR2) (isPolyTime_pair hCp hJ0))
      (isPolyTime_pair hR3 hK0))
  have h7 := isPolyTime_comp (β := GraphCtx × Hex) hSub0 isPolyTime_minor3IsUnit
  exact pt_and (pt_and (pt_and (pt_and (pt_and (pt_and h1 h2) h3) h4) h5) h6) h7

def t3Hits (g : GraphCtx) : List T3Cand :=
  (allT3Cands g.1.2).filter fun c => t3Cond (g, c)

theorem isPolyTime_t3Hits : IsPolyTime t3Hits := by
  have hG : IsPolyTime (fun g : GraphCtx => g) := isPolyTime_id
  exact isPolyTime_filterCtx
    (isPolyTime_comp (β := List ℕ) (pt_snd (pt_fst hG)) isPolyTime_allT3Cands)
    isPolyTime_t3Cond

def f3rBody (p : (List Bool × List Bool) × List Bool) : List Bool :=
  let mList := p.1.1
  let flatA := p.2
  let m := mList.length
  let rng := List.range mList.length
  let g : GraphCtx := ((m, rng), flatA)
  let gT : GraphCtx := ((m, rng), transposeFlat ((m, rng), flatA))
  let hitsR := t3Hits g
  let hitsC := t3Hits gT
  let m1List := mList ++ [true]
  let m1 := m1List.length
  let rngP1 := List.range m1List.length
  if !decide (hitsR.length = 0) then
    let c := hitsR[0]?.getD (false, ((0, 0), (0, 0)))
    [false] ++ m1List ++ [false] ++ m1List ++ [false] ++ g3Flat ((g, rngP1), c)
  else if !decide (hitsC.length = 0) then
    let c := hitsC[0]?.getD (false, ((0, 0), (0, 0)))
    let flatGT := g3Flat ((gT, rngP1), c)
    [false] ++ m1List ++ [false] ++ m1List ++ [false] ++ transposeFlat ((m1, rngP1), flatGT)
  else
    [true] ++ mList ++ [false] ++ mList ++ [false] ++ flatA

def f3r (inp : List Bool) : List Bool :=
  f3rBody (parseInput inp)

theorem isPolyTime_f3r : IsPolyTime f3r := by
  let P := (List Bool × List Bool) × List Bool
  have hP : IsPolyTime (fun p : P => p) := isPolyTime_id
  have hMList := pt_fst (pt_fst hP)
  have hFlatA := pt_snd hP
  have hM := pt_listLength hMList
  have hRng := pt_listIndices hMList
  have hG : IsPolyTime (fun p : P => ((p.1.1.length, List.range p.1.1.length), p.2)) :=
    isPolyTime_pair (isPolyTime_pair hM hRng) hFlatA
  have hFlatT := isPolyTime_comp (β := (ℕ × List ℕ) × List Bool) hG isPolyTime_transposeFlat
  have hGT := isPolyTime_pair (isPolyTime_pair hM hRng) hFlatT
  have hHitsR := isPolyTime_comp (β := GraphCtx) hG isPolyTime_t3Hits
  have hHitsC := isPolyTime_comp (β := GraphCtx) hGT isPolyTime_t3Hits
  have hM1List := pt_append hMList (isPolyTime_const [true])
  have hM1 := pt_listLength hM1List
  have hRngP1 := pt_listIndices hM1List
  have hCR := pt_getD ((false, ((0, 0), (0, 0))) : T3Cand) hHitsR (isPolyTime_const (0 : ℕ))
  have hCC := pt_getD ((false, ((0, 0), (0, 0))) : T3Cand) hHitsC (isPolyTime_const (0 : ℕ))
  have hFlatR := isPolyTime_comp (β := (GraphCtx × List ℕ) × T3Cand)
    (isPolyTime_pair (isPolyTime_pair hG hRngP1) hCR) isPolyTime_g3Flat
  have hFlatGT := isPolyTime_comp (β := (GraphCtx × List ℕ) × T3Cand)
    (isPolyTime_pair (isPolyTime_pair hGT hRngP1) hCC) isPolyTime_g3Flat
  have hFlatC := isPolyTime_comp (β := (ℕ × List ℕ) × List Bool)
    (isPolyTime_pair (isPolyTime_pair hM1 hRngP1) hFlatGT) isPolyTime_transposeFlat
  have hOutR :=
    pt_append
      (pt_append
        (pt_append
          (pt_append
            (pt_append (isPolyTime_const [false]) hM1List)
            (isPolyTime_const [false]))
          hM1List)
        (isPolyTime_const [false]))
      hFlatR
  have hOutC :=
    pt_append
      (pt_append
        (pt_append
          (pt_append
            (pt_append (isPolyTime_const [false]) hM1List)
            (isPolyTime_const [false]))
          hM1List)
        (isPolyTime_const [false]))
      hFlatC
  have hOutPass :=
    pt_append
      (pt_append
        (pt_append
          (pt_append
            (pt_append (isPolyTime_const [true]) hMList)
            (isPolyTime_const [false]))
          hMList)
        (isPolyTime_const [false]))
      hFlatA
  have hBody : IsPolyTime f3rBody :=
    isPolyTime_ite (pt_not (pt_eqNat (pt_listLength hHitsR) (isPolyTime_const (0 : ℕ))))
      hOutR
      (isPolyTime_ite (pt_not (pt_eqNat (pt_listLength hHitsC) (isPolyTime_const (0 : ℕ))))
        hOutC hOutPass)
  exact isPolyTime_comp (β := P) isPolyTime_parseInput hBody

theorem tm2_f3r : Nonempty (TM2ComputableInPolyTime id id f3r) :=
  raw_of_isPolyTime isPolyTime_f3r

end GenFilterAlgo

namespace GenFilterMath

open OMA.S_mo_403860 GenFilterAlgo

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

lemma flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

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


def ofList (m : ℕ) (bs : List Bool) : Fin m → Bool :=
  fun i => bs[i.1]?.getD false

def actCnt {m : ℕ} (p : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin m => p i = true).card

noncomputable def subMatchings {m : ℕ} (A : Fin m → Fin m → Bool)
    (actR actC : Fin m → Bool) : ℕ :=
  Nat.card {e : {i : Fin m // actR i = true} ≃ {j : Fin m // actC j = true} //
    ∀ i, A i.1 (e i).1 = true}


private lemma subMatchings_zero {m : ℕ} (A : Fin m → Fin m → Bool)
    (actR actC : Fin m → Bool)
    (hR : ∀ i, actR i = false) (hC : ∀ j, actC j = false) :
    subMatchings A actR actC = 1 := by
  unfold subMatchings
  have : IsEmpty {i : Fin m // actR i = true} :=
    ⟨fun x => by have hx := x.2; rw [hR x.1] at hx; cases hx⟩
  have : IsEmpty {j : Fin m // actC j = true} :=
    ⟨fun x => by have hx := x.2; rw [hC x.1] at hx; cases hx⟩
  have : Unique {e : {i : Fin m // actR i = true} ≃ {j : Fin m // actC j = true} //
      ∀ i, A i.1 (e i).1 = true} :=
    { default := ⟨Equiv.equivOfIsEmpty _ _, fun i => isEmptyElim i⟩
      uniq := fun ⟨e, _⟩ => by apply Subtype.ext; ext i; exact isEmptyElim i }
  exact Nat.card_unique

private lemma subMatchings_peel {m : ℕ} (A : Fin m → Fin m → Bool)
    (actR actC : Fin m → Bool) (i0 j0 : Fin m)
    (hi0 : actR i0 = true) (hj0 : actC j0 = true) (hA : A i0 j0 = true)
    (huniq : ∀ j, actC j = true → A i0 j = true → j = j0) :
    subMatchings A actR actC =
      subMatchings A (fun i => actR i && !decide (i = i0)) (fun j => actC j && !decide (j = j0)) := by
  unfold subMatchings
  let actR' := fun i => actR i && !decide (i = i0)
  let actC' := fun j => actC j && !decide (j = j0)
  let S := {e : {i : Fin m // actR i = true} ≃ {j : Fin m // actC j = true} // ∀ i, A i.1 (e i).1 = true}
  let S' := {e : {i : Fin m // actR' i = true} ≃ {j : Fin m // actC' j = true} // ∀ i, A i.1 (e i).1 = true}
  have hmust : ∀ (e : {i : Fin m // actR i = true} ≃ {j : Fin m // actC j = true}),
      (∀ i, A i.1 (e i).1 = true) → e ⟨i0, hi0⟩ = ⟨j0, hj0⟩ := fun e he =>
    Subtype.ext (huniq (e ⟨i0, hi0⟩).1 (e ⟨i0, hi0⟩).2 (he ⟨i0, hi0⟩))
  let toFun : S → S' := fun ⟨e, he⟩ =>
    let he0 : e ⟨i0, hi0⟩ = ⟨j0, hj0⟩ := hmust e he
    ⟨{
      toFun := fun x =>
        have hxR : actR x.1 = true := (Bool.and_eq_true _ _ |>.mp x.2).1
        have hxne : x.1 ≠ i0 := by
          have := (Bool.and_eq_true _ _ |>.mp x.2).2
          simpa using this
        ⟨(e ⟨x.1, hxR⟩).1, by
          simp only [actC', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          refine ⟨(e ⟨x.1, hxR⟩).2, fun hjeq => hxne ?_⟩
          have h1 : e ⟨x.1, hxR⟩ = e ⟨i0, hi0⟩ := by
            rw [he0]; exact Subtype.ext hjeq
          exact congrArg Subtype.val (e.injective h1)⟩
      invFun := fun y =>
        have hyC : actC y.1 = true := (Bool.and_eq_true _ _ |>.mp y.2).1
        have hyne : y.1 ≠ j0 := by
          have := (Bool.and_eq_true _ _ |>.mp y.2).2
          simpa using this
        ⟨(e.symm ⟨y.1, hyC⟩).1, by
          simp only [actR', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          refine ⟨(e.symm ⟨y.1, hyC⟩).2, fun hieq => hyne ?_⟩
          have h1 : e.symm ⟨y.1, hyC⟩ = ⟨i0, hi0⟩ := Subtype.ext hieq
          have h2 := congrArg e h1
          simp only [Equiv.apply_symm_apply, he0] at h2
          exact congrArg Subtype.val h2⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hxR : actR x.1 = true := (Bool.and_eq_true _ _ |>.mp x.2).1
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        have hyC : actC y.1 = true := (Bool.and_eq_true _ _ |>.mp y.2).1
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    }, fun x => by
      have hxR : actR x.1 = true := (Bool.and_eq_true _ _ |>.mp x.2).1
      exact he ⟨x.1, hxR⟩⟩
  let invFun : S' → S := fun ⟨e, he⟩ =>
    ⟨{
      toFun := fun x =>
        if hx : x.1 = i0 then ⟨j0, hj0⟩
        else
          have hx' : actR' x.1 = true := by simp [actR', x.2, hx]
          ⟨(e ⟨x.1, hx'⟩).1, (Bool.and_eq_true _ _ |>.mp (e ⟨x.1, hx'⟩).2).1⟩
      invFun := fun y =>
        if hy : y.1 = j0 then ⟨i0, hi0⟩
        else
          have hy' : actC' y.1 = true := by simp [actC', y.2, hy]
          ⟨(e.symm ⟨y.1, hy'⟩).1, (Bool.and_eq_true _ _ |>.mp (e.symm ⟨y.1, hy'⟩).2).1⟩
      left_inv := fun x => by
        by_cases hx : x.1 = i0
        · apply Subtype.ext; simp [hx]
        · have hx' : actR' x.1 = true := by simp [actR', x.2, hx]
          have hyne : (e ⟨x.1, hx'⟩).1 ≠ j0 := by
            have := (Bool.and_eq_true _ _ |>.mp (e ⟨x.1, hx'⟩).2).2
            simpa using this
          apply Subtype.ext
          simp only [dif_neg hx, dif_neg hyne, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y.1 = j0
        · apply Subtype.ext; simp [hy]
        · have hy' : actC' y.1 = true := by simp [actC', y.2, hy]
          have hxne : (e.symm ⟨y.1, hy'⟩).1 ≠ i0 := by
            have := (Bool.and_eq_true _ _ |>.mp (e.symm ⟨y.1, hy'⟩).2).2
            simpa using this
          apply Subtype.ext
          simp only [dif_neg hy, dif_neg hxne, Subtype.coe_eta, Equiv.apply_symm_apply]
    }, fun x => by
      dsimp only [Equiv.coe_fn_mk]
      by_cases hx : x.1 = i0
      · simp only [dif_pos hx]; rw [hx]; exact hA
      · simp only [dif_neg hx]
        have hx' : actR' x.1 = true := by simp [actR', x.2, hx]
        exact he ⟨x.1, hx'⟩⟩
  refine Nat.card_congr
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext; ext x
        dsimp only [toFun, invFun, Equiv.coe_fn_mk]
        by_cases hx : x.1 = i0
        · simp only [dif_pos hx]
          have hx' : x = ⟨i0, hi0⟩ := Subtype.ext hx
          rw [hx', hmust e he]
        · simp only [dif_neg hx]
      right_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext; ext x
        dsimp only [toFun, invFun, Equiv.coe_fn_mk]
        have hxne : x.1 ≠ i0 := by
          have := (Bool.and_eq_true _ _ |>.mp x.2).2
          simpa using this
        simp only [dif_neg hxne] }

private lemma exists_unit_row_of_subMatchings_one {m : ℕ} (A : Fin m → Fin m → Bool)
    (actR actC : Fin m → Bool)
    (h1 : subMatchings A actR actC = 1) (hne : ∃ i, actR i = true) :
    ∃ i0 j0 : Fin m, actR i0 = true ∧ actC j0 = true ∧ A i0 j0 = true ∧
      (∀ j, actC j = true → A i0 j = true → j = j0) := by
  classical
  let α := {i : Fin m // actR i = true}
  let β := {j : Fin m // actC j = true}
  let M := {e : α ≃ β // ∀ i, A i.1 (e i).1 = true}
  have hcard : Fintype.card M = 1 := by
    have := h1
    unfold subMatchings at this
    rwa [Nat.card_eq_fintype_card] at this
  obtain ⟨⟨e, he⟩⟩ : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have huniqM : ∀ m' : M, m' = ⟨e, he⟩ := fun m' =>
    Fintype.card_le_one_iff.mp (by omega) m' ⟨e, he⟩
  by_contra hno
  push Not at hno
  have hstep_ex : ∀ u : α, ∃ v : α, v ≠ u ∧ A u.1 (e v).1 = true := by
    intro u
    obtain ⟨j, hjC, hAuj, hjne⟩ := hno u.1 (e u).1 u.2 (e u).2 (he u)
    refine ⟨e.symm ⟨j, hjC⟩, ?_, ?_⟩
    · intro hEq
      have h2 := congrArg (fun x => (e x).1) hEq
      simp only [Equiv.apply_symm_apply] at h2
      exact hjne h2
    · simpa using hAuj
  choose next hnext_ne hnext_A using hstep_ex
  obtain ⟨i_w, hi_w⟩ := hne
  let u0 : α := ⟨i_w, hi_w⟩
  let f : ℕ → α := fun k => next^[k] u0
  have hf_succ : ∀ k, f (k + 1) = next (f k) := fun k => Function.iterate_succ_apply' next k u0
  have hex : ∃ b : ℕ, ∃ a < b, f a = f b := by
    obtain ⟨p, q, hpq, hfpq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact ⟨q, p, hlt, hfpq⟩
    · exact ⟨p, q, hgt, hfpq.symm⟩
  let b := Nat.find hex
  obtain ⟨a, hab, hfab⟩ := Nat.find_spec hex
  have hmin : ∀ a' b', a' < b' → b' < b → f a' ≠ f b' := fun a' b' hlt hb' heq =>
    Nat.find_min hex hb' ⟨a', hlt, heq⟩
  have hdist : ∀ k1 k2, k1 < b → k2 < b → f k1 = f k2 → k1 = k2 := by
    intro k1 k2 h1b h2b heq
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hmin k1 k2 hlt h2b heq
    · exact hmin k2 k1 hgt h1b heq.symm
  let inC : α → Prop := fun x => ∃ k, a ≤ k ∧ k < b ∧ f k = x
  let π : α → α := fun x => if inC x then next x else x
  have hπ_inC : ∀ x, inC x → inC (π x) := by
    intro x hx
    rcases hx with ⟨k, hak, hkb, rfl⟩
    have hfk_in : inC (f k) := ⟨k, hak, hkb, rfl⟩
    have h1 : π (f k) = f (k + 1) := by
      simp only [π, if_pos hfk_in, hf_succ]
    rw [h1]
    by_cases hkb' : k + 1 < b
    · exact ⟨k + 1, by omega, hkb', rfl⟩
    · have hkeq : k + 1 = b := by omega
      rw [hkeq, ← hfab]
      exact ⟨a, le_refl a, hab, rfl⟩
  have hπ_inj : Function.Injective π := by
    intro x y hxy
    by_cases hx : inC x <;> by_cases hy : inC y
    · rcases hx with ⟨k1, ha1, hb1, rfl⟩
      rcases hy with ⟨k2, ha2, hb2, rfl⟩
      have hk1_in : inC (f k1) := ⟨k1, ha1, hb1, rfl⟩
      have hk2_in : inC (f k2) := ⟨k2, ha2, hb2, rfl⟩
      simp only [π, if_pos hk1_in, if_pos hk2_in, ← hf_succ] at hxy
      let k1' := if k1 + 1 = b then a else k1 + 1
      let k2' := if k2 + 1 = b then a else k2 + 1
      have hk1'_lt : k1' < b := by dsimp [k1']; split_ifs <;> omega
      have hk2'_lt : k2' < b := by dsimp [k2']; split_ifs <;> omega
      have hf1' : f k1' = f (k1 + 1) := by
        dsimp [k1']; split_ifs with h
        · rw [h, hfab]
        · rfl
      have hf2' : f k2' = f (k2 + 1) := by
        dsimp [k2']; split_ifs with h
        · rw [h, hfab]
        · rfl
      have heq' : k1' = k2' := hdist k1' k2' hk1'_lt hk2'_lt (by rw [hf1', hf2', hxy])
      have hk12 : k1 = k2 := by
        dsimp only [k1', k2'] at heq'
        split_ifs at heq' <;> omega
      rw [hk12]
    · have hpy : π y = y := by simp [π, hy]
      have hin : inC (π y) := hxy ▸ hπ_inC x hx
      rw [hpy] at hin
      exact False.elim (hy hin)
    · have hpx : π x = x := by simp [π, hx]
      have hin : inC (π x) := hxy.symm ▸ hπ_inC y hy
      rw [hpx] at hin
      exact False.elim (hx hin)
    · simp only [π, if_neg hx, if_neg hy] at hxy
      exact hxy
  let e' : α ≃ β := (Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)).trans e
  have he' : ∀ x, A x.1 (e' x).1 = true := by
    intro x
    change A x.1 (e (π x)).1 = true
    by_cases hx : inC x
    · simp only [π, if_pos hx]; exact hnext_A x
    · simp only [π, if_neg hx]; exact he x
  have hEqM : (⟨e', he'⟩ : M) = ⟨e, he⟩ := huniqM ⟨e', he'⟩
  have hEqE : e' (f a) = e (f a) := congrArg (fun m' : M => m'.1 (f a)) hEqM
  have hfa_inC : inC (f a) := ⟨a, le_refl a, hab, rfl⟩
  change e (π (f a)) = e (f a) at hEqE
  simp only [π, if_pos hfa_inC] at hEqE
  exact hnext_ne (f a) (e.injective hEqE)

private lemma length_eq_one_iff_exists_unique {l : List ℕ} (hnd : l.Nodup) :
    l.length = 1 ↔ ∃ x, ∀ y, y ∈ l ↔ y = x := by
  constructor
  · intro h
    cases l with
    | nil => simp at h
    | cons a t =>
      cases t with
      | nil => exact ⟨a, fun y => by simp⟩
      | cons _ _ => simp at h
  · rintro ⟨x, hx⟩
    cases l with
    | nil => exact absurd ((hx x).mpr rfl) (by simp)
    | cons a t =>
      have ha : a = x := (hx a).mp (by simp)
      cases t with
      | nil => rfl
      | cons b t' =>
        have hb : b = x := (hx b).mp (by simp)
        rw [List.nodup_cons] at hnd
        exact absurd (by simp [ha, hb]) hnd.1

private lemma head_of_length_one {l : List ℕ} (h : l.length = 1) :
    l[0]?.getD 0 ∈ l ∧ ∀ y ∈ l, y = l[0]?.getD 0 := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp
    | cons _ _ => simp at h

private lemma actCnt_zero_iff {m : ℕ} (p : Fin m → Bool) :
    actCnt p = 0 ↔ ∀ i : Fin m, p i = false := by
  unfold actCnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i
    have hi := h (Finset.mem_univ i)
    cases hpi : p i with
    | false => rfl
    | true => exact False.elim (hi hpi)
  · intro h i _
    rw [h i]
    decide

private lemma actCnt_erase_one {m : ℕ} (p : Fin m → Bool) (i0 : Fin m) (hi0 : p i0 = true) :
    actCnt (fun i => p i && !decide (i = i0)) + 1 = actCnt p := by
  unfold actCnt
  have hsub : (Finset.univ.filter fun i : Fin m => (p i && !decide (i = i0)) = true) =
      (Finset.univ.filter fun i : Fin m => p i = true).erase i0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    tauto
  rw [hsub, Finset.card_erase_add_one]
  simp [hi0]

private lemma ofList_map_range {m : ℕ} (f : ℕ → Bool) (i : Fin m) :
    ofList m ((List.range m).map f) i = f i.1 := by
  unfold ofList
  simp [i.2]


private lemma rowCols_mem_iff {m : ℕ} (A : Fin m → Fin m → Bool) (actC : List Bool)
    (i : Fin m) (j : ℕ) :
    j ∈ rowCols ((((m, List.range m), flatOf A), actC), i.1) ↔
      ∃ hj : j < m, ofList m actC ⟨j, hj⟩ = true ∧ A i ⟨j, hj⟩ = true := by
  unfold rowCols ofList
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨hj, hC, hA⟩
    refine ⟨hj, hC, ?_⟩
    rwa [matGet_flatOf A i ⟨j, hj⟩] at hA
  · rintro ⟨hj, hC, hA⟩
    refine ⟨hj, hC, ?_⟩
    rwa [matGet_flatOf A i ⟨j, hj⟩]

private lemma peelStep_props {m : ℕ} (A : Fin m → Fin m → Bool) (st : PeelSt)
    (hcnt : actCnt (ofList m st.1) = actCnt (ofList m st.2)) :
    actCnt (ofList m (peelStep ((m, List.range m), flatOf A) st).1) =
      actCnt (ofList m (peelStep ((m, List.range m), flatOf A) st).2) ∧
    subMatchings A (ofList m (peelStep ((m, List.range m), flatOf A) st).1)
      (ofList m (peelStep ((m, List.range m), flatOf A) st).2) =
      subMatchings A (ofList m st.1) (ofList m st.2) ∧
    (subMatchings A (ofList m st.1) (ofList m st.2) = 1 →
      0 < actCnt (ofList m st.1) →
      actCnt (ofList m (peelStep ((m, List.range m), flatOf A) st).1) + 1 =
        actCnt (ofList m st.1)) ∧
    (actCnt (ofList m st.1) = 0 →
      actCnt (ofList m (peelStep ((m, List.range m), flatOf A) st).1) = 0) := by
  let g : GraphCtx := ((m, List.range m), flatOf A)
  change actCnt (ofList m (peelStep g st).1) = actCnt (ofList m (peelStep g st).2) ∧
    subMatchings A (ofList m (peelStep g st).1) (ofList m (peelStep g st).2) =
      subMatchings A (ofList m st.1) (ofList m st.2) ∧
    (subMatchings A (ofList m st.1) (ofList m st.2) = 1 →
      0 < actCnt (ofList m st.1) →
      actCnt (ofList m (peelStep g st).1) + 1 = actCnt (ofList m st.1)) ∧
    (actCnt (ofList m st.1) = 0 → actCnt (ofList m (peelStep g st).1) = 0)
  set us := unitRows (g, st)
  by_cases hus : us.length = 0
  · have hst' : peelStep g st = st := by
      simp only [peelStep, us, decide_eq_true_eq, if_pos hus]
    rw [hst']
    refine ⟨hcnt, rfl, ?_, id⟩
    intro h1 hpos
    have hne : ∃ i : Fin m, ofList m st.1 i = true := by
      by_contra hall
      push Not at hall
      have hz : actCnt (ofList m st.1) = 0 :=
        (actCnt_zero_iff _).mpr fun i => by cases h : ofList m st.1 i <;> [rfl; exact False.elim (hall i h)]
      omega
    obtain ⟨i0, j0, hi0R, hj0C, hAi0j0, huniq⟩ :=
      exists_unit_row_of_subMatchings_one A (ofList m st.1) (ofList m st.2) h1 hne
    have hnd : (rowCols ((g, st.2), i0.1)).Nodup := by
      unfold rowCols; exact List.nodup_range.filter _
    have hrc_len : (rowCols ((g, st.2), i0.1)).length = 1 := by
      rw [length_eq_one_iff_exists_unique hnd]
      refine ⟨j0.1, fun y => ?_⟩
      rw [rowCols_mem_iff A st.2 i0 y]
      constructor
      · rintro ⟨hy, hyC, hAy⟩
        exact congrArg Fin.val (huniq ⟨y, hy⟩ hyC hAy)
      · rintro rfl
        exact ⟨j0.2, hj0C, hAi0j0⟩
    have hi0_mem : i0.1 ∈ us := by
      simp only [us, unitRows, g, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨i0.2, hi0R, hrc_len⟩
    have hlen_pos : 0 < us.length := List.length_pos_of_mem hi0_mem
    omega
  · have hst' : peelStep g st =
        (g.1.2.map fun i => st.1[i]?.getD false && !decide (i = us[0]?.getD 0),
         g.1.2.map fun j => st.2[j]?.getD false && !decide (j = (rowCols ((g, st.2), us[0]?.getD 0))[0]?.getD 0)) := by
      simp only [peelStep, us, decide_eq_true_eq, if_neg hus]
    have hi0_mem : us[0]?.getD 0 ∈ us := by
      cases hus_eq : us with
      | nil => simp [hus_eq] at hus
      | cons a t => simp
    have hi0_spec : us[0]?.getD 0 < m ∧ st.1[us[0]?.getD 0]?.getD false = true ∧
        (rowCols ((g, st.2), us[0]?.getD 0)).length = 1 := by
      simpa [us, unitRows, g, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] using hi0_mem
    let i0 : Fin m := ⟨us[0]?.getD 0, hi0_spec.1⟩
    have hrc_one : (rowCols ((g, st.2), i0.1)).length = 1 := hi0_spec.2.2
    obtain ⟨hj0_mem, hj0_uniq⟩ := head_of_length_one hrc_one
    obtain ⟨hj0_lt, hj0C, hAi0j0⟩ := (rowCols_mem_iff A st.2 i0 _).mp hj0_mem
    let j0 : Fin m := ⟨(rowCols ((g, st.2), i0.1))[0]?.getD 0, hj0_lt⟩
    have huniq_j0 : ∀ j : Fin m, ofList m st.2 j = true → A i0 j = true → j = j0 := by
      intro j hjC hAij
      have hj_mem : j.1 ∈ rowCols ((g, st.2), i0.1) :=
        (rowCols_mem_iff A st.2 i0 j.1).mpr ⟨j.2, hjC, hAij⟩
      exact Fin.ext (hj0_uniq j.1 hj_mem)
    have hofR' : ofList m (peelStep g st).1 = fun i : Fin m => ofList m st.1 i && !decide (i = i0) := by
      funext i
      rw [hst']
      dsimp only [g]
      rw [ofList_map_range]
      simp [ofList, i0, Fin.ext_iff]
    have hofC' : ofList m (peelStep g st).2 = fun j : Fin m => ofList m st.2 j && !decide (j = j0) := by
      funext j
      rw [hst']
      dsimp only [g]
      rw [ofList_map_range]
      simp [ofList, j0, i0, g, Fin.ext_iff]
    have hdecR : actCnt (ofList m (peelStep g st).1) + 1 = actCnt (ofList m st.1) := by
      rw [hofR']; exact actCnt_erase_one (ofList m st.1) i0 hi0_spec.2.1
    have hdecC : actCnt (ofList m (peelStep g st).2) + 1 = actCnt (ofList m st.2) := by
      rw [hofC']; exact actCnt_erase_one (ofList m st.2) j0 hj0C
    have hsub_eq : subMatchings A (ofList m (peelStep g st).1) (ofList m (peelStep g st).2) =
        subMatchings A (ofList m st.1) (ofList m st.2) := by
      rw [hofR', hofC']
      exact (subMatchings_peel A (ofList m st.1) (ofList m st.2) i0 j0
        hi0_spec.2.1 hj0C hAi0j0 huniq_j0).symm
    refine ⟨by omega, hsub_eq, fun _ _ => hdecR, fun hz => by omega⟩

private lemma foldl_peelStep_pres {m : ℕ} (A : Fin m → Fin m → Bool) (ys : List ℕ) (s : PeelSt)
    (hs : actCnt (ofList m s.1) = actCnt (ofList m s.2)) :
    actCnt (ofList m (ys.foldl (fun u _ => peelStep ((m, List.range m), flatOf A) u) s).1) =
      actCnt (ofList m (ys.foldl (fun u _ => peelStep ((m, List.range m), flatOf A) u) s).2) ∧
    subMatchings A
      (ofList m (ys.foldl (fun u _ => peelStep ((m, List.range m), flatOf A) u) s).1)
      (ofList m (ys.foldl (fun u _ => peelStep ((m, List.range m), flatOf A) u) s).2) =
      subMatchings A (ofList m s.1) (ofList m s.2) := by
  induction ys generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | cons _ ys ihy =>
    simp only [List.foldl_cons]
    obtain ⟨hs1, hs2, _, _⟩ := peelStep_props A s hs
    obtain ⟨hy1, hy2⟩ := ihy (peelStep ((m, List.range m), flatOf A) s) hs1
    exact ⟨hy1, hy2.trans hs2⟩

private lemma foldl_peelStep_iff {m : ℕ} (A : Fin m → Fin m → Bool) (xs : List ℕ) (st : PeelSt)
    (hcnt : actCnt (ofList m st.1) = actCnt (ofList m st.2))
    (hle : actCnt (ofList m st.1) ≤ xs.length) :
    actCnt (ofList m (xs.foldl (fun s _ => peelStep ((m, List.range m), flatOf A) s) st).1) = 0 ↔
      subMatchings A (ofList m st.1) (ofList m st.2) = 1 := by
  induction xs generalizing st with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hle
    simp only [List.foldl_nil]
    have hR0 : ∀ i : Fin m, ofList m st.1 i = false := (actCnt_zero_iff _).mp hle
    have hC0 : ∀ j : Fin m, ofList m st.2 j = false := (actCnt_zero_iff _).mp (by omega)
    exact ⟨fun _ => subMatchings_zero A _ _ hR0 hC0, fun _ => hle⟩
  | cons _ xs ih =>
    simp only [List.foldl_cons, List.length_cons] at hle ⊢
    obtain ⟨hcnt', hsub', hdec, hzero⟩ := peelStep_props A st hcnt
    constructor
    · intro hfin
      obtain ⟨hfin_cnt, hfin_sub⟩ :=
        foldl_peelStep_pres A xs (peelStep ((m, List.range m), flatOf A) st) hcnt'
      have hR0 : ∀ i : Fin m,
          ofList m (xs.foldl (fun u _ => peelStep ((m, List.range m), flatOf A) u)
            (peelStep ((m, List.range m), flatOf A) st)).1 i = false :=
        (actCnt_zero_iff _).mp hfin
      have hC0 : ∀ j : Fin m,
          ofList m (xs.foldl (fun u _ => peelStep ((m, List.range m), flatOf A) u)
            (peelStep ((m, List.range m), flatOf A) st)).2 j = false :=
        (actCnt_zero_iff _).mp (hfin_cnt.symm.trans hfin)
      rw [← hsub', ← hfin_sub]
      exact subMatchings_zero A _ _ hR0 hC0
    · intro h1
      by_cases hz : actCnt (ofList m st.1) = 0
      · have hz' := hzero hz
        exact (ih (peelStep ((m, List.range m), flatOf A) st) hcnt' (by omega)).mpr (hsub'.trans h1)
      · have hpos : 0 < actCnt (ofList m st.1) := by omega
        have hdrop := hdec h1 hpos
        exact (ih (peelStep ((m, List.range m), flatOf A) st) hcnt' (by omega)).mpr (hsub'.trans h1)

private lemma filter_id_length_eq_zero_iff {m : ℕ} (bs : List Bool) (hlen : bs.length = m) :
    (bs.filter fun b => b).length = 0 ↔ actCnt (ofList m bs) = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff, actCnt_zero_iff]
  constructor
  · intro h i
    have hi : i.1 < bs.length := by omega
    have hmem : bs[i.1] ∈ bs := List.getElem_mem hi
    have hnf : bs[i.1] ≠ true := h bs[i.1] hmem
    unfold ofList
    rw [List.getElem?_eq_getElem hi]
    cases hb : bs[i.1] <;> simp_all
  · intro h b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hk' : k < m := by omega
    have := h ⟨k, hk'⟩
    unfold ofList at this
    rw [List.getElem?_eq_getElem hk] at this
    simp only [Option.getD_some] at this
    rw [this]; decide



private lemma actCnt_init3 {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    actCnt (fun i : Fin m => !decide (i.1 = a.1) && !decide (i.1 = b.1) && !decide (i.1 = c.1)) =
      m - 3 := by
  unfold actCnt
  have hsub : (Finset.univ.filter fun i : Fin m =>
      (!decide (i.1 = a.1) && !decide (i.1 = b.1) && !decide (i.1 = c.1)) = true) =
      ((Finset.univ.erase a).erase b).erase c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff]
    tauto
  rw [hsub,
      Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  omega

private lemma subMatchings_init3 {m : ℕ} (A : Fin m → Fin m → Bool)
    (r1 r2 r3 c1 c2 c3 : Fin m) :
    subMatchings A
      (fun i => !decide (i.1 = r1.1) && !decide (i.1 = r2.1) && !decide (i.1 = r3.1))
      (fun j => !decide (j.1 = c1.1) && !decide (j.1 = c2.1) && !decide (j.1 = c3.1)) =
    Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
        {j : Fin m // j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3} // ∀ i, A i.1 (e i).1 = true} := by
  unfold subMatchings
  let eqR : {i : Fin m // (!decide (i.1 = r1.1) && !decide (i.1 = r2.1) && !decide (i.1 = r3.1)) = true} ≃
      {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} :=
    Equiv.subtypeEquivRight fun i => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff]
      tauto
  let eqC : {j : Fin m // (!decide (j.1 = c1.1) && !decide (j.1 = c2.1) && !decide (j.1 = c3.1)) = true} ≃
      {j : Fin m // j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3} :=
    Equiv.subtypeEquivRight fun j => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff]
      tauto
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨eqR.symm.trans (e.trans eqC), fun x => by
          have h := he (eqR.symm x)
          simpa [eqR, eqC] using h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨eqR.trans (e.trans eqC.symm), fun x => by
          have h := he (eqR x)
          simpa [eqR, eqC] using h⟩
      left_inv := fun ⟨e, he⟩ => by apply Subtype.ext; ext x; simp
      right_inv := fun ⟨e, he⟩ => by apply Subtype.ext; ext x; simp }

lemma minor3IsUnit_eq_true_iff {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 c1 c2 c3 : Fin m}
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3) (hc23 : c2 ≠ c3) :
    minor3IsUnit (((m, List.range m), flatOf A), (((r1.1, r2.1), (c1.1, c2.1)), (r3.1, c3.1))) = true ↔
      Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
          {j : Fin m // j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3} // ∀ i, A i.1 (e i).1 = true} = 1 := by
  unfold minor3IsUnit
  dsimp only
  let g : GraphCtx := ((m, List.range m), flatOf A)
  let st0 : PeelSt :=
    ((List.range m).map fun i => !decide (i = r1.1) && !decide (i = r2.1) && !decide (i = r3.1),
     (List.range m).map fun j => !decide (j = c1.1) && !decide (j = c2.1) && !decide (j = c3.1))
  have hofR0 : ofList m st0.1 =
      fun i : Fin m => !decide (i.1 = r1.1) && !decide (i.1 = r2.1) && !decide (i.1 = r3.1) := by
    funext i; exact ofList_map_range _ i
  have hofC0 : ofList m st0.2 =
      fun j : Fin m => !decide (j.1 = c1.1) && !decide (j.1 = c2.1) && !decide (j.1 = c3.1) := by
    funext j; exact ofList_map_range _ j
  have hcnt0 : actCnt (ofList m st0.1) = actCnt (ofList m st0.2) := by
    rw [hofR0, hofC0, actCnt_init3 hr12 hr13 hr23, actCnt_init3 hc12 hc13 hc23]
  have hle0 : actCnt (ofList m st0.1) ≤ (List.range m).length := by
    rw [hofR0, actCnt_init3 hr12 hr13 hr23, List.length_range]; omega
  have hlenFin := foldl_peelStep_length g (List.range m) st0 (by simp [st0, g]) (by simp [st0, g])
  have hlen1 : ((List.range m).foldl (fun s _ => peelStep g s) st0).1.length = m := by
    simpa [g] using hlenFin.1
  rw [decide_eq_true_eq, filter_id_length_eq_zero_iff _ hlen1,
      foldl_peelStep_iff A (List.range m) st0 hcnt0 hle0, hofR0, hofC0,
      subMatchings_init3 A r1 r2 r3 c1 c2 c3]

lemma foldl_const_eq_iterate {α β : Type*} (f : α → α) (xs : List β) (init : α) :
    xs.foldl (fun a _ => f a) init = f^[xs.length] init := by
  induction xs generalizing init with
  | nil => simp
  | cons _ xs ih =>
    rw [List.foldl_cons, List.length_cons, Function.iterate_succ_apply, ih]

lemma natGetCap_eq_getElem {xs : List ℕ} {i n : ℕ}
    (hi : i < xs.length) (hv : xs[i] ≤ n) :
    natGetCap xs i n = xs[i] := by
  unfold natGetCap
  have h1 : decide (i + 1 ≤ xs.length) = true := by simp; omega
  rw [h1, if_pos rfl]
  simp only [List.getElem?_eq_getElem hi, Option.getD_some]
  by_cases hlt : xs[i] < n
  · have h2 : decide (xs[i] + 1 ≤ n) = true := by simp; omega
    rw [h2]; rfl
  · have heq : xs[i] = n := by omega
    have h2 : decide (xs[i] + 1 ≤ n) = false := by simp; omega
    rw [h2]; exact heq.symm

lemma natGetCap_listSet {n idx val : ℕ} {xs : List ℕ} (hval : val ≤ n)
    {i : ℕ} (hi : i < n) :
    natGetCap (listSet (List.range n) xs idx val n) i n =
      if i = idx then val else natGetCap xs i n := by
  have hlen : (listSet (List.range n) xs idx val n).length = n := by
    simp [listSet_length]
  have hi' : i < (listSet (List.range n) xs idx val n).length := by omega
  have hmem : (listSet (List.range n) xs idx val n)[i] ≤ n :=
    listSet_mem_le _ _ _ _ _ hval _ (List.getElem_mem hi')
  rw [natGetCap_eq_getElem hi' hmem]
  simp only [listSet, List.getElem_map, List.getElem_range]
  by_cases h : i = idx <;> simp [h]

private lemma foldl_findIdxStep_spec (xs : List ℕ) (target defVal k res : ℕ)
    (hdef : k + xs.length ≤ defVal) :
    let r := xs.foldl (findIdxStep target defVal) (k, res)
    (res ≠ defVal → r.2 = res) ∧
    (res = defVal →
      ((∃ i, ∃ hi : i < xs.length, xs[i] = target) →
        ∃ i, ∃ hi : i < xs.length, r.2 = k + i ∧ xs[i] = target) ∧
      ((∀ i, ∀ hi : i < xs.length, xs[i] ≠ target) → r.2 = defVal)) := by
  induction xs generalizing k res with
  | nil =>
    refine ⟨fun _ => rfl, fun hres => ⟨fun ⟨i, hi, _⟩ => by simp at hi, fun _ => hres⟩⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, findIdxStep]
    have hdef' : (k + 1) + xs.length ≤ defVal := by simp at hdef; omega
    have hih := ih (k + 1) (if decide (res = defVal) && decide (x = target) then k else res) hdef'
    refine ⟨?_, ?_⟩
    · intro hne
      have hcond : (decide (res = defVal) && decide (x = target)) = false := by
        simp [hne]
      rw [hcond] at hih ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hih ⊢
      exact hih.1 hne
    · intro hres
      subst res
      by_cases hx : x = target
      · have hcond : (decide (defVal = defVal) && decide (x = target)) = true := by simp [hx]
        rw [hcond] at hih ⊢
        simp only [↓reduceIte] at hih ⊢
        have hkne : k ≠ defVal := by simp at hdef; omega
        have hr2 : (xs.foldl (findIdxStep target defVal) (k + 1, k)).2 = k := hih.1 hkne
        refine ⟨fun _ => ⟨0, by simp, by omega, hx⟩, fun hall => False.elim (hall 0 (by simp) hx)⟩
      · have hcond : (decide (defVal = defVal) && decide (x = target)) = false := by simp [hx]
        rw [hcond] at hih ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hih ⊢
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, hxi⟩
          cases i with
          | zero => exact False.elim (hx hxi)
          | succ i =>
            obtain ⟨j, hj, hrj, hxj⟩ := (hih.2 trivial).1 ⟨i, by simp at hi; omega, hxi⟩
            exact ⟨j + 1, by simp; omega, by omega, hxj⟩
        · intro hall
          exact (hih.2 trivial).2 fun i hi => hall (i + 1) (by simp; omega)

lemma findIdx_unique {xs : List ℕ} {target n v : ℕ}
    (hlen : xs.length = n) (hv : v < n)
    (hget : natGetCap xs v n = target)
    (htgt : target < n)
    (hmem : ∀ x ∈ xs, x ≤ n)
    (huniq : ∀ w (hw : w < n), natGetCap xs w n = target → w = v) :
    findIdx xs target n = v := by
  unfold findIdx
  have hspec := (foldl_findIdxStep_spec xs target n 0 n (by omega)).2 rfl
  have hv' : v < xs.length := by omega
  have hxv : xs[v] = target := by
    have := natGetCap_eq_getElem hv' (hmem _ (List.getElem_mem hv'))
    omega
  obtain ⟨i, hi, hri, hxi⟩ := hspec.1 ⟨v, hv', hxv⟩
  rw [zero_add] at hri
  have hi_lt : i < n := by omega
  have hcap_i : natGetCap xs i n = target := by
    rw [natGetCap_eq_getElem hi (hmem _ (List.getElem_mem hi)), hxi]
  have hieq : i = v := huniq i hi_lt hcap_i
  omega

/-! Section 3: Augmenting-Path Matching Correctness -/

section MatchingProof

variable {n : ℕ} (A : Fin n → Fin n → Bool)

def IsPartialMatching (m : List ℕ) (k : ℕ) : Prop :=
  m.length = n ∧
  (∀ x ∈ m, x ≤ n) ∧
  (∀ v (hv : v < n), natGetCap m v n < n → natGetCap m v n < k) ∧
  (∀ v (hv : v < n) (h : natGetCap m v n < n), A ⟨natGetCap m v n, h⟩ ⟨v, hv⟩ = true) ∧
  (∀ v₁ v₂, v₁ < n → v₂ < n → natGetCap m v₁ n < n →
    natGetCap m v₁ n = natGetCap m v₂ n → v₁ = v₂) ∧
  (∀ x < k, ∃ v < n, natGetCap m v n = x)

private lemma foldl_relaxScanStep_spec (matchR parentR : List ℕ) (v : ℕ) (hv : v < n)
    (xs : List ℕ) (acc : ℕ) (hacc : acc ≤ n) (hxs : ∀ vp ∈ xs, vp < n) :
    let res := xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) acc
    res ≤ n ∧
    (acc < n → res = acc) ∧
    (acc = n →
      (∀ hlt : res < n, ∃ vp ∈ xs, natGetCap parentR vp n < n ∧
        natGetCap matchR vp n = res ∧ A ⟨res, hlt⟩ ⟨v, hv⟩ = true) ∧
      ((∃ vp ∈ xs, natGetCap parentR vp n < n ∧
        ∃ hm : natGetCap matchR vp n < n, A ⟨natGetCap matchR vp n, hm⟩ ⟨v, hv⟩ = true) →
        res < n)) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨hacc, fun _ => rfl, fun ha => ⟨fun hlt => by simp [ha] at hlt, fun ⟨_, hmem, _⟩ => by simp at hmem⟩⟩
  | cons vp xs ih =>
    dsimp only
    simp only [List.foldl_cons]
    have hvp : vp < n := hxs vp (List.mem_cons_self ..)
    have hxs' : ∀ w ∈ xs, w < n := fun w hw => hxs w (List.mem_cons_of_mem _ hw)
    set acc' := relaxScanStep n (flatOf A) matchR parentR v acc vp
    have hacc' : acc' ≤ n := by
      dsimp only [acc', relaxScanStep]
      split_ifs
      · exact natGetCap_le matchR vp n
      · exact hacc
    have hih := ih acc' hacc' hxs'
    refine ⟨hih.1, ?_, ?_⟩
    · intro hlt
      have heq : acc' = acc := by
        dsimp only [acc', relaxScanStep]
        have hf : decide (acc = n) = false := by simp; omega
        simp [hf]
      change xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) acc' = acc
      rw [heq] at hih ⊢
      exact hih.2.1 hlt
    · intro ha
      subst acc
      by_cases hhit : natGetCap parentR vp n < n ∧
          ∃ hm : natGetCap matchR vp n < n, A ⟨natGetCap matchR vp n, hm⟩ ⟨v, hv⟩ = true
      · rcases hhit with ⟨hpvp, hmvp, hA⟩
        have hmat : matGet n (flatOf A) (natGetCap matchR vp n) v = true :=
          matGet_flatOf A ⟨natGetCap matchR vp n, hmvp⟩ ⟨v, hv⟩ ▸ hA
        have hacc'_eq : acc' = natGetCap matchR vp n := by
          dsimp only [acc', relaxScanStep]
          have h1 : decide (n = n) = true := by simp
          have h2 : decide (natGetCap parentR vp n + 1 ≤ n) = true := by simp; omega
          have h3 : decide (natGetCap matchR vp n + 1 ≤ n) = true := by simp; omega
          rw [h1, h2, h3, hmat]; rfl
        have hres_eq : xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) acc' =
            natGetCap matchR vp n := by
          rw [hacc'_eq] at hih ⊢
          exact hih.2.1 hmvp
        refine ⟨fun hlt => ⟨vp, List.mem_cons_self .., hpvp, hres_eq.symm, by
            have : (⟨xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) acc', hlt⟩ : Fin n) =
              ⟨natGetCap matchR vp n, hmvp⟩ := Fin.ext hres_eq
            rw [this]; exact hA⟩,
          fun _ => by rw [hres_eq]; exact hmvp⟩
      · have hacc'_eq : acc' = n := by
          dsimp only [acc', relaxScanStep]
          split_ifs with hc
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨⟨_, hpvp⟩, hmvp⟩, hmat⟩
            have hA : A ⟨natGetCap matchR vp n, by omega⟩ ⟨v, hv⟩ = true := by
              rw [← matGet_flatOf A ⟨natGetCap matchR vp n, by omega⟩ ⟨v, hv⟩]; exact hmat
            exact hhit ⟨by omega, by omega, hA⟩
          · rfl
        rw [hacc'_eq] at hih
        have hfold : xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) acc' =
            xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) n := by rw [hacc'_eq]
        refine ⟨?_, ?_⟩
        · intro hlt
          have hlt' : xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) n < n := hfold ▸ hlt
          obtain ⟨w, hw, hp, hm, hA⟩ := (hih.2.2 rfl).1 hlt'
          refine ⟨w, List.mem_cons_of_mem _ hw, hp, hm.trans hfold.symm, ?_⟩
          have hfin : (⟨xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) acc', hlt⟩ : Fin n) =
              ⟨xs.foldl (relaxScanStep n (flatOf A) matchR parentR v) n, hlt'⟩ := Fin.ext hfold
          rw [hfin]; exact hA
        · rintro ⟨w, hw, hp, hm, hA⟩
          rw [hfold]
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact False.elim (hhit ⟨hp, hm, hA⟩)
          · exact (hih.2.2 rfl).2 ⟨w, hw', hp, hm, hA⟩

private lemma foldl_findUnmatchedStep_spec (matchR parentR : List ℕ)
    (xs : List ℕ) (acc : ℕ) (hacc : acc ≤ n) (hxs : ∀ v ∈ xs, v < n) :
    let res := xs.foldl (findUnmatchedStep n matchR parentR) acc
    res ≤ n ∧
    (acc < n → res = acc) ∧
    (acc = n →
      (res < n → res ∈ xs ∧ natGetCap matchR res n = n ∧ natGetCap parentR res n < n) ∧
      ((∃ v ∈ xs, natGetCap matchR v n = n ∧ natGetCap parentR v n < n) → res < n)) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨hacc, fun _ => rfl, fun ha => ⟨fun hlt => by simp [ha] at hlt, fun ⟨_, hm, _⟩ => by simp at hm⟩⟩
  | cons v xs ih =>
    dsimp only
    simp only [List.foldl_cons]
    have hv : v < n := hxs v (List.mem_cons_self ..)
    have hxs' : ∀ w ∈ xs, w < n := fun w hw => hxs w (List.mem_cons_of_mem _ hw)
    set acc' := findUnmatchedStep n matchR parentR acc v
    have hacc' : acc' ≤ n := by
      dsimp only [acc', findUnmatchedStep]
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
      · exact hacc
    have hih := ih acc' hacc' hxs'
    refine ⟨hih.1, ?_, ?_⟩
    · intro hlt
      have heq : acc' = acc := by
        dsimp only [acc', findUnmatchedStep]
        have hf : decide (acc = n) = false := by simp; omega
        simp [hf]
      rw [heq] at hih ⊢
      exact hih.2.1 hlt
    · intro ha
      subst acc
      by_cases hhit : natGetCap matchR v n = n ∧ natGetCap parentR v n < n
      · have hacc'_eq : acc' = v := by
          dsimp only [acc', findUnmatchedStep]
          have h1 : decide (n = n) = true := by simp
          have h2 : decide (natGetCap matchR v n = n) = true := by simp [hhit.1]
          have h3 : decide (natGetCap parentR v n + 1 ≤ n) = true := by simp; omega
          have h4 : decide (v + 1 ≤ n) = true := by simp; omega
          rw [h1, h2, h3, h4]; rfl
        have hres_eq : xs.foldl (findUnmatchedStep n matchR parentR) acc' = v := by
          rw [hacc'_eq] at hih ⊢
          exact hih.2.1 hv
        refine ⟨fun _ => by rw [hres_eq]; exact ⟨List.mem_cons_self .., hhit.1, hhit.2⟩,
          fun _ => by rw [hres_eq]; exact hv⟩
      · have hacc'_eq : acc' = n := by
          dsimp only [acc', findUnmatchedStep]
          split_ifs with hc
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact hhit ⟨hc.1.1.2, by omega⟩
          · rfl
        rw [hacc'_eq] at hih ⊢
        refine ⟨?_, ?_⟩
        · intro hlt
          obtain ⟨hmem, hm, hp⟩ := (hih.2.2 rfl).1 hlt
          exact ⟨List.mem_cons_of_mem _ hmem, hm, hp⟩
        · rintro ⟨w, hw, hm, hp⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact False.elim (hhit ⟨hm, hp⟩)
          · exact (hih.2.2 rfl).2 ⟨w, hw', hm, hp⟩

/-! Properties of `parIter` and Half A (Hall obstruction) + Half B (Flip correctness) -/

private def parIter (matchR : List ℕ) (u : ℕ) (s : ℕ) : List ℕ :=
  let ctx : MatchCtx := ((n, List.range n), (flatOf A, matchR))
  (relaxOnce ctx)^[s] (initParentR ctx u)

private lemma buildParentR_eq_parIter (matchR : List ℕ) (u : ℕ) :
    buildParentR ((n, List.range n), (flatOf A, matchR)) u = parIter A matchR u n := by
  unfold buildParentR parIter
  rw [foldl_const_eq_iterate, List.length_range]

private lemma parIter_length (matchR : List ℕ) (u s : ℕ) :
    (parIter A matchR u s).length = n := by
  induction s with
  | zero => simp [parIter, initParentR]
  | succ s ih =>
    simp only [parIter, Function.iterate_succ_apply']
    exact (relaxOnce_length _ _).trans (List.length_range)

private lemma parIter_mem_le (matchR : List ℕ) (u s : ℕ) :
    ∀ x ∈ parIter A matchR u s, x ≤ n := by
  induction s with
  | zero => exact initParentR_mem_le _ _
  | succ s _ =>
    simp only [parIter, Function.iterate_succ_apply']
    exact relaxOnce_mem_le _ _

private lemma parIter_zero_get {matchR : List ℕ} {u v : ℕ} (hu : u < n) (hv : v < n) :
    natGetCap (parIter A matchR u 0) v n = if A ⟨u, hu⟩ ⟨v, hv⟩ then u else n := by
  have hlen : (parIter A matchR u 0).length = n := parIter_length A matchR u 0
  have hv' : v < (parIter A matchR u 0).length := by omega
  rw [natGetCap_eq_getElem hv' (parIter_mem_le A matchR u 0 _ (List.getElem_mem hv'))]
  simp only [parIter, Function.iterate_zero_apply, initParentR, List.getElem_map, List.getElem_range]
  rw [matGet_flatOf A ⟨u, hu⟩ ⟨v, hv⟩]
  have hu' : decide (u + 1 ≤ n) = true := by simp; omega
  simp only [hu', Bool.and_true]

private lemma parIter_succ_get {matchR : List ℕ} {u s v : ℕ} (hv : v < n) :
    natGetCap (parIter A matchR u (s + 1)) v n =
      relaxEntry ((n, List.range n), (flatOf A, matchR)) (parIter A matchR u s) v := by
  have hlen : (parIter A matchR u (s + 1)).length = n := parIter_length A matchR u (s + 1)
  have hv' : v < (parIter A matchR u (s + 1)).length := by omega
  rw [natGetCap_eq_getElem hv' (parIter_mem_le A matchR u (s + 1) _ (List.getElem_mem hv'))]
  simp only [parIter, Function.iterate_succ_apply', relaxOnce, List.getElem_map, List.getElem_range]

private lemma parIter_stable {matchR : List ℕ} {u s v : ℕ} (hv : v < n)
    (hlt : natGetCap (parIter A matchR u s) v n < n) :
    natGetCap (parIter A matchR u (s + 1)) v n = natGetCap (parIter A matchR u s) v n := by
  rw [parIter_succ_get A hv]
  unfold relaxEntry
  have h1 : decide (natGetCap (parIter A matchR u s) v n + 1 ≤ n) = true := by simp; omega
  simp only [h1, ↓reduceIte]

private lemma parIter_mono {matchR : List ℕ} {u s₁ s₂ v : ℕ} (hv : v < n) (hle : s₁ ≤ s₂)
    (hlt : natGetCap (parIter A matchR u s₁) v n < n) :
    natGetCap (parIter A matchR u s₂) v n = natGetCap (parIter A matchR u s₁) v n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hlt' : natGetCap (parIter A matchR u (s₁ + d)) v n < n := by rw [ih]; exact hlt
    rw [parIter_stable A hv hlt', ih]

private lemma parIter_succ_new {matchR : List ℕ} {u s v : ℕ} (hv : v < n)
    (hnew : natGetCap (parIter A matchR u (s + 1)) v n < n)
    (hold : natGetCap (parIter A matchR u s) v n = n) :
    ∃ vp < n, natGetCap (parIter A matchR u s) vp n < n ∧
      natGetCap matchR vp n = natGetCap (parIter A matchR u (s + 1)) v n ∧
      A ⟨natGetCap (parIter A matchR u (s + 1)) v n, hnew⟩ ⟨v, hv⟩ = true := by
  have hget : natGetCap (parIter A matchR u (s + 1)) v n =
      (List.range n).foldl (relaxScanStep n (flatOf A) matchR (parIter A matchR u s) v) n := by
    rw [parIter_succ_get A hv]
    unfold relaxEntry
    have hf : decide (natGetCap (parIter A matchR u s) v n + 1 ≤ n) = false := by simp; omega
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have hnew' : (List.range n).foldl (relaxScanStep n (flatOf A) matchR (parIter A matchR u s) v) n < n := by
    rw [← hget]; exact hnew
  have hspec := (foldl_relaxScanStep_spec A matchR (parIter A matchR u s) v hv (List.range n) n
    (le_refl _) (fun w hw => List.mem_range.mp hw)).2.2 rfl
  obtain ⟨vp, hvp, hp, hm, hA⟩ := hspec.1 hnew'
  refine ⟨vp, List.mem_range.mp hvp, hp, hm.trans hget.symm, ?_⟩
  have hfin : (⟨natGetCap (parIter A matchR u (s + 1)) v n, hnew⟩ : Fin n) =
      ⟨(List.range n).foldl (relaxScanStep n (flatOf A) matchR (parIter A matchR u s) v) n, hnew'⟩ :=
    Fin.ext hget
  rw [hfin]; exact hA

private lemma parIter_succ_closed {matchR : List ℕ} {u s v vp : ℕ} (hv : v < n) (hvp : vp < n)
    (hp : natGetCap (parIter A matchR u s) vp n < n)
    (hm : natGetCap matchR vp n < n)
    (hA : A ⟨natGetCap matchR vp n, hm⟩ ⟨v, hv⟩ = true) :
    natGetCap (parIter A matchR u (s + 1)) v n < n := by
  by_cases hcur : natGetCap (parIter A matchR u s) v n < n
  · rw [parIter_stable A hv hcur]; exact hcur
  · have heq : natGetCap (parIter A matchR u s) v n = n := by
      have := natGetCap_le (parIter A matchR u s) v n; omega
    rw [parIter_succ_get A hv]
    unfold relaxEntry
    have hf : decide (natGetCap (parIter A matchR u s) v n + 1 ≤ n) = false := by simp; omega
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hspec := (foldl_relaxScanStep_spec A matchR (parIter A matchR u s) v hv (List.range n) n
      (le_refl _) (fun w hw => List.mem_range.mp hw)).2.2 rfl
    exact hspec.2 ⟨vp, List.mem_range.mpr hvp, hp, hm, hA⟩

private def reachSet (matchR : List ℕ) (u s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => natGetCap (parIter A matchR u s) v.1 n < n

private lemma reachSet_mono (matchR : List ℕ) (u s : ℕ) :
    reachSet A matchR u s ⊆ reachSet A matchR u (s + 1) := by
  intro v hv
  simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rw [parIter_stable A v.2 hv]
  exact hv

private lemma parIter_eq_of_reachSet_eq {matchR : List ℕ} {u s : ℕ}
    (heq : reachSet A matchR u s = reachSet A matchR u (s + 1)) :
    parIter A matchR u (s + 1) = parIter A matchR u s := by
  apply List.ext_getElem
  · rw [parIter_length, parIter_length]
  · intro v h1 h2
    have hv : v < n := by rw [parIter_length] at h1; exact h1
    have hc1 := natGetCap_eq_getElem h1 (parIter_mem_le A matchR u (s + 1) _ (List.getElem_mem h1))
    have hc2 := natGetCap_eq_getElem h2 (parIter_mem_le A matchR u s _ (List.getElem_mem h2))
    rw [← hc1, ← hc2]
    by_cases hlt : natGetCap (parIter A matchR u s) v n < n
    · exact parIter_stable A hv hlt
    · have hmem : (⟨v, hv⟩ : Fin n) ∉ reachSet A matchR u s := by
        simp [reachSet, hlt]
      rw [heq] at hmem
      simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
      have hle1 := natGetCap_le (parIter A matchR u (s + 1)) v n
      have hle2 := natGetCap_le (parIter A matchR u s) v n
      omega

private lemma reachSet_fixed_at_n (matchR : List ℕ) (u : ℕ) :
    reachSet A matchR u (n + 1) = reachSet A matchR u n := by
  by_cases h : ∃ s < n, reachSet A matchR u s = reachSet A matchR u (s + 1)
  · rcases h with ⟨s, hs, heq⟩
    have hfp : parIter A matchR u (s + 1) = parIter A matchR u s :=
      parIter_eq_of_reachSet_eq A heq
    have hfp' : relaxOnce ((n, List.range n), (flatOf A, matchR)) (parIter A matchR u s) =
        parIter A matchR u s := by
      simpa only [parIter, Function.iterate_succ_apply'] using hfp
    have hconst : ∀ d, parIter A matchR u (s + d) = parIter A matchR u s := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        have hstep : parIter A matchR u (s + d + 1) =
            relaxOnce ((n, List.range n), (flatOf A, matchR)) (parIter A matchR u (s + d)) := by
          simp only [parIter, Function.iterate_succ_apply']
        rw [hstep, ih]
        exact hfp'
    have h1 : parIter A matchR u (n + 1) = parIter A matchR u s := by
      have h := hconst (n + 1 - s)
      have heq1 : s + (n + 1 - s) = n + 1 := by omega
      rwa [heq1] at h
    have h2 : parIter A matchR u n = parIter A matchR u s := by
      have h := hconst (n - s)
      have heq2 : s + (n - s) = n := by omega
      rwa [heq2] at h
    unfold reachSet
    rw [h1, h2]
  · push Not at h
    have hgrow : ∀ t ≤ n, (reachSet A matchR u 0).card + t ≤ (reachSet A matchR u t).card := by
      intro t ht
      induction t with
      | zero => simp
      | succ t ih =>
        have hlt : reachSet A matchR u t ⊂ reachSet A matchR u (t + 1) :=
          ssubset_iff_subset_ne.mpr ⟨reachSet_mono A matchR u t, h t (by omega)⟩
        have hc := Finset.card_lt_card hlt
        have hprev := ih (by omega)
        omega
    have hcard : Fintype.card (Fin n) ≤ (reachSet A matchR u n).card := by
      rw [Fintype.card_fin]
      have := hgrow n (le_refl n); omega
    have huniv : reachSet A matchR u n = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
    apply Finset.Subset.antisymm
    · rw [huniv]; exact Finset.subset_univ _
    · exact reachSet_mono A matchR u n

private lemma reachSet_nonempty_bound {matchR : List ℕ} {u : ℕ}
    (hne : (reachSet A matchR u 0).Nonempty) :
    reachSet A matchR u n = reachSet A matchR u (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases h : ∃ s < m, reachSet A matchR u s = reachSet A matchR u (s + 1)
    · rcases h with ⟨s, hs, heq⟩
      have hfp := parIter_eq_of_reachSet_eq A heq
      have hfp' : relaxOnce ((m + 1, List.range (m + 1)), (flatOf A, matchR)) (parIter A matchR u s) =
          parIter A matchR u s := by
        simpa only [parIter, Function.iterate_succ_apply'] using hfp
      have hconst : ∀ d, parIter A matchR u (s + d) = parIter A matchR u s := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc]
          have hstep : parIter A matchR u (s + d + 1) =
              relaxOnce ((m + 1, List.range (m + 1)), (flatOf A, matchR)) (parIter A matchR u (s + d)) := by
            simp only [parIter, Function.iterate_succ_apply']
          rw [hstep, ih]; exact hfp'
      have h1 : parIter A matchR u (m + 1) = parIter A matchR u s := by
        have h := hconst (m + 1 - s)
        have heq1 : s + (m + 1 - s) = m + 1 := by omega
        rwa [heq1] at h
      have h2 : parIter A matchR u m = parIter A matchR u s := by
        have h := hconst (m - s)
        have heq2 : s + (m - s) = m := by omega
        rwa [heq2] at h
      unfold reachSet; simp only [Nat.add_sub_cancel]; rw [h1, h2]
    · push Not at h
      have hgrow : ∀ t ≤ m, (reachSet A matchR u 0).card + t ≤ (reachSet A matchR u t).card := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have hlt : reachSet A matchR u t ⊂ reachSet A matchR u (t + 1) :=
            ssubset_iff_subset_ne.mpr ⟨reachSet_mono A matchR u t, h t (by omega)⟩
          have hc := Finset.card_lt_card hlt
          have hprev := ih (by omega)
          omega
      have hc0 : 1 ≤ (reachSet A matchR u 0).card := Finset.card_pos.mpr hne
      have hcard : Fintype.card (Fin (m + 1)) ≤ (reachSet A matchR u m).card := by
        rw [Fintype.card_fin]
        have := hgrow m (le_refl m); omega
      have huniv : reachSet A matchR u m = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
      simp only [Nat.add_sub_cancel]
      apply Finset.Subset.antisymm
      · rw [huniv]; exact Finset.subset_univ _
      · exact reachSet_mono A matchR u m

private lemma reachSet_empty_all {matchR : List ℕ} {u : ℕ}
    (hemp : reachSet A matchR u 0 = ∅) (s : ℕ) :
    reachSet A matchR u s = ∅ := by
  induction s with
  | zero => exact hemp
  | succ s ih =>
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hold : natGetCap (parIter A matchR u s) v.1 n = n := by
      have hnot : v ∉ reachSet A matchR u s := by rw [ih]; simp
      simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have := natGetCap_le (parIter A matchR u s) v.1 n; omega
    obtain ⟨vp, hvp, hp, _, _⟩ := parIter_succ_new A v.2 hv hold
    have hmem : (⟨vp, hvp⟩ : Fin n) ∈ reachSet A matchR u s := by
      simp [reachSet, hp]
    rw [ih] at hmem
    simp at hmem

/-! Half A: Hall obstruction when `findUnmatched = n` -/

private lemma hall_obstruction {matchR : List ℕ} {u : ℕ} (hu : u < n)
    (hm : IsPartialMatching A matchR u)
    (hfail : findUnmatched ((n, List.range n), (flatOf A, matchR))
      (buildParentR ((n, List.range n), (flatOf A, matchR)) u) = n) :
    matchings A = 0 := by
  rw [buildParentR_eq_parIter] at hfail
  unfold findUnmatched at hfail
  have hspec := (foldl_findUnmatchedStep_spec matchR (parIter A matchR u n) (List.range n) n
    (le_refl _) (fun v hv => List.mem_range.mp hv)).2.2 rfl
  have hall_matched : ∀ v : Fin n, v ∈ reachSet A matchR u n → natGetCap matchR v.1 n < n := by
    intro v hv
    simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_contra hnot
    have heq : natGetCap matchR v.1 n = n := by
      have := natGetCap_le matchR v.1 n; omega
    have hlt := hspec.2 ⟨v.1, List.mem_range.mpr v.2, heq, hv⟩
    dsimp only at hfail
    rw [hfail] at hlt
    exact lt_irrefl n hlt
  let Rn := reachSet A matchR u n
  let f : Fin n → Fin n := fun v =>
    if h : natGetCap matchR v.1 n < n then ⟨natGetCap matchR v.1 n, h⟩ else ⟨u, hu⟩
  let Lset : Finset (Fin n) := insert ⟨u, hu⟩ (Rn.image f)
  have hu_notin : (⟨u, hu⟩ : Fin n) ∉ Rn.image f := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    have hlt := hall_matched v hv
    have hfv' : natGetCap matchR v.1 n = u := by
      have := congrArg Fin.val hfv
      simpa [f, hlt] using this
    have hlt_u := hm.2.2.1 v.1 v.2 hlt
    omega
  have hf_inj : Set.InjOn f Rn := by
    intro v₁ hv₁ v₂ hv₂ hfeq
    have h1 := hall_matched v₁ hv₁
    have h2 := hall_matched v₂ hv₂
    have hval : natGetCap matchR v₁.1 n = natGetCap matchR v₂.1 n := by
      have := congrArg Fin.val hfeq
      simpa [f, h1, h2] using this
    exact Fin.ext (hm.2.2.2.2.1 v₁.1 v₂.1 v₁.2 v₂.2 h1 hval)
  have hLcard : Lset.card = Rn.card + 1 := by
    rw [Finset.card_insert_of_notMem hu_notin, Finset.card_image_of_injOn hf_inj]
  have hclosed : ∀ x ∈ Lset, ∀ v : Fin n, A x v = true → v ∈ Rn := by
    intro x hx v hAxv
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · have h0 : v ∈ reachSet A matchR u 0 := by
        simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [parIter_zero_get A hu v.2, hAxv]
        simpa using hu
      have hmono : ∀ s, reachSet A matchR u 0 ⊆ reachSet A matchR u s := by
        intro s
        induction s with
        | zero => exact Finset.Subset.refl _
        | succ s ih => exact Finset.Subset.trans ih (reachSet_mono A matchR u s)
      exact hmono n h0
    · rw [Finset.mem_image] at hmem
      rcases hmem with ⟨vp, hvp, rfl⟩
      have hlt := hall_matched vp hvp
      have hAxv' : A ⟨natGetCap matchR vp.1 n, hlt⟩ v = true := by
        simpa [f, hlt] using hAxv
      have hp : natGetCap (parIter A matchR u n) vp.1 n < n := by
        simpa [Rn, reachSet] using hvp
      have hnext : v ∈ reachSet A matchR u (n + 1) := by
        simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact parIter_succ_closed A v.2 vp.2 hp hlt hAxv'
      rw [reachSet_fixed_at_n] at hnext
      exact hnext
  unfold matchings
  have : IsEmpty {e : Fin n ≃ Fin n // ∀ i, A i (e i) = true} := by
    refine ⟨fun ⟨e, he⟩ => ?_⟩
    have hsub : Lset.image e ⊆ Rn := by
      intro w hw
      rw [Finset.mem_image] at hw
      rcases hw with ⟨x, hx, rfl⟩
      exact hclosed x hx (e x) (he x)
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ e.injective, hLcard] at hcard_le
    omega
  simp

/-! Half B: Flipping an augmenting path preserves/extends sub-matching -/

private lemma flip_augment_ok {matchR : List ℕ} {u : ℕ} (hu : u < n)
    (hm : IsPartialMatching A matchR u)
    (hsucc : findUnmatched ((n, List.range n), (flatOf A, matchR))
      (buildParentR ((n, List.range n), (flatOf A, matchR)) u) ≠ n) :
    let ctx : MatchCtx := ((n, List.range n), (flatOf A, matchR))
    let par := buildParentR ctx u
    let v0 := findUnmatched ctx par
    IsPartialMatching A (flipPath ctx par u v0) (u + 1) := by
  intro ctx par v0
  have hpar_eq : par = parIter A matchR u n := buildParentR_eq_parIter A matchR u
  have hv0_le : v0 ≤ n := findUnmatched_le ctx par
  have hv0_ne : v0 ≠ n := hsucc
  have hv0_lt : v0 < n := by omega
  have hspec0 := (foldl_findUnmatchedStep_spec matchR par (List.range n) n
    (le_refl _) (fun v hv => List.mem_range.mp hv)).2.2 rfl
  have hv0_props : natGetCap matchR v0 n = n ∧ natGetCap par v0 n < n := by
    have h := hspec0.1 hv0_lt
    exact ⟨h.2.1, h.2.2⟩
  -- Birth round for reachable vertices
  have hR0_ne : (reachSet A matchR u 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall := reachSet_empty_all A hemp n
    have hv0_mem : (⟨v0, hv0_lt⟩ : Fin n) ∈ reachSet A matchR u n := by
      simp [reachSet, ← hpar_eq, hv0_props.2]
    rw [hall] at hv0_mem
    simp at hv0_mem
  have hbirth_ex : ∀ v < n, natGetCap par v n < n →
      ∃ s, natGetCap (parIter A matchR u s) v n < n := by
    intro v hv hlt
    exact ⟨n, hpar_eq ▸ hlt⟩
  let birth : ∀ v, (v < n) → (natGetCap par v n < n) → ℕ :=
    fun v hv hlt => Nat.find (hbirth_ex v hv hlt)
  have hbirth_spec : ∀ v hv hlt, natGetCap (parIter A matchR u (birth v hv hlt)) v n < n :=
    fun v hv hlt => Nat.find_spec (hbirth_ex v hv hlt)
  have hbirth_min : ∀ v hv hlt s, s < birth v hv hlt → natGetCap (parIter A matchR u s) v n = n := by
    intro v hv hlt s hs
    have hnot := Nat.find_min (hbirth_ex v hv hlt) hs
    have := natGetCap_le (parIter A matchR u s) v n
    omega
  have hbirth_le : ∀ v hv hlt, birth v hv hlt ≤ n - 1 := by
    intro v hv hlt
    have hv_mem : (⟨v, hv⟩ : Fin n) ∈ reachSet A matchR u n := by
      simp [reachSet, ← hpar_eq, hlt]
    rw [reachSet_nonempty_bound A hR0_ne] at hv_mem
    simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
    exact Nat.find_min' (hbirth_ex v hv hlt) hv_mem
  have hpar_eq_birth : ∀ v hv hlt,
      natGetCap par v n = natGetCap (parIter A matchR u (birth v hv hlt)) v n := by
    intro v hv hlt
    rw [hpar_eq]
    have hle : birth v hv hlt ≤ n := le_trans (hbirth_le v hv hlt) (Nat.sub_le n 1)
    exact parIter_mono A hv hle (hbirth_spec v hv hlt)
  -- Express flipPath as n iterates of flipStep
  let initM : List ℕ := (List.range n).map fun i => natGetCap matchR i n
  have hinitM_eq : initM = matchR := by
    apply List.ext_getElem
    · simp [initM, hm.1]
    · intro i h1 h2
      simp only [initM, List.getElem_map, List.getElem_range]
      exact natGetCap_eq_getElem h2 (hm.2.1 _ (List.getElem_mem h2))
  have hflip_eq : flipPath ctx par u v0 =
      ((flipStep ctx par u)^[n] (v0, matchR)).2 := by
    unfold flipPath
    have hcap : decide (v0 + 1 ≤ n) = true := by simp; omega
    simp only [ctx, hcap, ↓reduceIte]
    rw [foldl_const_eq_iterate, List.length_range]
    change ((flipStep ctx par u)^[n] (v0, initM)).2 = _
    rw [hinitM_eq]
  rw [hflip_eq]
  -- Loop invariant for t iterations of flipStep
  let Inv : ℕ → ℕ × List ℕ → Prop := fun t st =>
    st.2.length = n ∧
    (∀ x ∈ st.2, x ≤ n) ∧
    (∀ v (hv : v < n) (h : natGetCap st.2 v n < n), A ⟨natGetCap st.2 v n, h⟩ ⟨v, hv⟩ = true) ∧
    ((st.1 = n ∧ IsPartialMatching A st.2 (u + 1)) ∨
     (∃ hcur : st.1 < n, ∃ hpar_c : natGetCap par st.1 n < n,
       birth st.1 hcur hpar_c + t ≤ birth v0 hv0_lt hv0_props.2 ∧
       (∀ w (hw : w < n) (hpw : natGetCap par w n < n),
         birth w hw hpw ≤ birth st.1 hcur hpar_c → natGetCap st.2 w n = natGetCap matchR w n) ∧
       (∀ w (hw : w < n), w ≠ st.1 → natGetCap st.2 w n < n → natGetCap st.2 w n < u) ∧
       (∀ w₁ w₂, w₁ < n → w₂ < n → w₁ ≠ st.1 → w₂ ≠ st.1 →
         natGetCap st.2 w₁ n < n → natGetCap st.2 w₁ n = natGetCap st.2 w₂ n → w₁ = w₂) ∧
       (∀ x < u, ∃ w < n, w ≠ st.1 ∧ natGetCap st.2 w n = x)))
  have hInv0 : Inv 0 (v0, matchR) := by
    dsimp only [Inv]
    refine ⟨hm.1, hm.2.1, hm.2.2.2.1, Or.inr ⟨hv0_lt, hv0_props.2, by omega, ?_, ?_, ?_, ?_⟩⟩
    · intro w _ _ _; rfl
    · intro w hw _ hlt; exact hm.2.2.1 w hw hlt
    · intro w₁ w₂ h1 h2 _ _ hlt heq; exact hm.2.2.2.2.1 w₁ w₂ h1 h2 hlt heq
    · intro x hx
      obtain ⟨w, hw, hmw⟩ := hm.2.2.2.2.2 x hx
      refine ⟨w, hw, ?_, hmw⟩
      intro hweq; subst w; rw [hv0_props.1] at hmw; omega
  have hInvStep : ∀ t st, Inv t st → Inv (t + 1) (flipStep ctx par u st) := by
    intro t ⟨curV, mCur⟩ h
    dsimp only [Inv] at h
    rcases h with ⟨hmlen, hmmem, hmA, hcase⟩
    rcases hcase with ⟨hcur_eq, hdone⟩ | ⟨hcur, hpar_c, hb_le, huntouch, hlt_u, hinj_u, hsurj_u⟩
    · subst curV
      have hfs : flipStep ctx par u (n, mCur) = (n, mCur) := by
        simp [flipStep, ctx]
      rw [hfs]
      exact ⟨hmlen, hmmem, hmA, Or.inl ⟨rfl, hdone⟩⟩
    · -- curV < n
      set x := natGetCap par curV n
      have hx_lt : x < n := hpar_c
      have hx_le : x ≤ n := le_of_lt hx_lt
      have hcur_ne : decide (curV = n) = false := by simp; omega
      -- Analyze birth(curV)
      cases hb : birth curV hcur hpar_c with
      | zero =>
        have hx_eq_u : x = u := by
          dsimp only [x]
          rw [hpar_eq_birth curV hcur hpar_c, hb, parIter_zero_get A hu hcur]
          have h0 := hbirth_spec curV hcur hpar_c
          rw [hb, parIter_zero_get A hu hcur] at h0
          by_cases hAuv : A ⟨u, hu⟩ ⟨curV, hcur⟩ = true
          · simp [hAuv]
          · simp [hAuv] at h0
        have hAuv : A ⟨u, hu⟩ ⟨curV, hcur⟩ = true := by
          have h0 := hbirth_spec curV hcur hpar_c
          rw [hb, parIter_zero_get A hu hcur] at h0
          by_contra hnot
          have hf : A ⟨u, hu⟩ ⟨curV, hcur⟩ = false := by cases h : A ⟨u, hu⟩ ⟨curV, hcur⟩ <;> simp_all
          simp [hf] at h0
        set mNext := listSet (List.range n) mCur curV x n
        have hfs : flipStep ctx par u (curV, mCur) = (n, mNext) := by
          simp [flipStep, ctx, hcur_ne, x, hx_eq_u, mNext]
        rw [hfs]
        dsimp only [Inv]
        have hmNext_len : mNext.length = n := by simp [mNext, listSet_length]
        have hmNext_mem : ∀ y ∈ mNext, y ≤ n := listSet_mem_le _ _ _ _ _ hx_le
        have hmNext_A : ∀ v (hv : v < n) (h : natGetCap mNext v n < n),
            A ⟨natGetCap mNext v n, h⟩ ⟨v, hv⟩ = true := by
          intro v hv hlt
          have hget := natGetCap_listSet hx_le hv (xs := mCur) (idx := curV)
          change natGetCap mNext v n = _ at hget
          by_cases hvc : v = curV
          · subst hvc
            have hval : natGetCap mNext v n = u := by rw [hget, if_pos rfl, hx_eq_u]
            have hfin : (⟨natGetCap mNext v n, hlt⟩ : Fin n) = ⟨u, hu⟩ := Fin.ext hval
            rw [hfin]; exact hAuv
          · have hval : natGetCap mNext v n = natGetCap mCur v n := by rw [hget, if_neg hvc]
            have hlt' : natGetCap mCur v n < n := by omega
            have hfin : (⟨natGetCap mNext v n, hlt⟩ : Fin n) = ⟨natGetCap mCur v n, hlt'⟩ := Fin.ext hval
            rw [hfin]; exact hmA v hv hlt'
        refine ⟨hmNext_len, hmNext_mem, hmNext_A, Or.inl ⟨rfl, ?_⟩⟩
        refine ⟨hmNext_len, hmNext_mem, ?_, hmNext_A, ?_, ?_⟩
        · intro v hv hlt
          have hget := natGetCap_listSet hx_le hv (xs := mCur) (idx := curV)
          change natGetCap mNext v n = _ at hget
          by_cases hvc : v = curV
          · rw [hget, if_pos hvc, hx_eq_u]; omega
          · rw [hget, if_neg hvc] at hlt ⊢; have := hlt_u v hv hvc hlt; omega
        · intro w₁ w₂ h1 h2 hlt1 heq
          have hg1 := natGetCap_listSet hx_le h1 (xs := mCur) (idx := curV)
          have hg2 := natGetCap_listSet hx_le h2 (xs := mCur) (idx := curV)
          change natGetCap mNext w₁ n = _ at hg1
          change natGetCap mNext w₂ n = _ at hg2
          by_cases hc1 : w₁ = curV <;> by_cases hc2 : w₂ = curV
          · omega
          · rw [hg1, if_pos hc1, hx_eq_u, hg2, if_neg hc2] at heq
            have hlt2 : natGetCap mCur w₂ n < n := by omega
            have := hlt_u w₂ h2 hc2 hlt2; omega
          · rw [hg1, if_neg hc1, hg2, if_pos hc2, hx_eq_u] at heq
            have hlt1' : natGetCap mCur w₁ n < n := by omega
            have := hlt_u w₁ h1 hc1 hlt1'; omega
          · rw [hg1, if_neg hc1] at hlt1 heq
            rw [hg2, if_neg hc2] at heq
            exact hinj_u w₁ w₂ h1 h2 hc1 hc2 hlt1 heq
        · intro y hy
          by_cases hyu : y = u
          · subst hyu
            refine ⟨curV, hcur, ?_⟩
            have hget := natGetCap_listSet hx_le hcur (xs := mCur) (idx := curV)
            change natGetCap mNext curV n = _ at hget
            rw [hget, if_pos rfl, hx_eq_u]
          · obtain ⟨w, hw, hwc, hmw⟩ := hsurj_u y (by omega)
            refine ⟨w, hw, ?_⟩
            have hget := natGetCap_listSet hx_le hw (xs := mCur) (idx := curV)
            change natGetCap mNext w n = _ at hget
            rw [hget, if_neg hwc, hmw]
      | succ s =>
        have hnew : natGetCap (parIter A matchR u (s + 1)) curV n < n := by
          rw [← hb]; exact hbirth_spec curV hcur hpar_c
        have hold : natGetCap (parIter A matchR u s) curV n = n :=
          hbirth_min curV hcur hpar_c s (by omega)
        obtain ⟨vp, hvp, hp_vp, hm_vp, hA_vp⟩ := parIter_succ_new A hcur hnew hold
        have hx_eq : x = natGetCap (parIter A matchR u (s + 1)) curV n := by
          dsimp only [x]; rw [hpar_eq_birth curV hcur hpar_c, hb]
        have hmv_eq : natGetCap matchR vp n = x := hm_vp.trans hx_eq.symm
        have hx_lt_u : x < u := by
          rw [← hmv_eq]; exact hm.2.2.1 vp hvp (by omega)
        have hx_ne_u : x ≠ u := by omega
        have hfind : findIdx matchR x n = vp :=
          findIdx_unique hm.1 hvp hmv_eq hx_lt hm.2.1
            (fun w hw hmw => hm.2.2.2.2.1 w vp hw hvp (by omega) (hmw.trans hmv_eq.symm))
        set mNext := listSet (List.range n) mCur curV x n
        have hfs : flipStep ctx par u (curV, mCur) = (vp, mNext) := by
          dsimp only [flipStep, ctx]
          have h1 : decide (curV = n) = false := hcur_ne
          have h2 : decide (x = u) = false := by simp [hx_ne_u]
          simp [h1, x, h2, hfind, hvp, mNext]
        rw [hfs]
        dsimp only [Inv]
        have hpar_vp : natGetCap par vp n < n := by
          rw [hpar_eq]
          have hle : s ≤ n := by
            have := hbirth_le curV hcur hpar_c; omega
          rw [parIter_mono A hvp hle hp_vp]; exact hp_vp
        have hbirth_vp_le : birth vp hvp hpar_vp ≤ s :=
          Nat.find_min' (hbirth_ex vp hvp hpar_vp) hp_vp
        have hvp_ne_cur : vp ≠ curV := by
          intro heq; subst heq
          have : birth vp hcur hpar_c ≤ s := by
            have heq' : birth vp hcur hpar_c = birth vp hvp hpar_vp := rfl
            omega
          omega
        have hmNext_len : mNext.length = n := by simp [mNext, listSet_length]
        have hmNext_mem : ∀ y ∈ mNext, y ≤ n := listSet_mem_le _ _ _ _ _ hx_le
        have hAxv : A ⟨x, hx_lt⟩ ⟨curV, hcur⟩ = true := by
          have hfin : (⟨x, hx_lt⟩ : Fin n) = ⟨natGetCap (parIter A matchR u (s + 1)) curV n, hnew⟩ :=
            Fin.ext hx_eq
          rw [hfin]; exact hA_vp
        have hmNext_A : ∀ v (hv : v < n) (h : natGetCap mNext v n < n),
            A ⟨natGetCap mNext v n, h⟩ ⟨v, hv⟩ = true := by
          intro v hv hlt
          have hget := natGetCap_listSet hx_le hv (xs := mCur) (idx := curV)
          change natGetCap mNext v n = _ at hget
          by_cases hvc : v = curV
          · subst hvc
            have hval : natGetCap mNext v n = x := by rw [hget, if_pos rfl]
            have hfin : (⟨natGetCap mNext v n, hlt⟩ : Fin n) = ⟨x, hx_lt⟩ := Fin.ext hval
            rw [hfin]; exact hAxv
          · have hval : natGetCap mNext v n = natGetCap mCur v n := by rw [hget, if_neg hvc]
            have hlt' : natGetCap mCur v n < n := by omega
            have hfin : (⟨natGetCap mNext v n, hlt⟩ : Fin n) = ⟨natGetCap mCur v n, hlt'⟩ := Fin.ext hval
            rw [hfin]; exact hmA v hv hlt'
        have hmCur_vp : natGetCap mCur vp n = x := by
          have h1 := huntouch vp hvp hpar_vp (by omega)
          rw [h1, hmv_eq]
        refine ⟨hmNext_len, hmNext_mem, hmNext_A, Or.inr ⟨hvp, hpar_vp, by omega, ?_, ?_, ?_, ?_⟩⟩
        · -- untouched vertices with birth ≤ birth vp
          intro w hw hpw hbw
          have hget := natGetCap_listSet hx_le hw (xs := mCur) (idx := curV)
          change natGetCap mNext w n = _ at hget
          have hw_ne_cur : w ≠ curV := by
            intro heq; subst heq
            have : birth w hcur hpar_c = birth w hw hpw := rfl
            omega
          rw [hget, if_neg hw_ne_cur]
          exact huntouch w hw hpw (by omega)
        · -- entries < u for w ≠ vp
          intro w hw hne hlt
          have hget := natGetCap_listSet hx_le hw (xs := mCur) (idx := curV)
          change natGetCap mNext w n = _ at hget
          by_cases hwc : w = curV
          · rw [hget, if_pos hwc]; exact hx_lt_u
          · rw [hget, if_neg hwc] at hlt ⊢; exact hlt_u w hw hwc hlt
        · -- injectivity on w ≠ vp
          intro w₁ w₂ h1 h2 hne1 hne2 hlt1 heq
          have hg1 := natGetCap_listSet hx_le h1 (xs := mCur) (idx := curV)
          have hg2 := natGetCap_listSet hx_le h2 (xs := mCur) (idx := curV)
          change natGetCap mNext w₁ n = _ at hg1
          change natGetCap mNext w₂ n = _ at hg2
          by_cases hc1 : w₁ = curV <;> by_cases hc2 : w₂ = curV
          · omega
          · rw [hg1, if_pos hc1, hg2, if_neg hc2] at heq
            have h2eq : w₂ = vp := hinj_u w₂ vp h2 hvp hc2 hvp_ne_cur (by omega) (heq.symm.trans hmCur_vp.symm)
            exact False.elim (hne2 h2eq)
          · rw [hg1, if_neg hc1, hg2, if_pos hc2] at heq
            have h1eq : w₁ = vp := hinj_u w₁ vp h1 hvp hc1 hvp_ne_cur (by omega) (heq.trans hmCur_vp.symm)
            exact False.elim (hne1 h1eq)
          · rw [hg1, if_neg hc1] at hlt1 heq
            rw [hg2, if_neg hc2] at heq
            exact hinj_u w₁ w₂ h1 h2 hc1 hc2 hlt1 heq
        · -- surjectivity onto {0..u-1} on w ≠ vp
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            refine ⟨curV, hcur, hvp_ne_cur.symm, ?_⟩
            have hget := natGetCap_listSet hx_le hcur (xs := mCur) (idx := curV)
            change natGetCap mNext curV n = _ at hget
            rw [hget, if_pos rfl]
          · obtain ⟨w, hw, hwc, hmw⟩ := hsurj_u y hy
            have hw_ne_vp : w ≠ vp := by
              intro heq; subst heq; omega
            refine ⟨w, hw, hw_ne_vp, ?_⟩
            have hget := natGetCap_listSet hx_le hw (xs := mCur) (idx := curV)
            change natGetCap mNext w n = _ at hget
            rw [hget, if_neg hwc, hmw]
  have hInvAll : ∀ t, Inv t ((flipStep ctx par u)^[t] (v0, matchR)) := by
    intro t
    induction t with
    | zero => exact hInv0
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact hInvStep t _ ih
  have hFinal := hInvAll n
  rcases hFinal.2.2.2 with ⟨_, hdone⟩ | ⟨hcur, hpar_c, hb_le, _⟩
  · exact hdone
  · have := hbirth_le v0 hv0_lt hv0_props.2
    omega

/-! Full `findMatching` theorem -/

lemma findMatching_spec (hn : 2 ≤ n) :
    let res := findMatching ((n, List.range n), flatOf A)
    (res.1 = false → matchings A = 0) ∧
    (res.1 = true → IsPartialMatching A res.2 n) := by
  let g : GraphCtx := ((n, List.range n), flatOf A)
  have hinv : ∀ k ≤ n,
      let st := (List.range k).foldl (augmentStep g) (true, (List.range n).map fun _ => n)
      (st.1 = false → matchings A = 0) ∧
      (st.1 = true → IsPartialMatching A st.2 k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; exact le_refl _
      · intro v hv hlt
        have hlen : ((List.range n).map fun _ : ℕ => n).length = n := by simp
        have hcap := natGetCap_eq_getElem (xs := (List.range n).map fun _ => n) (i := v) (n := n)
          (by omega) (by simp)
        simp only [List.getElem_map] at hcap
        omega
      · intro v hv hlt
        have hcap := natGetCap_eq_getElem (xs := (List.range n).map fun _ => n) (i := v) (n := n)
          (by simp; omega) (by simp)
        simp only [List.getElem_map] at hcap
        omega
      · intro v₁ _ h1 _ hlt
        have hcap := natGetCap_eq_getElem (xs := (List.range n).map fun _ => n) (i := v₁) (n := n)
          (by simp; omega) (by simp)
        simp only [List.getElem_map] at hcap
        omega
      · intro x hx; omega
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (augmentStep g) (true, (List.range n).map fun _ => n)
      have hprev := ih (by omega)
      dsimp only [augmentStep]
      by_cases hok : st.1 = true
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hm := hprev.2 hok
        by_cases hv0 : findUnmatched (g.1, (g.2, st.2)) (buildParentR (g.1, (g.2, st.2)) k) = n
        · have hgn : g.1.1 = n := rfl
          simp only [hv0, hgn, decide_true, ↓reduceIte]
          exact ⟨fun _ => hall_obstruction A (by omega) hm hv0, fun h => by simp at h⟩
        · have hgn : g.1.1 = n := rfl
          simp only [hgn, hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => by simp at h, fun _ => flip_augment_ok A (by omega) hm hv0⟩
      · have hokf : st.1 = false := by cases h : st.1 <;> simp_all
        simp only [hokf, Bool.not_false, ↓reduceIte]
        exact ⟨fun _ => hprev.1 hokf, fun h => by simp at h⟩
  exact hinv n (le_refl n)

/-! Column permutation from a full sub-matching -/


end MatchingProof

private lemma mem_allPairsOf_iff {α : Type} (xs : List α) (p : α × α) :
    p ∈ allPairsOf xs ↔ p.1 ∈ xs ∧ p.2 ∈ xs := by
  unfold allPairsOf
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    cases hab; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h1, p.2, h2, rfl⟩

private lemma mem_allQuads_range_iff {m : ℕ} (q : Quad) :
    q ∈ allQuads (List.range m) ↔ q.1.1 < m ∧ q.1.2 < m ∧ q.2.1 < m ∧ q.2.2 < m := by
  unfold allQuads
  rw [mem_allPairsOf_iff, mem_allPairsOf_iff, mem_allPairsOf_iff]
  simp only [List.mem_range, and_assoc]


private lemma nodup_allPairsOf {α : Type} {xs : List α} (h : xs.Nodup) :
    (allPairsOf xs).Nodup := by
  unfold allPairsOf
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => h.map (fun _ _ heq => (Prod.mk.inj heq).2), ?_⟩
  exact h.imp fun {a b} hab p hp1 hp2 => by
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, heq⟩
    exact hab (Prod.mk.inj heq).1.symm

private lemma mem_minor3Keep_iff {m : ℕ} (a b c : Fin m) (x : ℕ) :
    x ∈ minor3Keep (List.range m) a.1 b.1 c.1 ↔ x < m ∧ x ≠ a.1 ∧ x ≠ b.1 ∧ x ≠ c.1 := by
  simp only [minor3Keep, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  tauto

private lemma minor3Keep_nodup {m : ℕ} (a b c : Fin m) :
    (minor3Keep (List.range m) a.1 b.1 c.1).Nodup :=
  List.nodup_range.filter _

private lemma minor3Keep_length {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (minor3Keep (List.range m) a.1 b.1 c.1).length = m - 3 := by
  have hnd := minor3Keep_nodup a b c
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : (minor3Keep (List.range m) a.1 b.1 c.1).toFinset =
      (((Finset.range m).erase a.1).erase b.1).erase c.1 := by
    ext x
    simp only [List.mem_toFinset, mem_minor3Keep_iff, Finset.mem_erase, Finset.mem_range]
    tauto
  have hab' : b.1 ≠ a.1 := fun h => hab (Fin.ext h.symm)
  have hac' : c.1 ≠ a.1 := fun h => hac (Fin.ext h.symm)
  have hbc' : c.1 ≠ b.1 := fun h => hbc (Fin.ext h.symm)
  rw [hset,
      Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hbc', Finset.mem_erase.mpr ⟨hac', Finset.mem_range.mpr c.2⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab', Finset.mem_range.mpr b.2⟩),
      Finset.card_erase_of_mem (Finset.mem_range.mpr a.2),
      Finset.card_range]
  omega

private noncomputable def keep3Equiv {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin (m - 3) ≃ {i : Fin m // i ≠ a ∧ i ≠ b ∧ i ≠ c} :=
  let rs := minor3Keep (List.range m) a.1 b.1 c.1
  have hlen : rs.length = m - 3 := minor3Keep_length hab hac hbc
  have hnd : rs.Nodup := minor3Keep_nodup a b c
  let f : Fin (m - 3) → {i : Fin m // i ≠ a ∧ i ≠ b ∧ i ≠ c} := fun k =>
    have hk : k.1 < rs.length := by omega
    have hmem := (mem_minor3Keep_iff a b c rs[k.1]).mp (List.getElem_mem hk)
    ⟨⟨rs[k.1], hmem.1⟩,
      fun h => hmem.2.1 (congrArg Fin.val h),
      fun h => hmem.2.2.1 (congrArg Fin.val h),
      fun h => hmem.2.2.2 (congrArg Fin.val h)⟩
  Equiv.ofBijective f ⟨by
    intro k1 k2 heq
    have hval : rs[k1.1]'(by omega) = rs[k2.1]'(by omega) :=
      congrArg (fun x => x.1.1) heq
    have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k1.1, by omega⟩) (a₂ := ⟨k2.1, by omega⟩) hval
    exact Fin.ext (congrArg (fun x : Fin rs.length => x.1) hidx), by
    intro x
    have hmem : x.1.1 ∈ rs := (mem_minor3Keep_iff a b c x.1.1).mpr
      ⟨x.1.2,
       fun h => x.2.1 (Fin.ext h),
       fun h => x.2.2.1 (Fin.ext h),
       fun h => x.2.2.2 (Fin.ext h)⟩
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨k, by omega⟩, ?_⟩
    apply Subtype.ext; apply Fin.ext
    exact hget⟩

private lemma minor3Keep_eq_ofFn {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    minor3Keep (List.range m) a.1 b.1 c.1 =
      List.ofFn (fun k : Fin (m - 3) => (keep3Equiv hab hac hbc k).1.1) := by
  apply List.ext_getElem
  · rw [minor3Keep_length hab hac hbc, List.length_ofFn]
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rfl

private lemma minor3Ctx_eq {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 c1 c2 c3 : Fin m}
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3) (hc23 : c2 ≠ c3) :
    minor3Ctx (((m, List.range m), flatOf A), (((r1.1, r2.1), (c1.1, c2.1)), (r3.1, c3.1))) =
      ((m - 3, List.range (m - 3)),
        flatOf (fun i j : Fin (m - 3) =>
          A (keep3Equiv hr12 hr13 hr23 i).1 (keep3Equiv hc12 hc13 hc23 j).1)) := by
  unfold minor3Ctx
  dsimp only
  rw [minor3Keep_eq_ofFn hr12 hr13 hr23, minor3Keep_eq_ofFn hc12 hc13 hc23]
  simp only [List.length_ofFn]
  congr 1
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
  dsimp only [Function.comp_apply]
  exact matGet_flatOf A (keep3Equiv hr12 hr13 hr23 i).1 (keep3Equiv hc12 hc13 hc23 j).1

private lemma matchings_keep3_eq {m : ℕ} (A : Fin m → Fin m → Bool)
    {r1 r2 r3 c1 c2 c3 : Fin m}
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3) (hc23 : c2 ≠ c3) :
    matchings (fun i j : Fin (m - 3) =>
        A (keep3Equiv hr12 hr13 hr23 i).1 (keep3Equiv hc12 hc13 hc23 j).1) =
      Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
          {j : Fin m // j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3} // ∀ i, A i.1 (e i).1 = true} := by
  unfold matchings
  let eR := keep3Equiv hr12 hr13 hr23
  let eC := keep3Equiv hc12 hc13 hc23
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ =>
        ⟨eR.symm.trans (e.trans eC), fun x => by
          have h : A (eR (eR.symm x)).1 (eC (e (eR.symm x))).1 = true := he (eR.symm x)
          have hx : (eR (eR.symm x)).1 = x.1 := congrArg Subtype.val (eR.apply_symm_apply x)
          rw [hx] at h
          exact h⟩
      invFun := fun ⟨e, he⟩ =>
        ⟨eR.trans (e.trans eC.symm), fun i => by
          have h := he (eR i)
          have hy : (eC (eC.symm (e (eR i)))).1 = (e (eR i)).1 :=
            congrArg Subtype.val (eC.apply_symm_apply _)
          change A (eR i).1 (eC (eC.symm (e (eR i)))).1 = true
          rw [hy]
          exact h⟩
      left_inv := fun ⟨e, he⟩ => by apply Subtype.ext; ext i; simp
      right_inv := fun ⟨e, he⟩ => by apply Subtype.ext; ext x; simp }

private lemma matchings_pos_of_isPartialMatching {n : ℕ} (M : Fin n → Fin n → Bool)
    {mList : List ℕ} (hm : IsPartialMatching M mList n) : 0 < matchings M := by
  have hσ_val : ∀ j : Fin n, ∃ v < n, natGetCap mList v n = j.1 :=
    fun j => hm.2.2.2.2.2 j.1 j.2
  have hfind_spec : ∀ j : Fin n,
      findIdx mList j.1 n < n ∧ natGetCap mList (findIdx mList j.1 n) n = j.1 := by
    intro j
    obtain ⟨v, hv, hmv⟩ := hσ_val j
    have heq : findIdx mList j.1 n = v :=
      findIdx_unique hm.1 hv hmv j.2 hm.2.1
        (fun w hw hmw => hm.2.2.2.2.1 w v hw hv (by omega) (hmw.trans hmv.symm))
    rw [heq]; exact ⟨hv, hmv⟩
  let f : Fin n → Fin n := fun j => ⟨findIdx mList j.1 n, (hfind_spec j).1⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := (hfind_spec j₁).2
    have h2 := (hfind_spec j₂).2
    have hv : findIdx mList j₁.1 n = findIdx mList j₂.1 n := congrArg Fin.val heq
    rw [hv] at h1
    exact Fin.ext (h1.symm.trans h2)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : ∀ i : Fin n, M i (σ i) = true := by
    intro i
    have h1 := (hfind_spec i).2
    have hlt : natGetCap mList (σ i).1 n < n := by
      change natGetCap mList (findIdx mList i.1 n) n < n; omega
    have hA := hm.2.2.2.1 (σ i).1 (σ i).2 hlt
    have hfin : (⟨natGetCap mList (σ i).1 n, hlt⟩ : Fin n) = i := Fin.ext h1
    rw [hfin] at hA
    exact hA
  unfold matchings
  exact Nat.card_pos_iff.mpr ⟨⟨⟨σ, hσ⟩⟩, Finite.of_fintype _⟩

private lemma minor3IsZero_eq_true_iff {m : ℕ} (hm : 5 ≤ m) (A : Fin m → Fin m → Bool)
    {r1 r2 r3 c1 c2 c3 : Fin m}
    (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3)
    (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3) (hc23 : c2 ≠ c3) :
    minor3IsZero (((m, List.range m), flatOf A), (((r1.1, r2.1), (c1.1, c2.1)), (r3.1, c3.1))) = true ↔
      Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
          {j : Fin m // j ≠ c1 ∧ j ≠ c2 ∧ j ≠ c3} // ∀ i, A i.1 (e i).1 = true} = 0 := by
  unfold minor3IsZero
  rw [minor3Ctx_eq A hr12 hr13 hr23 hc12 hc13 hc23]
  let M : Fin (m - 3) → Fin (m - 3) → Bool := fun i j =>
    A (keep3Equiv hr12 hr13 hr23 i).1 (keep3Equiv hc12 hc13 hc23 j).1
  rw [← matchings_keep3_eq A hr12 hr13 hr23 hc12 hc13 hc23]
  change (!(findMatching ((m - 3, List.range (m - 3)), flatOf M)).1) = true ↔ matchings M = 0
  have hspec := findMatching_spec M (by omega)
  constructor
  · intro h
    have hf : (findMatching ((m - 3, List.range (m - 3)), flatOf M)).1 = false := by
      cases hb : (findMatching ((m - 3, List.range (m - 3)), flatOf M)).1 <;> simp_all
    exact hspec.1 hf
  · intro hz
    cases hb : (findMatching ((m - 3, List.range (m - 3)), flatOf M)).1 with
    | false => rfl
    | true =>
      have hpos := matchings_pos_of_isPartialMatching M (hspec.2 hb)
      omega

private lemma eq_singleton_of_nodup_mem_all_eq {α : Type} {l : List α} {x : α}
    (hnd : l.Nodup) (hmem : x ∈ l) (hall : ∀ y ∈ l, y = x) : l = [x] := by
  cases l with
  | nil => cases hmem
  | cons a t =>
    have ha : a = x := hall a (List.mem_cons_self ..)
    subst ha
    cases t with
    | nil => rfl
    | cons b u =>
      have hb : b = a := hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      subst hb
      have hnd' := List.nodup_cons.mp hnd
      exact absurd (List.mem_cons_self ..) hnd'.1


private lemma mem_allT3Cands_range_iff {m : ℕ} (c : T3Cand) :
    c ∈ allT3Cands (List.range m) ↔ c.2.1.1 < m ∧ c.2.1.2 < m ∧ c.2.2.1 < m ∧ c.2.2.2 < m := by
  unfold allT3Cands
  rcases c with ⟨t, q⟩
  cases t <;> simp [mem_allQuads_range_iff]

private lemma p2Algo_flatOf {m : ℕ} (M : Fin m → Fin m → Bool) (a b j k : Fin m) :
    p2Algo m (flatOf M) a.1 b.1 j.1 k.1 =
      (if M a j = true ∧ M b k = true then 1 else 0) +
      (if M a k = true ∧ M b j = true then 1 else 0) := by
  simp [p2Algo, matGet_flatOf]

private lemma transposeFlat_eq_flatOf {m : ℕ} (M : Fin m → Fin m → Bool) :
    transposeFlat ((m, List.range m), flatOf M) = flatOf (fun i j : Fin m => M j i) := by
  unfold transposeFlat
  dsimp only
  rw [flatMap_map_range_eq_flatOf]
  congr 1
  funext i j
  exact matGet_flatOf M j i

private lemma g3Flat_eq_flatOf {m : ℕ} (M : Fin m → Fin m → Bool)
    (t : Bool) (r1 r2 r3 cp : Fin m) :
    g3Flat ((((m, List.range m), flatOf M), List.range (m + 1)), (t, ((r1.1, r2.1), (r3.1, cp.1)))) =
      flatOf (fun (i j : Fin (m + 1)) =>
        if hi : i.1 < m then
          if hj : j.1 < m then
            if (if t then i.1 = r2.1 else i.1 = r1.1 ∨ i.1 = r3.1) ∧ j.1 = cp.1 then false
            else M ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else decide (if t then i.1 = r1.1 ∨ i.1 = r3.1 else i.1 = r2.1)
        else if _ : j.1 < m then decide (j.1 = cp.1) else true) := by
  unfold g3Flat
  dsimp only
  rw [flatMap_map_range_eq_flatOf]
  congr 1
  funext i j
  by_cases hi : i.1 < m
  · have hi' : i.1 + 1 ≤ m := by omega
    by_cases hj : j.1 < m
    · have hj' : j.1 + 1 ≤ m := by omega
      simp only [hi, hi', hj, hj', decide_true, ↓reduceIte, ↓reduceDIte]
      cases t
      · by_cases hd : (i.1 = r1.1 ∨ i.1 = r3.1) ∧ j.1 = cp.1
        · simp [hd]
        · have hd' : ¬ (((decide (i.1 = r1.1) || decide (i.1 = r3.1)) && decide (j.1 = cp.1)) = true) := by
            simpa [Bool.and_eq_true, Bool.or_eq_true] using hd
          simp only [Bool.false_eq_true, ↓reduceIte, hd, hd']
          exact matGet_flatOf M ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · by_cases hd : i.1 = r2.1 ∧ j.1 = cp.1
        · simp [hd]
        · have hd' : ¬ ((decide (i.1 = r2.1) && decide (j.1 = cp.1)) = true) := by
            simpa [Bool.and_eq_true] using hd
          simp only [↓reduceIte, hd, hd']
          exact matGet_flatOf M ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · have hj' : ¬ (j.1 + 1 ≤ m) := by omega
      cases t
      · simp [hi, hi', hj, hj']
      · by_cases h1 : i.1 = r1.1 <;> by_cases h3 : i.1 = r3.1 <;> simp [hi, hi', hj, hj', h1, h3]
  · have hi' : ¬ (i.1 + 1 ≤ m) := by omega
    by_cases hj : j.1 < m
    · have hj' : j.1 + 1 ≤ m := by omega
      simp only [hi, hi', hj, hj', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    · have hj' : ¬ (j.1 + 1 ≤ m) := by omega
      simp only [hi, hi', hj, hj', decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

private lemma mem_t3BadPairs_iff {m : ℕ} (hm : 5 ≤ m) (M : Fin m → Fin m → Bool)
    {r1 r2 r3 cp : Fin m} (hr12 : r1 ≠ r2) (hr13 : r1 ≠ r3) (hr23 : r2 ≠ r3) (jk : ℕ × ℕ) :
    jk ∈ t3BadPairs (((m, List.range m), flatOf M), ((r1.1, r2.1), (r3.1, cp.1))) ↔
      ∃ j k : Fin m, jk = (j.1, k.1) ∧
        j ≠ cp ∧ k ≠ cp ∧ j.1 < k.1 ∧
        ((if M r2 j = true ∧ M r3 k = true then 1 else 0) + (if M r2 k = true ∧ M r3 j = true then 1 else 0)) +
        ((if M r1 j = true ∧ M r2 k = true then 1 else 0) + (if M r1 k = true ∧ M r2 j = true then 1 else 0)) ≠
        ((if M r1 j = true ∧ M r3 k = true then 1 else 0) + (if M r1 k = true ∧ M r3 j = true then 1 else 0)) ∧
        Nat.card {e : {x : Fin m // x ≠ r1 ∧ x ≠ r2 ∧ x ≠ r3} ≃
            {y : Fin m // y ≠ cp ∧ y ≠ j ∧ y ≠ k} // ∀ x, M x.1 (e x).1 = true} ≠ 0 := by
  unfold t3BadPairs
  rw [List.mem_filter]
  constructor
  · rintro ⟨hmem, hcond⟩
    have hrng := (mem_allPairsOf_iff _ _).mp hmem
    let jfin : Fin m := ⟨jk.1, List.mem_range.mp hrng.1⟩
    let kfin : Fin m := ⟨jk.2, List.mem_range.mp hrng.2⟩
    have hjk_eq : jk = (jfin.1, kfin.1) := by rcases jk with ⟨a, b⟩; rfl
    have hp23 : p2Algo m (flatOf M) r2.1 r3.1 jk.1 jk.2 =
        (if M r2 jfin = true ∧ M r3 kfin = true then 1 else 0) +
        (if M r2 kfin = true ∧ M r3 jfin = true then 1 else 0) := p2Algo_flatOf M r2 r3 jfin kfin
    have hp12 : p2Algo m (flatOf M) r1.1 r2.1 jk.1 jk.2 =
        (if M r1 jfin = true ∧ M r2 kfin = true then 1 else 0) +
        (if M r1 kfin = true ∧ M r2 jfin = true then 1 else 0) := p2Algo_flatOf M r1 r2 jfin kfin
    have hp13 : p2Algo m (flatOf M) r1.1 r3.1 jk.1 jk.2 =
        (if M r1 jfin = true ∧ M r3 kfin = true then 1 else 0) +
        (if M r1 kfin = true ∧ M r3 jfin = true then 1 else 0) := p2Algo_flatOf M r1 r3 jfin kfin
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      hp23, hp12, hp13] at hcond
    rcases hcond with ⟨⟨⟨⟨hjcp, hkcp⟩, hjlt⟩, hneq⟩, hmf⟩
    have hjcp' : jfin ≠ cp := fun h => hjcp (congrArg Fin.val h)
    have hkcp' : kfin ≠ cp := fun h => hkcp (congrArg Fin.val h)
    have hjklt : jfin.1 < kfin.1 := by dsimp [jfin, kfin]; omega
    have hjkne : jfin ≠ kfin := fun h => by have := congrArg Fin.val h; omega
    refine ⟨jfin, kfin, hjk_eq, hjcp', hkcp', hjklt, hneq, fun hz => ?_⟩
    have hmt := (minor3IsZero_eq_true_iff hm M hr12 hr13 hr23 hjcp'.symm hkcp'.symm hjkne).mpr hz
    rw [hmt] at hmf
    cases hmf
  · rintro ⟨j, k, rfl, hjcp, hkcp, hjklt, hneq, hnz⟩
    refine ⟨(mem_allPairsOf_iff _ _).mpr ⟨List.mem_range.mpr j.2, List.mem_range.mpr k.2⟩, ?_⟩
    have hjkne : j ≠ k := fun h => by have := congrArg Fin.val h; omega
    have hmf : minor3IsZero (((m, List.range m), flatOf M), (((r1.1, r2.1), (cp.1, j.1)), (r3.1, k.1))) = false := by
      cases hb : minor3IsZero (((m, List.range m), flatOf M), (((r1.1, r2.1), (cp.1, j.1)), (r3.1, k.1))) with
      | false => rfl
      | true => exact absurd ((minor3IsZero_eq_true_iff hm M hr12 hr13 hr23 hjcp.symm hkcp.symm hjkne).mp hb) hnz
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      p2Algo_flatOf]
    exact ⟨⟨⟨⟨fun h => hjcp (Fin.ext h), fun h => hkcp (Fin.ext h)⟩, by omega⟩, hneq⟩, hmf⟩

private lemma t3Cond_eq_true_iff {m : ℕ} (hm : 5 ≤ m) (M : Fin m → Fin m → Bool)
    (t : Bool) (r1 r2 r3 cp : Fin m) :
    t3Cond (((m, List.range m), flatOf M), (t, ((r1.1, r2.1), (r3.1, cp.1)))) = true ↔
      ∃ j0 k0 : Fin m,
        r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ j0 ≠ cp ∧ k0 ≠ cp ∧ j0.1 < k0.1 ∧
        (if t then M r2 cp = true else M r1 cp = true ∧ M r3 cp = true) ∧
        (if t then
            ((if M r2 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r2 k0 = true ∧ M r3 j0 = true then 1 else 0)) +
            ((if M r1 j0 = true ∧ M r2 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r2 j0 = true then 1 else 0)) =
            ((if M r1 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r3 j0 = true then 1 else 0)) + 1
          else
            ((if M r1 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r3 j0 = true then 1 else 0)) =
            ((if M r2 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r2 k0 = true ∧ M r3 j0 = true then 1 else 0)) +
            ((if M r1 j0 = true ∧ M r2 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r2 j0 = true then 1 else 0)) + 1) ∧
        Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
            {j : Fin m // j ≠ cp ∧ j ≠ j0 ∧ j ≠ k0} // ∀ i, M i.1 (e i).1 = true} = 1 ∧
        (∀ j k : Fin m, j ≠ cp → k ≠ cp → j.1 < k.1 → (j ≠ j0 ∨ k ≠ k0) →
          ((if M r2 j = true ∧ M r3 k = true then 1 else 0) + (if M r2 k = true ∧ M r3 j = true then 1 else 0)) +
          ((if M r1 j = true ∧ M r2 k = true then 1 else 0) + (if M r1 k = true ∧ M r2 j = true then 1 else 0)) ≠
          ((if M r1 j = true ∧ M r3 k = true then 1 else 0) + (if M r1 k = true ∧ M r3 j = true then 1 else 0)) →
          Nat.card {e : {i : Fin m // i ≠ r1 ∧ i ≠ r2 ∧ i ≠ r3} ≃
              {y : Fin m // y ≠ cp ∧ y ≠ j ∧ y ≠ k} // ∀ i, M i.1 (e i).1 = true} = 0) := by
  let g : GraphCtx := ((m, List.range m), flatOf M)
  let q : Quad := ((r1.1, r2.1), (r3.1, cp.1))
  unfold t3Cond
  dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    matGet_flatOf]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h12, h13⟩, h23⟩, hcp⟩, hbadLen⟩, hcoeff⟩, hunit⟩
    have hr12 : r1 ≠ r2 := fun h => h12 (congrArg Fin.val h)
    have hr13 : r1 ≠ r3 := fun h => h13 (congrArg Fin.val h)
    have hr23 : r2 ≠ r3 := fun h => h23 (congrArg Fin.val h)
    cases hbad : t3BadPairs (g, q) with
    | nil => simp [g, q, hbad] at hbadLen
    | cons a l =>
      have hl : l = [] := by
        have : (a :: l).length = 1 := by simpa [g, q, hbad] using hbadLen
        cases l with
        | nil => rfl
        | cons _ _ => simp at this
      subst hl
      have ha_mem : a ∈ t3BadPairs (g, q) := by rw [hbad]; exact List.mem_cons_self ..
      obtain ⟨j0, k0, rfl, hj0cp, hk0cp, hjk0lt, _, _⟩ :=
        (mem_t3BadPairs_iff hm M hr12 hr13 hr23 a).mp ha_mem
      have hjk0ne : j0 ≠ k0 := fun h => by have := congrArg Fin.val h; omega
      have hunit' : minor3IsUnit (g, (((r1.1, r2.1), (cp.1, j0.1)), (r3.1, k0.1))) = true := by
        simpa [g, q, hbad] using hunit
      have hm1 := (minor3IsUnit_eq_true_iff M hr12 hr13 hr23 hj0cp.symm hk0cp.symm hjk0ne).mp hunit'
      have hcp' : if t then M r2 cp = true else M r1 cp = true ∧ M r3 cp = true := by
        cases t
        · simpa [Bool.and_eq_true] using hcp
        · simpa using hcp
      have hcoeff' :
          if t then
            ((if M r2 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r2 k0 = true ∧ M r3 j0 = true then 1 else 0)) +
            ((if M r1 j0 = true ∧ M r2 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r2 j0 = true then 1 else 0)) =
            ((if M r1 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r3 j0 = true then 1 else 0)) + 1
          else
            ((if M r1 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r3 j0 = true then 1 else 0)) =
            ((if M r2 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r2 k0 = true ∧ M r3 j0 = true then 1 else 0)) +
            ((if M r1 j0 = true ∧ M r2 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r2 j0 = true then 1 else 0)) + 1 := by
        cases t <;> simpa [g, q, hbad, p2Algo_flatOf] using hcoeff
      refine ⟨j0, k0, hr12, hr13, hr23, hj0cp, hk0cp, hjk0lt, hcp', hcoeff', hm1, ?_⟩
      intro j k hjcp hkcp hjklt hne hneq
      by_contra hnz
      have hjk_mem : (j.1, k.1) ∈ t3BadPairs (g, q) :=
        (mem_t3BadPairs_iff hm M hr12 hr13 hr23 (j.1, k.1)).mpr
          ⟨j, k, rfl, hjcp, hkcp, hjklt, hneq, hnz⟩
      rw [hbad] at hjk_mem
      simp only [List.mem_singleton, Prod.mk.injEq] at hjk_mem
      rcases hne with hnj | hnk
      · exact hnj (Fin.ext hjk_mem.1)
      · exact hnk (Fin.ext hjk_mem.2)
  · rintro ⟨j0, k0, hr12, hr13, hr23, hj0cp, hk0cp, hjk0lt, hcp, hcoeff, hm1, hzero⟩
    have hjk0ne : j0 ≠ k0 := fun h => by have := congrArg Fin.val h; omega
    have hneq0 :
        ((if M r2 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r2 k0 = true ∧ M r3 j0 = true then 1 else 0)) +
        ((if M r1 j0 = true ∧ M r2 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r2 j0 = true then 1 else 0)) ≠
        ((if M r1 j0 = true ∧ M r3 k0 = true then 1 else 0) + (if M r1 k0 = true ∧ M r3 j0 = true then 1 else 0)) := by
      cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcoeff <;> omega
    have hnd : (t3BadPairs (g, q)).Nodup :=
      (nodup_allPairsOf List.nodup_range).filter _
    have hmem0 : (j0.1, k0.1) ∈ t3BadPairs (g, q) :=
      (mem_t3BadPairs_iff hm M hr12 hr13 hr23 (j0.1, k0.1)).mpr
        ⟨j0, k0, rfl, hj0cp, hk0cp, hjk0lt, hneq0, by omega⟩
    have hall : ∀ x ∈ t3BadPairs (g, q), x = (j0.1, k0.1) := by
      intro x hx
      obtain ⟨j, k, rfl, hjcp, hkcp, hjklt, hneq, hnz⟩ :=
        (mem_t3BadPairs_iff hm M hr12 hr13 hr23 x).mp hx
      by_cases hsame : j = j0 ∧ k = k0
      · rw [hsame.1, hsame.2]
      · have hne : j ≠ j0 ∨ k ≠ k0 := by tauto
        exact absurd (hzero j k hjcp hkcp hjklt hne hneq) hnz
    have hbad_eq : t3BadPairs (g, q) = [(j0.1, k0.1)] :=
      eq_singleton_of_nodup_mem_all_eq hnd hmem0 hall
    have hunit : minor3IsUnit (g, (((r1.1, r2.1), (cp.1, j0.1)), (r3.1, k0.1))) = true :=
      (minor3IsUnit_eq_true_iff M hr12 hr13 hr23 hj0cp.symm hk0cp.symm hjk0ne).mpr hm1
    have hcp' : (if t then M r2 cp else M r1 cp && M r3 cp) = true := by
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcp ⊢
        simp [hcp.1, hcp.2]
      · simpa using hcp
    refine ⟨⟨⟨⟨⟨⟨fun h => hr12 (Fin.ext h), fun h => hr13 (Fin.ext h)⟩,
      fun h => hr23 (Fin.ext h)⟩, hcp'⟩, ?_⟩, ?_⟩, ?_⟩
    · change (t3BadPairs (g, q)).length = 1
      rw [hbad_eq]; rfl
    · change (if t then
          decide (p2Algo m (flatOf M) r2.1 r3.1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).2 +
                  p2Algo m (flatOf M) r1.1 r2.1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).2 =
                  p2Algo m (flatOf M) r1.1 r3.1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).2 + 1)
        else
          decide (p2Algo m (flatOf M) r1.1 r3.1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).2 =
                  p2Algo m (flatOf M) r2.1 r3.1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).2 +
                  p2Algo m (flatOf M) r1.1 r2.1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).1 ((t3BadPairs (g, q))[0]?.getD (0, 0)).2 + 1)) = true
      rw [hbad_eq]
      cases t <;> simpa [p2Algo_flatOf] using hcoeff
    · change minor3IsUnit (g, (((r1.1, r2.1), (cp.1, ((t3BadPairs (g, q))[0]?.getD (0, 0)).1)),
        (r3.1, ((t3BadPairs (g, q))[0]?.getD (0, 0)).2))) = true
      rw [hbad_eq]
      exact hunit

theorem f3r_spec (m : ℕ) (A : Fin m → Fin m → Bool) :
    let M3 (M : Fin m → Fin m → Bool) (a b c d f g : Fin m) :=
      Nat.card {e : {i : Fin m // i ≠ a ∧ i ≠ b ∧ i ≠ c} ≃ {j : Fin m // j ≠ d ∧ j ≠ f ∧ j ≠ g} // ∀ i, M i.1 (e i).1 = true}
    let p2 (M : Fin m → Fin m → Bool) (a b j k : Fin m) :=
      (if M a j = true ∧ M b k = true then 1 else 0) + (if M a k = true ∧ M b j = true then 1 else 0)
    let T3 (M : Fin m → Fin m → Bool) (t : Bool) (r1 r2 r3 cp j0 k0 : Fin m) :=
      r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ j0 ≠ cp ∧ k0 ≠ cp ∧ j0.1 < k0.1 ∧
      (if t then M r2 cp = true else M r1 cp = true ∧ M r3 cp = true) ∧
      (if t then p2 M r2 r3 j0 k0 + p2 M r1 r2 j0 k0 = p2 M r1 r3 j0 k0 + 1
       else p2 M r1 r3 j0 k0 = p2 M r2 r3 j0 k0 + p2 M r1 r2 j0 k0 + 1) ∧
      M3 M r1 r2 r3 cp j0 k0 = 1 ∧
      (∀ j k, j ≠ cp → k ≠ cp → j.1 < k.1 → (j ≠ j0 ∨ k ≠ k0) →
        p2 M r2 r3 j k + p2 M r1 r2 j k ≠ p2 M r1 r3 j k → M3 M r1 r2 r3 cp j k = 0)
    let g3 (M : Fin m → Fin m → Bool) (t : Bool) (r1 r2 r3 cp : Fin m) (i j : Fin (m + 1)) : Bool :=
      if hi : i.1 < m then
        if hj : j.1 < m then
          if (if t then i.1 = r2.1 else i.1 = r1.1 ∨ i.1 = r3.1) ∧ j.1 = cp.1 then false
          else M ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else decide (if t then i.1 = r1.1 ∨ i.1 = r3.1 else i.1 = r2.1)
      else if _ : j.1 < m then decide (j.1 = cp.1) else true
    let AT : Fin m → Fin m → Bool := fun a b => A b a
    7 ≤ m →
    (∃ t r1 r2 r3 cp j0 k0, T3 A t r1 r2 r3 cp j0 k0 ∧ f3r (encode A) = false :: encode (g3 A t r1 r2 r3 cp)) ∨
    (∃ t c1 c2 c3 rp i0 l0, T3 AT t c1 c2 c3 rp i0 l0 ∧ f3r (encode A) = false :: encode (fun i j => g3 AT t c1 c2 c3 rp j i)) ∨
    ((∀ t r1 r2 r3 cp j0 k0, ¬ T3 A t r1 r2 r3 cp j0 k0) ∧
     (∀ t c1 c2 c3 rp i0 l0, ¬ T3 AT t c1 c2 c3 rp i0 l0) ∧ f3r (encode A) = true :: encode A) := by
  intro M3 p2 T3 g3 AT hm7
  have hm5 : 5 ≤ m := by omega
  let g : GraphCtx := ((m, List.range m), flatOf A)
  let gT : GraphCtx := ((m, List.range m), flatOf AT)
  have hgT_eq : ((m, List.range m), transposeFlat ((m, List.range m), flatOf A)) = gT := by
    simp [gT, AT, transposeFlat_eq_flatOf]
  set hitsR := t3Hits g
  set hitsC := t3Hits gT
  have hf3r_unfold : f3r (encode A) =
      if !decide (hitsR.length = 0) then
        let c := hitsR[0]?.getD (false, ((0, 0), (0, 0)))
        [false] ++ (List.replicate m true ++ [true]) ++ [false] ++
          (List.replicate m true ++ [true]) ++ [false] ++
          g3Flat ((g, List.range (m + 1)), c)
      else if !decide (hitsC.length = 0) then
        let c := hitsC[0]?.getD (false, ((0, 0), (0, 0)))
        [false] ++ (List.replicate m true ++ [true]) ++ [false] ++
          (List.replicate m true ++ [true]) ++ [false] ++
          transposeFlat ((m + 1, List.range (m + 1)), g3Flat ((gT, List.range (m + 1)), c))
      else
        [true] ++ List.replicate m true ++ [false] ++ List.replicate m true ++ [false] ++ flatOf A := by
    unfold f3r f3rBody
    rw [parseInput_encode]
    simp only [List.length_replicate, List.length_append, List.length_singleton, hgT_eq]
    rfl
  by_cases hR0 : hitsR.length = 0
  · by_cases hC0 : hitsC.length = 0
    · right; right
      refine ⟨?_, ?_, ?_⟩
      · intro t r1 r2 r3 cp j0 k0 hT3
        have hcond : t3Cond (g, (t, ((r1.1, r2.1), (r3.1, cp.1)))) = true :=
          (t3Cond_eq_true_iff hm5 A t r1 r2 r3 cp).mpr ⟨j0, k0, hT3⟩
        have hmem : (t, ((r1.1, r2.1), (r3.1, cp.1))) ∈ hitsR := by
          simp only [hitsR, t3Hits, g, List.mem_filter]
          exact ⟨(mem_allT3Cands_range_iff _).mpr ⟨r1.2, r2.2, r3.2, cp.2⟩, hcond⟩
        have hpos : 0 < hitsR.length := List.length_pos_of_mem hmem
        omega
      · intro t c1 c2 c3 rp i0 l0 hT3
        have hcond : t3Cond (gT, (t, ((c1.1, c2.1), (c3.1, rp.1)))) = true :=
          (t3Cond_eq_true_iff hm5 AT t c1 c2 c3 rp).mpr ⟨i0, l0, hT3⟩
        have hmem : (t, ((c1.1, c2.1), (c3.1, rp.1))) ∈ hitsC := by
          simp only [hitsC, t3Hits, gT, List.mem_filter]
          exact ⟨(mem_allT3Cands_range_iff _).mpr ⟨c1.2, c2.2, c3.2, rp.2⟩, hcond⟩
        have hpos : 0 < hitsC.length := List.length_pos_of_mem hmem
        omega
      · rw [hf3r_unfold, if_neg (by simp [hR0]), if_neg (by simp [hC0]), encode_eq]
        simp [List.append_assoc]
    · right; left
      set c := hitsC[0]?.getD (false, ((0, 0), (0, 0)))
      have hc_mem : c ∈ hitsC := by
        cases h : hitsC with
        | nil => simp [h] at hC0
        | cons a l => simp [c, h]
      have hc_filt := List.mem_filter.mp hc_mem
      have hc_rng := (mem_allT3Cands_range_iff c).mp hc_filt.1
      let tf : Bool := c.1
      let c1f : Fin m := ⟨c.2.1.1, hc_rng.1⟩
      let c2f : Fin m := ⟨c.2.1.2, hc_rng.2.1⟩
      let c3f : Fin m := ⟨c.2.2.1, hc_rng.2.2.1⟩
      let rpf : Fin m := ⟨c.2.2.2, hc_rng.2.2.2⟩
      have hc_eq : c = (tf, ((c1f.1, c2f.1), (c3f.1, rpf.1))) := by
        rcases c with ⟨b, ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩⟩; rfl
      have hcond : t3Cond (gT, (tf, ((c1f.1, c2f.1), (c3f.1, rpf.1)))) = true := by
        simpa [← hc_eq] using hc_filt.2
      obtain ⟨i0, l0, hT3⟩ := (t3Cond_eq_true_iff hm5 AT tf c1f c2f c3f rpf).mp hcond
      refine ⟨tf, c1f, c2f, c3f, rpf, i0, l0, hT3, ?_⟩
      rw [hf3r_unfold, if_neg (by simp [hR0]), if_pos (by simp [hC0])]
      dsimp only
      rw [hc_eq, g3Flat_eq_flatOf AT tf c1f c2f c3f rpf, transposeFlat_eq_flatOf, encode_eq]
      have hrep : List.replicate m true ++ [true] = List.replicate (m + 1) true :=
        List.replicate_succ'.symm
      rw [hrep]
      simp [List.append_assoc, g3]
  · left
    set c := hitsR[0]?.getD (false, ((0, 0), (0, 0)))
    have hc_mem : c ∈ hitsR := by
      cases h : hitsR with
      | nil => simp [h] at hR0
      | cons a l => simp [c, h]
    have hc_filt := List.mem_filter.mp hc_mem
    have hc_rng := (mem_allT3Cands_range_iff c).mp hc_filt.1
    let tf : Bool := c.1
    let r1f : Fin m := ⟨c.2.1.1, hc_rng.1⟩
    let r2f : Fin m := ⟨c.2.1.2, hc_rng.2.1⟩
    let r3f : Fin m := ⟨c.2.2.1, hc_rng.2.2.1⟩
    let cpf : Fin m := ⟨c.2.2.2, hc_rng.2.2.2⟩
    have hc_eq : c = (tf, ((r1f.1, r2f.1), (r3f.1, cpf.1))) := by
      rcases c with ⟨b, ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩⟩; rfl
    have hcond : t3Cond (g, (tf, ((r1f.1, r2f.1), (r3f.1, cpf.1)))) = true := by
      simpa [← hc_eq] using hc_filt.2
    obtain ⟨j0, k0, hT3⟩ := (t3Cond_eq_true_iff hm5 A tf r1f r2f r3f cpf).mp hcond
    refine ⟨tf, r1f, r2f, r3f, cpf, j0, k0, hT3, ?_⟩
    rw [hf3r_unfold, if_pos (by simp [hR0])]
    dsimp only
    rw [hc_eq, g3Flat_eq_flatOf A tf r1f r2f r3f cpf, encode_eq]
    have hrep : List.replicate m true ++ [true] = List.replicate (m + 1) true :=
      List.replicate_succ'.symm
    rw [hrep]
    simp [List.append_assoc, g3]

end GenFilterMath

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 :=
  ⟨OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3.GenFilterAlgo.f3r,
   OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3.GenFilterAlgo.tm2_f3r,
   OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3.GenFilterMath.f3r_spec⟩
