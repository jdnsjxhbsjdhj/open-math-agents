import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proves `OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1.H2`:
extracting the `s.length`-bit little-endian prefix of `n` is computable in
polynomial time (`FinTM2`), and serial composition with any `IsPolyTime ext`
yields `IsPolyTime (fun p => ext (toBits p.1.length p.2))`.
-/

open ComplexityTheory Turing Computability

namespace OMA.P_Erdos78_erdos_78_variants_li_R2_H1_R1_H2

section Comp

def RIn {σ : Type} (f : σ → Option σ) (a : σ) (b : Option σ) (m : ℕ) : Prop :=
  ∃ n ≤ m, (flip bind f)^[n] (some a) = b

lemma RIn.single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    RIn f a (some b) 1 :=
  ⟨1, le_rfl, h⟩

lemma RIn.trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : RIn f a (some b) m₁) (h₂ : RIn f b c m₂) : RIn f a c (m₁ + m₂) := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma RIn.mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : RIn f a b m) (hm : m ≤ m') : RIn f a b m' := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

def pushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q => pushCount q
  | .pop _ _ q => pushCount q
  | .load _ q => pushCount q
  | .branch _ q₁ q₂ => pushCount q₁ + pushCount q₂
  | .goto _ => 0
  | .halt => 0

lemma stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushCount q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushCount]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | load a q ih =>
    simp only [TM2.stepAux, pushCount]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushCount]
    cases f v
    · exact (ih₂ v S).trans (by omega)
    · exact (ih₁ v S).trans (by omega)
  | goto f => simp [TM2.stepAux, pushCount]
  | halt => simp [TM2.stepAux, pushCount]

lemma exists_pushBound (M : FinTM2) : ∃ B : ℕ, ∀ l, pushCount (M.m l) ≤ B := by
  let _ : Fintype M.Λ := M.ΛFin
  exact ⟨Finset.univ.sup (fun l => pushCount (M.m l)),
    fun l => Finset.le_sup (f := fun l => pushCount (M.m l)) (Finset.mem_univ l)⟩

lemma step_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + B := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    exact (stepAux_len (M.m l) v S k).trans (Nat.add_le_add_left (hB l) _)

lemma iterate_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B) (n : ℕ)
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : (flip bind M.step)^[n] (some c) = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + n * B := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    cases hs : M.step c with
    | none =>
      rw [hs, iterate_none] at h
      exact absurd h (by simp)
    | some c₁ =>
      rw [hs] at h
      have h1 := ih c₁ h
      have h2 := step_len M hB hs k
      rw [Nat.succ_mul]
      omega

lemma initList_stk_len (M : FinTM2) (s : List (M.Γ M.k₀)) (k : M.K) :
    ((initList M s).stk k).length ≤ s.length := by
  by_cases h : k = M.k₀
  · subst h
    simp [initList]
  · simp [initList, h]

lemma haltList_stk_self (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk M.k₁ = s := by
  simp [haltList]

lemma haltList_stk_update (M : FinTM2) (s : List (M.Γ M.k₁)) :
    Function.update (haltList M s).stk M.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [haltList, h]

lemma out_len (M : FinTM2) {B : ℕ} (hB : ∀ l, pushCount (M.m l) ≤ B)
    {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) : out.length ≤ s.length + T * B := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  have h1 := iterate_len M hB n (initList M s) (haltList M out) hn M.k₁
  rw [haltList_stk_self] at h1
  have h2 := initList_stk_len M s M.k₁
  have h3 : n * B ≤ T * B := Nat.mul_le_mul_right B hle
  omega

variable (M N : FinTM2) (eo : M.Γ M.k₁ ≃ Bool) (ei : N.Γ N.k₀ ≃ Bool)

abbrev KK : Type := M.K ⊕ (N.K ⊕ Unit)
abbrev LL : Type := M.Λ ⊕ (N.Λ ⊕ Bool)
abbrev VV : Type := M.σ × N.σ × Option Bool
abbrev GG : KK M N → Type := fun k =>
  Sum.casesOn (motive := fun _ => Type) k M.Γ
    (fun k' => Sum.casesOn (motive := fun _ => Type) k' N.Γ (fun _ => Bool))

def liftM : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inl k) (fun v => f v.1) (liftM q)
  | .peek k f q => .peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .pop k f q => .pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftM q)
  | .load a q => .load (fun v => (a v.1, v.2)) (liftM q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftM q₁) (liftM q₂)
  | .goto f => .goto (fun v => Sum.inl (f v.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

def liftN : TM2.Stmt N.Γ N.Λ N.σ → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (liftN q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (liftN q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (liftN q)
  | .branch f q₁ q₂ => .branch (fun v => f v.2.1) (liftN q₁) (liftN q₂)
  | .goto f => .goto (fun v => Sum.inr (Sum.inl (f v.2.1)))
  | .halt => .halt

def prog : LL M N → TM2.Stmt (GG M N) (LL M N) (VV M N)
  | Sum.inl l => liftM M N (M.m l)
  | Sum.inr (Sum.inl l) => liftN M N (N.m l)
  | Sum.inr (Sum.inr false) =>
    .pop (Sum.inl M.k₁) (fun v (o : Option (M.Γ M.k₁)) => (v.1, v.2.1, o.map eo)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
          .goto fun _ => Sum.inr (Sum.inr false))
        (.goto fun _ => Sum.inr (Sum.inr true))
  | Sum.inr (Sum.inr true) =>
    .pop (Sum.inr (Sum.inr ())) (fun v (o : Option Bool) => (v.1, v.2.1, o)) <|
      .branch (fun v => v.2.2.isSome)
        (.push (Sum.inr (Sum.inl N.k₀)) (fun v => ei.symm (v.2.2.getD false)) <|
          .goto fun _ => Sum.inr (Sum.inr true))
        (.goto fun _ => Sum.inr (Sum.inl N.main))

def Cmp : FinTM2 :=
  letI := M.kFin
  letI := N.kFin
  letI := M.ΛFin
  letI := N.ΛFin
  letI := M.σFin
  letI := N.σFin
  { K := KK M N
    k₀ := Sum.inl M.k₀
    k₁ := Sum.inr (Sum.inl N.k₁)
    Γ := GG M N
    Λ := LL M N
    main := Sum.inl M.main
    σ := VV M N
    initialState := (M.initialState, N.initialState, none)
    Γk₀Fin := M.Γk₀Fin
    m := prog M N eo ei }

def mk (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    ∀ k : KK M N, List (GG M N k)
  | Sum.inl k => SM k
  | Sum.inr (Sum.inl k) => SN k
  | Sum.inr (Sum.inr _) => a

variable {M N} {eo} {ei}

lemma upd_M (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : M.K)
    (v : List (GG M N (Sum.inl k))) :
    Function.update (mk M N SM SN a) (Sum.inl k) v = mk M N (Function.update SM k v) SN a := by
  funext k'
  rcases k' with k' | k' | k'
  · by_cases h : k' = k
    · subst h; simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

lemma upd_N (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (k : N.K)
    (v : List (GG M N (Sum.inr (Sum.inl k)))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inl k)) v =
      mk M N SM (Function.update SN k v) a := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · by_cases h : k' = k
    · subst h; simp [Function.update, mk]
    · simp [Function.update, mk, h]
  · simp [Function.update, mk]

lemma upd_A (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (v : List (GG M N (Sum.inr (Sum.inr ())))) :
    Function.update (mk M N SM SN a) (Sum.inr (Sum.inr ())) v = mk M N SM SN v := by
  funext k'
  rcases k' with k' | k' | k'
  · simp [Function.update, mk]
  · simp [Function.update, mk]
  · simp [Function.update, mk]

def liftCfgM (c : TM2.Cfg M.Γ M.Λ M.σ) : (Cmp M N eo ei).Cfg :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, N.initialState, none),
    mk M N c.stk (fun _ => []) []⟩

def liftCfgN (c : TM2.Cfg N.Γ N.Λ N.σ) : (Cmp M N eo ei).Cfg :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (M.initialState, c.var, none),
    mk M N (fun _ => []) c.stk []⟩

def cfg (b : Bool) (o : Option Bool) (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k))
    (a : List Bool) : (Cmp M N eo ei).Cfg :=
  ⟨some (Sum.inr (Sum.inr b)), (M.initialState, N.initialState, o), mk M N SM SN a⟩

lemma stepAux_liftM (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftM M N q) (v, N.initialState, none) (mk M N S (fun _ => []) []) =
      liftCfgM (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftM, TM2.stepAux]; rw [upd_M]; exact ih _ _
  | peek k f q ih => simp only [liftM, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [liftM, TM2.stepAux]; rw [upd_M]; exact ih _ _
  | load a q ih => simp only [liftM, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftM, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftM {c c' : TM2.Cfg M.Γ M.Λ M.σ} (h : M.step c = some c') :
    (Cmp M N eo ei).step (liftCfgM c) = some (liftCfgM c') := by
  rcases c with ⟨_ | l, v, S⟩
  · exact absurd h (by simp [FinTM2.step, TM2.step])
  · have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    injection h' with h'
    subst h'
    show some (TM2.stepAux (liftM M N (M.m l)) (v, N.initialState, none)
      (mk M N S (fun _ => []) [])) = _
    exact congrArg some (stepAux_liftM (eo := eo) (ei := ei) (M.m l) v S)

lemma iterate_liftM (n : ℕ) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : (flip bind M.step)^[n] (some c) = some c') :
    (flip bind (Cmp M N eo ei).step)^[n] (some (liftCfgM c)) = some (liftCfgM c') := by
  induction n generalizing c with
  | zero =>
    have h' : some c = some c' := h
    injection h' with h'
    subst h'
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.step)^[n] (M.step c) = some c' at h
    change (flip bind (Cmp M N eo ei).step)^[n] ((Cmp M N eo ei).step (liftCfgM c)) = _
    cases hs : M.step c with
    | none => rw [hs, iterate_none] at h; exact absurd h (by simp)
    | some c₁ => rw [hs] at h; rw [step_liftM hs]; exact ih c₁ h

lemma stepAux_liftN (q : TM2.Stmt N.Γ N.Λ N.σ) (v : N.σ) (S : ∀ k, List (N.Γ k)) :
    TM2.stepAux (liftN M N q) (M.initialState, v, none) (mk M N (fun _ => []) S []) =
      liftCfgN (eo := eo) (ei := ei) (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftN, TM2.stepAux]; rw [upd_N]; exact ih _ _
  | peek k f q ih => simp only [liftN, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [liftN, TM2.stepAux]; rw [upd_N]; exact ih _ _
  | load a q ih => simp only [liftN, TM2.stepAux]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftN, TM2.stepAux, ih₁, ih₂]
    cases f v <;> rfl
  | goto f => rfl
  | halt => rfl

lemma step_liftN (c : TM2.Cfg N.Γ N.Λ N.σ) :
    (Cmp M N eo ei).step (liftCfgN c) = (N.step c).map liftCfgN := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · show some (TM2.stepAux (liftN M N (N.m l)) (M.initialState, v, none)
      (mk M N (fun _ => []) S [])) = _
    rw [stepAux_liftN]
    rfl

lemma iterate_liftN (n : ℕ) (o : Option (TM2.Cfg N.Γ N.Λ N.σ)) :
    (flip bind (Cmp M N eo ei).step)^[n] (o.map liftCfgN) =
      ((flip bind N.step)^[n] o).map liftCfgN := by
  have hs : Function.Semiconj (Option.map (liftCfgN (M := M) (N := N) (eo := eo) (ei := ei)))
      (flip bind N.step) (flip bind (Cmp M N eo ei).step) := by
    intro o
    rcases o with _ | c
    · rfl
    · show (N.step c).map liftCfgN = (Cmp M N eo ei).step (liftCfgN c)
      rw [step_liftN]
  exact ((hs.iterate_right n) o).symm

lemma step_mv1_cons (o : Option Bool) (c : M.Γ M.k₁) (s : List (M.Γ M.k₁))
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = c :: s) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg false (some (eo c)) (Function.update SM M.k₁ s) SN (eo c :: a)) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv1_nil (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool)
    (h : SM M.k₁ = []) :
    (Cmp M N eo ei).step (cfg false o SM SN a) =
      some (cfg true none (Function.update SM M.k₁ []) SN a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr false)))
    (M.initialState, N.initialState, o) (mk M N SM SN a)) = _
  simp [prog, TM2.stepAux, mk, upd_M, upd_A, cfg, h]
  rfl

lemma step_mv2_cons (o : Option Bool) (c : Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) :
    (Cmp M N eo ei).step (cfg true o SM SN (c :: a)) =
      some (cfg true (some c) SM (Function.update SN N.k₀ (ei.symm c :: SN N.k₀)) a) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N SM SN (c :: a))) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, cfg]
  rfl

lemma step_mv2_nil (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    (Cmp M N eo ei).step (cfg true o (fun _ => []) SN []) =
      some (liftCfgN ⟨some N.main, N.initialState, SN⟩) := by
  show some (TM2.stepAux (prog M N eo ei (Sum.inr (Sum.inr true)))
    (M.initialState, N.initialState, o) (mk M N (fun _ => []) SN [])) = _
  simp [prog, TM2.stepAux, mk, upd_N, upd_A, liftCfgN]
  rfl

lemma mv1_run (s : List (M.Γ M.k₁)) (o : Option Bool)
    (SM : ∀ k, List (M.Γ k)) (SN : ∀ k, List (N.Γ k)) (a : List Bool) (h : SM M.k₁ = s) :
    RIn (Cmp M N eo ei).step (cfg false o SM SN a)
      (some (cfg true none (Function.update SM M.k₁ []) SN ((s.map eo).reverse ++ a)))
      (s.length + 1) := by
  induction s generalizing o SM a with
  | nil => exact RIn.single (step_mv1_nil o SM SN a h)
  | cons c s ih =>
    have h1 := RIn.single (step_mv1_cons (eo := eo) (ei := ei) o c s SM SN a h)
    have h2 := ih (some (eo c)) (Function.update SM M.k₁ s) (eo c :: a)
      (Function.update_self _ _ _)
    have := RIn.trans h1 h2
    simp only [Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma mv2_run (a : List Bool) (o : Option Bool) (SN : ∀ k, List (N.Γ k)) :
    RIn (Cmp M N eo ei).step (cfg true o (fun _ => []) SN a)
      (some (liftCfgN ⟨some N.main, N.initialState,
        Function.update SN N.k₀ ((a.map ei.symm).reverse ++ SN N.k₀)⟩))
      (a.length + 1) := by
  induction a generalizing o SN with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
    exact RIn.single (step_mv2_nil o SN)
  | cons c a ih =>
    have := RIn.trans (RIn.single (step_mv2_cons (eo := eo) (ei := ei) o c (fun _ => []) SN a))
      (ih (some c) _)
    simp only [Function.update_self, Function.update_idem] at this
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using this

lemma initList_stk (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList]
  · simp [initList, h]

lemma initList_Cmp (s : List (M.Γ M.k₀)) :
    initList (Cmp M N eo ei) s = liftCfgM (initList M s) := by
  simp only [initList, liftCfgM]
  congr 1
  funext k
  rcases k with k | k | k
  · by_cases h : k = M.k₀
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne; exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (heq : (Sum.inl k : KK M N) = Sum.inl M.k₀)) h
      · rfl
  · rfl
  · rfl

lemma initList_N (s : List (N.Γ N.k₀)) :
    liftCfgN (eo := eo) (ei := ei)
      ⟨some N.main, N.initialState, Function.update (fun _ => []) N.k₀ s⟩ =
      liftCfgN (eo := eo) (ei := ei) (initList N s) := by
  have : (initList N s) = ⟨some N.main, N.initialState, (initList N s).stk⟩ := rfl
  rw [this, initList_stk]

lemma haltList_Cmp (s : List (N.Γ N.k₁)) :
    liftCfgN (eo := eo) (ei := ei) (haltList N s) = haltList (Cmp M N eo ei) s := by
  simp only [liftCfgN, haltList]
  congr 1
  funext k
  rcases k with k | k | k
  · rfl
  · by_cases h : k = N.k₁
    · subst h
      simp [mk]
      split
      · rfl
      · rename_i hne; exact absurd rfl hne
    · simp [mk, h]
      split
      · rename_i heq
        exact absurd (Sum.inl_injective (Sum.inr_injective
          (heq : (Sum.inr (Sum.inl k) : KK M N) = Sum.inr (Sum.inl N.k₁)))) h
      · rfl
  · rfl

lemma run_M {s : List (M.Γ M.k₀)} {out : List (M.Γ M.k₁)} {T : ℕ}
    (h : TM2OutputsInTime M s (some out) T) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (cfg false none (haltList M out).stk (fun _ => []) [])) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  rw [initList_Cmp]
  exact iterate_liftM n (initList M s) (haltList M out) hn

lemma run_N {s : List (N.Γ N.k₀)} {out : List (N.Γ N.k₁)} {T : ℕ}
    (h : TM2OutputsInTime N s (some out) T) :
    RIn (Cmp M N eo ei).step (liftCfgN (initList N s))
      (some (haltList (Cmp M N eo ei) out)) T := by
  obtain ⟨⟨n, hn⟩, hle⟩ := h
  refine ⟨n, hle, ?_⟩
  have := iterate_liftN (M := M) (N := N) (eo := eo) (ei := ei) n (some (initList N s))
  change (flip bind (Cmp M N eo ei).step)^[n] (Option.map liftCfgN (some (initList N s))) = _
  rw [this]
  refine (congrArg (Option.map liftCfgN) hn).trans ?_
  show some (liftCfgN (haltList N out)) = _
  rw [haltList_Cmp]

lemma transfer_run (out : List (M.Γ M.k₁)) :
    RIn (Cmp M N eo ei).step (cfg false none (haltList M out).stk (fun _ => []) [])
      (some (liftCfgN (initList N (List.map ei.symm (List.map eo out)))))
      ((out.length + 1) + (out.length + 1)) := by
  have h2 := mv1_run (eo := eo) (ei := ei) out none (haltList M out).stk (fun _ => []) []
    (haltList_stk_self M out)
  rw [haltList_stk_update] at h2
  have h3 := mv2_run (M := M) (eo := eo) (ei := ei) ((out.map eo).reverse ++ []) none
    (fun _ => [])
  have hcfg : (List.map ei.symm ((out.map eo).reverse ++ [])).reverse ++ [] =
      List.map ei.symm (List.map eo out) := by
    simp [List.map_reverse]
  rw [hcfg, initList_N] at h3
  have hlen : ((out.map eo).reverse ++ []).length = out.length := by simp
  rw [hlen] at h3
  exact h2.trans h3

lemma comp_run {s : List (M.Γ M.k₀)} {mid : List Bool} {out : List (N.Γ N.k₁)} {T₁ T₂ : ℕ}
    (h₁ : TM2OutputsInTime M s (some (List.map eo.symm mid)) T₁)
    (h₂ : TM2OutputsInTime N (List.map ei.symm mid) (some out) T₂) :
    RIn (Cmp M N eo ei).step (initList (Cmp M N eo ei) s)
      (some (haltList (Cmp M N eo ei) out))
      (T₁ + ((mid.length + 1) + (mid.length + 1)) + T₂) := by
  have a1 := run_M (N := N) (eo := eo) (ei := ei) h₁
  have a2 := transfer_run (M := M) (N := N) (eo := eo) (ei := ei) (List.map eo.symm mid)
  have a3 := run_N (M := M) (eo := eo) (ei := ei) h₂
  have hmid : List.map eo (List.map eo.symm mid) = mid := by simp
  have hlen : (List.map eo.symm mid).length = mid.length := by simp
  rw [hmid, hlen] at a2
  exact (a1.trans a2).trans a3

theorem comp_polyTime {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (f : α → β) (g : β → γ) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (g ∘ f) := by
  obtain ⟨M⟩ := hf
  obtain ⟨N⟩ := hg
  obtain ⟨B, hB⟩ := exists_pushBound M.tm
  refine ⟨{ tm := Cmp M.tm N.tm M.outputAlphabet N.inputAlphabet
            inputAlphabet := M.inputAlphabet
            outputAlphabet := N.outputAlphabet
            time := M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
              N.time.comp (Polynomial.X + M.time * Polynomial.C B)
            outputsFun := fun a => ?_ }⟩
  have hM := M.outputsFun a
  have hN := N.outputsFun (f a)
  set x := (BitstringEncoding.toEncoding (α := α)).encode a with hx
  set y := (BitstringEncoding.toEncoding (α := β)).encode (f a) with hy
  have hlen : y.length ≤ x.length + M.time.eval x.length * B := by
    have := out_len M.tm hB hM
    simpa using this
  have hrun := comp_run (M := M.tm) (N := N.tm) (eo := M.outputAlphabet)
    (ei := N.inputAlphabet) (mid := y) hM hN
  have hb : M.time.eval x.length + ((y.length + 1) + (y.length + 1)) + N.time.eval y.length ≤
      (M.time + Polynomial.C 2 * (Polynomial.X + M.time * Polynomial.C B + 1) +
        N.time.comp (Polynomial.X + M.time * Polynomial.C B)).eval x.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    have := eval_mono N.time hlen
    generalize M.time.eval x.length * B = W at *
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := hrun.mono hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

end Comp

section PrefixTM

inductive Tape | input | count | work | out deriving DecidableEq
instance : Fintype Tape := ⟨{.input, .count, .work, .out}, by intro t; cases t <;> simp⟩

inductive Label | readS | loop | rev | clear deriving DecidableEq
instance : Fintype Label := ⟨{.readS, .loop, .rev, .clear}, by intro l; cases l <;> simp⟩

abbrev Reg := Option Bool

def tapes (i c w o : List Bool) : Tape → List Bool
  | .input => i
  | .count => c
  | .work => w
  | .out => o

lemma getI (i c w o : List Bool) : tapes i c w o .input = i := rfl
lemma getC (i c w o : List Bool) : tapes i c w o .count = c := rfl
lemma getW (i c w o : List Bool) : tapes i c w o .work = w := rfl
lemma getO (i c w o : List Bool) : tapes i c w o .out = o := rfl

lemma updI (i c w o v : List Bool) :
    Function.update (tapes i c w o) .input v = tapes v c w o := by
  funext k; cases k <;> rfl

lemma updC (i c w o v : List Bool) :
    Function.update (tapes i c w o) .count v = tapes i v w o := by
  funext k; cases k <;> rfl

lemma updW (i c w o v : List Bool) :
    Function.update (tapes i c w o) .work v = tapes i c v o := by
  funext k; cases k <;> rfl

lemma updO (i c w o v : List Bool) :
    Function.update (tapes i c w o) .out v = tapes i c w v := by
  funext k; cases k <;> rfl

abbrev Stmt := TM2.Stmt (fun _ : Tape => Bool) Label Reg

def popIn : Stmt → Stmt := .pop .input (fun _ o => o)
def skipIn5 (q : Stmt) : Stmt :=
  .pop .input (fun v _ => v)
    (.pop .input (fun v _ => v)
      (.pop .input (fun v _ => v)
        (.pop .input (fun v _ => v)
          (.pop .input (fun v _ => v) q))))

def program : Label → Stmt
  | .readS =>
    popIn (.branch (fun r => r.getD false)
      (skipIn5 (.push .count (fun _ => true) (.goto fun _ => .readS)))
      (.goto fun _ => .loop))
  | .loop =>
    .pop .count (fun _ o => o)
      (.branch Option.isSome
        (popIn (.push .work (fun _ => true)
          (.push .work (fun r => r.getD false)
            (.push .work (fun _ => false) (.goto fun _ => .loop)))))
        (.goto fun _ => .rev))
  | .rev =>
    .pop .work (fun _ o => o)
      (.branch Option.isSome
        (.push .out (fun r => r.getD false) (.goto fun _ => .rev))
        (.goto fun _ => .clear))
  | .clear =>
    popIn (.branch Option.isSome
      (.goto fun _ => .clear)
      (.load (fun _ => none) .halt))

def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .out
  Γ _ := Bool
  Λ := Label
  main := .readS
  σ := Reg
  initialState := none
  m := program

abbrev Cfg := TM2.Cfg (fun _ : Tape => Bool) Label Reg

def mkCfg (l : Option Label) (r : Reg) (i c w o : List Bool) : Cfg :=
  ⟨l, r, tapes i c w o⟩

lemma encode_list_cons (b : Bool) (s : List Bool) :
    BitstringEncoding.bitEncode (b :: s) = true :: b :: false :: BitstringEncoding.bitEncode s :=
  rfl

lemma encode_list_nil : BitstringEncoding.bitEncode ([] : List Bool) = [] := rfl

lemma delimit_encode_list_cons (b : Bool) (s : List Bool) :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode (b :: s)) =
      true :: true :: true :: b :: true :: false ::
        BitstringEncoding.delimit (BitstringEncoding.bitEncode s) := by
  rw [encode_list_cons]
  rfl

lemma delimit_encode_list_nil :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode ([] : List Bool)) = [false] := rfl

lemma encodeNat_head_tail (n : ℕ) :
    (Computability.encodeNat n).head?.getD false = n.testBit 0 ∧
    (Computability.encodeNat n).tail = Computability.encodeNat (n / 2) := by
  have hnum : ∀ m : Num,
      (Computability.encodeNum m).head?.getD false = (m : ℕ).testBit 0 ∧
      (Computability.encodeNum m).tail = Computability.encodeNat ((m : ℕ) / 2) := by
    intro m
    cases m with
    | zero =>
      simp [Computability.encodeNum, Computability.encodeNat]
    | pos p =>
      cases p with
      | one =>
        simp [Computability.encodeNum, Computability.encodePosNum, Computability.encodeNat]
      | bit0 p =>
        have hc : ((Num.pos p.bit0 : Num) : ℕ) = 2 * (p : ℕ) := by
          rw [Num.cast_pos, PosNum.cast_bit0, two_mul]
        rw [hc]
        simp [Computability.encodeNum, Computability.encodePosNum, Computability.encodeNat]
      | bit1 p =>
        have hc : ((Num.pos p.bit1 : Num) : ℕ) = 2 * (p : ℕ) + 1 := by
          rw [Num.cast_pos, PosNum.cast_bit1, two_mul]
        rw [hc]
        have hd : (2 * (p : ℕ) + 1).testBit 0 = true := by simp [Nat.testBit_zero]
        have hdiv : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
        simp [hd, hdiv, Computability.encodeNat, Computability.encodeNum,
          Computability.encodePosNum]
  have hn := hnum (n : Num)
  simpa [Computability.encodeNat] using hn

def bitsPrefix (k n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin k => n.testBit i.val)

lemma bitsPrefix_zero (n : ℕ) : bitsPrefix 0 n = [] := rfl

lemma bitsPrefix_succ (k n : ℕ) :
    bitsPrefix (k + 1) n = n.testBit 0 :: bitsPrefix k (n / 2) := by
  apply List.ext_getElem
  · simp [bitsPrefix]
  · intro i h1 h2
    cases i with
    | zero => simp [bitsPrefix]
    | succ i =>
      simp [bitsPrefix, Nat.testBit_div_two]

lemma readS_step_cons (_b : Bool) (i c w o : List Bool) (r : Reg) (x1 x2 x3 x4 x5 : Bool) :
    TM2.step program (mkCfg (some .readS) r (true :: x1 :: x2 :: x3 :: x4 :: x5 :: i) c w o) =
      some (mkCfg (some .readS) (some true) i (true :: c) w o) := by
  show some (TM2.stepAux (program .readS) r (tapes (true :: x1 :: x2 :: x3 :: x4 :: x5 :: i) c w o)) = _
  simp [program, popIn, skipIn5, TM2.stepAux, getI, getC, updI, updC, mkCfg]

lemma readS_step_nil (i c w o : List Bool) (r : Reg) :
    TM2.step program (mkCfg (some .readS) r (false :: i) c w o) =
      some (mkCfg (some .loop) (some false) i c w o) := by
  show some (TM2.stepAux (program .readS) r (tapes (false :: i) c w o)) = _
  simp [program, popIn, TM2.stepAux, getI, updI, mkCfg]

lemma readS_run (s rest c w o : List Bool) (r : Reg) :
    RIn (TM2.step program)
      (mkCfg (some .readS) r (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ rest) c w o)
      (some (mkCfg (some .loop) (some false) rest (List.replicate s.length true ++ c) w o))
      (s.length + 1) := by
  induction s generalizing r c with
  | nil =>
    rw [delimit_encode_list_nil]
    simpa using RIn.single (readS_step_nil rest c w o r)
  | cons b s ih =>
    rw [delimit_encode_list_cons]
    have h1 := RIn.single (readS_step_cons b (BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ rest)
      c w o r true true b true false)
    have h2 := ih (true :: c) (some true)
    have h3 := h1.trans h2
    rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h3

lemma loop_step_cons (i c w o : List Bool) (r : Reg) (b : Bool) :
    TM2.step program (mkCfg (some .loop) r i (b :: c) w o) =
      some (mkCfg (some .loop) i.head? i.tail c (false :: i.head?.getD false :: true :: w) o) := by
  show some (TM2.stepAux (program .loop) r (tapes i (b :: c) w o)) = _
  simp [program, popIn, TM2.stepAux, getI, getC, getW, updI, updC, updW, mkCfg]

lemma loop_step_nil (i w o : List Bool) (r : Reg) :
    TM2.step program (mkCfg (some .loop) r i [] w o) =
      some (mkCfg (some .rev) none i [] w o) := by
  show some (TM2.stepAux (program .loop) r (tapes i [] w o)) = _
  simp [program, TM2.stepAux, getC, updC, mkCfg]

lemma loop_run (k n : ℕ) (w o : List Bool) (r : Reg) :
    RIn (TM2.step program)
      (mkCfg (some .loop) r (Computability.encodeNat n) (List.replicate k true) w o)
      (some (mkCfg (some .rev) none (Computability.encodeNat (n / 2 ^ k)) []
        ((BitstringEncoding.bitEncode (bitsPrefix k n)).reverse ++ w) o))
      (k + 1) := by
  induction k generalizing n w r with
  | zero =>
    simp only [List.replicate_zero, pow_zero, Nat.div_one, bitsPrefix_zero, encode_list_nil,
      List.reverse_nil, List.nil_append]
    exact RIn.single (loop_step_nil (Computability.encodeNat n) w o r)
  | succ k ih =>
    rw [List.replicate_succ]
    have h1 := RIn.single (loop_step_cons (Computability.encodeNat n) (List.replicate k true) w o r true)
    obtain ⟨hh, ht⟩ := encodeNat_head_tail n
    rw [hh, ht] at h1
    have h2 := ih (n / 2) (false :: n.testBit 0 :: true :: w) (Computability.encodeNat n).head?
    have h3 := h1.trans h2
    have hdiv : (n / 2) / 2 ^ k = n / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hrev : (BitstringEncoding.bitEncode (bitsPrefix k (n / 2))).reverse ++
        (false :: n.testBit 0 :: true :: w) =
        (BitstringEncoding.bitEncode (bitsPrefix (k + 1) n)).reverse ++ w := by
      rw [bitsPrefix_succ, encode_list_cons]
      simp [List.reverse_cons, List.append_assoc]
    rw [hdiv, hrev] at h3
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h3

lemma encodeNat_div_pow_length (k n : ℕ) :
    (Computability.encodeNat (n / 2 ^ k)).length ≤ (Computability.encodeNat n).length := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hdiv : n / 2 ^ (k + 1) = (n / 2) / 2 ^ k := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hdiv]
    refine (ih (n / 2)).trans ?_
    have ht := (encodeNat_head_tail n).2
    rw [← ht]
    simp

lemma rev_step_cons (i c : List Bool) (x : Bool) (w o : List Bool) (r : Reg) :
    TM2.step program (mkCfg (some .rev) r i c (x :: w) o) =
      some (mkCfg (some .rev) (some x) i c w (x :: o)) := by
  show some (TM2.stepAux (program .rev) r (tapes i c (x :: w) o)) = _
  simp [program, TM2.stepAux, getW, getO, updW, updO, mkCfg]

lemma rev_step_nil (i c o : List Bool) (r : Reg) :
    TM2.step program (mkCfg (some .rev) r i c [] o) =
      some (mkCfg (some .clear) none i c [] o) := by
  show some (TM2.stepAux (program .rev) r (tapes i c [] o)) = _
  simp [program, TM2.stepAux, getW, updW, mkCfg]

lemma rev_run (i c w o : List Bool) (r : Reg) :
    RIn (TM2.step program) (mkCfg (some .rev) r i c w o)
      (some (mkCfg (some .clear) none i c [] (w.reverse ++ o))) (w.length + 1) := by
  induction w generalizing o r with
  | nil => simpa using RIn.single (rev_step_nil i c o r)
  | cons x w ih =>
    have h1 := RIn.single (rev_step_cons i c x w o r)
    have h2 := ih (x :: o) (some x)
    have h3 := h1.trans h2
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h3

lemma clear_step_cons (x : Bool) (i o : List Bool) (r : Reg) :
    TM2.step program (mkCfg (some .clear) r (x :: i) [] [] o) =
      some (mkCfg (some .clear) (some x) i [] [] o) := by
  show some (TM2.stepAux (program .clear) r (tapes (x :: i) [] [] o)) = _
  simp [program, popIn, TM2.stepAux, getI, updI, mkCfg]

lemma clear_step_nil (o : List Bool) (r : Reg) :
    TM2.step program (mkCfg (some .clear) r [] [] [] o) =
      some (mkCfg none none [] [] [] o) := by
  show some (TM2.stepAux (program .clear) r (tapes [] [] [] o)) = _
  simp [program, popIn, TM2.stepAux, getI, updI, mkCfg]

lemma clear_run (i o : List Bool) (r : Reg) :
    RIn (TM2.step program) (mkCfg (some .clear) r i [] [] o)
      (some (mkCfg none none [] [] [] o)) (i.length + 1) := by
  induction i generalizing r with
  | nil => simpa using RIn.single (clear_step_nil o r)
  | cons x i ih =>
    have h1 := RIn.single (clear_step_cons x i o r)
    have h2 := ih (some x)
    have h3 := h1.trans h2
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h3

lemma initList_eq (inp : List Bool) :
    initList machine inp = mkCfg (some .readS) none inp [] [] [] := by
  simp only [initList, mkCfg, machine]
  congr 1
  funext k
  cases k <;> rfl

lemma haltList_eq (out : List Bool) :
    haltList machine out = mkCfg none none [] [] [] out := by
  simp only [haltList, mkCfg, machine]
  congr 1
  funext k
  cases k <;> rfl

lemma bitEncode_list_length (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [encode_list_cons]; simp [ih]; omega

lemma length_delimit_encode_list (s : List Bool) :
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode s)).length = 6 * s.length + 1 := by
  rw [BitstringEncoding.length_delimit, bitEncode_list_length]
  omega

lemma machine_polyTime :
    IsPolyTime (fun p : List Bool × ℕ =>
      List.ofFn (fun i : Fin p.1.length => p.2.testBit i.val)) := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl _
            outputAlphabet := Equiv.refl _
            time := Polynomial.X + Polynomial.C 3
            outputsFun := fun p => ?_ }⟩
  rcases p with ⟨s, n⟩
  have henc : BitstringEncoding.bitEncode (s, n) =
      BitstringEncoding.delimit (BitstringEncoding.bitEncode s) ++ Computability.encodeNat n :=
    rfl
  have h1 := readS_run s (Computability.encodeNat n) [] [] [] none
  simp only [List.append_nil] at h1
  have h2 := loop_run s.length n [] [] (some false)
  simp only [List.append_nil] at h2
  have h3 := rev_run (Computability.encodeNat (n / 2 ^ s.length)) []
    (BitstringEncoding.bitEncode (bitsPrefix s.length n)).reverse [] none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse,
    bitEncode_list_length, bitsPrefix, List.length_ofFn] at h3
  have h4 := clear_run (Computability.encodeNat (n / 2 ^ s.length))
    (BitstringEncoding.bitEncode (bitsPrefix s.length n)) none
  have htot := ((h1.trans h2).trans h3).trans h4
  rw [← henc] at htot
  have hlen_in : (BitstringEncoding.bitEncode (s, n)).length =
      6 * s.length + 1 + (Computability.encodeNat n).length := by
    rw [henc, List.length_append, length_delimit_encode_list]
  have hlen_div := encodeNat_div_pow_length s.length n
  have hbound : s.length + 1 + (s.length + 1) + (3 * s.length + 1) +
      ((Computability.encodeNat (n / 2 ^ s.length)).length + 1) ≤
      (Polynomial.X + Polynomial.C 3).eval (BitstringEncoding.bitEncode (s, n)).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  exact Classical.choice (by
    obtain ⟨k, hle, he⟩ := htot.mono hbound
    refine ⟨⟨⟨k, ?_⟩, hle⟩⟩
    change (flip bind (TM2.step program))^[k]
        (some (initList machine (List.map (id : Bool → Bool) (BitstringEncoding.bitEncode (s, n))))) =
      some (haltList machine (List.map (id : Bool → Bool)
        (BitstringEncoding.bitEncode (bitsPrefix s.length n))))
    let iter (c : Cfg) := (flip bind (TM2.step program))^[k] (some c)
    have startEq : initList machine (List.map (id : Bool → Bool) (BitstringEncoding.bitEncode (s, n))) =
        mkCfg (some .readS) none (BitstringEncoding.bitEncode (s, n)) [] [] [] :=
      (congrArg (fun y : List Bool => initList machine y) (List.map_id _)).trans (initList_eq _)
    have endEq : haltList machine (List.map (id : Bool → Bool) (BitstringEncoding.bitEncode (bitsPrefix s.length n))) =
        mkCfg none none [] [] [] (BitstringEncoding.bitEncode (bitsPrefix s.length n)) :=
      (congrArg (fun y : List Bool => haltList machine y) (List.map_id _)).trans (haltList_eq _)
    exact (congrArg iter startEq).trans (he.trans (congrArg some endEq.symm)))

end PrefixTM

end OMA.P_Erdos78_erdos_78_variants_li_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1.H2 := fun ext hext =>
  OMA.P_Erdos78_erdos_78_variants_li_R2_H1_R1_H2.comp_polyTime
    (fun p : List Bool × ℕ => List.ofFn (fun i : Fin p.1.length => p.2.testBit i.val))
    ext
    OMA.P_Erdos78_erdos_78_variants_li_R2_H1_R1_H2.machine_polyTime
    hext
