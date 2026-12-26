import OMAReductions.R_ComplexityTheory_P_ne_NP_R2

-- Credit: @NotoriousPyro

/-
# One-pass streaming recognition of short-code truth tables from bounded witness search

Direct `FinTM2` realizations of the McKay–Murray–Williams streaming algorithm (`init`, `out`,
`R_bad`, `R_merge`, `step`) built on a shared 7-stack dual-embedded host.
-/

namespace OMA.MMWDirect

open ComplexityTheory BitstringEncoding Turing Turing.TM2 Turing.TM2.Stmt StateTransition Function List Sum
open Polynomial (X eval_add eval_mul eval_pow eval_X eval_ofNat eval_one)

local instance (tm : FinTM2) : DecidableEq tm.K := tm.kDecidableEq
local instance (tm : FinTM2) : Fintype tm.K := tm.kFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

/- ### Generic `EvalsToInTime`, `Polynomial`, and `BitstringEncoding` helpers -/

def evals_step {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 := ⟨⟨1, h⟩, le_rfl⟩

def evals_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ} {m n : ℕ}
    (h : EvalsToInTime f a b m) (hmn : m ≤ n) : EvalsToInTime f a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

def evals_chain {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₁ + m₂) :=
  evals_mono (EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂) (by omega)

def evals_cast {σ : Type*} {f : σ → Option σ} {a : σ} {b b' : Option σ} {m n : ℕ}
    (h : EvalsToInTime f a b m) (hb : b = b') (hmn : m ≤ n) : EvalsToInTime f a b' n :=
  hb ▸ evals_mono h hmn

lemma isPolyTime_of_nonempty {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (tm : FinTM2) (e₁ : tm.Γ tm.k₀ ≃ Bool) (e₂ : tm.Γ tm.k₁ ≃ Bool) (T : Polynomial ℕ)
    (h : ∀ x, Nonempty (TM2OutputsInTime tm ((bitEncode x).map e₁.symm)
      (some ((bitEncode (f x)).map e₂.symm)) (T.eval (bitEncode x).length))) :
    IsPolyTime f :=
  ⟨⟨⟨tm, e₁, e₂⟩, T, fun x => Classical.choice (h x)⟩⟩

lemma map_refl_symm (l : List Bool) : l.map (Equiv.refl Bool).symm = l := by simp

lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl
lemma bitEncode_list_cons (b : Bool) (l : List Bool) :
    bitEncode (b :: l) = true :: b :: false :: bitEncode l := rfl
lemma bitEncode_list_append (u v : List Bool) :
    bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  induction u with | nil => rfl | cons b u ih => simp [bitEncode_list_cons, ih]
lemma bitEncode_list_len (l : List Bool) : (bitEncode l).length = 3 * l.length := by
  induction l with | nil => rfl | cons b l ih => simp [bitEncode_list_cons, ih]; omega
lemma bitEncode_bool_def (b : Bool) : bitEncode b = [b] := rfl
lemma bitEncode_pair_def {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl
lemma delimit_bitEncode_cons (b : Bool) (l : List Bool) :
    delimit (bitEncode (b :: l)) =
      true :: true :: true :: b :: true :: false :: delimit (bitEncode l) := rfl
lemma delimit_eq_flatMap (l : List Bool) :
    delimit l = l.flatMap (fun b => [true, b]) ++ [false] := by
  induction l with | nil => rfl | cons b ls ih => simp [delimit, ih]

lemma undelimit_eq_some_iff : ∀ {z x w : List Bool},
    undelimit z = some (x, w) → z = delimit x ++ w
  | [], _, _, h => by cases h
  | false :: _, _, _, h => by simp [undelimit] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | [true], _, _, h => by cases h
  | true :: _ :: rs, _, _, h => by
      simp only [undelimit, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨_, _⟩, hR, hpair⟩; cases hpair
      simp [delimit, undelimit_eq_some_iff hR]

/- ### Pure MMW arithmetic: binary addresses, lexicographic order, and increment -/

def binVal (a : List Bool) : ℕ :=
  a.foldl (fun j b => 2 * j + cond b 1 0) 0

lemma binVal_foldl (a : List Bool) (ac : ℕ) :
    a.foldl (fun j b => 2 * j + cond b 1 0) ac = ac * 2 ^ a.length + binVal a := by
  induction a generalizing ac with
  | nil => simp [binVal]
  | cons b xs ih =>
    simp only [binVal, foldl_cons, length_cons, mul_zero, zero_add] at ih ⊢
    rw [ih, ih (cond b 1 0)]; ring

lemma binVal_cons (b : Bool) (xs : List Bool) :
    binVal (b :: xs) = cond b 1 0 * 2 ^ xs.length + binVal xs := by
  simp only [binVal, foldl_cons, mul_zero, zero_add]; exact binVal_foldl xs (cond b 1 0)

lemma binVal_append (u v : List Bool) :
    binVal (u ++ v) = binVal u * 2 ^ v.length + binVal v := by
  simp only [binVal, foldl_append]; exact binVal_foldl v (binVal u)

lemma binVal_lt (a : List Bool) : binVal a < 2 ^ a.length := by
  induction a with
  | nil => simp [binVal]
  | cons b xs ih => rw [binVal_cons, length_cons, pow_succ']; cases b <;> simp <;> omega

lemma binVal_replicate_false (n : ℕ) : binVal (replicate n false) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [replicate_succ, binVal_cons, ih]

lemma binVal_inj {u v : List Bool} (h : u.length = v.length) (hb : binVal u = binVal v) :
    u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa using h
      rw [binVal_cons, binVal_cons, hl] at hb
      have hx := binVal_lt xs; have hy := binVal_lt ys; rw [hl] at hx
      cases x <;> cases y <;> simp at hb <;> try omega
      · exact congrArg (false :: ·) (ih hl (by omega))
      · exact congrArg (true :: ·) (ih hl (by omega))

def lexLtAux : List Bool → List Bool → Bool → Bool
  | [], [], lt => lt
  | a :: as, b :: bs, lt => lexLtAux as bs (if a == b then lt else b)
  | _, _, _ => false

lemma lexLtAux_eq {u v : List Bool} (h : u.length = v.length) (lt : Bool) :
    lexLtAux u.reverse v.reverse lt = true ↔
      binVal u < binVal v ∨ (binVal u = binVal v ∧ lt = true) := by
  induction u generalizing v lt with
  | nil => cases v with | nil => simp [lexLtAux, binVal] | cons _ _ => simp at h
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      have hL : as.length = bs.length := by simpa using h
      have hsplit : ∀ (x y : List Bool) (c d ac : Bool), x.length = y.length →
          lexLtAux (x ++ [c]) (y ++ [d]) ac = (if c == d then lexLtAux x y ac else d) := by
        intro x; induction x with
        | nil => intro y c d ac hxy; cases y with | nil => simp [lexLtAux] | cons _ _ => simp at hxy
        | cons p ps ihp =>
          intro y c d ac hxy; cases y with
          | nil => simp at hxy
          | cons q qs => exact ihp qs c d _ (by simpa using hxy)
      simp only [reverse_cons]
      rw [hsplit as.reverse bs.reverse a b lt (by simp [hL]), binVal_cons, binVal_cons, hL]
      have has := binVal_lt as; have hbs := binVal_lt bs; rw [hL] at has
      cases a <;> cases b <;> simp only [beq_self_eq_true, Bool.false_eq_true, Bool.true_eq_false,
        beq_iff_eq, ↓reduceIte, Bool.cond_false, Bool.cond_true, zero_mul, one_mul, zero_add]
      · exact ih hL lt
      · exact ⟨fun _ => Or.inl (by omega), fun _ => trivial⟩
      · exact ⟨False.elim, by rintro (h' | ⟨h', _⟩) <;> omega⟩
      · rw [ih hL lt]
        constructor
        · rintro (h' | ⟨h1, h2⟩)
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (h' | ⟨h1, h2⟩)
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, h2⟩

def lexLt (a b : List Bool) : Bool := lexLtAux a.reverse b.reverse false

lemma lexLt_iff_binVal_lt {a b : List Bool} (h : a.length = b.length) :
    lexLt a b = true ↔ binVal a < binVal b := by simp [lexLt, lexLtAux_eq h]

def incRev : List Bool → List Bool
  | [] => []
  | false :: xs => true :: xs
  | true :: xs => false :: incRev xs

def incAddr (a : List Bool) : List Bool := (incRev a.reverse).reverse

lemma length_incRev (a : List Bool) : (incRev a).length = a.length := by
  induction a with | nil => rfl | cons b xs ih => cases b <;> simp [incRev, ih]

lemma length_incAddr (a : List Bool) : (incAddr a).length = a.length := by
  simp [incAddr, length_incRev]

lemma binVal_incRev_reverse (r : List Bool) :
    binVal (incRev r).reverse = (binVal r.reverse + 1) % 2 ^ r.length := by
  induction r with
  | nil => simp [incRev, binVal]
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [incRev, reverse_cons, binVal_append, length_singleton, pow_one,
        length_cons, pow_succ]
      change binVal xs.reverse * 2 + 1 = (binVal xs.reverse * 2 + 0 + 1) % (2 ^ xs.length * 2)
      have hlt : binVal xs.reverse < 2 ^ xs.length := by simpa using binVal_lt xs.reverse
      rw [Nat.mod_eq_of_lt (by omega)]
    | true =>
      simp only [incRev, reverse_cons, binVal_append, length_singleton, pow_one,
        length_cons, pow_succ]
      change binVal (incRev xs).reverse * 2 + 0 = (binVal xs.reverse * 2 + 1 + 1) % (2 ^ xs.length * 2)
      rw [ih, add_zero, show binVal xs.reverse * 2 + 1 + 1 = (binVal xs.reverse + 1) * 2 by ring,
        Nat.mul_mod_mul_right]

lemma binVal_incAddr {a : List Bool} (h : binVal a + 1 < 2 ^ a.length) :
    binVal (incAddr a) = binVal a + 1 := by
  unfold incAddr
  rw [binVal_incRev_reverse, reverse_reverse, length_reverse, Nat.mod_eq_of_lt h]

/- ### Part 1: Direct `FinTM2` for `init` and `ou` -/

def initFn (u : List Bool) : List Bool := true :: delimit u
def outFn (s : List Bool) : Bool := !s.isEmpty

section InitOut

abbrev initM : FinTM2 where
  K := Fin 2; k₀ := 0; k₁ := 0; Γ _ := Bool; Λ := Fin 2; main := 0; σ := Option Bool; initialState := none
  m
    | 0 => pop 0 (fun _ o => o) (branch Option.isSome
        (pop 0 (fun _ o => o) (pop 0 (fun v _ => v) (push 1 (fun v => v.getD false) (goto (fun _ => 0)))))
        (push 0 (fun _ => false) (push 0 (fun _ => false) (push 0 (fun _ => true) (goto (fun _ => 1))))))
    | 1 => pop 1 (fun _ o => o) (branch Option.isSome
        (push 0 (fun _ => false) (push 0 (fun v => v.getD false) (push 0 (fun _ => true)
          (push 0 (fun _ => false) (push 0 (fun _ => true) (push 0 (fun _ => true) (goto (fun _ => 1))))))))
        (push 0 (fun _ => false) (push 0 (fun _ => true) (push 0 (fun _ => true) (load (fun _ => none) halt)))))

lemma isPolyTime_initFn : IsPolyTime initFn := by
  refine isPolyTime_of_nonempty initM (Equiv.refl Bool) (Equiv.refl Bool) (X + 4) (fun u => ?_)
  let st (s0 s1 : List Bool) : ∀ _ : Fin 2, List Bool := fun k => if k = 0 then s0 else s1
  have hu0 : ∀ s0 s1 s0', update (st s0 s1) 0 s0' = st s0' s1 := fun _ _ _ => by
    funext k; fin_cases k <;> rfl
  have hu1 : ∀ s0 s1 s1', update (st s0 s1) 1 s1' = st s0 s1' := fun _ _ _ => by
    funext k; fin_cases k <;> rfl
  have h0 : ∀ v (w ac : List Bool), EvalsToInTime initM.step ⟨some 0, v, st (bitEncode w) ac⟩
      (some ⟨some 1, none, st [true, false, false] (w.reverse ++ ac)⟩) (w.length + 1) := by
    intro v w; induction w generalizing v with
    | nil => intro ac; exact evals_step (by simp [FinTM2.step, TM2.step, initM, st, hu0, bitEncode_list_nil]; rfl)
    | cons b ws ih =>
      intro ac
      have hs : initM.step ⟨some 0, v, st (bitEncode (b :: ws)) ac⟩ =
          some ⟨some 0, some b, st (bitEncode ws) (b :: ac)⟩ := by
        simp [FinTM2.step, TM2.step, initM, st, hu0, hu1, bitEncode_list_cons]; rfl
      exact evals_cast (evals_chain (evals_step hs) (ih (some b) (b :: ac)))
        (by simp [reverse_cons, append_assoc]) (by simp; omega)
  have h1 : ∀ v (uR ou : List Bool), EvalsToInTime initM.step ⟨some 1, v, st ou uR⟩
      (some (haltList initM (bitEncode (true :: uR.reverse.flatMap (fun b => [true, b])) ++ ou)))
      (uR.length + 1) := by
    intro v uR; induction uR generalizing v with
    | nil =>
      intro ou
      have hh : haltList initM (true :: true :: false :: ou) = ⟨none, none, st (true :: true :: false :: ou) []⟩ := by
        cases h : haltList initM (true :: true :: false :: ou); simp only [haltList, initM] at h; cases h; rfl
      exact evals_cast (evals_step (f := initM.step) (by simp [FinTM2.step, TM2.step, initM, st, hu0, hu1]; rfl))
        (by rw [reverse_nil, flatMap_nil, bitEncode_list_cons, bitEncode_list_nil, cons_append, cons_append, cons_append, nil_append, hh]) le_rfl
    | cons b us ih =>
      intro ou
      have hs : initM.step ⟨some 1, v, st ou (b :: us)⟩ =
          some ⟨some 1, some b, st (true :: true :: false :: true :: b :: false :: ou) us⟩ := by
        simp [FinTM2.step, TM2.step, initM, st, hu0, hu1]; rfl
      have hrc := ih (some b) (true :: true :: false :: true :: b :: false :: ou)
      have hq : bitEncode (true :: us.reverse.flatMap (fun b => [true, b])) ++
          (true :: true :: false :: true :: b :: false :: ou) =
          bitEncode (true :: (b :: us).reverse.flatMap (fun b => [true, b])) ++ ou := by
        simp [reverse_cons, flatMap_append, bitEncode_list_append, bitEncode_list_cons,
          bitEncode_list_nil, append_assoc]
      rw [hq] at hrc; exact evals_mono (evals_chain (evals_step hs) hrc) (by simp; omega)
  have hinit : initList initM (bitEncode u) = ⟨some 0, none, st (bitEncode u) []⟩ := by
    cases h : initList initM (bitEncode u); simp only [initList, initM] at h; cases h; rfl
  have h0' := h0 none u []; rw [append_nil] at h0'
  have hmain := evals_chain h0' (h1 none u.reverse [true, false, false])
  have hfn : bitEncode (true :: u.reverse.reverse.flatMap (fun b => [true, b])) ++ [true, false, false] =
      bitEncode (initFn u) := by
    simp [initFn, delimit_eq_flatMap, bitEncode_list_cons, bitEncode_list_append, bitEncode_list_nil]
  rw [hfn] at hmain
  unfold TM2OutputsInTime
  rw [map_refl_symm, map_refl_symm, hinit]
  exact ⟨evals_mono hmain (by simp [bitEncode_list_len, eval_add, eval_X, eval_ofNat]; omega)⟩

abbrev outM : FinTM2 where
  K := Unit; k₀ := (); k₁ := (); Γ _ := Bool; Λ := Fin 2; main := 0; σ := Option Bool; initialState := none
  m
    | 0 => pop () (fun _ o => o) (branch Option.isSome (goto (fun _ => 1))
        (push () (fun _ => false) (load (fun _ => none) halt)))
    | 1 => pop () (fun _ o => o) (branch Option.isSome (goto (fun _ => 1))
        (push () (fun _ => true) (load (fun _ => none) halt)))

lemma isPolyTime_outFn : IsPolyTime outFn := by
  refine isPolyTime_of_nonempty outM (Equiv.refl Bool) (Equiv.refl Bool) (X + 4) (fun s => ?_)
  have hinit : initList outM (bitEncode s) = ⟨some 0, none, fun _ => bitEncode s⟩ := by
    cases h : initList outM (bitEncode s); simp only [initList, outM] at h; cases h; rfl
  have hhalt : ∀ b, haltList outM [b] = ⟨none, none, fun _ => [b]⟩ := by
    intro b; cases h : haltList outM [b]; simp only [haltList, outM] at h; cases h; rfl
  unfold TM2OutputsInTime
  rw [map_refl_symm, map_refl_symm, hinit, bitEncode_bool_def, Option.map_some, hhalt]
  cases s with
  | nil =>
    exact ⟨evals_mono (evals_step (by simp [FinTM2.step, TM2.step, outM, outFn, bitEncode_list_nil]; rfl))
      (by simp [eval_add, eval_X, eval_ofNat])⟩
  | cons b rs =>
    have h1 : outM.step ⟨some 0, none, fun _ => bitEncode (b :: rs)⟩ =
        some ⟨some 1, some true, fun _ => b :: false :: bitEncode rs⟩ := by
      simp [FinTM2.step, TM2.step, outM, bitEncode_list_cons]; rfl
    have hdrain : ∀ v (l : List Bool), EvalsToInTime outM.step ⟨some 1, v, fun _ => l⟩
        (some ⟨none, none, fun _ => [true]⟩) (l.length + 1) := by
      intro v l; induction l generalizing v with
      | nil => exact evals_step (by simp [FinTM2.step, TM2.step, outM]; rfl)
      | cons u us ih =>
        have hs : outM.step ⟨some 1, v, fun _ => u :: us⟩ = some ⟨some 1, some u, fun _ => us⟩ := by
          simp [FinTM2.step, TM2.step, outM]; rfl
        exact evals_mono (evals_chain (evals_step hs) (ih (some u))) (by simp; omega)
    have hres := evals_chain (evals_step h1) (hdrain (some true) (b :: false :: bitEncode rs))
    exact ⟨evals_cast hres (by simp [outFn]) (by simp [bitEncode_list_len, bitEncode_list_cons, eval_add, eval_X, eval_ofNat]; omega)⟩

end InitOut

/- ### Part 2: Shared 2-embedded-TM host with generic loop lemmas over `Fin 7 → List Bool` -/

section Host2

variable (tA tB : FinTM2)

abbrev HK := tA.K ⊕ tB.K ⊕ Fin 7
abbrev HΓ : HK tA tB → Type
  | inl k => tA.Γ k
  | inr (inl k) => tB.Γ k
  | inr (inr _) => Bool
abbrev Hσ := tA.σ ⊕ tB.σ ⊕ (Option Bool × Bool)

abbrev auxK {tA tB} (j : Fin 7) : HK tA tB := inr (inr j)

def unA {tA tB} : Hσ tA tB → tA.σ | inl v => v | _ => tA.initialState
def unB {tA tB} : Hσ tA tB → tB.σ | inr (inl v) => v | _ => tB.initialState
def hBit {tA tB} : Hσ tA tB → Bool | inr (inr (some b, _)) => b | _ => false
def hSome {tA tB} : Hσ tA tB → Bool | inr (inr (some _, _)) => true | _ => false
def hFlag {tA tB} : Hσ tA tB → Bool | inr (inr (_, fl)) => fl | _ => false
def hSetO {tA tB} (v : Hσ tA tB) (o : Option Bool) : Hσ tA tB := inr (inr (o, hFlag v))
def hSetF {tA tB} (fl : Bool) : Hσ tA tB := inr (inr (none, fl))

def liftA {L : Type} (ret : L) :
    TM2.Stmt tA.Γ tA.Λ tA.σ → TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB)
  | push k f q => push (inl k) (fun v => f (unA v)) (liftA ret q)
  | peek k f q => peek (inl k) (fun v o => inl (f (unA v) o)) (liftA ret q)
  | pop k f q => pop (inl k) (fun v o => inl (f (unA v) o)) (liftA ret q)
  | load f q => load (fun v => inl (f (unA v))) (liftA ret q)
  | branch f q₁ q₂ => branch (fun v => f (unA v)) (liftA ret q₁) (liftA ret q₂)
  | goto f => goto (fun v => inl (f (unA v)))
  | halt => goto (fun _ => inr (inr ret))

def liftB {L : Type} (ret : L) :
    TM2.Stmt tB.Γ tB.Λ tB.σ → TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB)
  | push k f q => push (inr (inl k)) (fun v => f (unB v)) (liftB ret q)
  | peek k f q => peek (inr (inl k)) (fun v o => inr (inl (f (unB v) o))) (liftB ret q)
  | pop k f q => pop (inr (inl k)) (fun v o => inr (inl (f (unB v) o))) (liftB ret q)
  | load f q => load (fun v => inr (inl (f (unB v)))) (liftB ret q)
  | branch f q₁ q₂ => branch (fun v => f (unB v)) (liftB ret q₁) (liftB ret q₂)
  | goto f => goto (fun v => inr (inl (f (unB v))))
  | halt => goto (fun _ => inr (inr ret))

def mkHStk (sA : ∀ k, List (tA.Γ k)) (sB : ∀ k, List (tB.Γ k))
    (bs : Fin 7 → List Bool) : ∀ k : HK tA tB, List (HΓ tA tB k)
  | inl k => sA k
  | inr (inl k) => sB k
  | inr (inr j) => bs j

def eA : ∀ k : tA.K, List (tA.Γ k) := fun _ => []
def eB : ∀ k : tB.K, List (tB.Γ k) := fun _ => []
def eAux : Fin 7 → List Bool := fun _ => []

lemma mkHStk_updA {inst : DecidableEq (HK tA tB)} (sA sB bs) (k : tA.K) (s : List (tA.Γ k)) :
    @update (HK tA tB) (fun j => List (HΓ tA tB j)) inst (mkHStk tA tB sA sB bs) (inl k) s =
      mkHStk tA tB (update sA k s) sB bs := by
  let _ : DecidableEq (HK tA tB) := inst; funext j; rcases j with j | j | j
  · by_cases h : j = k
    · subst h; rw [update_self]; exact (update_self j s sA).symm
    · rw [update_of_ne (by simp [h])]; change sA j = update sA k s j; exact (update_of_ne h s sA).symm
  · rw [update_of_ne (by simp)]; rfl
  · rw [update_of_ne (by simp)]; rfl

lemma mkHStk_updB {inst : DecidableEq (HK tA tB)} (sA sB bs) (k : tB.K) (s : List (tB.Γ k)) :
    @update (HK tA tB) (fun j => List (HΓ tA tB j)) inst (mkHStk tA tB sA sB bs) (inr (inl k)) s =
      mkHStk tA tB sA (update sB k s) bs := by
  let _ : DecidableEq (HK tA tB) := inst; funext j; rcases j with j | j | j
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h; rw [update_self]; exact (update_self j s sB).symm
    · rw [update_of_ne (by simp [h])]; change sB j = update sB k s j; exact (update_of_ne h s sB).symm
  · rw [update_of_ne (by simp)]; rfl

lemma mkHStk_updAux {inst : DecidableEq (HK tA tB)} (sA sB bs) (i : Fin 7) (s : List Bool) :
    @update (HK tA tB) (fun j => List (HΓ tA tB j)) inst (mkHStk tA tB sA sB bs) (auxK i) s =
      mkHStk tA tB sA sB (update bs i s) := by
  let _ : DecidableEq (HK tA tB) := inst; funext j; rcases j with j | j | j
  · rw [update_of_ne (by simp [auxK])]; rfl
  · rw [update_of_ne (by simp [auxK])]; rfl
  · by_cases h : j = i
    · subst h; change update _ (auxK j) _ (auxK j) = _; rw [update_self]; exact (update_self j s bs).symm
    · rw [update_of_ne (by simp [auxK, h])]; change bs j = update bs i s j; exact (update_of_ne h s bs).symm

abbrev mkHost {L : Type} [Fintype L] (mL rA rB : L)
    (bd : L → TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB)) : FinTM2 where
  K := HK tA tB; k₀ := auxK 0; k₁ := auxK 0; Γ := HΓ tA tB; Λ := tA.Λ ⊕ tB.Λ ⊕ L
  main := inr (inr mL); σ := Hσ tA tB; initialState := inr (inr (none, false))
  m
    | inl l => liftA tA tB rA (tA.m l)
    | inr (inl l) => liftB tA tB rB (tB.m l)
    | inr (inr l) => bd l

lemma host_initList {L : Type} [Fintype L] (mL rA rB : L) (bd) (s : List Bool) :
    initList (mkHost tA tB mL rA rB bd) s =
      ⟨some (inr (inr mL)), inr (inr (none, false)),
        mkHStk tA tB (eA tA) (eB tB) (update eAux 0 s)⟩ := by
  cases h : initList (mkHost tA tB mL rA rB bd) s with
  | mk l v stk =>
    simp only [initList, mkHost] at h ⊢; cases h; congr 1
    funext k; rcases k with k | k | j
    · simp [mkHStk, eA, auxK]
    · simp [mkHStk, eB, auxK]
    · by_cases hj : j = 0
      · subst hj; change dite (auxK 0 = (auxK 0 : HK tA tB)) _ _ = _; rw [dif_pos rfl]; simp [mkHStk]
      · change dite (inr (inr j) = (auxK 0 : HK tA tB)) _ _ = _; rw [dif_neg (by simp [auxK, hj])]; simp [mkHStk, eAux, hj]

lemma host_haltList {L : Type} [Fintype L] (mL rA rB : L) (bd) (s : List Bool) :
    haltList (mkHost tA tB mL rA rB bd) s =
      ⟨none, inr (inr (none, false)),
        mkHStk tA tB (eA tA) (eB tB) (update eAux 0 s)⟩ := by
  cases h : haltList (mkHost tA tB mL rA rB bd) s with
  | mk l v stk =>
    simp only [haltList, mkHost] at h ⊢; cases h; congr 1
    funext k; rcases k with k | k | j
    · simp [mkHStk, eA, auxK]
    · simp [mkHStk, eB, auxK]
    · by_cases hj : j = 0
      · subst hj; change dite (auxK 0 = (auxK 0 : HK tA tB)) _ _ = _; rw [dif_pos rfl]; simp [mkHStk]
      · change dite (inr (inr j) = (auxK 0 : HK tA tB)) _ _ = _; rw [dif_neg (by simp [auxK, hj])]; simp [mkHStk, eAux, hj]

lemma stepAux_liftA {L : Type} (ret : L) (q : TM2.Stmt tA.Γ tA.Λ tA.σ) (v : tA.σ) (sA sB bs) :
    let r := TM2.stepAux q v sA
    TM2.stepAux (liftA tA tB ret q) (inl v) (mkHStk tA tB sA sB bs) =
      ⟨match r.l with | some l => some (inl l) | none => some (inr (inr ret)),
        inl r.var, mkHStk tA tB r.stk sB bs⟩ := by
  induction q generalizing v sA with
  | push k f q ih => simp only [liftA, TM2.stepAux, unA, mkHStk_updA]; exact ih _ _
  | peek k f q ih => simp only [liftA, TM2.stepAux, unA, mkHStk]; exact ih _ _
  | pop k f q ih => simp only [liftA, TM2.stepAux, unA, mkHStk, mkHStk_updA]; exact ih _ _
  | load f q ih => simp only [liftA, TM2.stepAux, unA]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ => simp only [liftA, TM2.stepAux, unA]; cases f v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto f => simp [liftA, TM2.stepAux, unA]
  | halt => simp [liftA, TM2.stepAux]

lemma stepAux_liftB {L : Type} (ret : L) (q : TM2.Stmt tB.Γ tB.Λ tB.σ) (v : tB.σ) (sA sB bs) :
    let r := TM2.stepAux q v sB
    TM2.stepAux (liftB tA tB ret q) (inr (inl v)) (mkHStk tA tB sA sB bs) =
      ⟨match r.l with | some l => some (inr (inl l)) | none => some (inr (inr ret)),
        inr (inl r.var), mkHStk tA tB sA r.stk bs⟩ := by
  induction q generalizing v sB with
  | push k f q ih => simp only [liftB, TM2.stepAux, unB, mkHStk_updB]; exact ih _ _
  | peek k f q ih => simp only [liftB, TM2.stepAux, unB, mkHStk]; exact ih _ _
  | pop k f q ih => simp only [liftB, TM2.stepAux, unB, mkHStk, mkHStk_updB]; exact ih _ _
  | load f q ih => simp only [liftB, TM2.stepAux, unB]; exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ => simp only [liftB, TM2.stepAux, unB]; cases f v <;> [exact ih₂ _ _; exact ih₁ _ _]
  | goto f => simp [liftB, TM2.stepAux, unB]
  | halt => simp [liftB, TM2.stepAux]

def runHostA {L : Type} [Fintype L] (mL rA rB : L) (bd)
    {inp ou t} (h : TM2OutputsInTime tA inp (some ou) t) (sB bs) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inl tA.main), inl tA.initialState, mkHStk tA tB (initList tA inp).stk sB bs⟩
      (some ⟨some (inr (inr rA)), inl tA.initialState, mkHStk tA tB (haltList tA ou).stk sB bs⟩) t := by
  have hiter : ∀ (n : ℕ) (c₁ c₂ : tA.Cfg), (flip bind tA.step)^[n] (some c₁) = some c₂ →
      (flip bind (mkHost tA tB mL rA rB bd).step)^[n]
        (some ⟨match c₁.l with | some l => some (inl l) | none => some (inr (inr rA)),
          inl c₁.var, mkHStk tA tB c₁.stk sB bs⟩) =
        some ⟨match c₂.l with | some l => some (inl l) | none => some (inr (inr rA)),
          inl c₂.var, mkHStk tA tB c₂.stk sB bs⟩ := by
    intro n; induction n with
    | zero => intro c₁ c₂ he; simp only [Function.iterate_zero_apply, Option.some.injEq] at he ⊢; subst he; rfl
    | succ n ih =>
      intro c₁ c₂ he; rw [Function.iterate_succ_apply] at he ⊢
      rcases c₁ with ⟨_ | l, v, sA⟩
      · have hnone : ∀ m, (flip bind tA.step)^[m] none = none := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        change (flip bind tA.step)^[n] none = some c₂ at he; rw [hnone] at he; cases he
      · simp only [flip, FinTM2.step] at he ⊢
        have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inl l), inl v, mkHStk tA tB sA sB bs⟩ =
            some ⟨match (TM2.stepAux (tA.m l) v sA).l with | some l' => some (inl l') | none => some (inr (inr rA)),
              inl (TM2.stepAux (tA.m l) v sA).var, mkHStk tA tB (TM2.stepAux (tA.m l) v sA).stk sB bs⟩ := by
          simp only [FinTM2.step, TM2.step, mkHost]
          exact congrArg some (stepAux_liftA tA tB rA (tA.m l) v sA sB bs)
        change (flip bind (mkHost tA tB mL rA rB bd).step)^[n]
          ((mkHost tA tB mL rA rB bd).step ⟨some (inl l), inl v, mkHStk tA tB sA sB bs⟩) = _
        rw [hs]; exact ih _ _ he
  refine ⟨⟨h.steps, ?_⟩, h.steps_le_m⟩
  simpa [initList, haltList] using hiter h.steps (initList tA inp) (haltList tA ou) h.evals_in_steps

def runHostB {L : Type} [Fintype L] (mL rA rB : L) (bd)
    {inp ou t} (h : TM2OutputsInTime tB inp (some ou) t) (sA bs) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inl tB.main)), inr (inl tB.initialState), mkHStk tA tB sA (initList tB inp).stk bs⟩
      (some ⟨some (inr (inr rB)), inr (inl tB.initialState), mkHStk tA tB sA (haltList tB ou).stk bs⟩) t := by
  have hiter : ∀ (n : ℕ) (c₁ c₂ : tB.Cfg), (flip bind tB.step)^[n] (some c₁) = some c₂ →
      (flip bind (mkHost tA tB mL rA rB bd).step)^[n]
        (some ⟨match c₁.l with | some l => some (inr (inl l)) | none => some (inr (inr rB)),
          inr (inl c₁.var), mkHStk tA tB sA c₁.stk bs⟩) =
        some ⟨match c₂.l with | some l => some (inr (inl l)) | none => some (inr (inr rB)),
          inr (inl c₂.var), mkHStk tA tB sA c₂.stk bs⟩ := by
    intro n; induction n with
    | zero => intro c₁ c₂ he; simp only [Function.iterate_zero_apply, Option.some.injEq] at he ⊢; subst he; rfl
    | succ n ih =>
      intro c₁ c₂ he; rw [Function.iterate_succ_apply] at he ⊢
      rcases c₁ with ⟨_ | l, v, sB⟩
      · have hnone : ∀ m, (flip bind tB.step)^[m] none = none := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        change (flip bind tB.step)^[n] none = some c₂ at he; rw [hnone] at he; cases he
      · simp only [flip, FinTM2.step] at he ⊢
        have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inr (inl l)), inr (inl v), mkHStk tA tB sA sB bs⟩ =
            some ⟨match (TM2.stepAux (tB.m l) v sB).l with | some l' => some (inr (inl l')) | none => some (inr (inr rB)),
              inr (inl (TM2.stepAux (tB.m l) v sB).var), mkHStk tA tB sA (TM2.stepAux (tB.m l) v sB).stk bs⟩ := by
          simp only [FinTM2.step, TM2.step, mkHost]
          exact congrArg some (stepAux_liftB tA tB rB (tB.m l) v sA sB bs)
        change (flip bind (mkHost tA tB mL rA rB bd).step)^[n]
          ((mkHost tA tB mL rA rB bd).step ⟨some (inr (inl l)), inr (inl v), mkHStk tA tB sA sB bs⟩) = _
        rw [hs]; exact ih _ _ he
  refine ⟨⟨h.steps, ?_⟩, h.steps_le_m⟩
  simpa [initList, haltList] using hiter h.steps (initList tB inp) (haltList tB ou) h.evals_in_steps

/- ### Reusable `Stmt` macros and generic loop lemmas -/

def readDelBit {L : Type} (onBit onEnd : TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB)) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  pop (auxK 0) hSetO (branch hBit
    (pop (auxK 0) (fun v _ => v) (pop (auxK 0) (fun v _ => v)
      (pop (auxK 0) hSetO (pop (auxK 0) (fun v _ => v) (pop (auxK 0) (fun v _ => v) onBit)))))
    onEnd)

def readRawBit {L : Type} (onBit onEnd : TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB)) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  pop (auxK 0) hSetO (branch hSome (pop (auxK 0) hSetO (pop (auxK 0) (fun v _ => v) onBit)) onEnd)

def pushDelBit {L : Type} (k : HK tA tB) (f : Hσ tA tB → Bool) (enc : Bool → HΓ tA tB k)
    (q : TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB)) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  push k (fun _ => enc false) (push k (fun _ => enc true) (push k (fun v => enc (f v))
    (push k (fun _ => enc true) (push k (fun _ => enc true) (push k (fun _ => enc true) q)))))

def pushRawBit {L : Type} (k : HK tA tB) (f : Hσ tA tB → Bool) (enc : Bool → HΓ tA tB k)
    (q : TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB)) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  push k (fun _ => enc false) (push k (fun v => enc (f v)) (push k (fun _ => enc true) q))

def drainAuxStmt {L : Type} (j : Fin 7) (sf nx : L) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  pop (auxK j) hSetO (branch hSome (goto (fun _ => inr (inr sf))) (goto (fun _ => inr (inr nx))))

def parseDelStmt {L : Type} (dst : Fin 7) (sf nx fa : L) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  readDelBit tA tB
    (branch hBit
      (readDelBit tA tB (push (auxK dst) hBit (goto (fun _ => inr (inr sf)))) (goto (fun _ => inr (inr fa))))
      (goto (fun _ => inr (inr nx))))
    (goto (fun _ => inr (inr fa)))

def readDelAllStmt {L : Type} (dst : Fin 7) (sf nx : L) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  readDelBit tA tB (push (auxK dst) hBit (goto (fun _ => inr (inr sf)))) (goto (fun _ => inr (inr nx)))

def readRawAllStmt {L : Type} (dst : Fin 7) (sf nx : L) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  readRawBit tA tB (push (auxK dst) hBit (goto (fun _ => inr (inr sf)))) (goto (fun _ => inr (inr nx)))

def moveRevStmt {L : Type} (src dst : Fin 7) (sf nx : L) :
    TM2.Stmt (HΓ tA tB) (tA.Λ ⊕ tB.Λ ⊕ L) (Hσ tA tB) :=
  pop (auxK src) hSetO (branch hSome (push (auxK dst) hBit (goto (fun _ => inr (inr sf))))
    (goto (fun _ => inr (inr nx))))

def runDrainAux {L : Type} [Fintype L] {mL rA rB sf nx : L} {bd}
    {j : Fin 7} (hbody : bd sf = drainAuxStmt tA tB j sf nx)
    (v : Hσ tA tB) (sA sB bs) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
      (some ⟨some (inr (inr nx)), hSetO v none, mkHStk tA tB sA sB (update bs j [])⟩)
      ((bs j).length + 1) := by
  have hrc : ∀ s v bs, bs j = s →
      EvalsToInTime (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
        (some ⟨some (inr (inr nx)), hSetO v none, mkHStk tA tB sA sB (update bs j [])⟩)
        (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro v bs hbj
      exact evals_step (by simp [FinTM2.step, TM2.step, mkHost, hbody, drainAuxStmt, mkHStk, mkHStk_updAux, hbj, hSetO, hFlag, hSome]; rfl)
    | cons b ss ih =>
      intro v bs hbj
      have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩ =
          some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB sA sB (update bs j ss)⟩ := by
        simp [FinTM2.step, TM2.step, mkHost, hbody, drainAuxStmt, mkHStk, mkHStk_updAux, hbj, hSetO, hFlag, hSome]; rfl
      exact evals_cast (evals_chain (evals_step hs) (ih (hSetO v (some b)) _ (by simp))) (by simp [update_idem, hSetO, hFlag]) (by simp; omega)
  exact hrc (bs j) v bs rfl

def runDrainHalt {L : Type} [Fintype L] {mL rA rB : L} {bd}
    (ls : Fin 7 → L) (oB : List Bool)
    (h05 : ∀ i : Fin 6, bd (ls ⟨i.val, by omega⟩) = drainAuxStmt tA tB ⟨i.val, by omega⟩ (ls ⟨i.val, by omega⟩) (ls ⟨i.val + 1, by omega⟩))
    (h6 : bd (ls 6) = pop (auxK 6) hSetO (branch hSome (goto (fun _ => inr (inr (ls 6))))
      (match oB with
        | [] => load (fun _ => hSetF false) halt
        | [b] => push (auxK 0) (fun _ => b) (load (fun _ => hSetF false) halt)
        | _ => load (fun _ => hSetF false) halt)))
    (hout : oB = [] ∨ ∃ b, oB = [b])
    (v : Hσ tA tB) (bs : Fin 7 → List Bool) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr (ls 0))), v, mkHStk tA tB (eA tA) (eB tB) bs⟩
      (some (haltList (mkHost tA tB mL rA rB bd) oB))
      ((bs 0).length + (bs 1).length + (bs 2).length + (bs 3).length + (bs 4).length + (bs 5).length + (bs 6).length + 7) := by
  let M := mkHost tA tB mL rA rB bd
  let v0 := hSetO v none
  have hv0 : hSetO v0 none = v0 := by simp [v0, hSetO, hFlag]
  have d0 := runDrainAux tA tB (mL := mL) (rA := rA) (rB := rB) (h05 0) v (eA tA) (eB tB) bs
  have d1 := runDrainAux tA tB (mL := mL) (rA := rA) (rB := rB) (h05 1) v0 (eA tA) (eB tB) (update bs 0 [])
  have d2 := runDrainAux tA tB (mL := mL) (rA := rA) (rB := rB) (h05 2) v0 (eA tA) (eB tB) (update (update bs 0 []) 1 [])
  have d3 := runDrainAux tA tB (mL := mL) (rA := rA) (rB := rB) (h05 3) v0 (eA tA) (eB tB) (update (update (update bs 0 []) 1 []) 2 [])
  have d4 := runDrainAux tA tB (mL := mL) (rA := rA) (rB := rB) (h05 4) v0 (eA tA) (eB tB) (update (update (update (update bs 0 []) 1 []) 2 []) 3 [])
  have d5 := runDrainAux tA tB (mL := mL) (rA := rA) (rB := rB) (h05 5) v0 (eA tA) (eB tB) (update (update (update (update (update bs 0 []) 1 []) 2 []) 3 []) 4 [])
  simp only [hv0] at d1 d2 d3 d4 d5
  let z6 := update (update (update (update (update (update bs 0 []) 1 []) 2 []) 3 []) 4 []) 5 []
  have h6eq : ∀ s : List Bool, update z6 6 s = update eAux 6 s := by
    intro s; funext k; fin_cases k <;> simp [z6, eAux]
  have d6 : ∀ v s, EvalsToInTime M.step
      ⟨some (inr (inr (ls 6))), v, mkHStk tA tB (eA tA) (eB tB) (update eAux 6 s)⟩
      (some (haltList M oB)) (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      rw [host_haltList]
      match oB, hout, h6 with
      | [], _, h6 =>
        exact evals_step (by
          simp [FinTM2.step, TM2.step, M, mkHost, h6, mkHStk, mkHStk_updAux, hSetO, hFlag, hSetF, hSome, eAux]
          congr 3; funext k; fin_cases k <;> simp [eAux])
      | [b], _, h6 =>
        exact evals_step (by
          simp [FinTM2.step, TM2.step, M, mkHost, h6, mkHStk, mkHStk_updAux, hSetO, hFlag, hSetF, hSome, eAux]
          congr 3; funext k; fin_cases k <;> simp [eAux])
      | _ :: _ :: _, hout, _ => exact absurd hout (by simp)
    | cons b ss ih =>
      have hs : M.step ⟨some (inr (inr (ls 6))), v, mkHStk tA tB (eA tA) (eB tB) (update eAux 6 (b :: ss))⟩ =
          some ⟨some (inr (inr (ls 6))), hSetO v (some b), mkHStk tA tB (eA tA) (eB tB) (update eAux 6 ss)⟩ := by
        simp [FinTM2.step, TM2.step, M, mkHost, h6, mkHStk, mkHStk_updAux, hSetO, hFlag, hSome, update_idem]; rfl
      exact evals_mono (evals_chain (evals_step hs) (ih _)) (by simp; omega)
  have hbs6 : z6 = update eAux 6 (bs 6) := by
    have : z6 6 = bs 6 := by simp [z6]
    rw [← this, ← h6eq (z6 6)]; simp
  have d6' : EvalsToInTime M.step ⟨some (inr (inr (ls 6))), v0, mkHStk tA tB (eA tA) (eB tB) z6⟩
      (some (haltList M oB)) ((bs 6).length + 1) := by rw [hbs6]; exact d6 v0 (bs 6)
  have hall := evals_chain d0 (evals_chain d1 (evals_chain d2 (evals_chain d3 (evals_chain d4 (evals_chain d5 d6')))))
  refine evals_mono hall ?_
  simp [z6]; omega

lemma runParseDelNone {L : Type} [Fintype L] {mL rA rB sf nx fa : L} {bd}
    {dst : Fin 7} (hdst : dst ≠ 0) (hbody : bd sf = parseDelStmt tA tB dst sf nx fa)
    (v : Hσ tA tB) (z suf : List Bool) (bs : Fin 7 → List Bool)
    (h0 : bs 0 = delimit (bitEncode z) ++ suf) (hz : undelimit z = none) :
    ∃ v' bs', (∀ k, k ≠ 0 → k ≠ dst → bs' k = bs k) ∧
      (bs' 0).length ≤ 6 * z.length + suf.length + 1 ∧ (bs' dst).length ≤ (bs dst).length + z.length ∧
      Nonempty (EvalsToInTime (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩
        (some ⟨some (inr (inr fa)), v', mkHStk tA tB (eA tA) (eB tB) bs'⟩) (z.length + 1)) := by
  match z with
  | [] =>
    refine ⟨hSetO v (some false), update bs 0 suf, fun k hk _ => by simp [hk], by simp, by simp [hdst], ⟨evals_step ?_⟩⟩
    simp [FinTM2.step, TM2.step, mkHost, hbody, parseDelStmt, readDelBit, mkHStk, mkHStk_updAux,
      h0, delimit_bitEncode_nil, hSetO, hFlag, hBit]; rfl
  | false :: _ => simp [undelimit] at hz
  | [true] =>
    refine ⟨hSetO v (some false), update bs 0 suf, fun k hk _ => by simp [hk], by simp; omega, by simp [hdst], ⟨evals_mono (evals_step ?_) (by simp)⟩⟩
    simp [FinTM2.step, TM2.step, mkHost, hbody, parseDelStmt, readDelBit, mkHStk, mkHStk_updAux,
      h0, delimit_bitEncode_cons, delimit_bitEncode_nil, hSetO, hFlag, hBit, update_idem]; rfl
  | true :: b :: rs =>
    have hR : undelimit rs = none := by simpa [undelimit] using hz
    let z1 := update (update bs 0 (delimit (bitEncode rs) ++ suf)) dst (b :: bs dst)
    have hs : (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩ =
        some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB (eA tA) (eB tB) z1⟩ := by
      simp [FinTM2.step, TM2.step, mkHost, hbody, parseDelStmt, readDelBit, mkHStk, mkHStk_updAux,
        h0, delimit_bitEncode_cons, hSetO, hFlag, hBit, z1, update_idem, hdst, hdst.symm]; rfl
    obtain ⟨v', bs', hoth, h0', hd', ⟨hr⟩⟩ :=
      runParseDelNone hdst hbody (hSetO v (some b)) rs suf z1 (by simp [z1, hdst.symm]) hR
    refine ⟨v', bs', fun k hk1 hk2 => by rw [hoth k hk1 hk2]; simp [z1, hk1, hk2],
      by simp at h0' ⊢; omega, by simp [z1] at hd' ⊢; omega, ⟨evals_mono (evals_chain (evals_step hs) hr) (by simp; omega)⟩⟩

def runParseDelSome {L : Type} [Fintype L] {mL rA rB sf nx fa : L} {bd}
    {dst : Fin 7} (hdst : dst ≠ 0) (hbody : bd sf = parseDelStmt tA tB dst sf nx fa)
    (v : Hσ tA tB) (u rs suf : List Bool) (bs : Fin 7 → List Bool)
    (h0 : bs 0 = delimit (bitEncode (delimit u ++ rs)) ++ suf) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩
      (some ⟨some (inr (inr nx)), hSetO v (some false),
        mkHStk tA tB (eA tA) (eB tB) (update (update bs 0 (delimit (bitEncode rs) ++ suf)) dst (u.reverse ++ bs dst))⟩)
      (u.length + 1) := by
  induction u generalizing v bs with
  | nil =>
    have hup : update (update bs 0 (delimit (bitEncode rs) ++ suf)) dst ([] ++ bs dst) =
        update bs 0 (delimit (bitEncode rs) ++ suf) := by
      funext k; by_cases hk : k = dst <;> simp [hdst, hk]
    rw [reverse_nil, hup]
    exact evals_step (by
      simp [FinTM2.step, TM2.step, mkHost, hbody, parseDelStmt, readDelBit, mkHStk, mkHStk_updAux,
        h0, delimit, delimit_bitEncode_cons, hSetO, hFlag, hBit, update_idem]; rfl)
  | cons b us ih =>
    let z1 := update (update bs 0 (delimit (bitEncode (delimit us ++ rs)) ++ suf)) dst (b :: bs dst)
    have hs : (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩ =
        some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB (eA tA) (eB tB) z1⟩ := by
      simp [FinTM2.step, TM2.step, mkHost, hbody, parseDelStmt, readDelBit, mkHStk, mkHStk_updAux,
        h0, delimit, delimit_bitEncode_cons, hSetO, hFlag, hBit, z1, update_idem, hdst, hdst.symm]; rfl
    have hr := ih (hSetO v (some b)) z1 (by simp [z1, hdst.symm])
    have hq : update (update z1 0 (delimit (bitEncode rs) ++ suf)) dst (us.reverse ++ z1 dst) =
        update (update bs 0 (delimit (bitEncode rs) ++ suf)) dst ((b :: us).reverse ++ bs dst) := by
      funext k; by_cases hkd : k = dst
      · subst hkd; simp [z1, reverse_cons, append_assoc]
      · by_cases hk0 : k = 0 <;> simp [z1, hkd, hk0, hdst.symm]
    rw [hq] at hr
    exact evals_cast (evals_chain (evals_step hs) hr) (by simp [hSetO, hFlag]) (by simp; omega)

def runReadDelAll {L : Type} [Fintype L] {mL rA rB sf nx : L} {bd}
    {dst : Fin 7} (hdst : dst ≠ 0) (hbody : bd sf = readDelAllStmt tA tB dst sf nx)
    (v : Hσ tA tB) (u suf : List Bool) (bs : Fin 7 → List Bool)
    (h0 : bs 0 = delimit (bitEncode u) ++ suf) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩
      (some ⟨some (inr (inr nx)), hSetO v (some false),
        mkHStk tA tB (eA tA) (eB tB) (update (update bs 0 suf) dst (u.reverse ++ bs dst))⟩)
      (u.length + 1) := by
  induction u generalizing v bs with
  | nil =>
    have hup : update (update bs 0 suf) dst ([] ++ bs dst) = update bs 0 suf := by
      funext k; by_cases hk : k = dst <;> simp [hdst, hk]
    rw [reverse_nil, hup]
    exact evals_step (by
      simp [FinTM2.step, TM2.step, mkHost, hbody, readDelAllStmt, readDelBit, mkHStk, mkHStk_updAux,
        h0, delimit_bitEncode_nil, hSetO, hFlag, hBit]; rfl)
  | cons b us ih =>
    let z1 := update (update bs 0 (delimit (bitEncode us) ++ suf)) dst (b :: bs dst)
    have hs : (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩ =
        some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB (eA tA) (eB tB) z1⟩ := by
      simp [FinTM2.step, TM2.step, mkHost, hbody, readDelAllStmt, readDelBit, mkHStk, mkHStk_updAux,
        h0, delimit_bitEncode_cons, hSetO, hFlag, hBit, z1, update_idem, hdst, hdst.symm]; rfl
    have hr := ih (hSetO v (some b)) z1 (by simp [z1, hdst.symm])
    have hq : update (update z1 0 suf) dst (us.reverse ++ z1 dst) =
        update (update bs 0 suf) dst ((b :: us).reverse ++ bs dst) := by
      funext k; by_cases hkd : k = dst
      · subst hkd; simp [z1, reverse_cons, append_assoc]
      · by_cases hk0 : k = 0 <;> simp [z1, hkd, hk0, hdst.symm]
    rw [hq] at hr
    exact evals_cast (evals_chain (evals_step hs) hr) (by simp [hSetO, hFlag]) (by simp; omega)

def runReadRawAll {L : Type} [Fintype L] {mL rA rB sf nx : L} {bd}
    {dst : Fin 7} (hdst : dst ≠ 0) (hbody : bd sf = readRawAllStmt tA tB dst sf nx)
    (v : Hσ tA tB) (u : List Bool) (bs : Fin 7 → List Bool) (h0 : bs 0 = bitEncode u) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩
      (some ⟨some (inr (inr nx)), hSetO v none,
        mkHStk tA tB (eA tA) (eB tB) (update (update bs 0 []) dst (u.reverse ++ bs dst))⟩)
      (u.length + 1) := by
  induction u generalizing v bs with
  | nil =>
    have hup : update (update bs 0 []) dst ([] ++ bs dst) = update bs 0 [] := by
      funext k; by_cases hk : k = dst <;> simp [hdst, hk]
    rw [reverse_nil, hup]
    exact evals_step (by
      simp [FinTM2.step, TM2.step, mkHost, hbody, readRawAllStmt, readRawBit, mkHStk, mkHStk_updAux,
        h0, bitEncode_list_nil, hSetO, hFlag, hSome]; rfl)
  | cons b us ih =>
    let z1 := update (update bs 0 (bitEncode us)) dst (b :: bs dst)
    have hs : (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB (eA tA) (eB tB) bs⟩ =
        some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB (eA tA) (eB tB) z1⟩ := by
      simp [FinTM2.step, TM2.step, mkHost, hbody, readRawAllStmt, readRawBit, mkHStk, mkHStk_updAux,
        h0, bitEncode_list_cons, hSetO, hFlag, hSome, hBit, z1, update_idem, hdst, hdst.symm]; rfl
    have hr := ih (hSetO v (some b)) z1 (by simp [z1, hdst.symm])
    have hq : update (update z1 0 []) dst (us.reverse ++ z1 dst) =
        update (update bs 0 []) dst ((b :: us).reverse ++ bs dst) := by
      funext k; by_cases hkd : k = dst
      · subst hkd; simp [z1, reverse_cons, append_assoc]
      · by_cases hk0 : k = 0 <;> simp [z1, hkd, hk0, hdst.symm]
    rw [hq] at hr
    exact evals_cast (evals_chain (evals_step hs) hr) (by simp [hSetO, hFlag]) (by simp; omega)

def runMoveRev {L : Type} [Fintype L] {mL rA rB sf nx : L} {bd}
    {src dst : Fin 7} (hne : src ≠ dst) (hbody : bd sf = moveRevStmt tA tB src dst sf nx)
    (v : Hσ tA tB) (sA sB bs) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
      (some ⟨some (inr (inr nx)), hSetO v none,
        mkHStk tA tB sA sB (update (update bs src []) dst ((bs src).reverse ++ bs dst))⟩)
      ((bs src).length + 1) := by
  have hrc : ∀ s v bs, bs src = s →
      EvalsToInTime (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
        (some ⟨some (inr (inr nx)), hSetO v none,
          mkHStk tA tB sA sB (update (update bs src []) dst (s.reverse ++ bs dst))⟩)
        (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro v bs hsrc
      have hup : update (update bs src []) dst ([] ++ bs dst) = update bs src [] := by
        funext k; by_cases hk : k = dst <;> simp [hne.symm, hk]
      rw [reverse_nil, hup]
      exact evals_step (by simp [FinTM2.step, TM2.step, mkHost, hbody, moveRevStmt, mkHStk, mkHStk_updAux, hsrc, hSetO, hFlag, hSome]; rfl)
    | cons b ss ih =>
      intro v bs hsrc
      let z1 := update (update bs src ss) dst (b :: bs dst)
      have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩ =
          some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB sA sB z1⟩ := by
        simp [FinTM2.step, TM2.step, mkHost, hbody, moveRevStmt, mkHStk, mkHStk_updAux, hsrc, hSetO, hFlag, hSome, hBit, z1, hne, hne.symm]; rfl
      have hr := ih (hSetO v (some b)) z1 (by simp [z1, hne])
      have hq : update (update z1 src []) dst (ss.reverse ++ z1 dst) =
          update (update bs src []) dst ((b :: ss).reverse ++ bs dst) := by
        funext k; by_cases hkd : k = dst
        · subst hkd; simp [z1, reverse_cons, append_assoc]
        · by_cases hks : k = src <;> simp [z1, hkd, hks, hne]
      rw [hq] at hr
      exact evals_cast (evals_chain (evals_step hs) hr) (by simp [hSetO, hFlag]) (by simp; omega)
  exact hrc (bs src) v bs rfl

def runPushRawTo {L : Type} [Fintype L] {mL rA rB sf nx : L} {bd}
    (enc : Bool → tA.Γ tA.k₀) {src : Fin 7} (sv : Option (Fin 7))
    (hsave : ∀ d, sv = some d → d ≠ src)
    (hbody : bd sf = pop (auxK src) hSetO (branch hSome
      (match sv with
        | none => pushRawBit tA tB (inl tA.k₀) hBit enc (goto (fun _ => inr (inr sf)))
        | some d => push (auxK d) hBit (pushRawBit tA tB (inl tA.k₀) hBit enc (goto (fun _ => inr (inr sf)))))
      (push (inl tA.k₀) (fun _ => enc false) (goto (fun _ => inr (inr nx))))))
    (v : Hσ tA tB) (sA sB bs) (suf : List Bool) (hsuf : sA tA.k₀ = suf.map enc) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
      (some ⟨some (inr (inr nx)), hSetO v none,
        mkHStk tA tB (update sA tA.k₀ ((false :: bitEncode (bs src).reverse ++ suf).map enc)) sB
          (match sv with
            | none => update bs src []
            | some d => update (update bs src []) d ((bs src).reverse ++ bs d))⟩)
      ((bs src).length + 1) := by
  have hrc : ∀ w v sA bs suf, bs src = w → sA tA.k₀ = suf.map enc →
      EvalsToInTime (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
        (some ⟨some (inr (inr nx)), hSetO v none,
          mkHStk tA tB (update sA tA.k₀ ((false :: bitEncode w.reverse ++ suf).map enc)) sB
            (match sv with
              | none => update bs src []
              | some d => update (update bs src []) d (w.reverse ++ bs d))⟩)
        (w.length + 1) := by
    intro w; induction w with
    | nil =>
      intro v sA bs suf hsrc hsuf
      have hup : (match sv with
          | none => update bs src []
          | some d => update (update bs src []) d (([] : List Bool).reverse ++ bs d)) =
          update bs src [] := by
        cases sv with
        | none => rfl
        | some d => funext k; by_cases hk : k = d <;> simp [hsave d rfl, hk]
      rw [hup]
      exact evals_step (by
        simp [FinTM2.step, TM2.step, mkHost, hbody, mkHStk, mkHStk_updAux, mkHStk_updA, hsrc, hsuf,
          hSetO, hFlag, hSome, bitEncode_list_nil]; rfl)
    | cons b ws ih =>
      intro v sA bs suf hsrc hsuf
      let q1 := update sA tA.k₀ ((true :: b :: false :: suf).map enc)
      let z1 := match sv with
        | none => update bs src ws
        | some d => update (update bs src ws) d (b :: bs d)
      have hsrc1 : z1 src = ws := by
        cases sv with | none => simp [z1] | some d => simp [z1, (hsave d rfl).symm]
      have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩ =
          some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB q1 sB z1⟩ := by
        cases sv with
        | none =>
          simp [FinTM2.step, TM2.step, mkHost, hbody, pushRawBit, mkHStk, mkHStk_updAux, mkHStk_updA,
            hsrc, hsuf, hSetO, hFlag, hSome, hBit, q1, z1, update_idem]; rfl
        | some d =>
          have hd := hsave d rfl
          simp [FinTM2.step, TM2.step, mkHost, hbody, pushRawBit, mkHStk, mkHStk_updAux, mkHStk_updA,
            hsrc, hsuf, hSetO, hFlag, hSome, hBit, q1, z1, hd, hd.symm, update_idem]; rfl
      have hr := ih (hSetO v (some b)) q1 z1 (true :: b :: false :: suf) hsrc1 (by simp [q1])
      have heqA : bitEncode ws.reverse ++ (true :: b :: false :: suf) = bitEncode (b :: ws).reverse ++ suf := by
        simp [reverse_cons, bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil]
      have heqB : (match sv with
          | none => update z1 src []
          | some d => update (update z1 src []) d (ws.reverse ++ z1 d)) =
          (match sv with
          | none => update bs src []
          | some d => update (update bs src []) d ((b :: ws).reverse ++ bs d)) := by
        cases sv with
        | none => simp [z1]
        | some d =>
          funext k; by_cases hkd : k = d
          · subst hkd; simp [z1, reverse_cons, append_assoc]
          · by_cases hks : k = src <;> simp [z1, hkd, hks, (hsave d rfl).symm]
      exact evals_cast (evals_chain (evals_step hs) hr) (by
        have hA : update q1 tA.k₀ ((false :: bitEncode ws.reverse ++ (true :: b :: false :: suf)).map enc) =
            update sA tA.k₀ ((false :: bitEncode (b :: ws).reverse ++ suf).map enc) := by
          simp [q1, update_idem, heqA]
        cases sv with
        | none => rw [hA]; simp [z1, hSetO, hFlag]
        | some d =>
          have hB : update (update z1 src []) d (ws.reverse ++ z1 d) =
              update (update bs src []) d ((b :: ws).reverse ++ bs d) := by
            funext k; by_cases hkd : k = d
            · subst hkd; simp [z1, reverse_cons, append_assoc]
            · by_cases hks : k = src <;> simp [z1, hkd, hks, (hsave d rfl).symm]
          rw [hA]; dsimp only; rw [hB]; simp [hSetO, hFlag]) (by simp; omega)
  exact hrc (bs src) v sA bs suf rfl hsuf

def runPushRawToB {L : Type} [Fintype L] {mL rA rB sf nx : L} {bd}
    (enc : Bool → tB.Γ tB.k₀) {src : Fin 7}
    (hbody : bd sf = pop (auxK src) hSetO (branch hSome
      (pushRawBit tA tB (inr (inl tB.k₀)) hBit enc (goto (fun _ => inr (inr sf))))
      (push (inr (inl tB.k₀)) (fun _ => enc false) (goto (fun _ => inr (inr nx))))))
    (v : Hσ tA tB) (sA sB bs) (suf : List Bool) (hsuf : sB tB.k₀ = suf.map enc) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
      (some ⟨some (inr (inr nx)), hSetO v none,
        mkHStk tA tB sA (update sB tB.k₀ ((false :: bitEncode (bs src).reverse ++ suf).map enc))
          (update bs src [])⟩) ((bs src).length + 1) := by
  have hrc : ∀ w v sB bs suf, bs src = w → sB tB.k₀ = suf.map enc →
      EvalsToInTime (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
        (some ⟨some (inr (inr nx)), hSetO v none,
          mkHStk tA tB sA (update sB tB.k₀ ((false :: bitEncode w.reverse ++ suf).map enc))
            (update bs src [])⟩) (w.length + 1) := by
    intro w; induction w with
    | nil =>
      intro v sB bs suf hsrc hsuf
      exact evals_step (by
        simp [FinTM2.step, TM2.step, mkHost, hbody, mkHStk, mkHStk_updAux, mkHStk_updB, hsrc, hsuf,
          hSetO, hFlag, hSome, bitEncode_list_nil]; rfl)
    | cons b ws ih =>
      intro v sB bs suf hsrc hsuf
      let sB1 := update sB tB.k₀ ((true :: b :: false :: suf).map enc)
      have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩ =
          some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB sA sB1 (update bs src ws)⟩ := by
        simp [FinTM2.step, TM2.step, mkHost, hbody, pushRawBit, mkHStk, mkHStk_updAux, mkHStk_updB,
          hsrc, hsuf, hSetO, hFlag, hSome, hBit, sB1, update_idem]; rfl
      have hr := ih (hSetO v (some b)) sB1 (update bs src ws) (true :: b :: false :: suf) (by simp) (by simp [sB1])
      have heqB : bitEncode ws.reverse ++ (true :: b :: false :: suf) = bitEncode (b :: ws).reverse ++ suf := by
        simp [reverse_cons, bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil]
      exact evals_cast (evals_chain (evals_step hs) hr) (by simp [sB1, update_idem, heqB, hSetO, hFlag]) (by simp; omega)
  exact hrc (bs src) v sB bs suf rfl hsuf

def runPushDelToA {L : Type} [Fintype L] {mL rA rB sf : L} {bd}
    (enc : Bool → tA.Γ tA.k₀) {src : Fin 7} (sv : Option (Fin 7))
    (hsave : ∀ d, sv = some d → d ≠ src)
    (finNext : Option L) (addFalse : Bool) (doubleTrue : Bool)
    (hbody : bd sf = pop (auxK src) hSetO (branch hSome
      (let pushOps := if doubleTrue then
          pushDelBit tA tB (inl tA.k₀) hBit enc
            (pushDelBit tA tB (inl tA.k₀) (fun _ => true) enc (goto (fun _ => inr (inr sf))))
        else
          pushDelBit tA tB (inl tA.k₀) hBit enc (goto (fun _ => inr (inr sf)))
       match sv with | none => pushOps | some d => push (auxK d) hBit pushOps)
      (let doneStmt := match finNext with
          | none => load (fun _ => inl tA.initialState) (goto (fun _ => inl tA.main))
          | some nxt => goto (fun _ => inr (inr nxt))
       if addFalse then pushDelBit tA tB (inl tA.k₀) (fun _ => false) enc doneStmt else doneStmt)))
    (v : Hσ tA tB) (sA sB bs) (ac suf : List Bool)
    (hsuf : sA tA.k₀ = (delimit (bitEncode ac) ++ suf).map enc) :
    let pc := if doubleTrue then (bs src).reverse.flatMap (fun b => [true, b]) else (bs src).reverse
    let finalAcc := if addFalse then false :: (pc ++ ac) else pc ++ ac
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
      (some ⟨match finNext with | none => some (inl tA.main) | some nxt => some (inr (inr nxt)),
        match finNext with | none => inl tA.initialState | some _ => hSetO v none,
        mkHStk tA tB (update sA tA.k₀ ((delimit (bitEncode finalAcc) ++ suf).map enc)) sB
          (match sv with
            | none => update bs src []
            | some d => update (update bs src []) d ((bs src).reverse ++ bs d))⟩)
      ((bs src).length + 1) := by
  have hrc : ∀ w v sA bs ac, bs src = w → sA tA.k₀ = (delimit (bitEncode ac) ++ suf).map enc →
      let pc := if doubleTrue then w.reverse.flatMap (fun b => [true, b]) else w.reverse
      let finalAcc := if addFalse then false :: (pc ++ ac) else pc ++ ac
      EvalsToInTime (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
        (some ⟨match finNext with | none => some (inl tA.main) | some nxt => some (inr (inr nxt)),
          match finNext with | none => inl tA.initialState | some _ => hSetO v none,
          mkHStk tA tB (update sA tA.k₀ ((delimit (bitEncode finalAcc) ++ suf).map enc)) sB
            (match sv with
              | none => update bs src []
              | some d => update (update bs src []) d (w.reverse ++ bs d))⟩)
        (w.length + 1) := by
    intro w; induction w with
    | nil =>
      intro v sA bs ac hsrc hsuf
      have hupdB : (match sv with
          | none => update bs src []
          | some d => update (update bs src []) d (([] : List Bool).reverse ++ bs d)) =
          update bs src [] := by
        cases sv with
        | none => rfl
        | some d => funext k; by_cases hk : k = d <;> simp [hsave d rfl, hk]
      have hupdA : update sA tA.k₀ ((delimit (bitEncode ac)).map enc ++ suf.map enc) = sA := by
        funext k; by_cases hk : k = tA.k₀
        · subst hk; simp [hsuf]
        · simp [hk]
      rw [hupdB]
      cases addFalse <;> cases doubleTrue <;> cases finNext <;>
        exact evals_step (by
          simp [FinTM2.step, TM2.step, mkHost, hbody, pushDelBit, mkHStk, mkHStk_updAux, mkHStk_updA,
            hsrc, hsuf, hupdA, hSetO, hFlag, hSome, delimit_bitEncode_cons, update_idem]; rfl)
    | cons b ws ih =>
      intro v sA bs ac hsrc hsuf
      let a2 := if doubleTrue then true :: b :: ac else b :: ac
      let q1 := update sA tA.k₀ ((delimit (bitEncode a2) ++ suf).map enc)
      let z1 := match sv with
        | none => update bs src ws
        | some d => update (update bs src ws) d (b :: bs d)
      have hsrc1 : z1 src = ws := by
        cases sv with | none => simp [z1] | some d => simp [z1, (hsave d rfl).symm]
      have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩ =
          some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB q1 sB z1⟩ := by
        cases hsv : sv with
        | none =>
          cases doubleTrue <;>
            (simp [FinTM2.step, TM2.step, mkHost, hbody, pushDelBit, mkHStk, mkHStk_updAux, mkHStk_updA,
              hsrc, hsuf, hSetO, hFlag, hSome, hBit, q1, z1, a2, hsv, delimit_bitEncode_cons, update_idem]; rfl)
        | some d =>
          have hd := hsave d hsv
          cases doubleTrue <;>
            (simp [FinTM2.step, TM2.step, mkHost, hbody, pushDelBit, mkHStk, mkHStk_updAux, mkHStk_updA,
              hsrc, hsuf, hSetO, hFlag, hSome, hBit, q1, z1, a2, hsv, hd, hd.symm, delimit_bitEncode_cons, update_idem]; rfl)
      have hr := ih (hSetO v (some b)) q1 z1 a2 hsrc1 (by simp [q1])
      have heqB : (match sv with
          | none => update z1 src []
          | some d => update (update z1 src []) d (ws.reverse ++ z1 d)) =
          (match sv with
          | none => update bs src []
          | some d => update (update bs src []) d ((b :: ws).reverse ++ bs d)) := by
        cases sv with
        | none => simp [z1]
        | some d =>
          funext k; by_cases hkd : k = d
          · subst hkd; simp [z1, reverse_cons, append_assoc]
          · by_cases hks : k = src <;> simp [z1, hkd, hks, (hsave d rfl).symm]
      cases addFalse <;> cases doubleTrue <;> cases finNext <;>
        exact evals_cast (evals_chain (evals_step hs) hr) (by
          cases sv with
          | none =>
            simp [q1, z1, a2, update_idem, reverse_cons, flatMap_append, append_assoc, hSetO, hFlag]
          | some d =>
            have hB : update (update z1 src []) d (ws.reverse ++ z1 d) =
                update (update bs src []) d ((b :: ws).reverse ++ bs d) := by
              funext k; by_cases hkd : k = d
              · subst hkd; simp [z1, reverse_cons, append_assoc]
              · by_cases hks : k = src <;> simp [z1, hkd, hks, (hsave d rfl).symm]
            simp [q1, a2, update_idem, reverse_cons, flatMap_append, append_assoc, hB, hSetO, hFlag]) (by simp; omega)
  exact hrc (bs src) v sA bs ac rfl hsuf

def runPushDelToB {L : Type} [Fintype L] {mL rA rB sf : L} {bd}
    (enc : Bool → tB.Γ tB.k₀) {src : Fin 7}
    (hbody : bd sf = pop (auxK src) hSetO (branch hSome
      (pushDelBit tA tB (inr (inl tB.k₀)) hBit enc (goto (fun _ => inr (inr sf))))
      (load (fun _ => inr (inl tB.initialState)) (goto (fun _ => inr (inl tB.main))))))
    (v : Hσ tA tB) (sA sB bs) (ac suf : List Bool)
    (hsuf : sB tB.k₀ = (delimit (bitEncode ac) ++ suf).map enc) :
    EvalsToInTime (mkHost tA tB mL rA rB bd).step
      ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
      (some ⟨some (inr (inl tB.main)), inr (inl tB.initialState),
        mkHStk tA tB sA (update sB tB.k₀ ((delimit (bitEncode ((bs src).reverse ++ ac)) ++ suf).map enc))
          (update bs src [])⟩) ((bs src).length + 1) := by
  have hrc : ∀ w v sB bs ac, bs src = w → sB tB.k₀ = (delimit (bitEncode ac) ++ suf).map enc →
      EvalsToInTime (mkHost tA tB mL rA rB bd).step
        ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩
        (some ⟨some (inr (inl tB.main)), inr (inl tB.initialState),
          mkHStk tA tB sA (update sB tB.k₀ ((delimit (bitEncode (w.reverse ++ ac)) ++ suf).map enc))
            (update bs src [])⟩) (w.length + 1) := by
    intro w; induction w with
    | nil =>
      intro v sB bs ac hsrc hsuf
      have hu : update sB tB.k₀ ((delimit (bitEncode ac) ++ suf).map enc) = sB := by
        funext k; by_cases hk : k = tB.k₀
        · subst hk; simp [hsuf]
        · simp [hk]
      rw [reverse_nil, nil_append, hu]
      exact evals_step (by simp [FinTM2.step, TM2.step, mkHost, hbody, mkHStk, mkHStk_updAux, hsrc, hSetO, hFlag, hSome]; rfl)
    | cons b ws ih =>
      intro v sB bs ac hsrc hsuf
      let sB1 := update sB tB.k₀ ((delimit (bitEncode (b :: ac)) ++ suf).map enc)
      have hs : (mkHost tA tB mL rA rB bd).step ⟨some (inr (inr sf)), v, mkHStk tA tB sA sB bs⟩ =
          some ⟨some (inr (inr sf)), hSetO v (some b), mkHStk tA tB sA sB1 (update bs src ws)⟩ := by
        simp [FinTM2.step, TM2.step, mkHost, hbody, pushDelBit, mkHStk, mkHStk_updAux, mkHStk_updB,
          hsrc, hsuf, hSetO, hFlag, hSome, hBit, sB1, delimit_bitEncode_cons, update_idem]; rfl
      have hr := ih (hSetO v (some b)) sB1 (update bs src ws) (b :: ac) (by simp) (by simp [sB1])
      exact evals_cast (evals_chain (evals_step hs) hr) (by simp [sB1, update_idem, reverse_cons, append_assoc]) (by simp; omega)
  exact hrc (bs src) v sB bs ac rfl hsuf

end Host2

/- ### Part 3: `R_bad`, `R_merge`, and `step` -/

section MMW

variable (ev : List Bool × List Bool → Bool)

def R_bad (xa : List Bool × List Bool) : Bool :=
  match undelimit xa.1 with
  | none => false
  | some (ad, rs) =>
    match undelimit rs with
    | none => false
    | some (c, d) =>
      decide (xa.2.length = ad.length) && lexLt xa.2 ad && (ev (c, xa.2) != ev (d, xa.2))

section RBadTM

variable (ce : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
  (bitEncode : Bool → List Bool) ev)

def badBody : Fin 19 → TM2.Stmt (HΓ ce.tm ce.tm) (ce.tm.Λ ⊕ ce.tm.Λ ⊕ Fin 19) (Hσ ce.tm ce.tm)
  | ⟨0, _⟩ => parseDelStmt ce.tm ce.tm 1 0 1 12
  | ⟨1, _⟩ => parseDelStmt ce.tm ce.tm 2 1 2 12
  | ⟨2, _⟩ => readDelAllStmt ce.tm ce.tm 3 2 3
  | ⟨3, _⟩ => readRawAllStmt ce.tm ce.tm 4 3 4
  | ⟨4, _⟩ => pop (auxK 4) hSetO (branch hSome
      (push (auxK 5) hBit (pop (auxK 1) (fun v o => match o with
        | none => inr (inr (none, false))
        | some bA => inr (inr (some true, if hBit v == bA then hFlag v else bA)))
        (branch hSome (goto (fun _ => inr (inr 4))) (goto (fun _ => inr (inr 12))))))
      (pop (auxK 1) hSetO (branch hSome (goto (fun _ => inr (inr 12)))
        (branch hFlag (goto (fun _ => inr (inr 5))) (goto (fun _ => inr (inr 12)))))))
  | ⟨5, _⟩ => pop (auxK 5) hSetO (branch hSome
      (push (auxK 4) hBit (push (auxK 1) hBit (goto (fun _ => inr (inr 5)))))
      (goto (fun _ => inr (inr 6))))
  | ⟨6, _⟩ => pop (auxK 4) hSetO (branch hSome
      (pushRawBit ce.tm ce.tm (inl ce.tm.k₀) hBit ce.inputAlphabet.symm (goto (fun _ => inr (inr 6))))
      (push (inl ce.tm.k₀) (fun _ => ce.inputAlphabet.symm false) (goto (fun _ => inr (inr 7)))))
  | ⟨7, _⟩ => pop (auxK 2) hSetO (branch hSome
      (pushDelBit ce.tm ce.tm (inl ce.tm.k₀) hBit ce.inputAlphabet.symm (goto (fun _ => inr (inr 7))))
      (load (fun _ => inl ce.tm.initialState) (goto (fun _ => inl ce.tm.main))))
  | ⟨8, _⟩ => pop (inl ce.tm.k₁) (fun _ o => inr (inr (o.map ce.outputAlphabet, false)))
      (push (auxK 6) hBit (goto (fun _ => inr (inr 9))))
  | ⟨9, _⟩ => pop (auxK 1) hSetO (branch hSome
      (pushRawBit ce.tm ce.tm (inr (inl ce.tm.k₀)) hBit ce.inputAlphabet.symm (goto (fun _ => inr (inr 9))))
      (push (inr (inl ce.tm.k₀)) (fun _ => ce.inputAlphabet.symm false) (goto (fun _ => inr (inr 10)))))
  | ⟨10, _⟩ => pop (auxK 3) hSetO (branch hSome
      (pushDelBit ce.tm ce.tm (inr (inl ce.tm.k₀)) hBit ce.inputAlphabet.symm (goto (fun _ => inr (inr 10))))
      (load (fun _ => inr (inl ce.tm.initialState)) (goto (fun _ => inr (inl ce.tm.main)))))
  | ⟨11, _⟩ => pop (inr (inl ce.tm.k₁)) (fun _ o => inr (inr (none, (o.map ce.outputAlphabet).getD false)))
      (pop (auxK 6) hSetO (push (auxK 0) (fun v => hBit v != hFlag v) (load (fun _ => hSetF false) halt)))
  | ⟨12, _⟩ => drainAuxStmt ce.tm ce.tm 0 12 13
  | ⟨13, _⟩ => drainAuxStmt ce.tm ce.tm 1 13 14
  | ⟨14, _⟩ => drainAuxStmt ce.tm ce.tm 2 14 15
  | ⟨15, _⟩ => drainAuxStmt ce.tm ce.tm 3 15 16
  | ⟨16, _⟩ => drainAuxStmt ce.tm ce.tm 4 16 17
  | ⟨17, _⟩ => drainAuxStmt ce.tm ce.tm 5 17 18
  | ⟨18, _⟩ => pop (auxK 6) hSetO (branch hSome (goto (fun _ => inr (inr 18)))
      (push (auxK 0) (fun _ => false) (load (fun _ => hSetF false) halt)))
  | ⟨_ + 19, h⟩ => absurd h (by omega)

abbrev badM : FinTM2 := mkHost ce.tm ce.tm 0 8 11 (badBody ev ce)

include ce in
lemma isPolyTime_R_bad : IsPolyTime (R_bad ev) := by
  let M := badM ev ce
  let T : Polynomial ℕ := 2 * ce.time + 10 * X + 40
  refine isPolyTime_of_nonempty M (Equiv.refl Bool) (Equiv.refl Bool) T (fun ⟨x, a⟩ => ?_)
  have hD : ∀ v bs, EvalsToInTime M.step
      ⟨some (inr (inr 12)), v, mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs⟩
      (some (haltList M [false]))
      ((bs 0).length + (bs 1).length + (bs 2).length + (bs 3).length + (bs 4).length + (bs 5).length + (bs 6).length + 7) := by
    intro v bs
    exact runDrainHalt ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (bd := badBody ev ce) (fun i : Fin 7 => (⟨12 + i.val, by omega⟩ : Fin 19)) [false]
      (fun i => by fin_cases i <;> rfl) rfl (Or.inr ⟨false, rfl⟩) v bs
  have hCmp : ∀ (o : Option Bool) (fl : Bool) (u v : List Bool) (bs : Fin 7 → List Bool),
      bs 4 = u → bs 1 = v →
      if u.length = v.length ∧ lexLtAux u v fl = true then
        Nonempty (EvalsToInTime M.step
          ⟨some (inr (inr 4)), inr (inr (o, fl)), mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs⟩
          (some ⟨some (inr (inr 5)), inr (inr (none, true)),
            mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) (update (update (update bs 4 []) 1 []) 5 (u.reverse ++ bs 5))⟩)
          (u.length + 1))
      else
        ∃ v' bs', (∀ k, k ≠ 1 → k ≠ 4 → k ≠ 5 → bs' k = bs k) ∧
          (bs' 1).length ≤ v.length ∧ (bs' 4).length ≤ u.length ∧ (bs' 5).length ≤ u.length + (bs 5).length ∧
          Nonempty (EvalsToInTime M.step
            ⟨some (inr (inr 4)), inr (inr (o, fl)), mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs⟩
            (some ⟨some (inr (inr 12)), v', mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs'⟩) (u.length + 1)) := by
    intro o fl u; induction u generalizing o fl with
    | nil =>
      intro v bs h4 h1; cases v with
      | nil =>
        cases fl with
        | true =>
          simp only [length_nil, lexLtAux, and_self, ↓reduceIte, reverse_nil, nil_append]
          have hu : update (update (update bs 4 []) 1 []) 5 (bs 5) =
              update (update bs 4 []) 1 [] := by
            funext k; fin_cases k <;> simp
          rw [hu]
          exact ⟨evals_step (by simp [FinTM2.step, TM2.step, M, badM, mkHost, badBody, mkHStk, mkHStk_updAux, h4, h1, hSetO, hSome, hFlag]; rfl)⟩
        | false =>
          simp only [length_nil, lexLtAux, Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨inr (inr (none, false)), update (update bs 4 []) 1 [], fun k hk1 hk4 _ => by simp [hk1, hk4],
            by simp, by simp, by simp, ⟨evals_step ?_⟩⟩
          simp [FinTM2.step, TM2.step, M, badM, mkHost, badBody, mkHStk, mkHStk_updAux, h4, h1, hSetO, hSome, hFlag]; rfl
      | cons b z1 =>
        simp only [length_nil, length_cons, Nat.zero_ne_add_one, false_and, ↓reduceIte]
        refine ⟨inr (inr (some b, fl)), update (update bs 4 []) 1 z1, fun k hk1 hk4 _ => by simp [hk1, hk4],
          by simp, by simp, by simp, ⟨evals_step ?_⟩⟩
        simp [FinTM2.step, TM2.step, M, badM, mkHost, badBody, mkHStk, mkHStk_updAux, h4, h1, hSetO, hFlag, hSome]; rfl
    | cons a1 as ih =>
      intro v bs h4 h1; cases v with
      | nil =>
        simp only [length_cons, length_nil, Nat.add_one_ne_zero, false_and, ↓reduceIte]
        refine ⟨inr (inr (none, false)), update (update (update bs 4 as) 5 (a1 :: bs 5)) 1 [],
          fun k hk1 hk4 hk5 => by simp [hk1, hk4, hk5], by simp, by simp, (by simp [Nat.add_comm]), ⟨evals_mono (evals_step ?_) (by simp)⟩⟩
        simp [FinTM2.step, TM2.step, M, badM, mkHost, badBody, mkHStk, mkHStk_updAux, h4, h1, hSetO, hFlag, hSome, hBit]; rfl
      | cons b1 z1 =>
        let fl' := if a1 == b1 then fl else b1
        let bs' := update (update (update bs 4 as) 5 (a1 :: bs 5)) 1 z1
        have hs : M.step ⟨some (inr (inr 4)), inr (inr (o, fl)), mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs⟩ =
            some ⟨some (inr (inr 4)), inr (inr (some true, fl')), mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs'⟩ := by
          simp [FinTM2.step, TM2.step, M, badM, mkHost, badBody, mkHStk, mkHStk_updAux, h4, h1, hSetO, hSome, hBit, hFlag, fl', bs']; rfl
        have hrc := ih (some true) fl' z1 bs' (by simp [bs']) (by simp [bs'])
        simp only [length_cons, Nat.add_right_cancel_iff, lexLtAux] at hrc ⊢
        by_cases hc : as.length = z1.length ∧ lexLtAux as z1 fl' = true
        · rw [if_pos hc] at hrc; rw [if_pos hc]
          obtain ⟨hr⟩ := hrc
          have hu : update (update (update bs' 4 []) 1 []) 5 (as.reverse ++ bs' 5) =
              update (update (update bs 4 []) 1 []) 5 ((a1 :: as).reverse ++ bs 5) := by
            funext k; fin_cases k <;> simp [bs', reverse_cons, append_assoc]
          rw [hu] at hr
          exact ⟨evals_mono (evals_chain (evals_step hs) hr) (by omega)⟩
        · rw [if_neg hc] at hrc; rw [if_neg hc]
          obtain ⟨v', bs'', hoth, h1', h4', h5', ⟨hr⟩⟩ := hrc
          refine ⟨v', bs'', fun k hk1 hk4 hk5 => by rw [hoth k hk1 hk4 hk5]; simp [bs', hk1, hk4, hk5],
            by omega, by omega, by simp [bs'] at h5' ⊢; omega, ⟨evals_mono (evals_chain (evals_step hs) hr) (by omega)⟩⟩
  have hDup : ∀ v s (bs : Fin 7 → List Bool), bs 5 = s →
      EvalsToInTime M.step
        ⟨some (inr (inr 5)), v, mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs⟩
        (some ⟨some (inr (inr 6)), hSetO v none,
          mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm)
            (update (update (update bs 5 []) 4 (s.reverse ++ bs 4)) 1 (s.reverse ++ bs 1))⟩)
        (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      intro bs h5
      have hu : update (update (update bs 5 []) 4 ([] ++ bs 4)) 1 ([] ++ bs 1) =
          update bs 5 [] := by funext k; fin_cases k <;> simp
      rw [reverse_nil, hu]
      exact evals_step (by simp [FinTM2.step, TM2.step, M, badM, mkHost, badBody, mkHStk, mkHStk_updAux, h5, hSetO, hFlag, hSome]; rfl)
    | cons b ss ih =>
      intro bs h5
      let z1 := update (update (update bs 5 ss) 4 (b :: bs 4)) 1 (b :: bs 1)
      have hs : M.step ⟨some (inr (inr 5)), v, mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) bs⟩ =
          some ⟨some (inr (inr 5)), hSetO v (some b), mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) z1⟩ := by
        simp [FinTM2.step, TM2.step, M, badM, mkHost, badBody, mkHStk, mkHStk_updAux, h5, hSetO, hFlag, hSome, hBit, z1]; rfl
      have hr := ih (hSetO v (some b)) z1 (by simp [z1])
      have hu : update (update (update z1 5 []) 4 (ss.reverse ++ z1 4)) 1 (ss.reverse ++ z1 1) =
          update (update (update bs 5 []) 4 ((b :: ss).reverse ++ bs 4)) 1 ((b :: ss).reverse ++ bs 1) := by
        funext k; fin_cases k <;> simp [z1, reverse_cons, append_assoc]
      rw [hu] at hr
      exact evals_cast (evals_chain (evals_step hs) hr) (by simp [hSetO, hFlag]) (by simp; omega)
  unfold TM2OutputsInTime
  rw [map_refl_symm, map_refl_symm, host_initList]; simp only [bitEncode_pair_def, bitEncode_bool_def]
  have hN : (delimit (bitEncode x) ++ bitEncode a).length = 6 * x.length + 3 * a.length + 1 := by
    simp [length_delimit, bitEncode_list_len]; omega
  cases hx : undelimit x with
  | none =>
    simp only [R_bad, hx]
    obtain ⟨v', bs', hoth, h0', h1', ⟨hp⟩⟩ := runParseDelNone ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11)
      (sf := 0) (nx := 1) (fa := 12) (bd := badBody ev ce) (dst := 1) (by decide) rfl
      (inr (inr (none, false))) x (bitEncode a) (update eAux 0 (delimit (bitEncode x) ++ bitEncode a))
      (by simp) hx
    refine ⟨evals_mono (evals_chain hp (hD v' bs')) ?_⟩
    have h2 : bs' 2 = [] := by rw [hoth 2 (by decide) (by decide)]; simp [eAux]
    have h3 : bs' 3 = [] := by rw [hoth 3 (by decide) (by decide)]; simp [eAux]
    have h4 : bs' 4 = [] := by rw [hoth 4 (by decide) (by decide)]; simp [eAux]
    have h5 : bs' 5 = [] := by rw [hoth 5 (by decide) (by decide)]; simp [eAux]
    have h6 : bs' 6 = [] := by rw [hoth 6 (by decide) (by decide)]; simp [eAux]
    simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
      h2, h3, h4, h5, h6, length_nil, bitEncode_list_len, eAux, update_of_ne, hN,
      ne_eq, Fin.reduceEq, not_false_eq_true] at h0' h1' ⊢
    omega
  | some p1 =>
    rcases p1 with ⟨ad, rs⟩
    have hx_eq := undelimit_eq_some_iff hx
    have hp0 := runParseDelSome ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 0) (nx := 1) (fa := 12) (bd := badBody ev ce) (dst := 1) (by decide) rfl (inr (inr (none, false)))
      ad rs (bitEncode a) (update eAux 0 (delimit (bitEncode x) ++ bitEncode a)) (by simp [hx_eq])
    set z1 := update (update (update eAux 0 (delimit (bitEncode x) ++ bitEncode a)) 0
      (delimit (bitEncode rs) ++ bitEncode a)) 1 (ad.reverse ++ update eAux 0 (delimit (bitEncode x) ++ bitEncode a) 1)
    cases hR : undelimit rs with
    | none =>
      simp only [R_bad, hx, hR]
      obtain ⟨v', bs', hoth, h0', h2', ⟨hp1⟩⟩ := runParseDelNone ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 1) (nx := 2) (fa := 12) (bd := badBody ev ce) (dst := 2) (by decide) rfl
        _ rs (bitEncode a) z1 (by simp [z1]) hR
      refine ⟨evals_mono (evals_chain hp0 (evals_chain hp1 (hD v' bs'))) ?_⟩
      have hxlen : x.length = 2 * ad.length + 1 + rs.length := by rw [hx_eq]; simp [length_delimit]
      have h1 : bs' 1 = ad.reverse := by rw [hoth 1 (by decide) (by decide)]; simp [z1, eAux]
      have h3 : bs' 3 = [] := by rw [hoth 3 (by decide) (by decide)]; simp [z1, eAux]
      have h4 : bs' 4 = [] := by rw [hoth 4 (by decide) (by decide)]; simp [z1, eAux]
      have h5 : bs' 5 = [] := by rw [hoth 5 (by decide) (by decide)]; simp [z1, eAux]
      have h6 : bs' 6 = [] := by rw [hoth 6 (by decide) (by decide)]; simp [z1, eAux]
      simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
        h1, h3, h4, h5, h6, length_nil, length_reverse, bitEncode_list_len, z1, eAux,
        update_of_ne, hN, ne_eq, Fin.reduceEq, not_false_eq_true] at h0' h2' ⊢
      omega
    | some p2 =>
      rcases p2 with ⟨c, d⟩
      have hRe := undelimit_eq_some_iff hR
      have hxlen : x.length = 2 * ad.length + 2 * c.length + d.length + 2 := by
        rw [hx_eq, hRe]; simp [length_delimit]; omega
      let v1 : Hσ ce.tm ce.tm := hSetO (inr (inr (none, false))) (some false)
      let z2 := update (update z1 0 (delimit (bitEncode d) ++ bitEncode a)) 2 (c.reverse ++ z1 2)
      let bs3 := update (update z2 0 (bitEncode a)) 3 (d.reverse ++ z2 3)
      have hp1 := runParseDelSome ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 1) (nx := 2) (fa := 12) (bd := badBody ev ce) (dst := 2) (by decide) rfl v1 c d (bitEncode a) z1 (by simp [z1, hRe])
      have hp2 := runReadDelAll ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 2) (nx := 3) (bd := badBody ev ce) (dst := 3) (by decide) rfl (hSetO v1 (some false)) d (bitEncode a) z2 (by simp [z2])
      have hra := runReadRawAll ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 3) (nx := 4) (bd := badBody ev ce) (dst := 4) (by decide) rfl (hSetO (hSetO v1 (some false)) (some false)) a bs3 (by simp [bs3])
      have hP := evals_chain hp0 (evals_chain hp1 (evals_chain hp2 hra))
      set z4 := update (update (update (update (update (update z1 0 (delimit (bitEncode d) ++ bitEncode a)) 2 (c.reverse ++ z1 2)) 0 (bitEncode a)) 3 (d.reverse ++ update (update z1 0 (delimit (bitEncode d) ++ bitEncode a)) 2 (c.reverse ++ z1 2) 3)) 0 []) 4 (a.reverse ++ update (update (update (update z1 0 (delimit (bitEncode d) ++ bitEncode a)) 2 (c.reverse ++ z1 2)) 0 (bitEncode a)) 3 (d.reverse ++ update (update z1 0 (delimit (bitEncode d) ++ bitEncode a)) 2 (c.reverse ++ z1 2) 3) 4)
      have hbs4_0 : z4 0 = [] := by simp [z4]
      have hbs4_1 : z4 1 = ad.reverse := by simp [z4, z1, eAux]
      have hbs4_2 : z4 2 = c.reverse := by simp [z4, z1, eAux]
      have hbs4_3 : z4 3 = d.reverse := by simp [z4, z1, eAux]
      have hbs4_4 : z4 4 = a.reverse := by simp [z4, z1, eAux]
      have hbs4_5 : z4 5 = [] := by simp [z4, z1, eAux]
      have hbs4_6 : z4 6 = [] := by simp [z4, z1, eAux]
      have hcmp := hCmp none false a.reverse ad.reverse z4 hbs4_4 hbs4_1
      simp only [length_reverse, reverse_reverse, hbs4_5, append_nil] at hcmp
      have hf0 : hSetO (hSetO (hSetO (hSetO (inr (inr (none, false)) : Hσ ce.tm ce.tm) (some false)) (some false)) (some false)) none =
          inr (inr (none, false)) := rfl
      rw [hf0] at hP
      by_cases hcn : a.length = ad.length ∧ lexLt a ad = true
      · simp only [R_bad, hx, hR, hcn.1, hcn.2, decide_true, Bool.true_and]
        have hcn' : a.length = ad.length ∧ lexLtAux a.reverse ad.reverse false = true := hcn
        rw [if_pos hcn'] at hcmp
        obtain ⟨hcRun⟩ := hcmp
        let bsC := update (update (update z4 4 []) 1 []) 5 a
        let bsD := update (update (update bsC 5 []) 4 (a.reverse ++ bsC 4)) 1 (a.reverse ++ bsC 1)
        let bsP1 := update bsD 4 []
        let sAP1 := update (eA ce.tm) ce.tm.k₀ ((false :: bitEncode a).map ce.inputAlphabet.symm)
        have hdup := hDup (inr (inr (none, true))) a bsC (by simp [bsC])
        have hpa1 := runPushRawTo ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 6) (nx := 7) (bd := badBody ev ce) ce.inputAlphabet.symm (src := 4) none (by simp) rfl (hSetO (inr (inr (none, true))) none) (eA ce.tm) (eB ce.tm) bsD [] (by simp [eA])
        have hpa2 := runPushDelToA ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 7) (bd := badBody ev ce) ce.inputAlphabet.symm (src := 2) none (by simp) none false false rfl (hSetO (hSetO (inr (inr (none, true))) none) none) sAP1 (eB ce.tm) bsP1 [] (bitEncode a)
          (by simp [sAP1, delimit_bitEncode_nil])
        simp only [bsC, bsD, bsP1, sAP1, hbs4_2, update_of_ne, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, reverse_reverse, append_nil, update_idem, Bool.false_eq_true, ↓reduceIte] at hdup hpa1 hpa2
        have hiA : update (eA ce.tm) ce.tm.k₀ ((delimit (bitEncode c) ++ bitEncode a).map ce.inputAlphabet.symm) =
            (initList ce.tm ((bitEncode (c, a)).map ce.inputAlphabet.symm)).stk := by
          funext k; by_cases hk : k = ce.tm.k₀
          · subst hk; simp [initList, bitEncode_pair_def]
          · simp [initList, eA, hk]
        rw [hiA] at hpa2
        set zA := update (update (update (update (update (update (update z4 4 []) 1 []) 5 []) 4 a.reverse) 1 a.reverse) 4 []) 2 []
        have hsA := runHostA ce.tm ce.tm 0 8 11 (badBody ev ce) (ce.outputsFun (c, a)) (eB ce.tm) zA
        have hRA : M.step ⟨some (inr (inr 8)), inl ce.tm.initialState,
            mkHStk ce.tm ce.tm (haltList ce.tm ([ev (c, a)].map ce.outputAlphabet.symm)).stk (eB ce.tm) zA⟩ =
            some ⟨some (inr (inr 9)), inr (inr (some (ev (c, a)), false)),
              mkHStk ce.tm ce.tm (eA ce.tm) (eB ce.tm) (update zA 6 (ev (c, a) :: zA 6))⟩ := by
          simp only [FinTM2.step, TM2.step, stepAux, M, badM, mkHost, badBody, mkHStk, mkHStk_updA, mkHStk_updAux, hBit]
          have h1 : (haltList ce.tm [ce.outputAlphabet.symm (ev (c, a))]).stk ce.tm.k₁ = [ce.outputAlphabet.symm (ev (c, a))] := by simp [haltList]
          have h2 : update (haltList ce.tm [ce.outputAlphabet.symm (ev (c, a))]).stk ce.tm.k₁ [] = eA ce.tm := by
            funext k; by_cases hk : k = ce.tm.k₁
            · subst hk; simp [haltList, eA]
            · simp [haltList, eA, hk]
          simp [h1, h2, mkHStk, mkHStk_updA, mkHStk_updAux, hBit]; rfl
        have hpb1 := runPushRawToB ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 9) (nx := 10) (bd := badBody ev ce) ce.inputAlphabet.symm (src := 1) rfl (inr (inr (some (ev (c, a)), false))) (eA ce.tm) (eB ce.tm)
          (update zA 6 (ev (c, a) :: zA 6)) [] (by simp [eB])
        have hpb2 := runPushDelToB ce.tm ce.tm (mL := 0) (rA := 8) (rB := 11) (sf := 10) (bd := badBody ev ce) ce.inputAlphabet.symm (src := 3) rfl
          (hSetO (inr (inr (some (ev (c, a)), false))) none) (eA ce.tm)
          (update (eB ce.tm) ce.tm.k₀ ((false :: bitEncode a).map ce.inputAlphabet.symm))
          (update (update zA 6 (ev (c, a) :: zA 6)) 1 []) [] (bitEncode a)
          (by simp [delimit_bitEncode_nil])
        have hpb1_1 : (update zA 6 (ev (c, a) :: zA 6)) 1 = a.reverse := by simp [zA]
        have hpb2_3 : (update (update zA 6 (ev (c, a) :: zA 6)) 1 []) 3 = d.reverse := by simp [zA, hbs4_3]
        simp only [hpb1_1, hpb2_3, reverse_reverse, append_nil, update_idem] at hpb1 hpb2
        have hiB : update (eB ce.tm) ce.tm.k₀ ((delimit (bitEncode d) ++ bitEncode a).map ce.inputAlphabet.symm) =
            (initList ce.tm ((bitEncode (d, a)).map ce.inputAlphabet.symm)).stk := by
          funext k; by_cases hk : k = ce.tm.k₀
          · subst hk; simp [initList, bitEncode_pair_def]
          · simp [initList, eB, hk]
        rw [hiB] at hpb2
        set zB := update (update (update zA 6 (ev (c, a) :: zA 6)) 1 []) 3 []
        have hsB := runHostB ce.tm ce.tm 0 8 11 (badBody ev ce) (ce.outputsFun (d, a)) (eA ce.tm) zB
        have hRB : M.step ⟨some (inr (inr 11)), inr (inl ce.tm.initialState),
            mkHStk ce.tm ce.tm (eA ce.tm) (haltList ce.tm ([ev (d, a)].map ce.outputAlphabet.symm)).stk zB⟩ =
            some (haltList M [ev (c, a) != ev (d, a)]) := by
          rw [host_haltList]
          simp only [FinTM2.step, TM2.step, stepAux, M, badM, mkHost, badBody, mkHStk, mkHStk_updB, mkHStk_updAux, hSetO, hSetF, hBit, hFlag]
          have h1 : (haltList ce.tm [ce.outputAlphabet.symm (ev (d, a))]).stk ce.tm.k₁ = [ce.outputAlphabet.symm (ev (d, a))] := by simp [haltList]
          have h2 : update (haltList ce.tm [ce.outputAlphabet.symm (ev (d, a))]).stk ce.tm.k₁ [] = eB ce.tm := by
            funext k; by_cases hk : k = ce.tm.k₁
            · subst hk; simp [haltList, eB]
            · simp [haltList, eB, hk]
          have h6v : zB 6 = [ev (c, a)] := by simp [zB, zA, hbs4_6]
          have hfB : update (update zB 6 []) 0 ((ev (c, a) != ev (d, a)) :: zB 0) =
              update eAux 0 [ev (c, a) != ev (d, a)] := by
            funext k; fin_cases k <;> simp [zB, zA, hbs4_0, hbs4_5, eAux]
          simp [h1, h2, h6v, hfB, mkHStk, mkHStk_updB, mkHStk_updAux, hSetO, hSetF, hBit, hFlag]; rfl
        have hall := evals_chain hP (evals_chain hcRun (evals_chain hdup (evals_chain hpa1
          (evals_chain hpa2 (evals_chain hsA (evals_chain (evals_step hRA)
            (evals_chain hpb1 (evals_chain hpb2 (evals_chain hsB (evals_step hRB))))))))))
        have hcA : ce.time.eval (bitEncode (c, a)).length ≤ ce.time.eval (delimit (bitEncode x) ++ bitEncode a).length :=
          poly_eval_mono _ (by simp [bitEncode_pair_def, length_delimit, bitEncode_list_len, hN]; omega)
        have hcB : ce.time.eval (bitEncode (d, a)).length ≤ ce.time.eval (delimit (bitEncode x) ++ bitEncode a).length :=
          poly_eval_mono _ (by simp [bitEncode_pair_def, length_delimit, bitEncode_list_len, hN]; omega)
        refine ⟨evals_mono hall ?_⟩
        simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
          length_reverse, hN] at hcA hcB ⊢
        omega
      · have hRf : R_bad ev (x, a) = false := by
          simp only [R_bad, hx, hR, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_true]
          by_cases h1 : a.length = ad.length
          · left; right; cases h2 : lexLt a ad
            · rfl
            · exact (hcn ⟨h1, h2⟩).elim
          · left; left; exact h1
        rw [hRf]
        have hcn' : ¬ (a.length = ad.length ∧ lexLtAux a.reverse ad.reverse false = true) := hcn
        rw [if_neg hcn'] at hcmp
        obtain ⟨v', bs', hoth, h1', h4', h5', ⟨hcRun⟩⟩ := hcmp
        refine ⟨evals_mono (evals_chain hP (evals_chain hcRun (hD v' bs'))) ?_⟩
        have h0' : bs' 0 = [] := by rw [hoth 0 (by decide) (by decide) (by decide)]; exact hbs4_0
        have h2' : bs' 2 = c.reverse := by rw [hoth 2 (by decide) (by decide) (by decide)]; exact hbs4_2
        have h3' : bs' 3 = d.reverse := by rw [hoth 3 (by decide) (by decide) (by decide)]; exact hbs4_3
        have h6' : bs' 6 = [] := by rw [hoth 6 (by decide) (by decide) (by decide)]; exact hbs4_6
        simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
          h0', h2', h3', h6', hbs4_5, length_nil, length_reverse, hN] at h1' h4' h5' ⊢
        omega

end RBadTM

variable (fB : List Bool × List Bool → List Bool)

def R_merge (yd : List Bool × List Bool) : Bool :=
  match yd.1 with
  | [] => false
  | bit :: rs =>
    match undelimit rs with
    | none => false
    | some (ad, c) =>
      (fB (delimit ad ++ delimit c ++ yd.2, ad)).isEmpty && (ev (yd.2, ad) == bit)

section RMergeTM

variable (ce : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
  (bitEncode : Bool → List Bool) ev)
variable (cb : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
  (bitEncode : List Bool → List Bool) fB)
variable (hBS : ∀ x bud, fB (x, bud) = [] ∨
  ∃ w, w.length ≤ bud.length ∧ fB (x, bud) = true :: w)

def mergeBody : Fin 23 → TM2.Stmt (HΓ cb.tm ce.tm) (cb.tm.Λ ⊕ ce.tm.Λ ⊕ Fin 23) (Hσ cb.tm ce.tm)
  | ⟨0, _⟩ => readDelBit cb.tm ce.tm (push (auxK 1) hBit (goto (fun _ => inr (inr 1)))) (goto (fun _ => inr (inr 16)))
  | ⟨1, _⟩ => parseDelStmt cb.tm ce.tm 2 1 2 16
  | ⟨2, _⟩ => readDelAllStmt cb.tm ce.tm 3 2 3
  | ⟨3, _⟩ => readRawAllStmt cb.tm ce.tm 4 3 4
  | ⟨4, _⟩ => pop (auxK 2) hSetO (branch hSome
      (push (auxK 5) hBit (pushRawBit cb.tm ce.tm (inl cb.tm.k₀) hBit cb.inputAlphabet.symm (goto (fun _ => inr (inr 4)))))
      (push (inl cb.tm.k₀) (fun _ => cb.inputAlphabet.symm false) (goto (fun _ => inr (inr 5)))))
  | ⟨5, _⟩ => pop (auxK 4) hSetO (branch hSome
      (push (auxK 6) hBit (pushDelBit cb.tm ce.tm (inl cb.tm.k₀) hBit cb.inputAlphabet.symm (goto (fun _ => inr (inr 5)))))
      (pushDelBit cb.tm ce.tm (inl cb.tm.k₀) (fun _ => false) cb.inputAlphabet.symm (goto (fun _ => inr (inr 6)))))
  | ⟨6, _⟩ => pop (auxK 3) hSetO (branch hSome
      (pushDelBit cb.tm ce.tm (inl cb.tm.k₀) hBit cb.inputAlphabet.symm
        (pushDelBit cb.tm ce.tm (inl cb.tm.k₀) (fun _ => true) cb.inputAlphabet.symm (goto (fun _ => inr (inr 6)))))
      (pushDelBit cb.tm ce.tm (inl cb.tm.k₀) (fun _ => false) cb.inputAlphabet.symm (goto (fun _ => inr (inr 7)))))
  | ⟨7, _⟩ => moveRevStmt cb.tm ce.tm 5 2 7 8
  | ⟨8, _⟩ => pop (auxK 2) hSetO (branch hSome
      (push (auxK 5) hBit (pushDelBit cb.tm ce.tm (inl cb.tm.k₀) hBit cb.inputAlphabet.symm
        (pushDelBit cb.tm ce.tm (inl cb.tm.k₀) (fun _ => true) cb.inputAlphabet.symm (goto (fun _ => inr (inr 8))))))
      (load (fun _ => inl cb.tm.initialState) (goto (fun _ => inl cb.tm.main))))
  | ⟨9, _⟩ => pop (inl cb.tm.k₁) (fun _ o => inr (inr (o.map cb.outputAlphabet, false)))
      (branch hSome (goto (fun _ => inr (inr 15))) (goto (fun _ => inr (inr 10))))
  | ⟨10, _⟩ => moveRevStmt cb.tm ce.tm 5 2 10 11
  | ⟨11, _⟩ => moveRevStmt cb.tm ce.tm 6 4 11 12
  | ⟨12, _⟩ => pop (auxK 2) hSetO (branch hSome
      (pushRawBit cb.tm ce.tm (inr (inl ce.tm.k₀)) hBit ce.inputAlphabet.symm (goto (fun _ => inr (inr 12))))
      (push (inr (inl ce.tm.k₀)) (fun _ => ce.inputAlphabet.symm false) (goto (fun _ => inr (inr 13)))))
  | ⟨13, _⟩ => pop (auxK 4) hSetO (branch hSome
      (pushDelBit cb.tm ce.tm (inr (inl ce.tm.k₀)) hBit ce.inputAlphabet.symm (goto (fun _ => inr (inr 13))))
      (load (fun _ => inr (inl ce.tm.initialState)) (goto (fun _ => inr (inl ce.tm.main)))))
  | ⟨14, _⟩ => pop (inr (inl ce.tm.k₁)) (fun _ o => inr (inr (none, (o.map ce.outputAlphabet).getD false)))
      (pop (auxK 1) hSetO (push (auxK 0) (fun v => hFlag v == hBit v) (load (fun _ => hSetF false) halt)))
  | ⟨15, _⟩ => pop (inl cb.tm.k₁) (fun _ o => inr (inr (o.map cb.outputAlphabet, false)))
      (branch hSome (goto (fun _ => inr (inr 15))) (goto (fun _ => inr (inr 16))))
  | ⟨16, _⟩ => drainAuxStmt cb.tm ce.tm 0 16 17
  | ⟨17, _⟩ => drainAuxStmt cb.tm ce.tm 1 17 18
  | ⟨18, _⟩ => drainAuxStmt cb.tm ce.tm 2 18 19
  | ⟨19, _⟩ => drainAuxStmt cb.tm ce.tm 3 19 20
  | ⟨20, _⟩ => drainAuxStmt cb.tm ce.tm 4 20 21
  | ⟨21, _⟩ => drainAuxStmt cb.tm ce.tm 5 21 22
  | ⟨22, _⟩ => pop (auxK 6) hSetO (branch hSome (goto (fun _ => inr (inr 22)))
      (push (auxK 0) (fun _ => false) (load (fun _ => hSetF false) halt)))
  | ⟨_ + 23, h⟩ => absurd h (by omega)

abbrev mergeM : FinTM2 := mkHost cb.tm ce.tm 0 9 14 (mergeBody ev fB ce cb)

include ce cb hBS in
lemma isPolyTime_R_merge : IsPolyTime (R_merge ev fB) := by
  let M := mergeM ev fB ce cb
  let T : Polynomial ℕ :=
    cb.time.comp (2 * X + 20) + ce.time.comp (2 * X + 20) + 12 * X + 60
  refine isPolyTime_of_nonempty M (Equiv.refl Bool) (Equiv.refl Bool) T (fun ⟨y, d⟩ => ?_)
  have hD : ∀ v bs, EvalsToInTime M.step
      ⟨some (inr (inr 16)), v, mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) bs⟩
      (some (haltList M [false]))
      ((bs 0).length + (bs 1).length + (bs 2).length + (bs 3).length + (bs 4).length + (bs 5).length + (bs 6).length + 7) :=
    fun v bs => runDrainHalt cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (bd := mergeBody ev fB ce cb) (fun i : Fin 7 => (⟨16 + i.val, by omega⟩ : Fin 23)) [false]
      (fun i => by fin_cases i <;> rfl) rfl (Or.inr ⟨false, rfl⟩) v bs
  have hDA : ∀ v sA bs, (∀ k, k ≠ cb.tm.k₁ → sA k = []) →
      EvalsToInTime M.step ⟨some (inr (inr 15)), v, mkHStk cb.tm ce.tm sA (eB ce.tm) bs⟩
        (some ⟨some (inr (inr 16)), inr (inr (none, false)), mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) bs⟩)
        ((sA cb.tm.k₁).length + 1) := by
    intro v sA bs hoth
    have hrc : ∀ n v sA, (sA cb.tm.k₁).length = n → (∀ k, k ≠ cb.tm.k₁ → sA k = []) →
        EvalsToInTime M.step ⟨some (inr (inr 15)), v, mkHStk cb.tm ce.tm sA (eB ce.tm) bs⟩
          (some ⟨some (inr (inr 16)), inr (inr (none, false)), mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) bs⟩) (n + 1) := by
      intro n; induction n with
      | zero =>
        intro v sA hL ho
        have h0 : sA cb.tm.k₁ = [] := eq_nil_of_length_eq_zero hL
        have hq : update sA cb.tm.k₁ [] = eA cb.tm := by
          funext k; by_cases hk : k = cb.tm.k₁
          · subst hk; simp [eA]
          · simp [eA, hk, ho k hk]
        exact evals_step (by simp [FinTM2.step, TM2.step, M, mergeM, mkHost, mergeBody, mkHStk, mkHStk_updA, h0, hq, hSome]; rfl)
      | succ n ih =>
        intro v sA hL ho
        cases hk1 : sA cb.tm.k₁ with
        | nil => simp [hk1] at hL
        | cons u us =>
          have hs : M.step ⟨some (inr (inr 15)), v, mkHStk cb.tm ce.tm sA (eB ce.tm) bs⟩ =
              some ⟨some (inr (inr 15)), inr (inr (some (cb.outputAlphabet u), false)),
                mkHStk cb.tm ce.tm (update sA cb.tm.k₁ us) (eB ce.tm) bs⟩ := by
            simp [FinTM2.step, TM2.step, M, mergeM, mkHost, mergeBody, mkHStk, mkHStk_updA, hk1, hSome]; rfl
          exact evals_mono (evals_chain (evals_step hs)
            (ih _ _ (by simp [hk1] at hL ⊢; omega) (fun k hk => by simp [hk, ho k hk]))) (by omega)
    exact hrc (sA cb.tm.k₁).length v sA rfl hoth
  unfold TM2OutputsInTime
  rw [map_refl_symm, map_refl_symm, host_initList]; simp only [bitEncode_pair_def, bitEncode_bool_def]
  have hN : (delimit (bitEncode y) ++ bitEncode d).length = 6 * y.length + 3 * d.length + 1 := by
    simp [length_delimit, bitEncode_list_len]; omega
  cases y with
  | nil =>
    simp only [R_merge]
    have hs : M.step ⟨some (inr (inr 0)), inr (inr (none, false)),
        mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) (update eAux 0 (delimit (bitEncode ([] : List Bool)) ++ bitEncode d))⟩ =
        some ⟨some (inr (inr 16)), hSetO (inr (inr (none, false))) (some false),
        mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) (update eAux 0 (bitEncode d))⟩ := by
      simp [FinTM2.step, TM2.step, M, mergeM, mkHost, mergeBody, readDelBit, mkHStk, mkHStk_updAux,
        delimit_bitEncode_nil, hSetO, hFlag, hBit, update_idem]; rfl
    refine ⟨evals_mono (evals_chain (evals_step hs) (hD _ _)) ?_⟩
    simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
      update_self, update_of_ne, eAux, length_nil, bitEncode_list_len, hN,
      ne_eq, Fin.reduceEq, not_false_eq_true]
    omega
  | cons bit rs =>
    let z0 := update (update eAux 0 (delimit (bitEncode rs) ++ bitEncode d)) 1 [bit]
    have hs0 : M.step ⟨some (inr (inr 0)), inr (inr (none, false)),
        mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) (update eAux 0 (delimit (bitEncode (bit :: rs)) ++ bitEncode d))⟩ =
        some ⟨some (inr (inr 1)), hSetO (inr (inr (none, false))) (some bit),
        mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) z0⟩ := by
      simp [FinTM2.step, TM2.step, M, mergeM, mkHost, mergeBody, readDelBit, mkHStk, mkHStk_updAux,
        delimit_bitEncode_cons, hSetO, hFlag, hBit, z0, eAux, update_idem]; rfl
    cases hR : undelimit rs with
    | none =>
      simp only [R_merge, hR]
      obtain ⟨v', bs', hoth, h0', h2', ⟨hp1⟩⟩ :=
        runParseDelNone cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 1) (nx := 2) (fa := 16)
          (bd := mergeBody ev fB ce cb) (dst := 2) (by decide) rfl
          (hSetO (inr (inr (none, false))) (some bit)) rs (bitEncode d) z0 (by simp [z0]) hR
      refine ⟨evals_mono (evals_chain (evals_step hs0) (evals_chain hp1 (hD v' bs'))) ?_⟩
      have h1 : bs' 1 = [bit] := by rw [hoth 1 (by decide) (by decide)]; simp [z0]
      have h3 : bs' 3 = [] := by rw [hoth 3 (by decide) (by decide)]; simp [z0, eAux]
      have h4 : bs' 4 = [] := by rw [hoth 4 (by decide) (by decide)]; simp [z0, eAux]
      have h5 : bs' 5 = [] := by rw [hoth 5 (by decide) (by decide)]; simp [z0, eAux]
      have h6 : bs' 6 = [] := by rw [hoth 6 (by decide) (by decide)]; simp [z0, eAux]
      simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
        h1, h3, h4, h5, h6, length_nil, length_singleton, length_cons, bitEncode_list_len,
        z0, eAux, update_of_ne, hN, ne_eq, Fin.reduceEq, not_false_eq_true] at h0' h2' ⊢
      omega
    | some pair =>
      rcases pair with ⟨ad, c⟩
      have hRe := undelimit_eq_some_iff hR
      have hylen : (bit :: rs).length = 2 * ad.length + c.length + 2 := by
        rw [hRe]; simp [length_delimit]; omega
      let v1 : Hσ cb.tm ce.tm := hSetO (inr (inr (none, false))) (some bit)
      let z1 := update (update z0 0 (delimit (bitEncode c) ++ bitEncode d)) 2 (ad.reverse ++ z0 2)
      let z2 := update (update z1 0 (bitEncode d)) 3 (c.reverse ++ z1 3)
      have hp1 := runParseDelSome cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 1) (nx := 2) (fa := 16) (bd := mergeBody ev fB ce cb) (dst := 2) (by decide) rfl v1 ad c (bitEncode d) z0 (by simp [z0, hRe])
      have hp2 := runReadDelAll cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 2) (nx := 3) (bd := mergeBody ev fB ce cb) (dst := 3) (by decide) rfl (hSetO v1 (some false)) c (bitEncode d) z1 (by simp [z1])
      have hrd := runReadRawAll cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 3) (nx := 4) (bd := mergeBody ev fB ce cb) (dst := 4) (by decide) rfl (hSetO (hSetO v1 (some false)) (some false)) d z2 (by simp [z2])
      let bP := update (update z2 0 []) 4 (d.reverse ++ z2 4)
      let v4 : Hσ cb.tm ce.tm := hSetO (hSetO (hSetO v1 (some false)) (some false)) none
      have hv4 : hSetO v4 none = v4 := by simp [v4, hSetO, hFlag]
      have hV4 : bP 0 = [] ∧ bP 1 = [bit] ∧ bP 2 = ad.reverse ∧ bP 3 = c.reverse ∧
          bP 4 = d.reverse ∧ bP 5 = [] ∧ bP 6 = [] := by
        refine ⟨by simp [bP], by simp [bP, z2, z1, z0], by simp [bP, z2, z1, z0, eAux],
          by simp [bP, z2, z1, z0, eAux], by simp [bP, z2, z1, z0, eAux], by simp [bP, z2, z1, z0, eAux], by simp [bP, z2, z1, z0, eAux]⟩
      let sA4 := update (eA cb.tm) cb.tm.k₀ ((false :: bitEncode ad).map cb.inputAlphabet.symm)
      let z4 := update (update bP 2 []) 5 ad
      have hs4 := runPushRawTo cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 4) (nx := 5) (bd := mergeBody ev fB ce cb) cb.inputAlphabet.symm (src := 2) (some 5) (by simp) rfl v4 (eA cb.tm) (eB ce.tm) bP [] (by simp [eA])
      let sA5 := update sA4 cb.tm.k₀ ((delimit (bitEncode (false :: d)) ++ bitEncode ad).map cb.inputAlphabet.symm)
      let bs5 := update (update z4 4 []) 6 d
      have hs5 := runPushDelToA cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 5) (bd := mergeBody ev fB ce cb) cb.inputAlphabet.symm (src := 4) (some 6) (by simp) (some 6) true false rfl v4 sA4 (eB ce.tm) z4 [] (bitEncode ad)
        (by simp [sA4, delimit_bitEncode_nil])
      let sA6 := update sA5 cb.tm.k₀ ((delimit (bitEncode (false :: (c.flatMap (fun b => [true, b]) ++ false :: d))) ++ bitEncode ad).map cb.inputAlphabet.symm)
      let z6 := update bs5 3 []
      have hs6 := runPushDelToA cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 6) (bd := mergeBody ev fB ce cb) cb.inputAlphabet.symm (src := 3) none (by simp) (some 7) true true rfl v4 sA5 (eB ce.tm) bs5 (false :: d) (bitEncode ad)
        (by simp [sA5])
      let bs7 := update (update z6 5 []) 2 ad.reverse
      have hs7 := runMoveRev cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 7) (nx := 8) (bd := mergeBody ev fB ce cb) (src := 5) (dst := 2) (by decide) rfl v4 sA6 (eB ce.tm) z6
      have hs8 := runPushDelToA cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 8) (bd := mergeBody ev fB ce cb) cb.inputAlphabet.symm (src := 2) (some 5) (by simp) none false true rfl v4 sA6 (eB ce.tm) bs7
        (false :: (c.flatMap (fun b => [true, b]) ++ false :: d)) (bitEncode ad) (by simp [sA6])
      simp only [hv4, hV4.2.2.1, hV4.2.2.2.1, hV4.2.2.2.2.1, hV4.2.2.2.2.2.1,
        hV4.2.2.2.2.2.2, reverse_reverse, append_nil, update_self,
        update_of_ne, update_idem, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.reduceEq, not_false_eq_true,
        sA4, sA5, sA6, z4, bs5, z6, bs7] at hs4 hs5 hs6 hs7 hs8
      have haq : ad.flatMap (fun b => [true, b]) ++ false :: (c.flatMap (fun b => [true, b]) ++ false :: d) =
          delimit ad ++ delimit c ++ d := by simp [delimit_eq_flatMap, append_assoc]
      rw [haq] at hs8
      have hiA : update (eA cb.tm) cb.tm.k₀
          ((delimit (bitEncode (delimit ad ++ delimit c ++ d)) ++ bitEncode ad).map cb.inputAlphabet.symm) =
          (initList cb.tm ((bitEncode (delimit ad ++ delimit c ++ d, ad)).map cb.inputAlphabet.symm)).stk := by
        funext k; by_cases hk : k = cb.tm.k₀
        · subst hk; simp [initList, eA, bitEncode_pair_def]
        · simp [initList, eA, hk]
      rw [hiA] at hs8
      have hsA := runHostA cb.tm ce.tm 0 9 14 (mergeBody ev fB ce cb)
        (cb.outputsFun (delimit ad ++ delimit c ++ d, ad)) (eB ce.tm)
        (update (update (update (update (update (update (update (update bP 2 []) 5 ad) 4 []) 6 d) 3 []) 5 []) 2 []) 5 ad)
      have hP := evals_chain (evals_step hs0) (evals_chain hp1 (evals_chain hp2 (evals_chain hrd
        (evals_chain hs4 (evals_chain hs5 (evals_chain hs6 (evals_chain hs7 (evals_chain hs8 hsA))))))))
      have hBM : cb.time.eval (bitEncode (delimit ad ++ delimit c ++ d, ad)).length ≤
          (cb.time.comp (2 * X + 20)).eval (delimit (bitEncode (bit :: rs)) ++ bitEncode d).length := by
        rw [Polynomial.eval_comp]; apply poly_eval_mono
        simp only [eval_add, eval_mul, eval_X, eval_ofNat,
          bitEncode_pair_def, length_append, length_delimit, bitEncode_list_len, hN]; omega
      have hEM : ce.time.eval (bitEncode (d, ad)).length ≤
          (ce.time.comp (2 * X + 20)).eval (delimit (bitEncode (bit :: rs)) ++ bitEncode d).length := by
        rw [Polynomial.eval_comp]; apply poly_eval_mono
        simp only [eval_add, eval_mul, eval_X, eval_ofNat,
          bitEncode_pair_def, length_append, length_delimit, bitEncode_list_len, hN]; omega
      have hA1 : update (update (update (update (update (update (update (update bP 2 []) 5 ad) 4 []) 6 d) 3 []) 5 []) 2 []) 5 ad =
          update (update (update eAux 1 [bit]) 5 ad) 6 d := by
        funext k; fin_cases k <;> simp [hV4.1, hV4.2.1, eAux]
      rw [hA1] at hP
      let bM := update (update (update eAux 1 [bit]) 5 ad) 6 d
      rcases hBS (delimit ad ++ delimit c ++ d) ad with hnil | ⟨w, hwlen, hcons⟩
      · simp only [R_merge, hR, hnil, List.isEmpty_nil, Bool.true_and]
        rw [hnil] at hP
        have hRA : M.step ⟨some (inr (inr 9)), inl cb.tm.initialState,
            mkHStk cb.tm ce.tm (haltList cb.tm ((bitEncode ([] : List Bool)).map cb.outputAlphabet.symm)).stk (eB ce.tm) bM⟩ =
            some ⟨some (inr (inr 10)), inr (inr (none, false)),
              mkHStk cb.tm ce.tm (eA cb.tm) (eB ce.tm) bM⟩ := by
          simp only [FinTM2.step, TM2.step, stepAux, M, mergeM, mkHost, mergeBody, mkHStk, mkHStk_updA, hSome, bitEncode_list_nil]
          have h1 : (haltList cb.tm ([] : List (cb.tm.Γ cb.tm.k₁))).stk cb.tm.k₁ = [] := by simp [haltList]
          have h2 : update (haltList cb.tm ([] : List (cb.tm.Γ cb.tm.k₁))).stk cb.tm.k₁ [] = eA cb.tm := by
            funext k; by_cases hk : k = cb.tm.k₁
            · subst hk; simp [haltList, eA]
            · simp [haltList, eA, hk]
          simp [h1, h2, mkHStk, mkHStk_updA, hSome]; rfl
        let v10 : M.σ := inr (inr (none, false))
        let bs10 := update (update bM 5 []) 2 ad.reverse
        let bs11 := update (update bs10 6 []) 4 d.reverse
        have hr10 := runMoveRev cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 10) (nx := 11) (bd := mergeBody ev fB ce cb) (src := 5) (dst := 2) (by decide) rfl v10 (eA cb.tm) (eB ce.tm) bM
        have hr11 := runMoveRev cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 11) (nx := 12) (bd := mergeBody ev fB ce cb) (src := 6) (dst := 4) (by decide) rfl (hSetO v10 none) (eA cb.tm) (eB ce.tm) bs10
        have hpb1 := runPushRawToB cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 12) (nx := 13) (bd := mergeBody ev fB ce cb) ce.inputAlphabet.symm (src := 2) rfl (hSetO (hSetO v10 none) none) (eA cb.tm) (eB ce.tm) bs11 [] (by simp [eB])
        have hpb2 := runPushDelToB cb.tm ce.tm (mL := 0) (rA := 9) (rB := 14) (sf := 13) (bd := mergeBody ev fB ce cb) ce.inputAlphabet.symm (src := 4) rfl (hSetO (hSetO (hSetO v10 none) none) none) (eA cb.tm)
          (update (eB ce.tm) ce.tm.k₀ ((false :: bitEncode ad).map ce.inputAlphabet.symm)) (update bs11 2 []) [] (bitEncode ad) (by simp [delimit_bitEncode_nil])
        simp only [v10, bs11, bs10, bM, update_self, update_of_ne, update_idem, eAux,
          reverse_reverse, append_nil, ne_eq, Fin.reduceEq, not_false_eq_true] at hr10 hr11 hpb1 hpb2
        have hiB : update (eB ce.tm) ce.tm.k₀ ((delimit (bitEncode d) ++ bitEncode ad).map ce.inputAlphabet.symm) =
            (initList ce.tm ((bitEncode (d, ad)).map ce.inputAlphabet.symm)).stk := by
          funext k; by_cases hk : k = ce.tm.k₀
          · subst hk; simp [initList, bitEncode_pair_def]
          · simp [initList, eB, hk]
        rw [hiB] at hpb2
        have hsB := runHostB cb.tm ce.tm 0 9 14 (mergeBody ev fB ce cb) (ce.outputsFun (d, ad)) (eA cb.tm)
          (update (update (update (update (update (update (update (update (update eAux 1 [bit]) 5 ad) 6 d) 5 []) 2 ad.reverse) 6 []) 4 d.reverse) 2 []) 4 [])
        have hRB : M.step ⟨some (inr (inr 14)), inr (inl ce.tm.initialState),
            mkHStk cb.tm ce.tm (eA cb.tm) (haltList ce.tm ([ev (d, ad)].map ce.outputAlphabet.symm)).stk
              (update (update (update (update (update (update (update (update (update eAux 1 [bit]) 5 ad) 6 d) 5 []) 2 ad.reverse) 6 []) 4 d.reverse) 2 []) 4 [])⟩ =
            some (haltList M [ev (d, ad) == bit]) := by
          rw [host_haltList]
          simp only [FinTM2.step, TM2.step, stepAux, M, mergeM, mkHost, mergeBody, mkHStk, mkHStk_updB, mkHStk_updAux, hSetO, hSetF, hBit, hFlag]
          have h1 : (haltList ce.tm [ce.outputAlphabet.symm (ev (d, ad))]).stk ce.tm.k₁ = [ce.outputAlphabet.symm (ev (d, ad))] := by simp [haltList]
          have h2 : update (haltList ce.tm [ce.outputAlphabet.symm (ev (d, ad))]).stk ce.tm.k₁ [] = eB ce.tm := by
            funext k; by_cases hk : k = ce.tm.k₁
            · subst hk; simp [haltList, eB]
            · simp [haltList, eB, hk]
          simp [h1, h2, mkHStk, mkHStk_updB, mkHStk_updAux, hSetO, hSetF, hBit, hFlag]
          congr 3; funext k; fin_cases k <;> simp [eAux]
        refine ⟨evals_mono (evals_chain hP (evals_chain (evals_step hRA) (evals_chain hr10
          (evals_chain hr11 (evals_chain hpb1 (evals_chain hpb2 (evals_chain hsB (evals_step hRB)))))))) ?_⟩
        simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
          length_reverse, hN] at hBM hEM ⊢
        omega
      · simp only [R_merge, hR, hcons, isEmpty_cons, Bool.false_and]
        rw [hcons] at hP
        let sA' := update (haltList cb.tm ((bitEncode (true :: w)).map cb.outputAlphabet.symm)).stk
          cb.tm.k₁ ((true :: false :: bitEncode w).map cb.outputAlphabet.symm)
        have hRA : M.step ⟨some (inr (inr 9)), inl cb.tm.initialState,
            mkHStk cb.tm ce.tm (haltList cb.tm ((bitEncode (true :: w)).map cb.outputAlphabet.symm)).stk (eB ce.tm) bM⟩ =
            some ⟨some (inr (inr 15)), inr (inr (some true, false)),
              mkHStk cb.tm ce.tm sA' (eB ce.tm) bM⟩ := by
          simp only [FinTM2.step, TM2.step, stepAux, M, mergeM, mkHost, mergeBody, mkHStk, mkHStk_updA, hSome, bitEncode_list_cons]
          have h1 : (haltList cb.tm (cb.outputAlphabet.symm true :: cb.outputAlphabet.symm true :: cb.outputAlphabet.symm false :: (bitEncode w).map cb.outputAlphabet.symm)).stk cb.tm.k₁ =
              cb.outputAlphabet.symm true :: cb.outputAlphabet.symm true :: cb.outputAlphabet.symm false :: (bitEncode w).map cb.outputAlphabet.symm := by simp [haltList]
          simp [h1, sA', bitEncode_list_cons, mkHStk, mkHStk_updA, hSome]; rfl
        have hdrA := hDA (inr (inr (some true, false))) sA' bM (fun k hk => by simp [sA', haltList, hk])
        have hdr := hD (hSetO (inr (inr (some true, false))) none) bM
        refine ⟨evals_mono (evals_chain hP (evals_chain (evals_step hRA) (evals_chain hdrA hdr))) ?_⟩
        have hsl : (sA' cb.tm.k₁).length = 3 * w.length + 2 := by simp [sA', bitEncode_list_len]
        simp only [T, eval_add, eval_mul, eval_X, eval_ofNat,
          bM, update_self, update_of_ne, eAux, length_nil, length_singleton,
          length_reverse, hsl, hN, ne_eq, Fin.reduceEq, not_false_eq_true] at hBM ⊢
        omega

end RMergeTM

variable (fC : List Bool × List Bool → List Bool)

def stepFn (sb : List Bool × Bool) : List Bool :=
  match sb.1 with
  | [] => []
  | _ :: rs =>
    match undelimit rs with
    | none => []
    | some (ad, c) =>
      match fC (sb.2 :: rs, replicate ((ad.length + 1) ^ 4) false) with
      | [] => []
      | _ :: d => true :: delimit (incAddr ad) ++ d

section StepTM

variable (cc : TM2ComputableInPolyTime (bitEncode : List Bool × List Bool → List Bool)
  (bitEncode : List Bool → List Bool) fC)
variable (hCS : ∀ x bud, fC (x, bud) = [] ∨
  ∃ w, w.length ≤ bud.length ∧ fC (x, bud) = true :: w)

abbrev StepL := (Fin 4 × Fin 4) ⊕ Fin 22

def stepBody : StepL → TM2.Stmt (HΓ cc.tm (idComputer Bool)) (cc.tm.Λ ⊕ (idComputer Bool).Λ ⊕ StepL) (Hσ cc.tm (idComputer Bool))
  | inl (i, ⟨0, _⟩) => pop (auxK 4) hSetO (branch hSome
      (push (auxK 5) (fun _ => false) (goto (fun _ => inr (inr (inl (i, 1))))))
      (goto (fun _ => inr (inr (inl (i, 3))))))
  | inl (i, ⟨1, _⟩) => pop (auxK 2) hSetO (branch hSome
      (push (auxK 6) hBit (push (auxK 5) (fun _ => false) (goto (fun _ => inr (inr (inl (i, 1)))))))
      (goto (fun _ => inr (inr (inl (i, 2))))))
  | inl (i, ⟨2, _⟩) => moveRevStmt cc.tm (idComputer Bool) 6 2 (inl (i, 2)) (inl (i, 0))
  | inl (i, ⟨3, _⟩) => pop (auxK 5) hSetO (branch hSome
      (push (auxK 4) (fun _ => false) (goto (fun _ => inr (inr (inl (i, 3))))))
      (goto (fun _ => if h : i.val > 0 then inr (inr (inl (⟨i.val - 1, by omega⟩, 0))) else inr (inr (inr 4)))))
  | inr ⟨0, _⟩ => readDelBit cc.tm (idComputer Bool) (goto (fun _ => inr (inr (inr 1)))) (goto (fun _ => inr (inr (inr 15))))
  | inr ⟨1, _⟩ => parseDelStmt cc.tm (idComputer Bool) 2 (inr 1) (inr 2) (inr 15)
  | inr ⟨2, _⟩ => readDelAllStmt cc.tm (idComputer Bool) 3 (inr 2) (inr 3)
  | inr ⟨3, _⟩ => pop (auxK 0) hSetO (push (auxK 1) hBit (push (auxK 4) (fun _ => false)
      (goto (fun _ => inr (inr (inl (⟨3, by omega⟩, 0)))))))
  | inr ⟨4, _⟩ => pop (auxK 4) hSetO (branch hSome
      (pushRawBit cc.tm (idComputer Bool) (inl cc.tm.k₀) (fun _ => false) cc.inputAlphabet.symm (goto (fun _ => inr (inr (inr 4)))))
      (push (inl cc.tm.k₀) (fun _ => cc.inputAlphabet.symm false) (goto (fun _ => inr (inr (inr 5))))))
  | inr ⟨5, _⟩ => pop (auxK 3) hSetO (branch hSome
      (pushDelBit cc.tm (idComputer Bool) (inl cc.tm.k₀) hBit cc.inputAlphabet.symm (goto (fun _ => inr (inr (inr 5)))))
      (pushDelBit cc.tm (idComputer Bool) (inl cc.tm.k₀) (fun _ => false) cc.inputAlphabet.symm (goto (fun _ => inr (inr (inr 6))))))
  | inr ⟨6, _⟩ => pop (auxK 2) hSetO (branch hSome
      (push (auxK 5) hBit (pushDelBit cc.tm (idComputer Bool) (inl cc.tm.k₀) hBit cc.inputAlphabet.symm
        (pushDelBit cc.tm (idComputer Bool) (inl cc.tm.k₀) (fun _ => true) cc.inputAlphabet.symm (goto (fun _ => inr (inr (inr 6)))))))
      (goto (fun _ => inr (inr (inr 7)))))
  | inr ⟨7, _⟩ => pop (auxK 1) hSetO (pushDelBit cc.tm (idComputer Bool) (inl cc.tm.k₀) hBit cc.inputAlphabet.symm
      (load (fun _ => inl cc.tm.initialState) (goto (fun _ => inl cc.tm.main))))
  | inr ⟨8, _⟩ => pop (inl cc.tm.k₁) (fun _ o => inr (inr (o.map cc.outputAlphabet, false)))
      (branch hSome (pop (inl cc.tm.k₁) (fun v _ => v) (pop (inl cc.tm.k₁) (fun v _ => v)
        (goto (fun _ => inr (inr (inr 9)))))) (goto (fun _ => inr (inr (inr 15)))))
  | inr ⟨9, _⟩ => pop (inl cc.tm.k₁) (fun _ o => inr (inr (o.map cc.outputAlphabet, false)))
      (branch hSome (pop (inl cc.tm.k₁) (fun _ o => inr (inr (o.map cc.outputAlphabet, false)))
        (pop (inl cc.tm.k₁) (fun v _ => v) (push (auxK 4) hBit (goto (fun _ => inr (inr (inr 9)))))))
      (goto (fun _ => inr (inr (inr 10)))))
  | inr ⟨10, _⟩ => pop (auxK 5) hSetO (branch hSome (push (auxK 2) hBit (goto (fun _ => inr (inr (inr 10)))))
      (load (fun _ => hSetF true) (goto (fun _ => inr (inr (inr 11))))))
  | inr ⟨11, _⟩ => pop (auxK 2) hSetO (branch hSome
      (branch hFlag
        (branch hBit (push (auxK 5) (fun _ => false) (goto (fun _ => inr (inr (inr 11)))))
          (push (auxK 5) (fun _ => true) (load (fun _ => hSetF false) (goto (fun _ => inr (inr (inr 11)))))))
        (push (auxK 5) hBit (goto (fun _ => inr (inr (inr 11))))))
      (goto (fun _ => inr (inr (inr 12)))))
  | inr ⟨12, _⟩ => moveRevStmt cc.tm (idComputer Bool) 5 2 (inr 12) (inr 13)
  | inr ⟨13, _⟩ => pop (auxK 4) hSetO (branch hSome
      (pushRawBit cc.tm (idComputer Bool) (auxK 0) hBit id (goto (fun _ => inr (inr (inr 13)))))
      (pushRawBit cc.tm (idComputer Bool) (auxK 0) (fun _ => false) id (goto (fun _ => inr (inr (inr 14))))))
  | inr ⟨14, _⟩ => pop (auxK 2) hSetO (branch hSome
      (pushRawBit cc.tm (idComputer Bool) (auxK 0) hBit id
        (pushRawBit cc.tm (idComputer Bool) (auxK 0) (fun _ => true) id (goto (fun _ => inr (inr (inr 14))))))
      (pushRawBit cc.tm (idComputer Bool) (auxK 0) (fun _ => true) id (load (fun _ => hSetF false) halt)))
  | inr ⟨15, _⟩ => drainAuxStmt cc.tm (idComputer Bool) 0 (inr 15) (inr 16)
  | inr ⟨16, _⟩ => drainAuxStmt cc.tm (idComputer Bool) 1 (inr 16) (inr 17)
  | inr ⟨17, _⟩ => drainAuxStmt cc.tm (idComputer Bool) 2 (inr 17) (inr 18)
  | inr ⟨18, _⟩ => drainAuxStmt cc.tm (idComputer Bool) 3 (inr 18) (inr 19)
  | inr ⟨19, _⟩ => drainAuxStmt cc.tm (idComputer Bool) 4 (inr 19) (inr 20)
  | inr ⟨20, _⟩ => drainAuxStmt cc.tm (idComputer Bool) 5 (inr 20) (inr 21)
  | inl (_, ⟨_ + 4, h⟩) => absurd h (by omega)
  | inr ⟨21, _⟩ => pop (auxK 6) hSetO (branch hSome (goto (fun _ => inr (inr (inr 21))))
      (load (fun _ => hSetF false) halt))
  | inr ⟨_ + 22, h⟩ => absurd h (by omega)

abbrev stepM : FinTM2 :=
  mkHost cc.tm (idComputer Bool) (inr 0) (inr 8) (inr 15) (stepBody fC cc)

set_option maxHeartbeats 800000 in
include cc hCS in
lemma isPolyTime_stepFn : IsPolyTime (stepFn fC) := by
  let M := stepM fC cc
  let Q : Polynomial ℕ := 6 * X + 3 * (X + 1) ^ 4 + 20
  let T : Polynomial ℕ := cc.time.comp Q + 30 * (X + 1) ^ 5 + 80
  refine isPolyTime_of_nonempty M (Equiv.refl Bool) (Equiv.refl Bool) T (fun ⟨s, bit⟩ => ?_)
  let iM := idComputer Bool
  have hD : ∀ v bs, EvalsToInTime M.step
      ⟨some (inr (inr (inr 15))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
      (some (haltList M []))
      ((bs 0).length + (bs 1).length + (bs 2).length + (bs 3).length + (bs 4).length + (bs 5).length + (bs 6).length + 7) :=
    fun v bs => runDrainHalt cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15) (bd := stepBody fC cc) (fun i : Fin 7 => (inr ⟨15 + i.val, by omega⟩ : StepL)) []
      (fun i => by fin_cases i <;> rfl) rfl (Or.inl rfl) v bs
  have hMul1 : ∀ (i : Fin 4) v aL (bs : Fin 7 → List Bool), bs 2 = aL →
      EvalsToInTime M.step ⟨some (inr (inr (inl (i, 1)))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
        (some ⟨some (inr (inr (inl (i, 2)))), hSetO v none,
          mkHStk cc.tm iM (eA cc.tm) (eB iM)
            (update (update (update bs 2 []) 5 (replicate aL.length false ++ bs 5)) 6 (aL.reverse ++ bs 6))⟩)
        (aL.length + 1) := by
    intro i v aL; induction aL generalizing v with
    | nil =>
      intro bs h2
      have hu : update (update (update bs 2 []) 5 ([] ++ bs 5)) 6 ([] ++ bs 6) = update bs 2 [] := by
        funext k; fin_cases k <;> simp
      rw [length_nil, replicate_zero, reverse_nil, hu]
      exact evals_step (by simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h2, hSetO, hFlag, hSome]; rfl)
    | cons b us ih =>
      intro bs h2
      let z1 := update (update (update bs 2 us) 6 (b :: bs 6)) 5 (false :: bs 5)
      have hs : M.step ⟨some (inr (inr (inl (i, 1)))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
          some ⟨some (inr (inr (inl (i, 1)))), hSetO v (some b), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h2, hSetO, hFlag, hSome, hBit, z1]; rfl
      have hr := ih (hSetO v (some b)) z1 (by simp [z1])
      have hrep : replicate us.length false ++ false :: bs 5 = replicate (us.length + 1) false ++ bs 5 := by
        rw [replicate_succ', append_assoc]; rfl
      have hu : update (update (update z1 2 []) 5 (replicate us.length false ++ z1 5)) 6 (us.reverse ++ z1 6) =
          update (update (update bs 2 []) 5 (replicate (b :: us).length false ++ bs 5)) 6 ((b :: us).reverse ++ bs 6) := by
        funext k; fin_cases k <;> simp [z1, hrep, reverse_cons, append_assoc]
      exact evals_cast (evals_chain (evals_step hs) hr) (by rw [hu]; simp [hSetO, hFlag]) (by simp; omega)
  have hMul0 : ∀ (i : Fin 4) v bud (bs : Fin 7 → List Bool), bs 4 = bud → bs 6 = [] →
      EvalsToInTime M.step ⟨some (inr (inr (inl (i, 0)))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
        (some ⟨some (inr (inr (inl (i, 3)))), hSetO v none,
          mkHStk cc.tm iM (eA cc.tm) (eB iM)
            (update (update bs 4 []) 5 (replicate (bud.length * ((bs 2).length + 1)) false ++ bs 5))⟩)
        (bud.length * (2 * (bs 2).length + 3) + 1) := by
    intro i v bud; induction bud generalizing v with
    | nil =>
      intro bs h4 _
      have hu : update (update bs 4 []) 5 ([] ++ bs 5) = update bs 4 [] := by funext k; fin_cases k <;> simp
      rw [length_nil, zero_mul, zero_mul, replicate_zero, hu]
      exact evals_step (by simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h4, hSetO, hFlag, hSome]; rfl)
    | cons b us ih =>
      intro bs h4 h6
      let z1 := update (update bs 4 us) 5 (false :: bs 5)
      have hs : M.step ⟨some (inr (inr (inl (i, 0)))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
          some ⟨some (inr (inr (inl (i, 1)))), hSetO v (some b), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h4, hSetO, hFlag, hSome, z1]; rfl
      have h1 := hMul1 i (hSetO v (some b)) (bs 2) z1 (by simp [z1])
      have h2 := runMoveRev cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15) (sf := inl (i, 2)) (nx := inl (i, 0)) (bd := stepBody fC cc) (src := 6) (dst := 2) (by decide) rfl (hSetO (hSetO v (some b)) none) (eA cc.tm) (eB iM) (update (update (update z1 2 []) 5 (replicate (bs 2).length false ++ z1 5)) 6 ((bs 2).reverse ++ z1 6))
      set z2 := update (update (update (update (update z1 2 []) 5 (replicate (bs 2).length false ++ z1 5)) 6 ((bs 2).reverse ++ z1 6)) 6 []) 2 (((update (update (update z1 2 []) 5 (replicate (bs 2).length false ++ z1 5)) 6 ((bs 2).reverse ++ z1 6)) 6).reverse ++ (update (update (update z1 2 []) 5 (replicate (bs 2).length false ++ z1 5)) 6 ((bs 2).reverse ++ z1 6)) 2)
      have hbs2_eq : z2 = update (update bs 4 us) 5 (replicate ((bs 2).length + 1) false ++ bs 5) := by
        have hrep : replicate (bs 2).length false ++ false :: bs 5 = replicate ((bs 2).length + 1) false ++ bs 5 := by
          rw [replicate_succ', append_assoc]; rfl
        funext k; fin_cases k <;> simp [z2, z1, h6, hrep]
      have hlen6 : (update (update (update z1 2 []) 5 (replicate (bs 2).length false ++ z1 5)) 6 ((bs 2).reverse ++ z1 6) 6).length = (bs 2).length := by
        simp [z1, h6]
      rw [hbs2_eq, hlen6] at h2
      have h3 := ih (hSetO (hSetO (hSetO v (some b)) none) none) (update (update bs 4 us) 5 (replicate ((bs 2).length + 1) false ++ bs 5)) (by simp) (by simp [h6])
      have hrep2 : replicate (us.length * ((bs 2).length + 1)) false ++ (replicate ((bs 2).length + 1) false ++ bs 5) =
          replicate ((us.length + 1) * ((bs 2).length + 1)) false ++ bs 5 := by
        rw [← append_assoc, ← replicate_add]; congr 2; ring
      exact evals_cast (evals_chain (evals_step hs) (evals_chain h1 (evals_chain h2 h3)))
        (by congr 2; · simp [hSetO, hFlag]; · congr 1; funext k; fin_cases k <;> simp [← hrep2])
        (by simp; ring_nf; omega)
  have hMul3 : ∀ (i : Fin 4) v tmp (bs : Fin 7 → List Bool), bs 5 = tmp →
      EvalsToInTime M.step ⟨some (inr (inr (inl (i, 3)))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
        (some ⟨some (if h : i.val > 0 then inr (inr (inl (⟨i.val - 1, by omega⟩, 0))) else inr (inr (inr 4))),
          hSetO v none, mkHStk cc.tm iM (eA cc.tm) (eB iM)
            (update (update bs 5 []) 4 (replicate tmp.length false ++ bs 4))⟩) (tmp.length + 1) := by
    intro i v tmp; induction tmp generalizing v with
    | nil =>
      intro bs h5
      have hu : update (update bs 5 []) 4 ([] ++ bs 4) = update bs 5 [] := by funext k; fin_cases k <;> simp
      rw [length_nil, replicate_zero, hu]
      exact evals_step (by simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h5, hSetO, hFlag, hSome]; rfl)
    | cons b ts ih =>
      intro bs h5
      let z1 := update (update bs 5 ts) 4 (false :: bs 4)
      have hs : M.step ⟨some (inr (inr (inl (i, 3)))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
          some ⟨some (inr (inr (inl (i, 3)))), hSetO v (some b), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h5, hSetO, hFlag, hSome, z1]; rfl
      have hr := ih (hSetO v (some b)) z1 (by simp [z1])
      have hrep : replicate ts.length false ++ false :: bs 4 = replicate (ts.length + 1) false ++ bs 4 := by
        rw [replicate_succ', append_assoc]; rfl
      have hu : update (update z1 5 []) 4 (replicate ts.length false ++ z1 4) =
          update (update bs 5 []) 4 (replicate (b :: ts).length false ++ bs 4) := by
        funext k; fin_cases k <;> simp [z1, hrep]
      exact evals_cast (evals_chain (evals_step hs) hr) (by rw [hu]; simp [hSetO, hFlag]) (by simp; omega)
  have hM4 : ∀ v (bs : Fin 7 → List Bool), bs 4 = [false] → bs 5 = [] → bs 6 = [] →
      EvalsToInTime M.step ⟨some (inr (inr (inl (⟨3, by omega⟩, 0)))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
        (some ⟨some (inr (inr (inr 4))), hSetO v none,
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update bs 4 (replicate (((bs 2).length + 1) ^ 4) false))⟩)
        (16 * ((bs 2).length + 1) ^ 5 + 16) := by
    intro v bs h4 h5 h6
    let m := (bs 2).length + 1
    have hSt : ∀ (i : Fin 4) v k,
        EvalsToInTime M.step ⟨some (inr (inr (inl (i, 0)))), v,
            mkHStk cc.tm iM (eA cc.tm) (eB iM) (update bs 4 (replicate k false))⟩
          (some ⟨some (if h : i.val > 0 then inr (inr (inl (⟨i.val - 1, by omega⟩, 0))) else inr (inr (inr 4))),
            hSetO v none, mkHStk cc.tm iM (eA cc.tm) (eB iM) (update bs 4 (replicate (k * m) false))⟩)
          (k * (3 * m + 3) + 2) := by
      intro i v k
      have ha := hMul0 i v (replicate k false) (update bs 4 (replicate k false)) (by simp) (by simp [h6])
      have hb := hMul3 i (hSetO v none) (replicate (k * m) false) (update (update (update bs 4 (replicate k false)) 4 []) 5 (replicate (k * ((bs 2).length + 1)) false ++ bs 5)) (by simp [h5, m])
      have hu : update (update (update (update (update bs 4 (replicate k false)) 4 []) 5 (replicate (k * m) false ++ bs 5)) 5 []) 4
          (replicate (k * m) false ++ update (update (update bs 4 (replicate k false)) 4 []) 5 (replicate (k * m) false ++ bs 5) 4) =
          update bs 4 (replicate (k * m) false) := by
        funext j; fin_cases j <;> simp [h5]
      simp only [length_replicate, update_of_ne, h5, append_nil, hSetO, hFlag,
        ne_eq, Fin.reduceEq, not_false_eq_true] at ha hb
      have hc := evals_chain ha hb
      refine evals_cast hc (by congr 3; funext j; fin_cases j <;> simp [h5, m]) ?_
      dsimp only [m] at *; nlinarith
    have h0eq : update bs 4 (replicate 1 false) = bs := by funext j; by_cases hj : j = 4 <;> simp [h4, hj]
    have r3 := hSt ⟨3, by omega⟩ v 1
    have r2 := hSt ⟨2, by omega⟩ (hSetO v none) (1 * m)
    have r1 := hSt ⟨1, by omega⟩ (hSetO (hSetO v none) none) (1 * m * m)
    have r0 := hSt ⟨0, by omega⟩ (hSetO (hSetO (hSetO v none) none) none) (1 * m * m * m)
    simp only [Nat.succ_pos, ↓reduceDIte, lt_self_iff_false, Nat.reduceSub, hSetO, hFlag] at r3 r2 r1 r0
    rw [h0eq] at r3
    rw [show 1 * m * m * m * m = m ^ 4 by ring] at r0
    refine evals_mono (evals_chain r3 (evals_chain r2 (evals_chain r1 r0))) ?_
    dsimp only [m]
    generalize (bs 2).length = n
    have hpoly : 16 * (n + 1) ^ 5 + 16 = (1 * (3 * (n + 1) + 3) + 2 + (1 * (n + 1) * (3 * (n + 1) + 3) + 2 +
        (1 * (n + 1) * (n + 1) * (3 * (n + 1) + 3) + 2 + (1 * (n + 1) * (n + 1) * (n + 1) * (3 * (n + 1) + 3) + 2)))) +
        (16 * n ^ 5 + 77 * n ^ 4 + 142 * n ^ 3 + 118 * n ^ 2 + 32 * n) := by ring
    omega
  have hP4 : ∀ v sA k bs suf, bs 4 = replicate k false → sA cc.tm.k₀ = suf.map cc.inputAlphabet.symm →
      EvalsToInTime M.step ⟨some (inr (inr (inr 4))), v, mkHStk cc.tm iM sA (eB iM) bs⟩
        (some ⟨some (inr (inr (inr 5))), hSetO v none,
          mkHStk cc.tm iM (update sA cc.tm.k₀ ((false :: bitEncode (replicate k false) ++ suf).map cc.inputAlphabet.symm))
            (eB iM) (update bs 4 [])⟩) (k + 1) := by
    intro v sA k; induction k generalizing v sA with
    | zero =>
      intro bs suf h4 hsuf
      exact evals_step (by simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, mkHStk_updA, h4, hsuf, hSetO, hFlag, hSome, bitEncode_list_nil]; rfl)
    | succ k ih =>
      intro bs suf h4 hsuf
      let q1 := update sA cc.tm.k₀ ((true :: false :: false :: suf).map cc.inputAlphabet.symm)
      have hs : M.step ⟨some (inr (inr (inr 4))), v, mkHStk cc.tm iM sA (eB iM) bs⟩ =
          some ⟨some (inr (inr (inr 4))), hSetO v (some false), mkHStk cc.tm iM q1 (eB iM) (update bs 4 (replicate k false))⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, pushRawBit, mkHStk, mkHStk_updAux, mkHStk_updA,
          h4, hsuf, hSetO, hFlag, hSome, q1, replicate_succ, update_idem]; rfl
      have hr := ih (hSetO v (some false)) q1 (update bs 4 (replicate k false)) (true :: false :: false :: suf) (by simp) (by simp [q1])
      have hq : bitEncode (replicate k false) ++ (true :: false :: false :: suf) =
          bitEncode (replicate (k + 1) false) ++ suf := by
        rw [replicate_succ', bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil, append_assoc]; rfl
      exact evals_cast (evals_chain (evals_step hs) hr) (by simp [q1, update_idem, hq, hSetO, hFlag]) (by omega)
  have hRO : ∀ v sA (d : List Bool) bs, sA cc.tm.k₁ = (bitEncode d).map cc.outputAlphabet.symm → (∀ k, k ≠ cc.tm.k₁ → sA k = []) →
      EvalsToInTime M.step ⟨some (inr (inr (inr 9))), v, mkHStk cc.tm iM sA (eB iM) bs⟩
        (some ⟨some (inr (inr (inr 10))), inr (inr (none, false)),
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update bs 4 (d.reverse ++ bs 4))⟩) (d.length + 1) := by
    intro v sA d; induction d generalizing v sA with
    | nil =>
      intro bs hk1 hoth
      have hq : update sA cc.tm.k₁ [] = eA cc.tm := by
        funext k; by_cases hk : k = cc.tm.k₁
        · subst hk; simp [eA]
        · simp [eA, hk, hoth k hk]
      have hu : update bs 4 ([] ++ bs 4) = bs := by funext k; by_cases hk : k = 4 <;> simp [hk]
      rw [reverse_nil, hu]
      exact evals_step (by simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updA, hk1, bitEncode_list_nil, hq, hSome]; rfl)
    | cons b ds ih =>
      intro bs hk1 hoth
      let q1 := update sA cc.tm.k₁ ((bitEncode ds).map cc.outputAlphabet.symm)
      have hs : M.step ⟨some (inr (inr (inr 9))), v, mkHStk cc.tm iM sA (eB iM) bs⟩ =
          some ⟨some (inr (inr (inr 9))), inr (inr (some b, false)),
            mkHStk cc.tm iM q1 (eB iM) (update bs 4 (b :: bs 4))⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updA, mkHStk_updAux,
          hk1, bitEncode_list_cons, hSome, hBit, q1, update_idem]; rfl
      have hr := ih (inr (inr (some b, false))) q1 (update bs 4 (b :: bs 4)) (by simp [q1]) (fun k hk => by simp [q1, hk, hoth k hk])
      exact evals_cast (evals_chain (evals_step hs) hr) (by simp [update_idem, reverse_cons, append_assoc]) (by simp; omega)
  have hRv : ∀ v s (bs : Fin 7 → List Bool), bs 5 = s →
      EvalsToInTime M.step ⟨some (inr (inr (inr 10))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
        (some ⟨some (inr (inr (inr 11))), hSetF true,
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update (update bs 5 []) 2 (s.reverse ++ bs 2))⟩) (s.length + 1) := by
    intro v s; induction s generalizing v with
    | nil =>
      intro bs h5
      have hu : update (update bs 5 []) 2 ([] ++ bs 2) = update bs 5 [] := by funext k; fin_cases k <;> simp
      rw [reverse_nil, hu]
      exact evals_step (by simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h5, hSetO, hFlag, hSetF, hSome]; rfl)
    | cons b us ih =>
      intro bs h5
      let z1 := update (update bs 5 us) 2 (b :: bs 2)
      have hs : M.step ⟨some (inr (inr (inr 10))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
          some ⟨some (inr (inr (inr 10))), hSetO v (some b), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h5, hSetO, hFlag, hSome, hBit, z1]; rfl
      have hr := ih (hSetO v (some b)) z1 (by simp [z1])
      have hu : update (update z1 5 []) 2 (us.reverse ++ z1 2) =
          update (update bs 5 []) 2 ((b :: us).reverse ++ bs 2) := by
        funext k; fin_cases k <;> simp [z1, reverse_cons, append_assoc]
      rw [hu] at hr; exact evals_mono (evals_chain (evals_step hs) hr) (by simp; omega)
  have hInc : ∀ (o : Option Bool) (carry : Bool) (r : List Bool) (bs : Fin 7 → List Bool), bs 2 = r →
      ∃ fl', Nonempty (EvalsToInTime M.step
        ⟨some (inr (inr (inr 11))), inr (inr (o, carry)), mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
        (some ⟨some (inr (inr (inr 12))), inr (inr (none, fl')),
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update (update bs 2 []) 5 ((if carry then incRev r else r).reverse ++ bs 5))⟩)
        (r.length + 1)) := by
    intro o carry r; induction r generalizing o carry with
    | nil =>
      intro bs h2
      have hu : update (update bs 2 []) 5 ((if carry then incRev [] else []).reverse ++ bs 5) = update bs 2 [] := by
        cases carry <;> (funext k; fin_cases k <;> simp [incRev])
      rw [hu]
      refine ⟨carry, ⟨evals_step ?_⟩⟩
      cases carry <;> (simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h2, hSetO, hSome, hFlag]; rfl)
    | cons b us ih =>
      intro bs h2
      cases carry with
      | false =>
        let z1 := update (update bs 2 us) 5 (b :: bs 5)
        have hs : M.step ⟨some (inr (inr (inr 11))), inr (inr (o, false)), mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
            some ⟨some (inr (inr (inr 11))), inr (inr (some b, false)), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
          simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h2, hSetO, hSome, hFlag, hBit, z1]; rfl
        obtain ⟨fl', ⟨hr⟩⟩ := ih (some b) false z1 (by simp [z1])
        have hu : update (update z1 2 []) 5 (us.reverse ++ z1 5) =
            update (update bs 2 []) 5 ((b :: us).reverse ++ bs 5) := by
          funext k; fin_cases k <;> simp [z1, reverse_cons, append_assoc]
        simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
        rw [hu] at hr; exact ⟨fl', ⟨evals_mono (evals_chain (evals_step hs) hr) (by simp; omega)⟩⟩
      | true =>
        cases b with
        | true =>
          let z1 := update (update bs 2 us) 5 (false :: bs 5)
          have hs : M.step ⟨some (inr (inr (inr 11))), inr (inr (o, true)), mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
              some ⟨some (inr (inr (inr 11))), inr (inr (some true, true)), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
            simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h2, hSetO, hSome, hFlag, hBit, z1]; rfl
          obtain ⟨fl', ⟨hr⟩⟩ := ih (some true) true z1 (by simp [z1])
          have hu : update (update z1 2 []) 5 ((incRev us).reverse ++ z1 5) =
              update (update bs 2 []) 5 ((incRev (true :: us)).reverse ++ bs 5) := by
            funext k; fin_cases k <;> simp [z1, incRev, reverse_cons, append_assoc]
          simp only [↓reduceIte] at hr ⊢
          rw [hu] at hr; exact ⟨fl', ⟨evals_mono (evals_chain (evals_step hs) hr) (by simp; omega)⟩⟩
        | false =>
          let z1 := update (update bs 2 us) 5 (true :: bs 5)
          have hs : M.step ⟨some (inr (inr (inr 11))), inr (inr (o, true)), mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
              some ⟨some (inr (inr (inr 11))), inr (inr (none, false)), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
            simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, h2, hSetO, hSetF, hSome, hFlag, hBit, z1]; rfl
          obtain ⟨fl', ⟨hr⟩⟩ := ih none false z1 (by simp [z1])
          have hu : update (update z1 2 []) 5 (us.reverse ++ z1 5) =
              update (update bs 2 []) 5 ((incRev (false :: us)).reverse ++ bs 5) := by
            funext k; fin_cases k <;> simp [z1, incRev, reverse_cons, append_assoc]
          simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
          rw [hu] at hr; exact ⟨fl', ⟨evals_mono (evals_chain (evals_step hs) hr) (by simp; omega)⟩⟩
  have hE3 : ∀ v dR bs, bs 4 = dR →
      EvalsToInTime M.step ⟨some (inr (inr (inr 13))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩
        (some ⟨some (inr (inr (inr 14))), hSetO v none,
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update (update bs 4 []) 0 (bitEncode (false :: dR.reverse) ++ bs 0))⟩)
        (dR.length + 1) := by
    intro v dR; induction dR generalizing v with
    | nil =>
      intro bs h4
      exact evals_step (by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, pushRawBit, mkHStk, mkHStk_updAux,
          h4, hSetO, hFlag, hSome, bitEncode_list_cons, bitEncode_list_nil, update_idem]; rfl)
    | cons b us ih =>
      intro bs h4
      let z1 := update (update bs 4 us) 0 (true :: b :: false :: bs 0)
      have hs : M.step ⟨some (inr (inr (inr 13))), v, mkHStk cc.tm iM (eA cc.tm) (eB iM) bs⟩ =
          some ⟨some (inr (inr (inr 13))), hSetO v (some b), mkHStk cc.tm iM (eA cc.tm) (eB iM) z1⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, pushRawBit, mkHStk, mkHStk_updAux,
          h4, hSetO, hFlag, hSome, hBit, z1, update_idem]; rfl
      have hr := ih (hSetO v (some b)) z1 (by simp [z1])
      have hq : bitEncode (false :: us.reverse) ++ (true :: b :: false :: bs 0) =
          bitEncode (false :: (b :: us).reverse) ++ bs 0 := by
        simp [reverse_cons, bitEncode_list_cons, bitEncode_list_append, bitEncode_list_nil, append_assoc]
      have hu : update (update z1 4 []) 0 (bitEncode (false :: us.reverse) ++ z1 0) =
          update (update bs 4 []) 0 (bitEncode (false :: (b :: us).reverse) ++ bs 0) := by
        funext k; fin_cases k <;> simp [z1, hq]
      exact evals_cast (evals_chain (evals_step hs) hr) (by rw [hu]; simp [hSetO, hFlag]) (by simp; omega)
  have hE4 : ∀ v aR ou,
      EvalsToInTime M.step ⟨some (inr (inr (inr 14))), v,
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update (update eAux 0 ou) 2 aR)⟩
        (some (haltList M (bitEncode (true :: aR.reverse.flatMap (fun b => [true, b])) ++ ou))) (aR.length + 1) := by
    intro v aR; induction aR generalizing v with
    | nil =>
      intro ou
      rw [reverse_nil, flatMap_nil]
      dsimp only [M, stepM]; rw [host_haltList]
      exact evals_step (by
        simp [FinTM2.step, TM2.step, mkHost, stepBody, iM, pushRawBit, mkHStk, mkHStk_updAux,
          hSetO, hFlag, hSetF, hSome, update_idem]
        congr 3; funext k; fin_cases k <;> simp [eAux, bitEncode_list_cons, bitEncode_list_nil])
    | cons b us ih =>
      intro ou
      have hs : M.step ⟨some (inr (inr (inr 14))), v,
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update (update eAux 0 ou) 2 (b :: us))⟩ =
          some ⟨some (inr (inr (inr 14))), hSetO v (some b),
            mkHStk cc.tm iM (eA cc.tm) (eB iM) (update (update eAux 0 (true :: true :: false :: true :: b :: false :: ou)) 2 us)⟩ := by
        simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, pushRawBit, mkHStk, mkHStk_updAux,
          hSetO, hFlag, hSome, hBit, update_idem]
        congr 3; funext k; fin_cases k <;> simp [eAux]
      have hr := ih (hSetO v (some b)) (true :: true :: false :: true :: b :: false :: ou)
      have hq : bitEncode (true :: us.reverse.flatMap (fun b => [true, b])) ++
          (true :: true :: false :: true :: b :: false :: ou) =
          bitEncode (true :: (b :: us).reverse.flatMap (fun b => [true, b])) ++ ou := by
        simp [reverse_cons, flatMap_append, bitEncode_list_cons, bitEncode_list_append,
          bitEncode_list_nil, append_assoc]
      rw [hq] at hr; exact evals_mono (evals_chain (evals_step hs) hr) (by simp; omega)
  unfold TM2OutputsInTime
  rw [map_refl_symm, map_refl_symm, host_initList]; simp only [bitEncode_pair_def, bitEncode_bool_def]
  have hN : (delimit (bitEncode s) ++ [bit]).length = 6 * s.length + 2 := by
    simp [length_delimit, bitEncode_list_len]; omega
  cases s with
  | nil =>
    simp only [stepFn, bitEncode_list_nil]
    have hs : M.step ⟨some (inr (inr (inr 0))), inr (inr (none, false)),
        mkHStk cc.tm iM (eA cc.tm) (eB iM) (update eAux 0 (delimit (bitEncode ([] : List Bool)) ++ [bit]))⟩ =
        some ⟨some (inr (inr (inr 15))), hSetO (inr (inr (none, false))) (some false),
        mkHStk cc.tm iM (eA cc.tm) (eB iM) (update eAux 0 [bit])⟩ := by
      simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, readDelBit, mkHStk, mkHStk_updAux,
        delimit_bitEncode_nil, hSetO, hFlag, hBit, update_idem]; rfl
    refine ⟨evals_mono (evals_chain (evals_step hs) (hD _ _)) ?_⟩
    simp only [T, eval_add, eval_mul, eval_pow, eval_X,
      eval_ofNat, eval_one, update_self, update_of_ne, eAux,
      length_nil, length_singleton, hN, ne_eq, Fin.reduceEq, not_false_eq_true]
    omega
  | cons b0 rs =>
    have hs0 : M.step ⟨some (inr (inr (inr 0))), inr (inr (none, false)),
        mkHStk cc.tm iM (eA cc.tm) (eB iM) (update eAux 0 (delimit (bitEncode (b0 :: rs)) ++ [bit]))⟩ =
        some ⟨some (inr (inr (inr 1))), hSetO (inr (inr (none, false))) (some b0),
        mkHStk cc.tm iM (eA cc.tm) (eB iM) (update eAux 0 (delimit (bitEncode rs) ++ [bit]))⟩ := by
      simp [FinTM2.step, TM2.step, M, stepM, mkHost, stepBody, iM, readDelBit, mkHStk, mkHStk_updAux,
        delimit_bitEncode_cons, hSetO, hFlag, hBit, update_idem]; rfl
    cases hR : undelimit rs with
    | none =>
      simp only [stepFn, hR, bitEncode_list_nil]
      obtain ⟨v', bs', hoth, h0', h2', ⟨hp1⟩⟩ :=
        runParseDelNone cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15)
          (sf := inr 1) (nx := inr 2) (fa := inr 15) (bd := stepBody fC cc)
          (dst := 2) (by decide) rfl (hSetO (inr (inr (none, false))) (some b0)) rs [bit]
          (update eAux 0 (delimit (bitEncode rs) ++ [bit])) (by simp) hR
      refine ⟨evals_mono (evals_chain (evals_step hs0) (evals_chain hp1 (hD v' bs'))) ?_⟩
      have h1 : bs' 1 = [] := by rw [hoth 1 (by decide) (by decide)]; simp [eAux]
      have h3 : bs' 3 = [] := by rw [hoth 3 (by decide) (by decide)]; simp [eAux]
      have h4 : bs' 4 = [] := by rw [hoth 4 (by decide) (by decide)]; simp [eAux]
      have h5 : bs' 5 = [] := by rw [hoth 5 (by decide) (by decide)]; simp [eAux]
      have h6 : bs' 6 = [] := by rw [hoth 6 (by decide) (by decide)]; simp [eAux]
      have h5p : 6 * (b0 :: rs).length + 3 ≤ (6 * (b0 :: rs).length + 2 + 1) ^ 5 := by
        calc 6 * (b0 :: rs).length + 3 = (6 * (b0 :: rs).length + 3) ^ 1 := (pow_one _).symm
          _ ≤ (6 * (b0 :: rs).length + 2 + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [T, eval_add, eval_mul, eval_pow, eval_X,
        eval_ofNat, eval_one, h1, h3, h4, h5, h6, length_nil, length_singleton,
        length_cons, eAux, update_of_ne, hN, ne_eq, Fin.reduceEq, not_false_eq_true] at h0' h2' h5p ⊢
      omega
    | some pair =>
      rcases pair with ⟨ad, c⟩
      have hRe := undelimit_eq_some_iff hR
      have hslen : (b0 :: rs).length = 2 * ad.length + c.length + 2 := by
        rw [hRe]; simp [length_delimit]; omega
      have hp1 := runParseDelSome cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15) (sf := inr 1) (nx := inr 2) (fa := inr 15) (bd := stepBody fC cc) (dst := 2) (by decide) rfl
        (hSetO (inr (inr (none, false))) (some b0)) ad c [bit]
        (update eAux 0 (delimit (bitEncode rs) ++ [bit])) (by simp [hRe])
      have hp2 := runReadDelAll cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15) (sf := inr 2) (nx := inr 3) (bd := stepBody fC cc) (dst := 3) (by decide) rfl
        (hSetO (hSetO (inr (inr (none, false))) (some b0)) (some false)) c [bit]
        (update (update (update eAux 0 (delimit (bitEncode rs) ++ [bit])) 0 (delimit (bitEncode c) ++ [bit])) 2 (ad.reverse ++ update eAux 0 (delimit (bitEncode rs) ++ [bit]) 2)) (by simp)
      set bs3 := update (update (update (update (update eAux 0 (delimit (bitEncode rs) ++ [bit])) 0 (delimit (bitEncode c) ++ [bit])) 2 (ad.reverse ++ update eAux 0 (delimit (bitEncode rs) ++ [bit]) 2)) 0 [bit]) 3 (c.reverse ++ update (update (update eAux 0 (delimit (bitEncode rs) ++ [bit])) 0 (delimit (bitEncode c) ++ [bit])) 2 (ad.reverse ++ update eAux 0 (delimit (bitEncode rs) ++ [bit]) 2) 3)
      have hz3 : bs3 = update (update (update eAux 0 [bit]) 2 ad.reverse) 3 c.reverse := by
        funext k; fin_cases k <;> simp [bs3, eAux]
      rw [hz3] at hp2
      let z4 := update (update (update (update eAux 1 [bit]) 2 ad.reverse) 3 c.reverse) 4 [false]
      have hs3 : M.step ⟨some (inr (inr (inr 3))),
          hSetO (hSetO (hSetO (inr (inr (none, false))) (some b0)) (some false)) (some false),
          mkHStk cc.tm iM (eA cc.tm) (eB iM) (update (update (update eAux 0 [bit]) 2 ad.reverse) 3 c.reverse)⟩ =
          some ⟨some (inr (inr (inl (⟨3, by omega⟩, 0)))),
            hSetO (hSetO (hSetO (hSetO (inr (inr (none, false))) (some b0)) (some false)) (some false)) (some bit),
            mkHStk cc.tm iM (eA cc.tm) (eB iM) z4⟩ := by
        simp [FinTM2.step, TM2.step, stepAux, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updAux, hSetO, hBit]
        congr 2; apply congrArg (mkHStk cc.tm (idComputer Bool) (eA cc.tm) (eB (idComputer Bool)))
        funext k; fin_cases k <;> simp [z4, eAux]
      let v3 : M.σ := hSetO (hSetO (hSetO (hSetO (inr (inr (none, false))) (some b0)) (some false)) (some false)) (some bit)
      let bs4m := update z4 4 (replicate ((ad.length + 1) ^ 4) false)
      let sA4 := update (eA cc.tm) cc.tm.k₀ ((false :: bitEncode (replicate ((ad.length + 1) ^ 4) false)).map cc.inputAlphabet.symm)
      let sA5 := update (eA cc.tm) cc.tm.k₀ ((delimit (bitEncode (false :: c)) ++ bitEncode (replicate ((ad.length + 1) ^ 4) false)).map cc.inputAlphabet.symm)
      have hmul := hM4 v3 z4 (by simp [z4]) (by simp [z4, eAux]) (by simp [z4, eAux])
      have hp4 := hP4 (hSetO v3 none) (eA cc.tm) ((ad.length + 1) ^ 4) bs4m [] (by simp [bs4m]) (by simp [eA])
      have hp5 := runPushDelToA cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15) (sf := inr 5) (bd := stepBody fC cc) cc.inputAlphabet.symm (src := 3) none (by simp) (some (inr 6)) true false rfl
        (hSetO (hSetO v3 none) none) sA4 (eB iM) (update bs4m 4 []) []
        (bitEncode (replicate ((ad.length + 1) ^ 4) false)) (by simp [sA4, delimit_bitEncode_nil])
      have hp6 := runPushDelToA cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15) (sf := inr 6) (bd := stepBody fC cc) cc.inputAlphabet.symm (src := 2) (some 5) (by simp) (some (inr 7)) false true rfl
        (hSetO (hSetO (hSetO v3 none) none) none) sA5 (eB iM) (update (update bs4m 4 []) 3 [])
        (false :: c) (bitEncode (replicate ((ad.length + 1) ^ 4) false)) (by simp [sA5])
      simp only [v3, bs4m, z4, sA4, sA5, update_self, update_of_ne, update_idem, eAux,
        length_reverse, reverse_reverse, append_nil, Bool.false_eq_true, ↓reduceIte, ne_eq, Fin.reduceEq, not_false_eq_true] at hmul hp4 hp5 hp6
      have har : ad.flatMap (fun b => [true, b]) ++ false :: c = rs := by
        rw [hRe, delimit_eq_flatMap, append_assoc]; rfl
      rw [har] at hp6
      have hbs7_eq' : update (update (update (update (update (update (update eAux 1 [bit]) 2 ad.reverse) 3 c.reverse) 4 []) 3 []) 2 []) 5 ad =
          update (update eAux 1 [bit]) 5 ad := by funext k; fin_cases k <;> simp [eAux]
      rw [hbs7_eq'] at hp6
      have hs7 : M.step ⟨some (inr (inr (inr 7))),
          hSetO (hSetO (hSetO (hSetO (hSetO (hSetO (hSetO (hSetO (inr (inr (none, false))) (some b0)) (some false)) (some false)) (some bit)) none) none) none) none,
          mkHStk cc.tm iM
            (update (eA cc.tm) cc.tm.k₀ ((delimit (bitEncode rs) ++ bitEncode (replicate ((ad.length + 1) ^ 4) false)).map cc.inputAlphabet.symm))
            (eB iM) (update (update eAux 1 [bit]) 5 ad)⟩ =
          some ⟨some (inl cc.tm.main), inl cc.tm.initialState,
            mkHStk cc.tm iM
              (initList cc.tm ((bitEncode (bit :: rs, replicate ((ad.length + 1) ^ 4) false)).map cc.inputAlphabet.symm)).stk
              (eB iM) (update eAux 5 ad)⟩ := by
        simp [FinTM2.step, TM2.step, stepAux, M, stepM, mkHost, stepBody, iM, pushDelBit, mkHStk, mkHStk_updAux, mkHStk_updA,
          hSetO, hBit, update_idem]
        congr 2; apply congrArg₂ (mkHStk cc.tm (idComputer Bool) · (eB (idComputer Bool)) ·)
        · funext k; by_cases hk : k = cc.tm.k₀
          · subst hk; simp [initList, bitEncode_pair_def, delimit_bitEncode_cons]
          · simp [initList, eA, hk]
        · funext k; fin_cases k <;> simp [eAux]
      have hsA := runHostA cc.tm iM (inr 0) (inr 8) (inr 15) (stepBody fC cc)
        (cc.outputsFun (bit :: rs, replicate ((ad.length + 1) ^ 4) false))
        (eB iM) (update eAux 5 ad)
      have hP := evals_chain (evals_step hs0) (evals_chain hp1 (evals_chain hp2 (evals_chain (evals_step hs3)
        (evals_chain hmul (evals_chain hp4 (evals_chain hp5 (evals_chain hp6 (evals_chain (evals_step hs7) hsA))))))))
      let N := (delimit (bitEncode (b0 :: rs)) ++ [bit]).length
      have haN : ad.length ≤ N := by dsimp [N]; omega
      have hcN : c.length ≤ N := by dsimp [N]; omega
      have hpow4 : (ad.length + 1) ^ 4 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hpow5 : (ad.length + 1) ^ 5 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have hn5 : N + 1 ≤ (N + 1) ^ 5 := by
        calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
          _ ≤ (N + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      have hp45 : (N + 1) ^ 4 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      have hCM : cc.time.eval (bitEncode (bit :: rs, replicate ((ad.length + 1) ^ 4) false)).length ≤
          (cc.time.comp Q).eval N := by
        rw [Polynomial.eval_comp]; apply poly_eval_mono
        simp only [Q, eval_add, eval_mul, eval_pow, eval_X,
          eval_ofNat, eval_one, bitEncode_pair_def, length_append,
          length_delimit, bitEncode_list_len, length_replicate, length_cons]
        have : rs.length ≤ N := by dsimp [N]; rw [hN]; simp; omega
        omega
      rcases hCS (bit :: rs) (replicate ((ad.length + 1) ^ 4) false) with hnil | ⟨d, hdlen, hcons⟩
      · simp only [stepFn, hR, hnil, bitEncode_list_nil]
        rw [hnil] at hP
        have hRA : M.step ⟨some (inr (inr (inr 8))), inl cc.tm.initialState,
            mkHStk cc.tm iM (haltList cc.tm ((bitEncode ([] : List Bool)).map cc.outputAlphabet.symm)).stk (eB iM) (update eAux 5 ad)⟩ =
            some ⟨some (inr (inr (inr 15))), inr (inr (none, false)),
              mkHStk cc.tm iM (eA cc.tm) (eB iM) (update eAux 5 ad)⟩ := by
          simp only [FinTM2.step, TM2.step, stepAux, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updA, hSome, bitEncode_list_nil]
          have h1 : (haltList cc.tm ([] : List (cc.tm.Γ cc.tm.k₁))).stk cc.tm.k₁ = [] := by simp [haltList]
          have h2 : update (haltList cc.tm ([] : List (cc.tm.Γ cc.tm.k₁))).stk cc.tm.k₁ [] = eA cc.tm := by
            funext k; by_cases hk : k = cc.tm.k₁
            · subst hk; simp [haltList, eA]
            · simp [haltList, eA, hk]
          simp [h1, h2, mkHStk, mkHStk_updA, hSome]; rfl
        refine ⟨evals_mono (evals_chain hP (evals_chain (evals_step hRA) (hD (inr (inr (none, false))) (update eAux 5 ad)))) ?_⟩
        simp only [T, eval_add, eval_mul, eval_pow, eval_X,
          eval_ofNat, eval_one, update_self, update_of_ne, eAux,
          length_nil, ne_eq, Fin.reduceEq, not_false_eq_true] at hCM ⊢
        change _ ≤ (cc.time.comp Q).eval N + 30 * (N + 1) ^ 5 + 80; omega
      · simp only [stepFn, hR, hcons]
        rw [hcons] at hP; simp only [length_replicate] at hdlen
        let sA' := update (haltList cc.tm ((bitEncode (true :: d)).map cc.outputAlphabet.symm)).stk
          cc.tm.k₁ ((bitEncode d).map cc.outputAlphabet.symm)
        have hRA : M.step ⟨some (inr (inr (inr 8))), inl cc.tm.initialState,
            mkHStk cc.tm iM (haltList cc.tm ((bitEncode (true :: d)).map cc.outputAlphabet.symm)).stk (eB iM) (update eAux 5 ad)⟩ =
            some ⟨some (inr (inr (inr 9))), inr (inr (some true, false)),
              mkHStk cc.tm iM sA' (eB iM) (update eAux 5 ad)⟩ := by
          simp only [FinTM2.step, TM2.step, stepAux, M, stepM, mkHost, stepBody, iM, mkHStk, mkHStk_updA, hSome, bitEncode_list_cons, update_idem]
          have h1 : (haltList cc.tm (cc.outputAlphabet.symm true :: cc.outputAlphabet.symm true :: cc.outputAlphabet.symm false :: (bitEncode d).map cc.outputAlphabet.symm)).stk cc.tm.k₁ =
              cc.outputAlphabet.symm true :: cc.outputAlphabet.symm true :: cc.outputAlphabet.symm false ::
                (bitEncode d).map cc.outputAlphabet.symm := by simp [haltList]
          simp [h1, sA', bitEncode_list_cons, update_idem, mkHStk, mkHStk_updA, hSome]; rfl
        have hro := hRO (inr (inr (some true, false))) sA' d (update eAux 5 ad) (by simp [sA']) (fun k hk => by simp [sA', haltList, hk])
        have hbs10 : update (update eAux 5 ad) 4 (d.reverse ++ update eAux 5 ad 4) =
            update (update eAux 5 ad) 4 d.reverse := by simp [eAux]
        rw [hbs10] at hro
        have hr10 := hRv (inr (inr (none, false))) ad (update (update eAux 5 ad) 4 d.reverse) (by simp)
        have hbs11 : update (update (update (update eAux 5 ad) 4 d.reverse) 5 []) 2
            (ad.reverse ++ update (update eAux 5 ad) 4 d.reverse 2) =
            update (update eAux 4 d.reverse) 2 ad.reverse := by
          funext k; fin_cases k <;> simp [eAux]
        rw [hbs11] at hr10
        obtain ⟨fl', ⟨hinc⟩⟩ := hInc none true ad.reverse (update (update eAux 4 d.reverse) 2 ad.reverse) (by simp)
        have hbs12 : update (update (update (update eAux 4 d.reverse) 2 ad.reverse) 2 []) 5
            ((if true then incRev ad.reverse else ad.reverse).reverse ++ update (update eAux 4 d.reverse) 2 ad.reverse 5) =
            update (update eAux 4 d.reverse) 5 (incRev ad.reverse).reverse := by
          funext k; fin_cases k <;> simp [eAux]
        rw [hbs12] at hinc
        have hr12 := runMoveRev cc.tm iM (mL := inr 0) (rA := inr 8) (rB := inr 15) (sf := inr 12) (nx := inr 13) (bd := stepBody fC cc) (src := 5) (dst := 2) (by decide) rfl (inr (inr (none, fl'))) (eA cc.tm) (eB iM) (update (update eAux 4 d.reverse) 5 (incRev ad.reverse).reverse)
        have hbs13 : update (update (update (update eAux 4 d.reverse) 5 (incRev ad.reverse).reverse) 5 []) 2
            ((update (update eAux 4 d.reverse) 5 (incRev ad.reverse).reverse 5).reverse ++ update (update eAux 4 d.reverse) 5 (incRev ad.reverse).reverse 2) =
            update (update eAux 4 d.reverse) 2 (incRev ad.reverse) := by
          funext k; fin_cases k <;> simp [eAux]
        rw [hbs13] at hr12
        have he13 := hE3 (hSetO (inr (inr (none, fl'))) none) d.reverse (update (update eAux 4 d.reverse) 2 (incRev ad.reverse)) (by simp)
        have hbs14 : update (update (update (update eAux 4 d.reverse) 2 (incRev ad.reverse)) 4 []) 0
            (bitEncode (false :: d.reverse.reverse) ++ update (update eAux 4 d.reverse) 2 (incRev ad.reverse) 0) =
            update (update eAux 0 (bitEncode (false :: d))) 2 (incRev ad.reverse) := by
          funext k; fin_cases k <;> simp [eAux]
        rw [hbs14] at he13
        have he14 := hE4 (hSetO (hSetO (inr (inr (none, fl'))) none) none) (incRev ad.reverse) (bitEncode (false :: d))
        have hoq : bitEncode (true :: (incRev ad.reverse).reverse.flatMap (fun b => [true, b])) ++
            bitEncode (false :: d) = bitEncode (true :: delimit (incAddr ad) ++ d) := by
          simp [incAddr, delimit_eq_flatMap, bitEncode_list_cons, bitEncode_list_append, append_assoc]
        rw [hoq] at he14
        refine ⟨evals_mono (evals_chain hP (evals_chain (evals_step hRA) (evals_chain hro
          (evals_chain hr10 (evals_chain hinc (evals_chain hr12 (evals_chain he13 he14))))))) ?_⟩
        simp only [T, eval_add, eval_mul, eval_pow, eval_X,
          eval_ofNat, eval_one, update_self, update_of_ne, eAux,
          length_reverse, length_incRev, append_nil, ↓reduceIte, ne_eq, Fin.reduceEq, not_false_eq_true] at hCM ⊢
        change _ ≤ (cc.time.comp Q).eval N + 30 * (N + 1) ^ 5 + 80; omega

end StepTM

/- ### Part 4: Streaming correctness proof -/

theorem mmw_streaming
    (search : ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
      ∃ find : List Bool × List Bool → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w))
    (hEval : IsPolyTime ev) :
    ∃ (init : List Bool → List Bool)
        (step : (List Bool × Bool) → List Bool) (ou : List Bool → Bool) (k : ℕ),
        IsPolyTime init ∧ IsPolyTime step ∧ IsPolyTime ou ∧
      (∀ (n : ℕ) (initialBits : List Bool), initialBits.length ≤ 2 ^ n →
        (initialBits.foldl (fun s b => step (s, b)) (init (replicate n false))).length ≤
            (n + 1) ^ k + k) ∧
        ∀ (n : ℕ) (table : List Bool), table.length = 2 ^ n →
          (ou (table.foldl (fun s b => step (s, b)) (init (replicate n false))) = true ↔
            ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
              ∀ ad : List Bool, ad.length = n →
                ev (code, ad) = (table[binVal ad]?).getD false) := by
  obtain ⟨ce⟩ := hEval
  obtain ⟨fB, hFindBadP, hFindBadSpec⟩ := search (R_bad ev) (isPolyTime_R_bad ev ce)
  obtain ⟨cb⟩ := hFindBadP
  have hBS : ∀ x bud, fB (x, bud) = [] ∨
      ∃ w, w.length ≤ bud.length ∧ fB (x, bud) = true :: w := fun x bud => by
    by_cases h : fB (x, bud) = []
    · exact Or.inl h
    · obtain ⟨w, hw, _, hq⟩ := (hFindBadSpec x bud).2 h; exact Or.inr ⟨w, hw, hq⟩
  obtain ⟨fC, hFindCodeP, hFindCodeSpec⟩ :=
    search (R_merge ev fB) (isPolyTime_R_merge ev fB ce cb hBS)
  obtain ⟨cc⟩ := hFindCodeP
  have hCS : ∀ x bud, fC (x, bud) = [] ∨
      ∃ w, w.length ≤ bud.length ∧ fC (x, bud) = true :: w := fun x bud => by
    by_cases h : fC (x, bud) = []
    · exact Or.inl h
    · obtain ⟨w, hw, _, hq⟩ := (hFindCodeSpec x bud).2 h; exact Or.inr ⟨w, hw, hq⟩
  have hBadIff : ∀ (ad c d : List Bool),
      (fB (delimit ad ++ delimit c ++ d, ad)).isEmpty = true ↔
        ∀ a : List Bool, a.length = ad.length → binVal a < binVal ad → ev (c, a) = ev (d, a) := by
    intro ad c d
    rw [List.isEmpty_iff, (hFindBadSpec _ _).1]
    constructor
    · intro hno a halen halt
      by_contra hne
      apply hno; refine ⟨a, by omega, ?_⟩
      simp only [R_bad, append_assoc, undelimit_delimit, halen, decide_true, Bool.true_and,
        (lexLt_iff_binVal_lt halen).2 halt]
      cases h1 : ev (c, a) <;> cases h2 : ev (d, a) <;> simp_all
    · rintro hag ⟨a, _, hr⟩
      simp only [R_bad, append_assoc, undelimit_delimit, Bool.and_eq_true, decide_eq_true_eq,
        bne_iff_ne] at hr
      rcases hr with ⟨⟨hL, hlt⟩, hne⟩
      exact hne (hag a hL ((lexLt_iff_binVal_lt hL).1 hlt))
  let Good (n : ℕ) (bits s : List Bool) : Prop :=
    (s ≠ [] ↔ ∃ code : List Bool, code.length ≤ (n + 1) ^ 4 ∧
      ∀ a : List Bool, a.length = n → binVal a < bits.length → ev (code, a) = bits[binVal a]?.getD false) ∧
    (s ≠ [] → ∃ ad code : List Bool,
      s = true :: delimit ad ++ code ∧ ad.length = n ∧
      (bits.length < 2 ^ n → binVal ad = bits.length) ∧
      code.length ≤ (n + 1) ^ 4 ∧
      ∀ a : List Bool, a.length = n → binVal a < bits.length → ev (code, a) = bits[binVal a]?.getD false)
  have hInv : ∀ (n : ℕ) (bits : List Bool), bits.length ≤ 2 ^ n →
      Good n bits (bits.foldl (fun s b => stepFn fC (s, b)) (initFn (replicate n false))) := by
    intro n bits
    induction bits using reverseRecOn with
    | nil =>
      intro _
      simp only [foldl_nil, length_nil, Good]
      refine ⟨⟨fun _ => ⟨[], by simp, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩, fun _ => by simp [initFn]⟩,
        fun _ => ⟨replicate n false, [], by simp [initFn], by simp,
          fun _ => binVal_replicate_false n, by simp, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩⟩
    | append_singleton bits b ih =>
      intro hL
      have hL' : bits.length < 2 ^ n := by simp at hL; omega
      obtain ⟨hiff, halive⟩ := ih (by omega)
      set s := bits.foldl (fun s b => stepFn fC (s, b)) (initFn (replicate n false))
      rw [foldl_append, foldl_cons, foldl_nil]
      by_cases hs : s = []
      · have hSt : stepFn fC (s, b) = [] := by simp [hs, stepFn]
        rw [hSt]
        refine ⟨⟨fun h => (h rfl).elim, fun ⟨code, hclen, hceval⟩ => ?_⟩, fun h => (h rfl).elim⟩
        exact ((hiff.2 ⟨code, hclen, fun a halen halt => by
          have := hceval a halen (by simp; omega); rwa [List.getElem?_append_left halt] at this⟩) hs).elim
      · obtain ⟨ad, code, hseq, halen, hval, hclen, hceval⟩ := halive hs
        have hAV : binVal ad = bits.length := hval hL'
        have hstep_eq : stepFn fC (s, b) =
            match fC (b :: delimit ad ++ code, replicate ((n + 1) ^ 4) false) with
            | [] => []
            | _ :: d => true :: delimit (incAddr ad) ++ d := by simp [stepFn, hseq, halen]
        have hMergeIff : ∀ d : List Bool,
            R_merge ev fB (b :: delimit ad ++ code, d) = true ↔
              ∀ a : List Bool, a.length = n → binVal a < (bits ++ [b]).length →
                ev (d, a) = (bits ++ [b])[binVal a]?.getD false := by
          intro d
          rw [cons_append]; simp only [R_merge]; rw [undelimit_delimit]; simp only [Bool.and_eq_true, beq_iff_eq, ← append_assoc, hBadIff, halen]
          constructor
          · rintro ⟨hag, hcur⟩ a ha hlt
            simp only [length_append, length_singleton] at hlt
            by_cases hlt' : binVal a < bits.length
            · rw [List.getElem?_append_left hlt', ← hceval a ha hlt', hag a ha (by omega)]
            · have haeq : a = ad := binVal_inj (by omega) (by omega)
              subst haeq; rw [List.getElem?_append_right (by omega), hAV, Nat.sub_self]; simpa using hcur
          · intro hall
            refine ⟨fun a ha hlt => ?_, ?_⟩
            · rw [hAV] at hlt
              rw [hceval a ha hlt, hall a ha (by simp; omega), List.getElem?_append_left hlt]
            · have := hall ad halen (by simp; omega)
              rw [List.getElem?_append_right (by omega), hAV, Nat.sub_self] at this; simpa using this
        rw [hstep_eq]
        rcases hCS (b :: delimit ad ++ code) (replicate ((n + 1) ^ 4) false) with hnil | ⟨d, hdlen, hcons⟩
        · rw [hnil]
          refine ⟨⟨fun h => (h rfl).elim, fun ⟨d, hdlen, hDv⟩ => ?_⟩, fun h => (h rfl).elim⟩
          exact ((hFindCodeSpec _ _).1.1 hnil ⟨d, by simpa using hdlen, (hMergeIff d).2 hDv⟩).elim
        · rw [hcons]
          have hdlen' : d.length ≤ (n + 1) ^ 4 := by simpa using hdlen
          have hRtrue : R_merge ev fB (b :: delimit ad ++ code, d) = true := by
            obtain ⟨w, _, hr, hq⟩ := (hFindCodeSpec _ _).2 (by rw [hcons]; simp)
            rw [hcons] at hq; cases hq; exact hr
          have hDv := (hMergeIff d).1 hRtrue
          refine ⟨⟨fun _ => ⟨d, hdlen', hDv⟩, fun _ => by simp⟩, fun _ =>
            ⟨incAddr ad, d, rfl, by rw [length_incAddr, halen], fun hlt2 => by
              rw [binVal_incAddr (by rw [halen, hAV]; simp at hlt2; omega), hAV]; simp, hdlen', hDv⟩⟩
  refine ⟨initFn, stepFn fC, outFn, 5, isPolyTime_initFn,
    isPolyTime_stepFn fC cc hCS, isPolyTime_outFn, ?_, ?_⟩
  · intro n bits hL
    obtain ⟨_, halive⟩ := hInv n bits hL
    by_cases hs : bits.foldl (fun s b => stepFn fC (s, b)) (initFn (replicate n false)) = []
    · simp [hs]
    · obtain ⟨ad, code, hseq, halen, _, hclen, _⟩ := halive hs
      rw [hseq]; simp only [length_cons, length_append, length_delimit, halen]
      have h3 : (n + 1) ^ 4 + 2 * n + 2 ≤ (n + 1) ^ 5 + 5 := by
        rcases n with _ | n
        · decide
        · have : 2 * (n + 1 + 1) ^ 4 ≤ (n + 1 + 1) ^ 5 := by
            rw [pow_succ]; nlinarith [Nat.one_le_pow 4 (n + 2) (by omega)]
          have h2 : 2 * (n + 1) + 2 ≤ (n + 2) ^ 2 := by nlinarith
          have : 2 * (n + 1) + 2 ≤ (n + 2) ^ 4 := by nlinarith [Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) (show 2 ≤ 4 by omega)]
          nlinarith
      omega
  · intro n table hL
    obtain ⟨hiff, _⟩ := hInv n table hL.le
    simp only [outFn, Bool.not_eq_true', isEmpty_eq_false_iff]
    rw [hiff]
    exact ⟨fun ⟨code, hclen, hceval⟩ => ⟨code, hclen, fun ad ha => hceval ad ha (by rw [hL, ← ha]; exact binVal_lt ad)⟩,
      fun ⟨code, hclen, hceval⟩ => ⟨code, hclen, fun ad ha _ => hceval ad ha⟩⟩

end MMW

end OMA.MMWDirect

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2.H2 :=
  fun search ev hEval => OMA.MMWDirect.mmw_streaming ev search hEval
