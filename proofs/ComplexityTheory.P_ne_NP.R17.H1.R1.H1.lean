import OMAReductions.R_ComplexityTheory_P_ne_NP_R17_H1_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R17.H1.R1.H1`

We prove that the single-pass 3-CNF complement verifier `s3Ver` (returning `true` on malformed
3-CNF encodings or satisfying truth assignments, and `false` on valid 3-CNFs falsified by the
assignment) is computable in polynomial time (`IsPolyTime`).

We construct a 6-stack `FinTM2` (`inp`, `uTmp`, `aStk`, `aTmp`, `mStk`, `out`):
1. `decodeU`, `decodeA`, `revU`, `revA`: decode `bitEncode (u, a)` into `inp = u` and `aStk = a`.
2. `readM`: read the unary clause count `m` from `inp` onto `mStk` (draining to `true` if malformed).
3. `clauseLoop` + `litSign j` / `litIdx j` / `litRest j` (`j : Fin 3`): pop one clause counter,
   parse and evaluate 3 literals against `aStk` (restoring `aStk` from `aTmp` after each lookup,
   draining to `true` if `inp` terminates prematurely), and update `acc := acc && clauseOk`.
4. `checkEnd`: verify `inp = []` (draining to `true` if trailing bits remain, else to `acc`).
5. `drainAll res i`: drain all 5 working stacks, push `res` onto `out`, and halt.

Total steps on `(u, a)` with `N = (bitEncode (u, a)).length`:
`≤ 3 * N * (N + 1) + 10 * N + 25`.
-/

namespace OMA.PneNPR17H1R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

private lemma bitEncode_pair (u a : List Bool) :
    bitEncode (u, a) = delimit (bitEncode u) ++ bitEncode a := rfl

private lemma bitEncode_pair_len (u a : List Bool) :
    (bitEncode (u, a)).length = 6 * u.length + 1 + 3 * a.length := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_list_len, bitEncode_list_len]
  omega

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
    true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private def s3Unary : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def s3Lit (bs : List Bool) : Option ((Bool × ℕ) × List Bool) :=
  match bs with
  | [] => none
  | s :: r => (s3Unary r).map (fun p => ((s, p.1), p.2))

private def s3Clauses (a : List Bool) : ℕ → List Bool → Bool → Bool :=
  Nat.rec (fun bs acc => if bs.isEmpty then acc else true)
    (fun _ ih bs acc =>
      match s3Lit bs with
      | none => true
      | some (l1, r1) =>
        match s3Lit r1 with
        | none => true
        | some (l2, r2) =>
          match s3Lit r2 with
          | none => true
          | some (l3, r3) =>
            let ok := (a[l1.2]?.getD false == l1.1) ||
                      (a[l2.2]?.getD false == l2.1) ||
                      (a[l3.2]?.getD false == l3.1)
            ih r3 (acc && ok))

private def s3Ver (ua : List Bool × List Bool) : Bool :=
  match s3Unary ua.1 with
  | none => true
  | some (m, r) => s3Clauses ua.2 m r true

private lemma drop_head?_eq_getElem? :
    ∀ (ws : List Bool) (k : ℕ), (ws.drop k).head? = ws[k]? := by
  intro ws
  induction ws with
  | nil => intro k; simp
  | cons b t ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp [ih k]

private inductive S3K
  | inp | uTmp | aStk | aTmp | mStk | out
  deriving DecidableEq

private instance : Fintype S3K :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .uTmp | 2 => .aStk | 3 => .aTmp | 4 => .mStk | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .uTmp => ⟨1, by decide⟩ | .aStk => ⟨2, by decide⟩
        | .aTmp => ⟨3, by decide⟩ | .mStk => ⟨4, by decide⟩ | .out => ⟨5, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive S3Lab
  | decodeU | decodeA | revU | revA | readM | clauseLoop
  | litSign (j : Fin 3) | litIdx (j : Fin 3) | litRest (j : Fin 3)
  | checkEnd
  | drainAll (res : Bool) (i : Fin 5)
  deriving DecidableEq

private instance : Inhabited S3Lab := ⟨.decodeU⟩

private instance : Fintype S3Lab :=
  Fintype.ofEquiv (Fin 6 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Unit ⊕ (Bool × Fin 5))
    { toFun := fun
        | .inl i => match i.1 with
            | 0 => .decodeU | 1 => .decodeA | 2 => .revU
            | 3 => .revA | 4 => .readM | _ => .clauseLoop
        | .inr (.inl j) => .litSign j
        | .inr (.inr (.inl j)) => .litIdx j
        | .inr (.inr (.inr (.inl j))) => .litRest j
        | .inr (.inr (.inr (.inr (.inl ())))) => .checkEnd
        | .inr (.inr (.inr (.inr (.inr (r, i))))) => .drainAll r i
      invFun := fun
        | .decodeU => .inl ⟨0, by decide⟩ | .decodeA => .inl ⟨1, by decide⟩
        | .revU => .inl ⟨2, by decide⟩ | .revA => .inl ⟨3, by decide⟩
        | .readM => .inl ⟨4, by decide⟩ | .clauseLoop => .inl ⟨5, by decide⟩
        | .litSign j => .inr (.inl j)
        | .litIdx j => .inr (.inr (.inl j))
        | .litRest j => .inr (.inr (.inr (.inl j)))
        | .checkEnd => .inr (.inr (.inr (.inr (.inl ()))))
        | .drainAll r i => .inr (.inr (.inr (.inr (.inr (r, i)))))
      left_inv := by
        intro x
        rcases x with ⟨i, hi⟩ | j | j | j | ⟨⟩ | ⟨r, i⟩
        · interval_cases i <;> rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      right_inv := by intro l; cases l <;> rfl }

private abbrev S3σ := Bool × Bool × Bool × Option Bool
private abbrev S3Γ : S3K → Type := fun _ => Bool
private abbrev S3Cfg := TM2.Cfg S3Γ S3Lab S3σ

private def s3DrainStk : Fin 5 → S3K
  | ⟨0, _⟩ => .inp
  | ⟨1, _⟩ => .uTmp
  | ⟨2, _⟩ => .aStk
  | ⟨3, _⟩ => .aTmp
  | ⟨4, _⟩ => .mStk

private def s3Prog : S3Lab → TM2.Stmt S3Γ S3Lab S3σ
  | .decodeU =>
      .peek .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.getD false)
          (.pop .inp (fun v _ => v)
            (.pop .inp (fun v _ => v)
              (.pop .inp (fun v _ => v)
                (.pop .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
                  (.push .uTmp (fun v => v.2.2.2.getD false)
                    (.pop .inp (fun v _ => v)
                      (.pop .inp (fun v _ => (v.1, v.2.1, v.2.2.1, none))
                        (.goto (fun _ => .decodeU)))))))))
          (.pop .inp (fun v _ => (v.1, v.2.1, v.2.2.1, none))
            (.goto (fun _ => .decodeA))))
  | .decodeA =>
      .pop .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.pop .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
            (.push .aTmp (fun v => v.2.2.2.getD false)
              (.pop .inp (fun v _ => (v.1, v.2.1, v.2.2.1, none))
                (.goto (fun _ => .decodeA)))))
          (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .revU))))
  | .revU =>
      .pop .uTmp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push .inp (fun v => v.2.2.2.getD false)
            (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .revU))))
          (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .revA))))
  | .revA =>
      .pop .aTmp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push .aStk (fun v => v.2.2.2.getD false)
            (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .revA))))
          (.load (fun _ => (true, false, false, none)) (.goto (fun _ => .readM))))
  | .readM =>
      .pop .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.branch (fun v => v.2.2.2.getD false)
            (.push .mStk (fun _ => true)
              (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .readM))))
            (.load (fun _ => (true, false, false, none)) (.goto (fun _ => .clauseLoop))))
          (.load (fun _ => (false, false, false, none)) (.goto (fun _ => .drainAll true 0))))
  | .clauseLoop =>
      .pop .mStk (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.load (fun v => (v.1, false, false, none)) (.goto (fun _ => .litSign 0)))
          (.load (fun v => (v.1, false, false, none)) (.goto (fun _ => .checkEnd))))
  | .litSign j =>
      .pop .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.load (fun v => (v.1, v.2.1, v.2.2.2.getD false, none)) (.goto (fun _ => .litIdx j)))
          (.load (fun _ => (false, false, false, none)) (.goto (fun _ => .drainAll true 0))))
  | .litIdx j =>
      .pop .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.branch (fun v => v.2.2.2.getD false)
            (.pop .aStk (fun v o => (v.1, v.2.1, v.2.2.1, o))
              (.branch (fun v => v.2.2.2.isSome)
                (.push .aTmp (fun v => v.2.2.2.getD false)
                  (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .litIdx j))))
                (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .litIdx j)))))
            (.peek .aStk (fun v o =>
                (v.1, v.2.1 || (o.getD false == v.2.2.1), false, none))
              (.goto (fun _ => .litRest j))))
          (.load (fun _ => (false, false, false, none)) (.goto (fun _ => .drainAll true 0))))
  | .litRest j =>
      .pop .aTmp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.push .aStk (fun v => v.2.2.2.getD false)
            (.load (fun v => (v.1, v.2.1, v.2.2.1, none)) (.goto (fun _ => .litRest j))))
          (match j with
           | ⟨0, _⟩ => .load (fun v => (v.1, v.2.1, false, none)) (.goto (fun _ => .litSign 1))
           | ⟨1, _⟩ => .load (fun v => (v.1, v.2.1, false, none)) (.goto (fun _ => .litSign 2))
           | ⟨2, _⟩ => .load (fun v => (v.1 && v.2.1, false, false, none))
               (.goto (fun _ => .clauseLoop))))
  | .checkEnd =>
      .peek .inp (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.load (fun _ => (false, false, false, none)) (.goto (fun _ => .drainAll true 0)))
          (.branch (fun v => v.1)
            (.load (fun _ => (false, false, false, none)) (.goto (fun _ => .drainAll true 0)))
            (.load (fun _ => (false, false, false, none)) (.goto (fun _ => .drainAll false 0)))))
  | .drainAll res i =>
      .pop (s3DrainStk i) (fun v o => (v.1, v.2.1, v.2.2.1, o))
        (.branch (fun v => v.2.2.2.isSome)
          (.load (fun _ => (false, false, false, none)) (.goto (fun _ => .drainAll res i)))
          (if h : i.1 + 1 < 5 then
            .load (fun _ => (false, false, false, none))
              (.goto (fun _ => .drainAll res ⟨i.1 + 1, h⟩))
          else
            .push .out (fun _ => res)
              (.load (fun _ => (false, false, false, none)) .halt)))

private def s3TM : FinTM2 where
  K := S3K
  k₀ := .inp
  k₁ := .out
  Γ := S3Γ
  Λ := S3Lab
  main := .decodeU
  σ := S3σ
  initialState := (false, false, false, none)
  m := s3Prog

private def s3StepIter (t : ℕ) (c : S3Cfg) : Option S3Cfg :=
  (fun o => Option.bind o (TM2.step s3Prog))^[t] (some c)

private lemma s3StepIter_succ (t : ℕ) (c₁ c₂ : S3Cfg)
    (h : TM2.step s3Prog c₁ = some c₂) :
    s3StepIter (t + 1) c₁ = s3StepIter t c₂ := by
  unfold s3StepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma s3StepIter_trans {t₁ t₂ : ℕ} {c₁ c₂ : S3Cfg} {res : Option S3Cfg}
    (h₁ : s3StepIter t₁ c₁ = some c₂) (h₂ : s3StepIter t₂ c₂ = res) :
    s3StepIter (t₁ + t₂) c₁ = res := by
  unfold s3StepIter at h₁ h₂ ⊢
  rw [add_comm, Function.iterate_add_apply, h₁, h₂]

private structure S3Stks where
  inp  : List Bool := []
  uTmp : List Bool := []
  aStk : List Bool := []
  aTmp : List Bool := []
  mStk : List Bool := []
  out  : List Bool := []

private def S3Stks.get (s : S3Stks) : S3K → List Bool
  | .inp => s.inp
  | .uTmp => s.uTmp
  | .aStk => s.aStk
  | .aTmp => s.aTmp
  | .mStk => s.mStk
  | .out => s.out

private def S3Stks.set (s : S3Stks) : S3K → List Bool → S3Stks
  | .inp, l => { s with inp := l }
  | .uTmp, l => { s with uTmp := l }
  | .aStk, l => { s with aStk := l }
  | .aTmp, l => { s with aTmp := l }
  | .mStk, l => { s with mStk := l }
  | .out, l => { s with out := l }

private def S3Stks.totalLen (s : S3Stks) : ℕ :=
  s.inp.length + s.uTmp.length + s.aStk.length + s.aTmp.length + s.mStk.length

private lemma update_S3Stks_get (s : S3Stks) (k : S3K) (l : List Bool) :
    Function.update s.get k l = (s.set k l).get := by
  funext j; cases k <;> cases j <;> simp [Function.update, S3Stks.get, S3Stks.set]

private def mkS3Cfg (l : Option S3Lab) (v : S3σ) (s : S3Stks) : S3Cfg :=
  ⟨l, v, s.get⟩

private lemma run_drainOne (res : Bool) (i : Fin 5) (s : S3Stks) :
    s3StepIter ((s.get (s3DrainStk i)).length + 1)
      (mkS3Cfg (some (.drainAll res i)) (false, false, false, none) s) =
    some (if h : i.1 + 1 < 5 then
        mkS3Cfg (some (.drainAll res ⟨i.1 + 1, h⟩)) (false, false, false, none)
          (s.set (s3DrainStk i) [])
      else
        mkS3Cfg none (false, false, false, none)
          ((s.set (s3DrainStk i) []).set .out (res :: (s.set (s3DrainStk i) []).out))) := by
  have haux : ∀ (l : List Bool) (s0 : S3Stks), s0.get (s3DrainStk i) = l →
      s3StepIter (l.length + 1)
        (mkS3Cfg (some (.drainAll res i)) (false, false, false, none) s0) =
      some (if h : i.1 + 1 < 5 then
          mkS3Cfg (some (.drainAll res ⟨i.1 + 1, h⟩)) (false, false, false, none)
            (s0.set (s3DrainStk i) [])
        else
          mkS3Cfg none (false, false, false, none)
            ((s0.set (s3DrainStk i) []).set .out (res :: (s0.set (s3DrainStk i) []).out))) := by
    intro l
    induction l with
    | nil =>
      intro s0 h0
      rw [show ([] : List Bool).length + 1 = 1 from rfl]
      refine s3StepIter_succ 0 _ _ ?_
      split_ifs with h
      · simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, h0, h, update_S3Stks_get]
      · simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, h0, h, update_S3Stks_get]
        rfl
    | cons b t ih =>
      intro s0 h0
      rw [List.length_cons]
      have hst : TM2.step s3Prog (mkS3Cfg (some (.drainAll res i)) (false, false, false, none) s0) =
          some (mkS3Cfg (some (.drainAll res i)) (false, false, false, none)
            (s0.set (s3DrainStk i) t)) := by
        simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, h0, update_S3Stks_get]
      have hget : (s0.set (s3DrainStk i) t).get (s3DrainStk i) = t := by
        rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
      have hset : (s0.set (s3DrainStk i) t).set (s3DrainStk i) [] = s0.set (s3DrainStk i) [] := by
        rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
      rw [s3StepIter_succ (t.length + 1) _ _ hst, ih (s0.set (s3DrainStk i) t) hget, hset]
  exact haux (s.get (s3DrainStk i)) s rfl

private lemma run_drainAll (res : Bool) (s : S3Stks) (hout : s.out = []) :
    s3StepIter (s.totalLen + 5)
      (mkS3Cfg (some (.drainAll res 0)) (false, false, false, none) s) =
    some (haltList s3TM (List.map (Equiv.refl Bool).invFun [res])) := by
  have d0 := run_drainOne res ⟨0, by decide⟩ s
  have d1 := run_drainOne res ⟨1, by decide⟩ { s with inp := [] }
  have d2 := run_drainOne res ⟨2, by decide⟩ { s with inp := [], uTmp := [] }
  have d3 := run_drainOne res ⟨3, by decide⟩ { s with inp := [], uTmp := [], aStk := [] }
  have d4 := run_drainOne res ⟨4, by decide⟩ { s with inp := [], uTmp := [], aStk := [], aTmp := [] }
  simp only [s3DrainStk, S3Stks.get, S3Stks.set, show (0 : ℕ) + 1 < 5 by decide,
    show (1 : ℕ) + 1 < 5 by decide, show (2 : ℕ) + 1 < 5 by decide,
    show (3 : ℕ) + 1 < 5 by decide, show ¬ (4 : ℕ) + 1 < 5 by decide,
    dite_true, dite_false] at d0 d1 d2 d3 d4
  have c1 := s3StepIter_trans d0 d1
  have c2 := s3StepIter_trans c1 d2
  have c3 := s3StepIter_trans c2 d3
  have c4 := s3StepIter_trans c3 d4
  have hsum : s.inp.length + 1 + (s.uTmp.length + 1) + (s.aStk.length + 1) +
      (s.aTmp.length + 1) + (s.mStk.length + 1) = s.totalLen + 5 := by
    dsimp only [S3Stks.totalLen]; omega
  rw [hsum] at c4
  exact c4.trans (by
    congr 1
    dsimp only [mkS3Cfg, haltList, s3TM]
    congr 1; funext k; cases k <;> (simp [S3Stks.get, hout]; try rfl))

private lemma run_decodeU :
    ∀ (u a acc : List Bool),
      s3StepIter (u.length + 1)
        (mkS3Cfg (some .decodeU) (false, false, false, none)
          { inp := delimit (bitEncode u) ++ bitEncode a, uTmp := acc }) =
      some (mkS3Cfg (some .decodeA) (false, false, false, none)
        { inp := bitEncode a, uTmp := u.reverse ++ acc }) := by
  intro u
  induction u with
  | nil =>
    intro a acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine s3StepIter_succ 0 _ _ ?_
    simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, delimit_bitEncode_nil,
      update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons b t ih =>
    intro a acc
    rw [List.length_cons]
    have hst : TM2.step s3Prog
        (mkS3Cfg (some .decodeU) (false, false, false, none)
          { inp := delimit (bitEncode (b :: t)) ++ bitEncode a, uTmp := acc }) =
      some (mkS3Cfg (some .decodeU) (false, false, false, none)
        { inp := delimit (bitEncode t) ++ bitEncode a, uTmp := b :: acc }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, delimit_bitEncode_cons,
        update_S3Stks_get, S3Stks.get, S3Stks.set]
    rw [s3StepIter_succ (t.length + 1) _ _ hst, ih a (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_decodeA :
    ∀ (a uRev acc : List Bool),
      s3StepIter (a.length + 1)
        (mkS3Cfg (some .decodeA) (false, false, false, none)
          { inp := bitEncode a, uTmp := uRev, aTmp := acc }) =
      some (mkS3Cfg (some .revU) (false, false, false, none)
        { uTmp := uRev, aTmp := a.reverse ++ acc }) := by
  intro a
  induction a with
  | nil =>
    intro uRev acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine s3StepIter_succ 0 _ _ ?_
    simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, bitEncode_list_nil,
      update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons b t ih =>
    intro uRev acc
    rw [List.length_cons]
    have hst : TM2.step s3Prog
        (mkS3Cfg (some .decodeA) (false, false, false, none)
          { inp := bitEncode (b :: t), uTmp := uRev, aTmp := acc }) =
      some (mkS3Cfg (some .decodeA) (false, false, false, none)
        { inp := bitEncode t, uTmp := uRev, aTmp := b :: acc }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, bitEncode_list_cons,
        update_S3Stks_get, S3Stks.get, S3Stks.set]
    rw [s3StepIter_succ (t.length + 1) _ _ hst, ih uRev (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revU :
    ∀ (l aRev acc : List Bool),
      s3StepIter (l.length + 1)
        (mkS3Cfg (some .revU) (false, false, false, none)
          { inp := acc, uTmp := l, aTmp := aRev }) =
      some (mkS3Cfg (some .revA) (false, false, false, none)
        { inp := l.reverse ++ acc, aTmp := aRev }) := by
  intro l
  induction l with
  | nil =>
    intro aRev acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine s3StepIter_succ 0 _ _ ?_
    simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons b t ih =>
    intro aRev acc
    rw [List.length_cons]
    have hst : TM2.step s3Prog
        (mkS3Cfg (some .revU) (false, false, false, none)
          { inp := acc, uTmp := b :: t, aTmp := aRev }) =
      some (mkS3Cfg (some .revU) (false, false, false, none)
        { inp := b :: acc, uTmp := t, aTmp := aRev }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
    rw [s3StepIter_succ (t.length + 1) _ _ hst, ih aRev (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revA :
    ∀ (l u acc : List Bool),
      s3StepIter (l.length + 1)
        (mkS3Cfg (some .revA) (false, false, false, none)
          { inp := u, aStk := acc, aTmp := l }) =
      some (mkS3Cfg (some .readM) (true, false, false, none)
        { inp := u, aStk := l.reverse ++ acc }) := by
  intro l
  induction l with
  | nil =>
    intro u acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine s3StepIter_succ 0 _ _ ?_
    simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons b t ih =>
    intro u acc
    rw [List.length_cons]
    have hst : TM2.step s3Prog
        (mkS3Cfg (some .revA) (false, false, false, none)
          { inp := u, aStk := acc, aTmp := b :: t }) =
      some (mkS3Cfg (some .revA) (false, false, false, none)
        { inp := u, aStk := b :: acc, aTmp := t }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
    rw [s3StepIter_succ (t.length + 1) _ _ hst, ih u (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_readM :
    ∀ (u a : List Bool) (k : ℕ),
      match s3Unary u with
      | none =>
        ∃ m' ≤ u.length + k,
          s3StepIter (u.length + 1)
            (mkS3Cfg (some .readM) (true, false, false, none)
              { inp := u, aStk := a, mStk := List.replicate k true }) =
          some (mkS3Cfg (some (.drainAll true 0)) (false, false, false, none)
            { aStk := a, mStk := List.replicate m' true })
      | some (m, rest) =>
        m + 1 + rest.length = u.length ∧
        s3StepIter (m + 1)
          (mkS3Cfg (some .readM) (true, false, false, none)
            { inp := u, aStk := a, mStk := List.replicate k true }) =
        some (mkS3Cfg (some .clauseLoop) (true, false, false, none)
          { inp := rest, aStk := a, mStk := List.replicate (m + k) true }) := by
  intro u
  induction u with
  | nil =>
    intro a k
    dsimp only [s3Unary]
    refine ⟨k, by omega, ?_⟩
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine s3StepIter_succ 0 _ _ ?_
    simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons b r ih =>
    intro a k
    cases b with
    | false =>
      change 0 + 1 + r.length = (false :: r).length ∧ _
      refine ⟨by simp; omega, ?_⟩
      rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine s3StepIter_succ 0 _ _ ?_
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
    | true =>
      have hst : TM2.step s3Prog
          (mkS3Cfg (some .readM) (true, false, false, none)
            { inp := true :: r, aStk := a, mStk := List.replicate k true }) =
        some (mkS3Cfg (some .readM) (true, false, false, none)
          { inp := r, aStk := a, mStk := List.replicate (k + 1) true }) := by
        simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get,
          S3Stks.get, S3Stks.set, List.replicate_succ]
      have hrec := ih a (k + 1)
      have hU : s3Unary (true :: r) = (s3Unary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hU]
      cases hr : s3Unary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨m', hm', hrun⟩
        refine ⟨m', by simp; omega, ?_⟩
        rw [List.length_cons, s3StepIter_succ (r.length + 1) _ _ hst]
        exact hrun
      | some p =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rcases hrec with ⟨hlen, hrun⟩
        refine ⟨by simp; omega, ?_⟩
        rw [show p.1 + 1 + 1 = (p.1 + 1) + 1 from rfl,
          s3StepIter_succ (p.1 + 1) _ _ hst, hrun]
        congr 3; congr 1; omega

private lemma run_litIdx (j : Fin 3) (a : List Bool) (acc clauseOk s : Bool) (m : ℕ) :
    ∀ (bs : List Bool) (d : ℕ),
      match s3Unary bs with
      | none =>
        ∃ d',
          s3StepIter (bs.length + 1)
            (mkS3Cfg (some (.litIdx j)) (acc, clauseOk, s, none)
              { inp := bs, aStk := a.drop d, aTmp := (a.take d).reverse,
                mStk := List.replicate m true }) =
          some (mkS3Cfg (some (.drainAll true 0)) (false, false, false, none)
            { aStk := a.drop d', aTmp := (a.take d').reverse, mStk := List.replicate m true })
      | some (v, rest) =>
        v + 1 + rest.length = bs.length ∧
        s3StepIter (v + 1)
          (mkS3Cfg (some (.litIdx j)) (acc, clauseOk, s, none)
            { inp := bs, aStk := a.drop d, aTmp := (a.take d).reverse,
              mStk := List.replicate m true }) =
        some (mkS3Cfg (some (.litRest j))
          (acc, clauseOk || (a[d + v]?.getD false == s), false, none)
          { inp := rest, aStk := a.drop (d + v), aTmp := (a.take (d + v)).reverse,
            mStk := List.replicate m true }) := by
  intro bs
  induction bs with
  | nil =>
    intro d
    dsimp only [s3Unary]
    refine ⟨d, ?_⟩
    rw [show ([] : List Bool).length + 1 = 1 from rfl]
    refine s3StepIter_succ 0 _ _ ?_
    simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons b r ih =>
    intro d
    cases b with
    | false =>
      change 0 + 1 + r.length = (false :: r).length ∧ _
      refine ⟨by simp; omega, ?_⟩
      rw [show (0 : ℕ) + 1 = 1 from rfl, add_zero]
      refine s3StepIter_succ 0 _ _ ?_
      rw [← drop_head?_eq_getElem? a d]
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
    | true =>
      have hst : TM2.step s3Prog
          (mkS3Cfg (some (.litIdx j)) (acc, clauseOk, s, none)
            { inp := true :: r, aStk := a.drop d, aTmp := (a.take d).reverse,
              mStk := List.replicate m true }) =
        some (mkS3Cfg (some (.litIdx j)) (acc, clauseOk, s, none)
          { inp := r, aStk := a.drop (d + 1), aTmp := (a.take (d + 1)).reverse,
            mStk := List.replicate m true }) := by
        cases hd : a.drop d with
        | nil =>
          have hge : a.length ≤ d := List.drop_eq_nil_iff.mp hd
          have ht1 : a.take (d + 1) = a.take d := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le hge]
          have hd1 : a.drop (d + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
          rw [ht1, hd1]
          simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
        | cons c t =>
          have hlt : d < a.length := by
            by_contra h; rw [List.drop_of_length_le (by omega)] at hd; cases hd
          have hc : a[d] = c := by
            have h1 := drop_head?_eq_getElem? a d
            rw [hd, List.head?_cons, List.getElem?_eq_getElem hlt] at h1
            injection h1 with h1; exact h1.symm
          have ht1 : (a.take (d + 1)).reverse = c :: (a.take d).reverse := by
            rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
              List.reverse_append, List.reverse_singleton, List.singleton_append, hc]
          have hd1 : a.drop (d + 1) = t := by
            have h := List.drop_add_one_eq_tail_drop (l := a) (i := d)
            rw [h, hd, List.tail_cons]
          rw [ht1, hd1]
          simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
      have hrec := ih (d + 1)
      have hU : s3Unary (true :: r) = (s3Unary r).map (fun p => (p.1 + 1, p.2)) := rfl
      rw [hU]
      cases hr : s3Unary r with
      | none =>
        rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
        rcases hrec with ⟨d', hrun⟩
        refine ⟨d', ?_⟩
        rw [List.length_cons, s3StepIter_succ (r.length + 1) _ _ hst]
        exact hrun
      | some p =>
        rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
        rcases hrec with ⟨hlen, hrun⟩
        refine ⟨by simp; omega, ?_⟩
        rw [show p.1 + 1 + 1 = (p.1 + 1) + 1 from rfl,
          s3StepIter_succ (p.1 + 1) _ _ hst, hrun]
        have heq : d + 1 + p.1 = d + (p.1 + 1) := by omega
        rw [heq]

private lemma run_litRest (j : Fin 3) (rest : List Bool) (m : ℕ) (acc clauseOk : Bool) :
    ∀ (l aAcc : List Bool),
      s3StepIter (l.length + 1)
        (mkS3Cfg (some (.litRest j)) (acc, clauseOk, false, none)
          { inp := rest, aStk := aAcc, aTmp := l, mStk := List.replicate m true }) =
      some (match j with
        | ⟨0, _⟩ => mkS3Cfg (some (.litSign 1)) (acc, clauseOk, false, none)
            { inp := rest, aStk := l.reverse ++ aAcc, mStk := List.replicate m true }
        | ⟨1, _⟩ => mkS3Cfg (some (.litSign 2)) (acc, clauseOk, false, none)
            { inp := rest, aStk := l.reverse ++ aAcc, mStk := List.replicate m true }
        | ⟨2, _⟩ => mkS3Cfg (some .clauseLoop) (acc && clauseOk, false, false, none)
            { inp := rest, aStk := l.reverse ++ aAcc, mStk := List.replicate m true }) := by
  intro l
  induction l with
  | nil =>
    intro aAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine s3StepIter_succ 0 _ _ ?_
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons c t ih =>
    intro aAcc
    rw [List.length_cons]
    have hst : TM2.step s3Prog
        (mkS3Cfg (some (.litRest j)) (acc, clauseOk, false, none)
          { inp := rest, aStk := aAcc, aTmp := c :: t, mStk := List.replicate m true }) =
      some (mkS3Cfg (some (.litRest j)) (acc, clauseOk, false, none)
        { inp := rest, aStk := c :: aAcc, aTmp := t, mStk := List.replicate m true }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
    rw [s3StepIter_succ (t.length + 1) _ _ hst, ih (c :: aAcc)]
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_oneLit (j : Fin 3) (a bs : List Bool) (m : ℕ) (acc clauseOk : Bool) :
    match s3Lit bs with
    | none =>
      ∃ t ≤ bs.length + 1, ∃ d',
        s3StepIter t
          (mkS3Cfg (some (.litSign j)) (acc, clauseOk, false, none)
            { inp := bs, aStk := a, mStk := List.replicate m true }) =
        some (mkS3Cfg (some (.drainAll true 0)) (false, false, false, none)
          { aStk := a.drop d', aTmp := (a.take d').reverse, mStk := List.replicate m true })
    | some ((s, v), rest) =>
      v + 2 + rest.length = bs.length ∧
      ∃ t ≤ (v + 2) + (a.length + 1),
        s3StepIter t
          (mkS3Cfg (some (.litSign j)) (acc, clauseOk, false, none)
            { inp := bs, aStk := a, mStk := List.replicate m true }) =
        some (match j with
          | ⟨0, _⟩ => mkS3Cfg (some (.litSign 1))
              (acc, clauseOk || (a[v]?.getD false == s), false, none)
              { inp := rest, aStk := a, mStk := List.replicate m true }
          | ⟨1, _⟩ => mkS3Cfg (some (.litSign 2))
              (acc, clauseOk || (a[v]?.getD false == s), false, none)
              { inp := rest, aStk := a, mStk := List.replicate m true }
          | ⟨2, _⟩ => mkS3Cfg (some .clauseLoop)
              (acc && (clauseOk || (a[v]?.getD false == s)), false, false, none)
              { inp := rest, aStk := a, mStk := List.replicate m true }) := by
  cases bs with
  | nil =>
    dsimp only [s3Lit]
    refine ⟨1, by simp, 0, ?_⟩
    simp only [List.drop_zero, List.take_zero, List.reverse_nil]
    refine s3StepIter_succ 0 _ _ ?_
    simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
  | cons s r =>
    dsimp only [s3Lit]
    have hst : TM2.step s3Prog
        (mkS3Cfg (some (.litSign j)) (acc, clauseOk, false, none)
          { inp := s :: r, aStk := a, mStk := List.replicate m true }) =
      some (mkS3Cfg (some (.litIdx j)) (acc, clauseOk, s, none)
        { inp := r, aStk := a, mStk := List.replicate m true }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
    have hidx := run_litIdx j a acc clauseOk s m r 0
    simp only [List.drop_zero, List.take_zero, List.reverse_nil, zero_add] at hidx
    cases hu : s3Unary r with
    | none =>
      rw [hu] at hidx; dsimp only [Option.map_none] at hidx ⊢
      rcases hidx with ⟨d', hrun⟩
      refine ⟨r.length + 2, by simp, d', ?_⟩
      rw [show r.length + 2 = (r.length + 1) + 1 from rfl,
        s3StepIter_succ (r.length + 1) _ _ hst]
      exact hrun
    | some p =>
      rw [hu] at hidx; dsimp only [Option.map_some] at hidx ⊢
      rcases hidx with ⟨hlen, hrun⟩
      have hrest := run_litRest j p.2 m acc (clauseOk || (a[p.1]?.getD false == s))
        (a.take p.1).reverse (a.drop p.1)
      simp only [List.reverse_reverse, List.take_append_drop, List.length_reverse] at hrest
      have s1 := s3StepIter_succ (p.1 + 1) _ _ hst
      rw [hrun] at s1
      have s2 := s3StepIter_trans s1 hrest
      have htk : (a.take p.1).length ≤ a.length := by simp
      exact ⟨by simp; omega, _, by omega, s2⟩

private lemma run_clauseLoop (a : List Bool) :
    ∀ (m : ℕ) (bs : List Bool) (acc : Bool),
      ∃ t ≤ bs.length + 3 * m * (a.length + 1) + m + 2,
        ∃ (stF : S3Stks), stF.out = [] ∧ stF.totalLen ≤ bs.length + a.length + m ∧
          s3StepIter t
            (mkS3Cfg (some .clauseLoop) (acc, false, false, none)
              { inp := bs, aStk := a, mStk := List.replicate m true }) =
          some (mkS3Cfg (some (.drainAll (s3Clauses a m bs acc) 0))
            (false, false, false, none) stF) := by
  intro m
  induction m with
  | zero =>
    intro bs acc
    have hst0 : TM2.step s3Prog
        (mkS3Cfg (some .clauseLoop) (acc, false, false, none)
          { inp := bs, aStk := a, mStk := [] }) =
      some (mkS3Cfg (some .checkEnd) (acc, false, false, none)
        { inp := bs, aStk := a }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get, S3Stks.get, S3Stks.set]
    cases bs with
    | nil =>
      have hst1 : TM2.step s3Prog
          (mkS3Cfg (some .checkEnd) (acc, false, false, none) { aStk := a }) =
        some (mkS3Cfg (some (.drainAll acc 0)) (false, false, false, none) { aStk := a }) := by
        cases acc <;>
          simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, S3Stks.get]
      have c := s3StepIter_succ 1 _ _ hst0; rw [s3StepIter_succ 0 _ _ hst1] at c
      exact ⟨2, by simp, { aStk := a }, rfl, by simp [S3Stks.totalLen], c⟩
    | cons b r =>
      have hst1 : TM2.step s3Prog
          (mkS3Cfg (some .checkEnd) (acc, false, false, none) { inp := b :: r, aStk := a }) =
        some (mkS3Cfg (some (.drainAll true 0)) (false, false, false, none)
          { inp := b :: r, aStk := a }) := by
        simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, S3Stks.get]
      have c := s3StepIter_succ 1 _ _ hst0; rw [s3StepIter_succ 0 _ _ hst1] at c
      exact ⟨2, by simp, { inp := b :: r, aStk := a }, rfl, by simp [S3Stks.totalLen], c⟩
  | succ m ih =>
    intro bs acc
    have hst0 : TM2.step s3Prog
        (mkS3Cfg (some .clauseLoop) (acc, false, false, none)
          { inp := bs, aStk := a, mStk := List.replicate (m + 1) true }) =
      some (mkS3Cfg (some (.litSign 0)) (acc, false, false, none)
        { inp := bs, aStk := a, mStk := List.replicate m true }) := by
      simp [TM2.step, s3Prog, TM2.stepAux, mkS3Cfg, update_S3Stks_get,
        S3Stks.get, S3Stks.set, List.replicate_succ]
    have hL1 := run_oneLit 0 a bs m acc false
    have hCl : s3Clauses a (m + 1) bs acc =
        match s3Lit bs with
        | none => true
        | some (l1, r1) =>
          match s3Lit r1 with
          | none => true
          | some (l2, r2) =>
            match s3Lit r2 with
            | none => true
            | some (l3, r3) =>
              s3Clauses a m r3 (acc && ((a[l1.2]?.getD false == l1.1) ||
                (a[l2.2]?.getD false == l2.1) || (a[l3.2]?.getD false == l3.1))) := rfl
    rw [hCl]
    cases hl1 : s3Lit bs with
    | none =>
      rw [hl1] at hL1; dsimp only at hL1 ⊢
      rcases hL1 with ⟨t1, ht1, d', hrun1⟩
      have s1 := s3StepIter_succ t1 _ _ hst0; rw [hrun1] at s1
      have hdlen : (a.drop d').length + (a.take d').length = a.length := by
        rw [add_comm, ← List.length_append, List.take_append_drop]
      refine ⟨t1 + 1, by omega,
        { aStk := a.drop d', aTmp := (a.take d').reverse, mStk := List.replicate m true },
        rfl, ?_, s1⟩
      simp only [S3Stks.totalLen, List.length_nil, List.length_reverse, List.length_replicate]
      omega
    | some p1 =>
      rcases p1 with ⟨⟨s1, v1⟩, r1⟩
      rw [hl1] at hL1; dsimp only [Bool.false_or] at hL1 ⊢
      rcases hL1 with ⟨hlen1, t1, ht1, hrun1⟩
      have c1 := s3StepIter_succ t1 _ _ hst0; rw [hrun1] at c1
      set ok1 := (a[v1]?.getD false == s1)
      have hL2 := run_oneLit 1 a r1 m acc ok1
      cases hl2 : s3Lit r1 with
      | none =>
        rw [hl2] at hL2; dsimp only at hL2 ⊢
        rcases hL2 with ⟨t2, ht2, d', hrun2⟩
        have c2 := s3StepIter_trans c1 hrun2
        have hdlen : (a.drop d').length + (a.take d').length = a.length := by
          rw [add_comm, ← List.length_append, List.take_append_drop]
        refine ⟨_, ?_,
          { aStk := a.drop d', aTmp := (a.take d').reverse, mStk := List.replicate m true },
          rfl, ?_, c2⟩
        · have : 3 * (m + 1) * (a.length + 1) = 3 * m * (a.length + 1) + 3 * (a.length + 1) := by ring
          omega
        · simp only [S3Stks.totalLen, List.length_nil, List.length_reverse, List.length_replicate]
          omega
      | some p2 =>
        rcases p2 with ⟨⟨s2, v2⟩, r2⟩
        rw [hl2] at hL2; dsimp only at hL2 ⊢
        rcases hL2 with ⟨hlen2, t2, ht2, hrun2⟩
        have c2 := s3StepIter_trans c1 hrun2
        set ok12 := ok1 || (a[v2]?.getD false == s2)
        have hL3 := run_oneLit 2 a r2 m acc ok12
        cases hl3 : s3Lit r2 with
        | none =>
          rw [hl3] at hL3; dsimp only at hL3 ⊢
          rcases hL3 with ⟨t3, ht3, d', hrun3⟩
          have c3 := s3StepIter_trans c2 hrun3
          have hdlen : (a.drop d').length + (a.take d').length = a.length := by
            rw [add_comm, ← List.length_append, List.take_append_drop]
          refine ⟨_, ?_,
            { aStk := a.drop d', aTmp := (a.take d').reverse, mStk := List.replicate m true },
            rfl, ?_, c3⟩
          · have : 3 * (m + 1) * (a.length + 1) = 3 * m * (a.length + 1) + 3 * (a.length + 1) := by ring
            omega
          · simp only [S3Stks.totalLen, List.length_nil, List.length_reverse, List.length_replicate]
            omega
        | some p3 =>
          rcases p3 with ⟨⟨s3, v3⟩, r3⟩
          rw [hl3] at hL3; dsimp only at hL3 ⊢
          rcases hL3 with ⟨hlen3, t3, ht3, hrun3⟩
          have c3 := s3StepIter_trans c2 hrun3
          obtain ⟨trec, htrec, stF, houtF, hlenF, hrecRun⟩ :=
            ih r3 (acc && (ok12 || (a[v3]?.getD false == s3)))
          have c4 := s3StepIter_trans c3 hrecRun
          refine ⟨_, ?_, stF, houtF, by omega, c4⟩
          have : 3 * (m + 1) * (a.length + 1) = 3 * m * (a.length + 1) + 3 * (a.length + 1) := by ring
          omega

private noncomputable def s3TimePoly : Polynomial ℕ :=
  Polynomial.C 3 * Polynomial.X * (Polynomial.X + Polynomial.C 1) +
  Polynomial.C 10 * Polynomial.X + Polynomial.C 25

private lemma s3_exists_steps (ua : List Bool × List Bool) :
    ∃ t ≤ s3TimePoly.eval (bitEncode ua).length,
      s3StepIter t (initList s3TM (List.map (Equiv.refl Bool).invFun (bitEncode ua))) =
      some (haltList s3TM (List.map (Equiv.refl Bool).invFun [s3Ver ua])) := by
  rcases ua with ⟨u, a⟩
  set N := (bitEncode (u, a)).length
  have hN : N = 6 * u.length + 1 + 3 * a.length := bitEncode_pair_len u a
  have hinit : initList s3TM (List.map (Equiv.refl Bool).invFun (bitEncode (u, a))) =
      mkS3Cfg (some .decodeU) (false, false, false, none)
        { inp := delimit (bitEncode u) ++ bitEncode a } := by
    dsimp only [initList, mkS3Cfg, s3TM]
    congr 1; funext k; cases k <;> simp [S3Stks.get, bitEncode_pair]
  have s1 := run_decodeU u a []
  simp only [List.append_nil] at s1
  have s2 := run_decodeA a u.reverse []
  simp only [List.append_nil] at s2
  have s3 := run_revU u.reverse a.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s3
  have s4 := run_revA a.reverse u []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s4
  have c1 := s3StepIter_trans s1 s2
  have c2 := s3StepIter_trans c1 s3
  have c3 := s3StepIter_trans c2 s4
  have hrm := run_readM u a 0
  simp only [List.replicate_zero, add_zero] at hrm
  have hpoly : s3TimePoly.eval N = 3 * N * (N + 1) + 10 * N + 25 := by
    simp only [s3TimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  dsimp only [s3Ver]
  cases hu : s3Unary u with
  | none =>
    rw [hu] at hrm; dsimp only at hrm ⊢
    rcases hrm with ⟨m', hm', hrunM⟩
    set stF : S3Stks := { aStk := a, mStk := List.replicate m' true }
    have hd := run_drainAll true stF rfl
    have c4 := s3StepIter_trans c3 hrunM
    have c5 := s3StepIter_trans c4 hd
    rw [← hinit] at c5
    refine ⟨_, ?_, c5⟩
    rw [hpoly]
    simp only [stF, S3Stks.totalLen, List.length_nil, List.length_replicate]
    omega
  | some p =>
    rcases p with ⟨m, rest⟩
    rw [hu] at hrm; dsimp only at hrm ⊢
    rcases hrm with ⟨hlenM, hrunM⟩
    obtain ⟨tc, htc, stF, houtF, hlenF, hrunC⟩ := run_clauseLoop a m rest true
    have hd := run_drainAll (s3Clauses a m rest true) stF houtF
    have c4 := s3StepIter_trans c3 hrunM
    have c5 := s3StepIter_trans c4 hrunC
    have c6 := s3StepIter_trans c5 hd
    rw [← hinit] at c6
    refine ⟨_, ?_, c6⟩
    rw [hpoly]
    have hmul : 3 * m * (a.length + 1) ≤ 3 * N * (N + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
    omega

private noncomputable def s3Computable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      s3Ver where
  tm := s3TM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := s3TimePoly
  outputsFun ua :=
    { steps := (s3_exists_steps ua).choose
      evals_in_steps := (s3_exists_steps ua).choose_spec.2
      steps_le_m := (s3_exists_steps ua).choose_spec.1 }

end OMA.PneNPR17H1R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R17_H1_R1.H1 :=
  ⟨OMA.PneNPR17H1R1H1.s3Computable⟩
