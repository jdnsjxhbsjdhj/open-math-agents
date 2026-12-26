import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1

-- Step Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction Constant14.c14_upper_bound.R1.H2.R1.H2.R1
-- Credit: @wholien
-- H4 := ∀ table : Fin 230 → Fin 2 → Fin 231 × Fin 2 × Dir,     let M : Machine (Fin 2) (Fin 230) := fun q b =>       let (target, written, dir) := table q b       some ((if h : target.val < 230 then some ⟨target.val, h⟩ else none), .write written dir)     let step : (Fin 231 × (ℤ → Fin 2)) → Option (Fin 231 × (ℤ → Fin 2)) := fun c =>       if h : c.1.val < 230 then         let (target, written, dir) := table ⟨c.1.val, h⟩ (c.2 0)         let offset : ℤ := match dir with | .left => -1 | .right => 1         some (target, fun i => Function.update c.2 0 written (i + offset))       else none     M.IsHalting ↔ ∃ k : ℕ, (fun c => Option.bind c step)^[k + 1] (some (0, fun _ => 0)) = none

open Turing BusyBeaver

private def label : Option (Fin 230) → Fin 231
  | none => 230
  | some q => q.castSucc

private def encode (c : Cfg (Fin 2) (Fin 230)) : Fin 231 × (ℤ → Fin 2) :=
  (label c.q, c.tape.nth)

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1.H4 := by
  intro table M step
  have recover (q : Fin 231) :
      label (if h : q.val < 230 then some ⟨q.val, h⟩ else none) = q := by
    split
    · rfl
    · apply Fin.ext
      change 230 = q.val
      omega
  have sim (c : Cfg (Fin 2) (Fin 230)) : (M.step c).map encode = step (encode c) := by
    rcases c with ⟨_ | q, t⟩
    · rfl
    simp only [Machine.step, M, step, encode, label, Fin.val_castSucc, dif_pos q.isLt,
      Fin.eta, Tape.nth_zero]
    generalize table q t.head = v
    obtain ⟨u, b, d⟩ := v
    simp only [Option.map_some, encode, recover, Option.some.injEq, Prod.mk.injEq, true_and]
    funext i
    cases d <;> simp [Tape.move_left_nth, Tape.move_right_nth, Tape.write_nth,
      Function.update_apply, sub_eq_add_neg]
  have run (n : ℕ) : (M.multiStep (Machine.init []) n).map encode =
      (fun c => Option.bind c step)^[n] (some (0, fun _ => 0)) := by
    induction n with
    | zero =>
      suffices (Tape.mk₁ ([] : List (Fin 2))).nth = fun _ => 0 by
        exact congrArg (fun f => some ((0 : Fin 231), f)) this
      funext i
      match i with
      | .ofNat 0 => rfl
      | .ofNat (n+1) | .negSucc n =>
        change (ListBlank.mk ([] : List (Fin 2))).nth n = 0
        simp [ListBlank.nth_mk]
    | succ n ih =>
      rw [Machine.multiStep_succ, Function.iterate_succ', Function.comp_apply, ← ih]
      cases M.multiStep (Machine.init []) n with
      | none => rfl
      | some c => exact sim c
  rw [Machine.isHalting_iff_exists_haltsAt]
  exact exists_congr fun n => by rw [← run, Option.map_eq_none_iff]; rfl
