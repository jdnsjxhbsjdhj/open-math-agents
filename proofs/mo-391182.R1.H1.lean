import OMAReductions.R_mo_391182_R1

-- Step mo-391182.R1.H1
-- Credit: @qixingyiguan
-- The reduction algorithm below follows @para1lel's private prim_reduce
-- proof in the parent reduction mo-391182.R1.

section

open FreeGroup Primrec

/-- `reduce` is literally a `List.rec`, so `list_rec` applies up to unfolding. -/
private theorem prim_reduce : Primrec (reduce (α := Fin 2)) :=
  (list_rec .id (const []) ((list_casesOn (snd.comp snd) (list_cons.comp fst (const []))
    (Primrec.ite ((dom_finite fun q : (Fin 2 × Bool) × (Fin 2 × Bool) =>
      decide (q.1.1 = q.2.1 ∧ q.1.2 = !q.2.2)).primrecPred.comp ((fst.comp fst).pair (fst.comp snd)))
      (snd.comp snd) (list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd)
        (snd.comp snd)))).to₂).comp snd).to₂).of_eq fun _ => by rfl

/-- If the states of all suffixes satisfy P, the same holds after free reduction.
A cancellation at the head simply skips a state of the reduced tail. -/
private theorem safe_reduce (P : FreeGroup (Fin 2) → Prop) w (hw : ∀ n, P (mk (List.drop n w))) :
    ∀ n, P (mk ((reduce w).drop n)) := by
  induction w with
  | nil => exact hw
  | cons a w ih =>
    have tail := ih fun n => hw (n+1)
    rintro (_ | n)
    · rw [List.drop_zero, reduce.self]
      exact hw 0
    rw [reduce.cons]
    revert tail
    cases reduce w with
    | nil => exact fun h => h n
    | cons b v =>
      dsimp only
      split_ifs <;> intro h
      exacts [h (n+2), h n]

/-- Use the right-to-left action on cosets, represented by their membership tests.
Only the suffixes of the six signed generator words are needed; the overflow state
is absorbing, a successful run stores the true coset, and a run on the finite core
always succeeds. -/
theorem OMA.solution : OMA.R_mo_391182_R1.H1 := by
  intro f
  classical
  let H := (lift f).range
  let C (x y : FreeGroup (Fin 2)) := y * x ∈ H
  let block (p : Fin 3 × Bool) := lift f (bif p.2 then of p.1 else (of p.1)⁻¹)
  let S := Finset.univ.biUnion fun a => ((block a).toWord.tails.map fun v => C (mk v)).toFinset
  have mem a v (h : v <:+ (block a).toWord) : C (mk v) ∈ S := Finset.mem_biUnion.2
    ⟨a, Finset.mem_univ _, List.mem_toFinset.2 (List.mem_map_of_mem ((List.mem_tails _ _).2 h))⟩
  have start : C (mk []) ∈ S := mem (0, true) [] List.nil_suffix
  have bounded : ∀ x ∈ H, ∀ n, C (mk (x.toWord.drop n)) ∈ S := by
    rintro _ ⟨z, rfl⟩
    induction z using FreeGroup.induction_on with
    | C1 => simpa using start
    | of i => exact fun _ => mem (i, true) _ (List.drop_suffix _ _)
    | inv_of i _ => exact fun _ => mem (i, false) _ (List.drop_suffix _ _)
    | mul x y hx hy =>
      rw [_root_.map_mul, toWord_mul]
      refine safe_reduce (C · ∈ S) _ fun n => ?_
      by_cases hn : n ≤ (lift f x).toWord.length
      · rw [List.drop_append_of_le_length hn, ← mul_mk, mk_toWord]
        simpa only [C, ← mul_assoc, H.mul_mem_cancel_right ⟨y, rfl⟩] using hx n
      · rw [List.drop_append, List.drop_of_length_le (le_of_not_ge hn), List.nil_append]
        exact hy _
  let : Primcodable ↥S := Primcodable.ofEquiv _ S.equivFin
  let : Fintype (Option ↥S) := ⟨insert none (Finset.univ.image some), by rintro (_ | _) <;> simp⟩
  let shift a (p : FreeGroup (Fin 2) → Prop) y := p (y * mk [a])
  let step a (q : Option ↥S) : Option ↥S :=
    q.bind fun s => if h : shift a s.1 ∈ S then some ⟨_, h⟩ else none
  let run := List.foldr step (some ⟨_, start⟩)
  have advance a v : shift a (C (mk v)) = C (mk (a :: v)) :=
    funext fun y => congrArg (· ∈ H) (mul_assoc y _ _)
  have sound w : ∀ q ∈ run w, q.1 = C (mk w) := by
    induction w with
    | nil => rintro _ ⟨⟩; rfl
    | cons a w ih =>
      intro q e
      obtain ⟨s, h, e⟩ := Option.bind_eq_some_iff.1 e
      rw [ih s h, advance] at e
      split at e <;> cases e
      rfl
  have complete w (hw : ∀ n, C (mk (List.drop n w)) ∈ S) : run w = some ⟨_, hw 0⟩ := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      show step a (run w) = _
      rw [ih fun n => hw (n+1)]
      simp only [step, Option.bind_some, advance]
      exact dif_pos (hw 0)
  refine ((dom_finite fun q : Option ↥S => decide (∃ s ∈ q, s.1 1)).comp ((list_foldr .id (const _)
    ((dom_finite (Function.uncurry step)).comp snd).to₂).comp
      prim_reduce)).to_comp.computablePred.of_eq fun w =>
        ⟨?_, fun h => ⟨_, complete _ (bounded _ h), ?_⟩⟩
  · rintro ⟨s, e, h⟩
    rw [sound _ _ e] at h
    simpa [C, H, reduce.self] using h
  · simpa [C, H, reduce.self] using h

end
