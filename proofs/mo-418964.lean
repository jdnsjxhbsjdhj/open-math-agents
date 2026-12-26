import OMAStatements.S_mo_418964

-- Credit: @MonMothma1ABY
-- Source: https://mathoverflow.net/questions/418964
-- Original statement and first proof by @Kay0k1.
-- See markvs's answer at https://mathoverflow.net/a/419473 for the subgroup description.

/-!
Use the left action of the full matrix group on itself. The four sectors
include the boundary rays, so ping-pong works without constructing a
subgroup action on vectors. For generation, a lexicographic descent
handles the upper unitriangular case by the same elementary row moves.
-/

open Matrix OMA.S_mo_418964

namespace DirectSanov

abbrev Mat := SpecialLinearGroup (Fin 2) ℤ

/-- On the group itself, split the first column into four half-open sectors.
The boundary directions are assigned asymmetrically, so no parity restriction
on the columns is necessary. -/
def X (i : Fin 2) : Set Mat := {g |
  let x := g.1 0 0
  let y := g.1 1 0
  if i = 0 then 0 < y ∧ y ≤ x ∨ x ≤ y ∧ y < 0
  else 0 < x ∧ x < y ∨ y < x ∧ x < 0}

def Y (i : Fin 2) : Set Mat := {g |
  let x := g.1 0 0
  let y := g.1 1 0
  if i = 0 then 0 ≤ y ∧ y < -x ∨ -x < y ∧ y ≤ 0
  else 0 ≤ x ∧ x ≤ -y ∨ -y ≤ x ∧ x ≤ 0}

lemma free : Function.Injective wordMap := by
  have nz (g : Mat) : g.1 0 0 ≠ 0 ∨ g.1 1 0 ≠ 0 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    by_contra! hc
    simp [hc.1,hc.2] at h
  refine FreeGroup.injective_lift_of_ping_pong ![A,B] X Y ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨A*B, Or.inl ⟨by decide,by decide⟩⟩
    · exact ⟨B, Or.inl ⟨by decide,by decide⟩⟩
  · intro i j ne
    rw [Function.onFun, Set.disjoint_left]
    intro g
    fin_cases i <;> fin_cases j <;> simp [X] at * <;> omega
  · intro i j ne
    rw [Function.onFun, Set.disjoint_left]
    intro g
    fin_cases i <;> fin_cases j <;> simp [Y] at * <;> omega
  · intro i j
    rw [Set.disjoint_left]
    intro g
    fin_cases i <;> fin_cases j <;> simp [X,Y] <;> omega
  all_goals
    intro i w hw
    obtain ⟨g,hg,rfl⟩ := Set.mem_smul_set.mp hw
    have := nz g
    fin_cases i
  all_goals
    first | change A*g ∈ X 0 | change B*g ∈ X 1 | change A⁻¹*g ∈ Y 0 | change B⁻¹*g ∈ Y 1
    simp [X,Y,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at hg ⊢
    norm_num [A,B]
    omega

lemma inside : Set.range wordMap ⊆ sanov := by
  have stable (w : FreeGroup (Fin 2)) : ∀ y ∈ sanov, wordMap w * y ∈ sanov := by
    induction w with
    | C1 => simp
    | mul a b ha hb =>
      intro y hy
      rw [map_mul, mul_assoc]
      exact ha _ (hb y hy)
    | of i | inv_of i _ =>
      intro y hy
      fin_cases i <;>
        simp [wordMap, sanov, adjugate_fin_two,
          Matrix.mul_apply, Fin.sum_univ_two] at hy ⊢ <;>
        norm_num [A, B] <;> omega
  rintro _ ⟨w, rfl⟩
  simpa using stable w 1 (by norm_num [sanov, Matrix.one_apply])

/-- First decrease the sum of absolute values in the first column.
Once the lower entry is zero, decrease the absolute upper right entry. -/
lemma generate (g : Mat) (hg : g ∈ sanov) : g ∈ wordMap.range := by
  have ha : A ∈ wordMap.range := ⟨FreeGroup.of 0, by simp [wordMap]⟩
  have hb : B ∈ wordMap.range := ⟨FreeGroup.of 1, by simp [wordMap]⟩
  have aa := wordMap.range.inv_mem ha
  have bb := wordMap.range.inv_mem hb
  simp [sanov] at hg
  by_cases hc : g.1 1 0 = 0
  · have det := g.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at det
    have left := Int.eq_one_or_neg_one_of_mul_eq_one det
    have hx : g.1 0 0 = 1 := by omega
    rw [hx, one_mul] at det
    by_cases hz : g.1 0 1 = 0
    · have e : g = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hx,hc,hz,det]
      exact e.symm ▸ wordMap.range.one_mem
    by_cases hp : 0 < g.1 0 1
    · exact (wordMap.range.mul_mem_cancel_left aa).mp (generate _ (by
        simp [sanov,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
        norm_num [A]
        omega))
    · exact (wordMap.range.mul_mem_cancel_left ha).mp (generate _ (by
        simp [sanov,Matrix.mul_apply,Fin.sum_univ_two]
        norm_num [A]
        omega))
  by_cases abs : (g.1 0 0).natAbs < (g.1 1 0).natAbs <;>
    by_cases sign : (0 < g.1 0 0 ↔ 0 < g.1 1 0)
  · refine (wordMap.range.mul_mem_cancel_left bb).mp (generate _ ?_)
    simp [sanov,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num [B]
    omega
  · refine (wordMap.range.mul_mem_cancel_left hb).mp (generate _ ?_)
    simp [sanov,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num [B]
    omega
  · refine (wordMap.range.mul_mem_cancel_left aa).mp (generate _ ?_)
    simp [sanov,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num [A]
    omega
  · refine (wordMap.range.mul_mem_cancel_left ha).mp (generate _ ?_)
    simp [sanov,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num [A]
    omega
termination_by ((g.1 0 0).natAbs + (g.1 1 0).natAbs, (g.1 0 1).natAbs)
decreasing_by
  all_goals
    simp_wf
    simp [adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    norm_num [A,B]
    simp [sanov] at hg
    first
    | apply Prod.Lex.left; omega
    | simp [hc]
      apply Prod.Lex.right
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero, hx, one_mul] at det
      omega

end DirectSanov

open DirectSanov

theorem OMA.solution : type_of% @OMA.S_mo_418964.main := by
  exact ⟨free, Set.Subset.antisymm inside (fun g hg => generate g hg)⟩

