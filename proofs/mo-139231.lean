import OMAStatements.S_mo_139231
import Mathlib

open CategoryTheory OMA.S_mo_139231

theorem OMA.solution : type_of% @OMA.S_mo_139231.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y f
    induction f using Quotient.inductionOn with | h A => rfl
  · intro X Y Z f g
    induction f using Quotient.inductionOn with | h A =>
    induction g using Quotient.inductionOn with | h B =>
    apply Quotient.sound
    exact ⟨
      { toFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩
        invFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl },
      fun _ => rfl, fun _ => rfl⟩
  · intro E
    refine ⟨?_, ?_, ?_⟩
    · rintro X Y A B ⟨e, hl, hr⟩
      have h1 : A.left = B.left ∘ e := funext fun s => (hl s).symm
      have h2 : A.right = B.right ∘ e := funext fun s => (hr s).symm
      unfold rawPullPush
      rw [h1, h2, E.pull_comp, E.push_comp]
      ext x
      have h := DFunLike.congr_fun (E.push_pull_equiv e) (E.pull B.left x)
      exact congrArg (E.push B.right) h
    · intro X
      change (E.push id).comp (E.pull id) = _
      rw [E.pull_id, E.push_id]
      rfl
    · intro X Y Z A B
      change (E.push (B.right ∘ fun p : { q : A.S × B.S // A.right q.1 = B.left q.2 } => p.1.2)).comp
        (E.pull (A.left ∘ fun p : { q : A.S × B.S // A.right q.1 = B.left q.2 } => p.1.1)) = _
      rw [E.pull_comp, E.push_comp]
      ext x
      have h := DFunLike.congr_fun (E.beck_chevalley A.right B.left) (E.pull A.left x)
      exact congrArg (E.push B.right) h
  · intro S T Y _ _ _ _ r l α t
    change ∑ p ∈ Finset.univ.filter
        (fun p : { q : S × T // r q.1 = l q.2 } => p.1.2 = t), α p.1.1 =
      ∑ s ∈ Finset.univ.filter (fun s => r s = l t), α s
    refine Finset.sum_bij (fun p _ => p.1.1) ?_ ?_ ?_ ?_
    · rintro ⟨⟨s, t'⟩, h⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      subst hp
      exact h
    · rintro ⟨⟨s, t'⟩, h⟩ hp ⟨⟨s2, t2⟩, h2⟩ hp2 he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp2 he
      subst hp he hp2
      rfl
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨⟨(s, t), hs⟩, by simp, rfl⟩
    · intro _ _
      rfl
