import OMAReductions.R_Erdos830_erdos_830_parts_i_R2
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H3 := by
  classical
  intro h0 hstep
  let s : Set (ℕ × ℕ) := {(a, b) | IsAmicable a b}
  obtain ⟨p, hp⟩ := h0
  let f : {p : ℕ × ℕ // p ∈ s} → {p : ℕ × ℕ // p ∈ s} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hlt (x : {p : ℕ × ℕ // p ∈ s}) :
      x.1.1 + x.1.2 < (f x).1.1 + (f x).1.2 :=
    (Classical.choose_spec (hstep x.1 x.2)).2
  let q : {p : ℕ × ℕ // p ∈ s} := ⟨p, hp⟩
  have hm : StrictMono fun n => (f^[n] q).1.1 + (f^[n] q).1.2 := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hlt (f^[n] q)
  have hi : Function.Injective fun n => (f^[n] q).1 := by
    intro i j hij
    apply hm.injective
    simpa using congrArg (fun p : ℕ × ℕ => p.1 + p.2) hij
  exact Set.infinite_of_injective_forall_mem hi (fun n => (f^[n] q).2)
