import OMAStatements.S_mo_432190
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432190.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g df dg s hf hg hfs hgs
    exact ⟨hf.mul hg, by field_simp [hfs, hgs]⟩
  · intro f df s k hf hfs
    refine ⟨hf.inv hfs, by field_simp [hfs], ?_⟩
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hfs]
  · intro ι S f df s hS
    classical
    have hhd : HasDerivAt (fun z ↦ ∏ i ∈ S, f i z)
        ((∏ i ∈ S, f i s) * ∑ i ∈ S, df i / f i s) s := by
      induction S using Finset.induction_on with
      | empty => simpa using hasDerivAt_const s (1 : ℂ)
      | @insert a T ha ih =>
        have ha_hd := (hS a (Finset.mem_insert_self a T)).1
        have ha_ne := (hS a (Finset.mem_insert_self a T)).2
        have hT := ih (fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))
        have hT_ne : (∏ i ∈ T, f i s) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hS i (Finset.mem_insert_of_mem hi)).2
        have hmul := ha_hd.mul hT
        have hfn : (fun z ↦ ∏ i ∈ insert a T, f i z) =
            (fun z ↦ f a z * ∏ i ∈ T, f i z) := by
          funext z; exact Finset.prod_insert ha
        rw [hfn, Finset.prod_insert ha, Finset.sum_insert ha]
        refine hmul.congr_deriv ?_
        symm
        rw [mul_add]
        congr 1
        · field_simp [ha_ne]
        · ring
    have hPne : (∏ i ∈ S, f i s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hS i hi).2
    refine ⟨hhd, ?_⟩
    rw [hhd.deriv, mul_div_cancel_left₀ _ hPne]
