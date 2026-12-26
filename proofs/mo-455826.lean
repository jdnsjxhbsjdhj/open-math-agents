import OMAStatements.S_mo_455826
import Mathlib
-- mo-455826 2026-12-25T13:32:10Z e04ee2c22aa4a170ee20e05982e89a52cdc11816
-- Model: GPT-6
open MvPolynomial OMA.S_mo_455826 Finset
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_455826.main := by
  classical
  intro K _ n hn W
  have line (u : Fin n → Fin 3 → K) (a : Fin n → Fin 3) (i : Fin n) (x : Fin 3) :
      (∏ j, u j (Function.update a i x j)) =
        u i x * ∏ j ∈ univ.erase i, u j (a j) := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have eqC (z : (Fin n → Fin 3) → K) (i : Fin n) (a : Fin n → Fin 3) :
      eval z (cub W i a) = 0 ↔ (W i).toProjective.Equation (fun x => z (Function.update a i x)) := by
    rw [cub, eval_rename]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i a b
    exact ((isHomogeneous_X K a).mul (isHomogeneous_X K b)).sub
      ((isHomogeneous_X K _).mul (isHomogeneous_X K _))
  · intro i a
    unfold cub
    apply IsHomogeneous.rename_isHomogeneous
    have Xh := isHomogeneous_X (σ := Fin 3) K
    have Ch := isHomogeneous_C (R := K) (Fin 3)
    exact ((((Xh 1).pow 2).mul (Xh 2)).add ((((Ch _).mul (Xh 0)).mul (Xh 1)).mul (Xh 2)) |>.add
      (((Ch _).mul (Xh 1)).mul ((Xh 2).pow 2))).sub
      (((((Xh 0).pow 3).add (((Ch _).mul ((Xh 0).pow 2)).mul (Xh 2))).add
        (((Ch _).mul (Xh 0)).mul ((Xh 2).pow 2))).add ((Ch _).mul ((Xh 2).pow 3)))
  · intro z hz
    constructor
    · rintro ⟨hq,hc⟩
      obtain ⟨b,hb⟩ := Function.ne_iff.mp hz
      change z b ≠ 0 at hb
      simp only [quad, map_sub, map_mul, eval_X, sub_eq_zero] at hq
      let k : Fin n := ⟨0,hn⟩
      let d : Fin n → K := fun i => if i = k then z b else 1
      have hd (i) : d i / z b ≠ 0 := div_ne_zero (by unfold d; split <;> simp [hb]) hb
      refine ⟨fun i => (d i / z b) • (fun x => z (Function.update b i x)), ?_, ?_⟩
      · intro i
        refine ⟨?_, ((W i).toProjective.equation_smul _ (isUnit_iff_ne_zero.mpr (hd i))).mpr
          ((eqC z i b).mp (hc i b))⟩
        intro h
        have h' := congrFun h (b i)
        simp [Pi.smul_apply, smul_eq_mul, hb, d] at h'
        split at h'
        · exact hb h'
        · exact one_ne_zero h'
      · intro a
        have aux (s : Finset (Fin n)) :
            z (fun j => if j ∈ s then a j else b j) =
              z b * ∏ i ∈ s, (z (Function.update b i (a i)) / z b) := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            let f := fun j => if j ∈ s then a j else b j
            have he : (fun j => if j ∈ insert i s then a j else b j) = Function.update f i (a i) := by
              funext j
              by_cases hj : j = i
              · subst j; simp
              simp [hj, f]
            have H := hq (i) (Function.update f i (a i)) b
            have fi : f i = b i := by simp [f, hi]
            rw [Function.update_self, ← fi, Function.update_idem, Function.update_eq_self] at H
            rw [he, prod_insert hi, mul_left_comm, ← ih]
            change _ = _ * z f
            field_simp
            linear_combination H
        have h := aux univ
        simp only [mem_univ, if_true] at h
        rw [h]
        simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, prod_mul_distrib]
        simp [d]
    · rintro ⟨u,hu,rfl'⟩
      constructor
      · intro i a b
        simp only [quad, map_sub, map_mul, eval_X, sub_eq_zero, rfl', line]
        rw [← mul_prod_erase univ (fun j => u j (a j)) (mem_univ i),
          ← mul_prod_erase univ (fun j => u j (b j)) (mem_univ i)]
        ring
      · intro i a
        rw [eqC]
        let t := ∏ j ∈ univ.erase i, u j (a j)
        have e : (fun x => z (Function.update a i x)) = t • u i := by
          funext x
          rw [rfl', line, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [e]
        by_cases ht : t = 0
        · rw [ht, zero_smul, WeierstrassCurve.Projective.equation_iff]
          simp
        exact ((W i).toProjective.equation_smul _ (isUnit_iff_ne_zero.mpr ht)).mpr (hu i).2
  · intro u v hu hv c hc h i
    choose a ha using fun j => Function.ne_iff.mp (hu j)
    have h0 : (∏ j, u j (a j)) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => ha j
    rw [h] at h0
    have hv' := prod_ne_zero_iff.mp (right_ne_zero_of_mul h0)
    let U := ∏ j ∈ univ.erase i, u j (a j)
    let V := ∏ j ∈ univ.erase i, v j (a j)
    have hU : U ≠ 0 := prod_ne_zero_iff.mpr fun j _ => ha j
    have hV : V ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hv' j (mem_univ j)
    refine ⟨c * V / U, div_ne_zero (mul_ne_zero hc hV) hU, ?_⟩
    funext x
    have H := h (Function.update a i x)
    rw [line, line] at H
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hU, H]
    unfold V
    ring
