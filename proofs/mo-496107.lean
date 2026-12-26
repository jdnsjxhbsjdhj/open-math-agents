import OMAStatements.S_mo_496107

open OMA.S_mo_496107

namespace OMA.P_mo_496107

abbrev I := Set.Icc (0 : ℝ) 1

def flip (x : I) : I :=
  ⟨1 - x.val, sub_nonneg.mpr x.property.2, by linarith [x.property.1]⟩

noncomputable def bendVal (x : ℝ) : ℝ := max (1 - 2 * x) ((1 - x) / 2)

noncomputable def bend (x : I) : I :=
  ⟨bendVal x.val, by
    exact le_trans (by linarith [x.property.2]) (le_max_right _ _),
    max_le (by linarith [x.property.1]) (by linarith [x.property.1])⟩

lemma flip_twice (x : I) : flip (flip x) = x := by
  apply Subtype.ext
  change 1 - (1 - x.val) = x.val
  ring

lemma bend_twice (x : I) : bend (bend x) = x := by
  apply Subtype.ext
  change bendVal (bendVal x.val) = x.val
  unfold bendVal
  by_cases h : 1 - 2 * x.val ≤ (1 - x.val) / 2
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring
  · have hh : (1 - x.val) / 2 ≤ 1 - 2 * x.val := le_of_not_ge h
    rw [max_eq_left hh, max_eq_right (by linarith)]
    ring

def involHomeo (f : I → I) (h : Function.Involutive f) (c : Continuous f) : I ≃ₜ I where
  toEquiv := ⟨f, f, h, h⟩
  continuous_toFun := c
  continuous_invFun := c

def f₁ : I ≃ₜ I := involHomeo flip flip_twice (by
  apply Continuous.subtype_mk
  fun_prop)

noncomputable def f₂ : I ≃ₜ I := involHomeo bend bend_twice (by
  apply Continuous.subtype_mk
  unfold bendVal
  exact Continuous.max (by fun_prop) (by fun_prop))

noncomputable def step : I → I := f₁.trans f₂

lemma step_val (x : I) : (step x).val = max (1 - 2 * (1 - x.val)) (x.val / 2) := by
  change max (1 - 2 * (1 - x.val)) ((1 - (1 - x.val)) / 2) = _
  rw [show 1 - (1 - x.val) = x.val by ring]

lemma step_pos {x : I} (hx : 0 < x.val) : 0 < (step x).val := by
  rw [step_val]
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

lemma step_lt {x : I} (hx : 0 < x.val) (hx' : x.val < 1) : (step x).val < x.val := by
  rw [step_val]
  exact max_lt (by linarith) (by linarith)

lemma step_infinite (n : ℕ) (hn : 0 < n) : step^[n] ≠ id := by
  let x : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have bounds (k : ℕ) : 0 < (step^[k] x).val ∧ (step^[k] x).val < 1 := by
    induction k with
    | zero => change 0 < (1 : ℝ) / 2 ∧ (1 : ℝ) / 2 < 1; norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨step_pos ih.1, (step_lt ih.1 ih.2).trans ih.2⟩
  have decreasing : StrictAnti (fun k : ℕ => (step^[k] x).val) := by
    intro a b hab
    exact (strictAnti_nat_of_succ_lt (f := fun k : ℕ => (step^[k] x).val)
      (fun k => by
        rw [Function.iterate_succ_apply']
        exact step_lt (bounds k).1 (bounds k).2)) hab
  intro h
  have hlt := decreasing hn
  change (step^[n] x).val < x.val at hlt
  rw [h] at hlt
  exact (lt_irrefl x.val) hlt

end OMA.P_mo_496107

open OMA.P_mo_496107

theorem OMA.solution : type_of% @OMA.S_mo_496107.main := by
  refine ⟨f₁, f₂, flip_twice, bend_twice, step_infinite, ?_⟩
  intro V _ φ hf
  classical
  let p : Equiv.Perm I := (f₁.trans f₂).toEquiv
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (φ p))
  have he : p ^ n = 1 := hf (by simpa only [map_pow, map_one] using hp)
  apply step_infinite n hn
  rw [← show ⇑p = step from rfl, ← Equiv.Perm.coe_pow, he]
  rfl
