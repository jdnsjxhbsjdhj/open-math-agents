import OMAStatements.S_mo_134699

open OMA.S_mo_134699

variable {K ι : Type} [Field K] [Fintype ι]

private theorem localForm {x d : ι → K} {k : ι} (hk : x k ≠ 0)
    {P : ι → ι → K} (h : equations x d P) (i j : ι) :
    P i j = x k * (x i * chart x P k j - x j * chart x P k i) := by
  unfold chart
  field_simp
  linear_combination h.2.2.1 k i j

private theorem solve {x d : ι → K} {k : ι} (hk : x k ≠ 0)
    (hx : tangent d x) (P : ι → ι → K) :
    equations x d P ↔ ∃ v, tangent d v ∧ P = wedge x v := by
  constructor
  · intro h
    refine ⟨fun j => P k j / x k, ?_, ?_⟩
    · unfold tangent
      simp only [← mul_div_assoc, ← Finset.sum_div, h.2.2.2 k, zero_div]
    · funext i j
      unfold wedge
      field_simp
      linear_combination h.2.2.1 k i j
  · rintro ⟨v, hv, rfl⟩
    unfold tangent at hx hv
    refine ⟨fun i => sub_self _, ?_, ?_, ?_⟩
    · intro i j
      unfold wedge
      ring
    · intro i j k
      unfold wedge
      ring
    · intro i
      have e (j : ι) : d j * wedge x v i j =
          x i * (d j * v j) - v i * (d j * x j) := by unfold wedge; ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hv, mul_zero, sub_zero]

private theorem closedAdd {x d : ι → K} {P Q : ι → ι → K}
    (p : equations x d P) (q : equations x d Q) :
    equations x d (fun i j => P i j + Q i j) := by
  obtain ⟨a,b,c,e⟩ := p
  obtain ⟨a',b',c',e'⟩ := q
  refine ⟨fun i => by simp [a, a'], ?_, ?_, ?_⟩
  · intro i j
    linear_combination b i j + b' i j
  · intro i j k
    linear_combination c i j k + c' i j k
  · intro i
    simp only [mul_add, Finset.sum_add_distrib, e, e', zero_add]

private theorem closedScale {x d : ι → K} {P : ι → ι → K}
    (p : equations x d P) (r : K) :
    equations x d (fun i j => r * P i j) := by
  obtain ⟨a,b,c,e⟩ := p
  refine ⟨fun i => by simp [a], ?_, ?_, ?_⟩
  · intro i j
    linear_combination r * b i j
  · intro i j k
    linear_combination r * c i j k
  · intro i
    simp only [mul_left_comm (d _) r, ← Finset.mul_sum, e, mul_zero]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_134699.main := by
  intro K ι _ _
  constructor
  · intro x d hx k hk
    refine ⟨solve hk hx, ?_, ?_⟩
    · intro v u
      constructor
      · intro h
        refine ⟨(v k - u k) / x k, ?_⟩
        intro j
        have e := congrFun (congrFun h k) j
        unfold wedge at e
        field_simp
        linear_combination e
      · rintro ⟨r,h⟩
        funext i j
        unfold wedge
        rw [h i, h j]
        ring
    · intro P hp
      refine ⟨?_, by simp [chart, hp.1], localForm hk hp, ?_⟩
      · unfold tangent chart
        simp only [← mul_div_assoc, ← Finset.sum_div, hp.2.2.2 k, zero_div]
      · intro i j _
        exact congrArg (fun t => t / x i ^ 2) (localForm hk hp i j)
  · intro S x d
    classical
    let W : Submodule K (Coeff ι K) :=
      { carrier := {c | ∀ s, equations (x s) (d s) (quad (x s) c)}
        zero_mem' := by intro s; simp [equations, quad]
        add_mem' := by
          intro a b ha hb s
          have h := closedAdd (ha s) (hb s)
          have eq : quad (x s) (a + b) = fun i j => quad (x s) a i j + quad (x s) b i j := by
            funext i j
            simp only [quad, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [eq]
          exact h
        smul_mem' := by
          intro r a ha s
          have h := closedScale (ha s) r
          have eq : quad (x s) (r • a) = fun i j => r * quad (x s) a i j := by
            funext i j
            simp only [quad, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
          rw [eq]
          exact h }
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' K W
    refine ⟨n, W.subtype.comp g, ?_⟩
    intro c
    constructor
    · intro h
      obtain ⟨v,hv⟩ := hg ⟨c,h⟩
      exact ⟨v, congrArg Subtype.val hv⟩
    · rintro ⟨v,rfl⟩
      exact (g v).property
