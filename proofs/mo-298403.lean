import OMAStatements.S_mo_298403

namespace OMA.P_mo_298403

open OMA.S_mo_298403 Real

lemma flow_add (b s t : ℝ) : flow b (s + t) = flow b s * flow b t := by
  simp only [flow, Prod.mk_mul_mk, ← Circle.exp_add]
  rw [mul_add, add_div]

/-- The flow as a homomorphism. -/
noncomputable def F (b : ℝ) : Multiplicative ℝ →* Circle × Circle where
  toFun t := flow b t.toAdd
  map_one' := by
    show flow b 0 = 1
    simp [flow]
  map_mul' s t := flow_add b _ _

lemma dense_of_irr {b : ℝ} (hb : b ≠ 0) (h : Irrational (b ^ 2)) : DenseRange (flow b) := by
  let K : Subgroup (Circle × Circle) := (F b).range.topologicalClosure
  have hfl : ∀ t, flow b t ∈ K := fun t => Subgroup.le_topologicalClosure _ ⟨Multiplicative.ofAdd t, rfl⟩
  have hK : IsClosed (K : Set (Circle × Circle)) := Subgroup.isClosed_topologicalClosure _
  let H : Set ℝ := {y | ((1 : Circle), Circle.exp y) ∈ K}
  have hH : IsClosed H := hK.preimage (by fun_prop : Continuous fun y : ℝ => ((1 : Circle), Circle.exp y))
  have hd : Dense (AddSubgroup.closure {2 * π / b ^ 2, 2 * π} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    have : 2 * π / b ^ 2 / (2 * π) = (b ^ 2)⁻¹ := by
      have := Real.pi_ne_zero
      field_simp
    rw [this]
    exact h.inv
  have hsub : (AddSubgroup.closure {2 * π / b ^ 2, 2 * π} : Set ℝ) ⊆ H := by
    intro y hy
    refine AddSubgroup.closure_induction (p := fun y _ => y ∈ H) ?_ ?_ ?_ ?_ hy
    · rintro x (rfl | rfl)
      · have := hfl (2 * π / b)
        have e : flow b (2 * π / b) = (1, Circle.exp (2 * π / b ^ 2)) := by
          simp only [flow]
          rw [mul_div_cancel₀ _ hb, Circle.exp_two_pi, div_div, ← sq]
        rw [e] at this
        exact this
      · show ((1 : Circle), Circle.exp (2 * π)) ∈ K
        rw [Circle.exp_two_pi]
        exact K.one_mem
    · show ((1 : Circle), Circle.exp 0) ∈ K
      rw [Circle.exp_zero]
      exact K.one_mem
    · intro x y _ _ h1 h2
      have := K.mul_mem h1 h2
      rw [Prod.mk_mul_mk, one_mul, ← Circle.exp_add] at this
      exact this
    · intro x _ h1
      have := K.inv_mem h1
      rw [Prod.inv_mk, inv_one, ← Circle.exp_neg] at this
      exact this
  have hall : ∀ y, y ∈ H := fun y => hH.closure_subset_iff.2 hsub (hd y)
  have htop : ∀ g : Circle × Circle, g ∈ K := by
    rintro ⟨z, w⟩
    obtain ⟨x, rfl⟩ : ∃ x, Circle.exp x = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨y, rfl⟩ : ∃ y, Circle.exp y = w := ⟨_, Circle.exp_arg w⟩
    have := K.mul_mem (hfl (x / b)) (hall (y - x / b / b))
    simp only [flow] at this
    rw [mul_div_cancel₀ _ hb, Prod.mk_mul_mk, mul_one, ← Circle.exp_add, add_sub_cancel] at this
    exact this
  intro g
  have := htop g
  have e : ((F b).range : Set (Circle × Circle)) = Set.range (flow b) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t.toAdd, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨Multiplicative.ofAdd t, rfl⟩
  rw [← e]
  exact this

lemma eq_of_dense {b : ℝ} (hd : DenseRange (flow b)) {Y : Type*} [TopologicalSpace Y] [T2Space Y] {u v : Circle × Circle → Y}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ t, u (flow b t) = v (flow b t)) (g : Circle × Circle) : u g = v g :=
  congrFun (hd.equalizer hu hv (funext h)) g

lemma circle_flow {b : ℝ} (hb : b ≠ 0) (m n : ℤ) (hn : n ≠ 0) (h : b ^ 2 = m / n) (t : ℝ) :
    flow b t = (Circle.exp (t / (b * n)) ^ m, Circle.exp (t / (b * n)) ^ n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hm : (m : ℝ) = b ^ 2 * n := by rw [h]; field_simp
  rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, zsmul_eq_mul, zsmul_eq_mul, hm]
  simp only [flow]
  congr 2
  · field_simp
  · field_simp

lemma irr_of_dense {b : ℝ} (hb : b ≠ 0) (h : DenseRange (flow b)) : Irrational (b ^ 2) := by
  rintro ⟨q, hq⟩
  have hn : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq' : b ^ 2 = (q.num : ℤ) / ((q.den : ℤ) : ℝ) := by
    rw [← hq]
    exact_mod_cast (Rat.num_div_den q).symm
  have hc : ∀ g : Circle × Circle, g.1 ^ (q.den : ℤ) = g.2 ^ q.num := by
    refine eq_of_dense h (continuous_fst.zpow _) (continuous_snd.zpow _) fun t => ?_
    rw [circle_flow hb _ _ hn hq' t]
    simp only
    rw [← zpow_mul, ← zpow_mul, mul_comm q.num]
  have h1 := hc (Circle.exp (π / q.den), 1)
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [one_zpow] at h1
  simp only at h1
  rw [← Circle.exp_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hd] at h1
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp only [Circle.coe_exp, Circle.coe_one, Complex.exp_pi_mul_I] at h2
  norm_num at h2

theorem OMA_main : type_of% @OMA.S_mo_298403.main := by
  intro b hb
  refine ⟨⟨irr_of_dense hb, dense_of_irr hb⟩, circle_flow hb, fun h => ⟨?_, ?_⟩⟩
  · intro X _ _ _ _
    have hd := dense_of_irr hb h
    refine ⟨fun L hL hi g x hx => ?_, fun x hx g => ?_, fun Z _ _ f hf hi g x => ?_⟩
    · have hc : IsClosed {g : Circle × Circle | g • x ∈ L} := hL.preimage (by fun_prop)
      exact hc.closure_subset_iff.2 (by rintro _ ⟨t, rfl⟩; exact hi t x hx) (hd g)
    · exact eq_of_dense hd (u := fun g : Circle × Circle => g • x) (v := fun _ => x) (by fun_prop) continuous_const hx g
    · exact eq_of_dense hd (u := fun g : Circle × Circle => f (g • x)) (v := fun _ => f x) (hf.comp (by fun_prop))
        continuous_const (fun t => hi t x) g
  · intro L hL hi u v z hz
    have hd := dense_of_irr hb h
    have hc : IsClosed {g : Circle × Circle | ((g.1 : ℂ) * z.1, (g.2 : ℂ) * z.2.1, ((g.1 * g.2)⁻¹ : Circle) * z.2.2) ∈ L} := by
      refine hL.preimage ?_
      have h3 : Continuous fun g : Circle × Circle => (((g.1 * g.2)⁻¹ : Circle) : ℂ) :=
        continuous_subtype_val.comp (by fun_prop)
      have h1 : Continuous fun g : Circle × Circle => (g.1 : ℂ) := continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun g : Circle × Circle => (g.2 : ℂ) := continuous_subtype_val.comp continuous_snd
      exact (h1.mul continuous_const).prodMk ((h2.mul continuous_const).prodMk (h3.mul continuous_const))
    refine hc.closure_subset_iff.2 ?_ (hd (u, v))
    rintro _ ⟨t, rfl⟩
    have := hi t z hz
    have e : Circle.exp (-(b + 1 / b) * t) = (Circle.exp (b * t) * Circle.exp (t / b))⁻¹ := by
      rw [← Circle.exp_add, ← Circle.exp_neg]
      congr 1
      ring
    rw [e] at this
    exact this

end OMA.P_mo_298403

theorem OMA.solution : type_of% @OMA.S_mo_298403.main := OMA.P_mo_298403.OMA_main
