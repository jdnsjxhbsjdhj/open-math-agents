import OMAStatements.S_mo_412675

open Set Topology
open scoped ContDiff
open Filter

namespace OMA.S_mo_412675.Counterexample

private def x (u : ℝ) : ℝ := u * (1 - u)
private def y (u : ℝ) : ℝ := (2 * u - 1) * x u
private def loop (a b : ℝ) (u : ℝ) : Space := (a * x u, b * y u, 0)

private theorem x_pos {u : ℝ} (hu : u ∈ Interior) : 0 < x u :=
  mul_pos hu.1 (sub_pos.mpr hu.2)

private theorem x_nonneg (u : unitInterval) : 0 ≤ x u :=
  mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)

private theorem x_zero {u : unitInterval} (h : x u = 0) : (u : ℝ) = 0 ∨ (u : ℝ) = 1 := by
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

private theorem smoothLoop (a b : ℝ) : ContDiff ℝ ∞ (loop a b) := by
  unfold loop y x
  fun_prop

private def cell (a b : ℝ) : Cell :=
  ⟨fun u => loop a b u, (smoothLoop a b).continuous.comp continuous_subtype_val⟩

@[simp] private theorem cell_zero (a b : ℝ) : cell a b 0 = 0 := by
  change loop a b 0 = 0
  simp [loop, x, y]

@[simp] private theorem cell_one (a b : ℝ) : cell a b 1 = 0 := by
  change loop a b 1 = 0
  simp [loop, x, y]

private theorem extend_eq (a b : ℝ) {u : ℝ} (hu : u ∈ Interior) :
    (asPath (cell a b)).extend u = loop a b u :=
  (asPath (cell a b)).extend_apply (Ioo_subset_Icc_self hu)

private def dx (u : ℝ) : ℝ := 1 - 2 * u
private def dy (u : ℝ) : ℝ := 2 * x u + (2 * u - 1) * dx u

private theorem loop_derivative (a b u : ℝ) :
    HasDerivAt (loop a b) (a * dx u, b * dy u, 0) u := by
  have h := hasDerivAt_id u
  have hx : HasDerivAt x (dx u) u := by
    rw [show dx u = 1 * (1 - u) + u * (-1) by unfold dx; ring]
    exact h.mul (h.const_sub 1)
  have hy : HasDerivAt y (dy u) u := by
    unfold y dy
    simpa only [id_eq, mul_one, one_mul, add_comm] using
      ((h.const_mul 2).sub_const 1).fun_mul hx
  exact (hx.const_mul a).prodMk ((hy.const_mul b).prodMk (hasDerivAt_const u (0 : ℝ)))

private theorem path_derivative (a b : ℝ) {u : ℝ} (hu : u ∈ Interior) :
    deriv (asPath (cell a b)).extend u = (a * dx u, b * dy u, 0) := by
  have h : ∀ᶠ t in 𝓝 u, t ∈ Interior := isOpen_Ioo.mem_nhds hu
  exact ((loop_derivative a b u).congr_of_eventuallyEq
    (h.mono fun _ ht => extend_eq a b ht)).deriv

private theorem embedded (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    embeddedInside (cell a b) := by
  constructor
  · let U := {p : Space | p.1 ≠ 0}
    let f : Interior → U := fun u =>
      ⟨loop a b u, mul_ne_zero ha (x_pos u.property).ne'⟩
    let g : U → ℝ := fun p => (1 + (p.val.2.1 / b) / (p.val.1 / a)) / 2
    have hf : Continuous f :=
      ((smoothLoop a b).continuous.comp continuous_subtype_val).subtype_mk _
    have hg : Continuous g := by
      have h₁ : Continuous (fun p : U => p.val.1 / a) :=
        (continuous_fst.comp continuous_subtype_val).div_const _
      have h₂ : Continuous (fun p : U => p.val.2.1 / b) :=
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).div_const _
      exact (continuous_const.add (h₂.div h₁ fun p => div_ne_zero p.property ha)).div_const _
    have hgf : g ∘ f = (Subtype.val : Interior → ℝ) := by
      funext u
      change (1 + (b * y u / b) / (a * x u / a)) / 2 = _
      field_simp [ha, hb, (x_pos u.property).ne']
      simp only [y]
      ring
    exact IsEmbedding.subtypeVal.comp
      (IsEmbedding.of_comp hf hg (hgf.symm ▸ IsEmbedding.subtypeVal))
  · intro u hu h
    rw [path_derivative a b hu] at h
    have h₁ : a * dx u = 0 := congrArg Prod.fst h
    have h₂ : b * dy u = 0 := congrArg (fun p : Space => p.2.1) h
    have hdx := (mul_eq_zero.mp h₁).resolve_left ha
    have hdy := (mul_eq_zero.mp h₂).resolve_left hb
    simp [dy, hdx, (x_pos hu).ne'] at hdy

private theorem regular (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    smoothCell (cell a b) ∧ embeddedInside (cell a b) :=
  ⟨⟨loop a b, univ, isOpen_univ, subset_univ _, (smoothLoop a b).contDiffOn,
    fun _ => rfl⟩, embedded a b ha hb⟩

/-- The two lobes meet only at the origin. -/
private theorem intersection (b : ℝ) :
    range (cell 1 1) ∩ range (cell (-1) b) = {(0 : Space)} := by
  ext p
  constructor
  · rintro ⟨⟨u, rfl⟩, ⟨v, h⟩⟩
    have h₁ : -1 * x v = 1 * x u := congrArg Prod.fst h
    have hx : x u = 0 := by linarith [x_nonneg u, x_nonneg v]
    rcases x_zero hx with hu | hu <;>
      simp [cell, loop, x, y, hu]
  · rintro hp
    have hp' : p = 0 := hp
    subst p
    exact ⟨⟨0, cell_zero 1 1⟩, ⟨0, cell_zero (-1) b⟩⟩

private theorem interior_disjoint (b : ℝ) :
    Disjoint (range (interiorParam (cell 1 1))) (range (interiorParam (cell (-1) b))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, h⟩
  have h₁ : -1 * x v = 1 * x u := congrArg Prod.fst h
  linarith [x_pos u.property, x_pos v.property]

private theorem faces (b : ℝ) (swap : Bool) :
    oppositeFaces (if swap then cell (-1) b else cell 1 1)
      (if swap then cell 1 1 else cell (-1) b) := by
  cases swap
  · intro _
    refine ⟨0, 1, ?_, ?_, by norm_num [faceSign]⟩
    · simp [facePoint]
    · simpa [facePoint] using intersection b
  · intro _
    refine ⟨0, 1, ?_, ?_, by norm_num [faceSign]⟩
    · simp [facePoint]
    · simpa [facePoint, inter_comm] using intersection b

private def chain (b : ℝ) : Chain where
  size := 2
  cell i := if i = 0 then cell 1 1 else cell (-1) b
  coefficient _ := 1
  distinct := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals
      have he := congrArg (fun c : Cell => (c ⟨1 / 2, by constructor <;> norm_num⟩).1) h
      norm_num [cell, loop, x] at he

private theorem admissible_chain (b : ℝ) (hb : b ≠ 0) : admissible (chain b) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact regular 1 1 one_ne_zero one_ne_zero
    · exact regular (-1) b (by norm_num) hb
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨interior_disjoint b, faces b false⟩
    · exact ⟨(interior_disjoint b).symm, faces b true⟩
    · exact (hij rfl).elim

private theorem chain_support (b : ℝ) :
    support (chain b) = range (cell 1 1) ∪ range (cell (-1) b) := by
  change (⋃ i : Fin 2, range (⇑(if i = 0 then cell 1 1 else cell (-1) b))) = _
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

private def rev (u : unitInterval) : unitInterval :=
  ⟨1 - (u : ℝ), sub_nonneg.mpr u.property.2, by linarith [u.property.1]⟩

private theorem reverse_cell (u : unitInterval) :
    cell (-1) (-1) u = cell (-1) 1 (rev u) := by
  change loop (-1) (-1) u = loop (-1) 1 (1 - (u : ℝ))
  apply Prod.ext
  · simp [loop, x]
    ring
  · apply Prod.ext
    · simp [loop, y, x]
      ring
    · rfl

private theorem same_support : support (chain 1) = support (chain (-1)) := by
  rw [chain_support, chain_support]
  congr 1
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨rev u, by rw [reverse_cell]; congr 1; apply Subtype.ext; simp [rev]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨rev u, (reverse_cell u).symm⟩

private theorem connected : IsConnected (support (chain 1)) := by
  rw [chain_support]
  exact IsConnected.union ⟨0, ⟨0, cell_zero 1 1⟩, ⟨0, cell_zero (-1) 1⟩⟩
    (isConnected_range (cell 1 1).continuous) (isConnected_range (cell (-1) 1).continuous)

private def first : Space →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def second : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def form (p : Space) : Space →L[ℝ] ℝ := p.1 • second - p.2.1 • first

private theorem smooth_form : ContDiff ℝ ∞ form := by
  unfold form
  fun_prop

private noncomputable def area : ℝ := ∫ u in (0 : ℝ)..1, 2 * x u ^ 2

private theorem area_pos : 0 < area := by
  have hc : Continuous (fun u => 2 * x u ^ 2) := by unfold x; fun_prop
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 0 1)
    (fun u hu => mul_pos (by norm_num) (pow_pos (x_pos hu) 2)) zero_lt_one

private theorem integral_cell (a b : ℝ) :
    curveIntegral form (asPath (cell a b)) = (a * b) * area := by
  rw [curveIntegral_eq_intervalIntegral_deriv, area, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  dsimp only
  rw [extend_eq a b hu, path_derivative a b hu]
  change (a * x u) * (b * dy u) - (b * y u) * (a * dx u) = _
  unfold dy y
  ring

private theorem integral_chain (b : ℝ) :
    chainIntegral form (chain b) = area - b * area := by
  unfold chainIntegral
  change (∑ i : Fin 2, ((1 : ℤ) : ℝ) * curveIntegral form
    (asPath (if i = 0 then cell 1 1 else cell (-1) b))) = _
  rw [Fin.sum_univ_two]
  simp [integral_cell, sub_eq_add_neg]

end OMA.S_mo_412675.Counterexample

open OMA.S_mo_412675 OMA.S_mo_412675.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412675.main) := by
  intro h
  have hh := h (chain 1) (chain (-1)) form (admissible_chain 1 one_ne_zero)
    (admissible_chain (-1) (by norm_num)) same_support connected smooth_form
  rw [integral_chain, integral_chain] at hh
  rcases hh with hh | hh <;> linarith [area_pos]
