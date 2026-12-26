import OMAStatements.S_mo_332369

open Matrix OMA.S_mo_332369

namespace OMA.P332369

variable (p : ℕ) [Fact p.Prime]

lemma slext {g h : G p} (H : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) = (h : Matrix (Fin 2) (Fin 2) ℚ_[p])) :
    g = h := Subtype.ext H

lemma coem (g h : G p) : ((g * h : G p) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
    (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) := rfl

/-- Upper unipotent matrices. -/
noncomputable def up (t : ℚ_[p]) : G p := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩
/-- Lower unipotent matrices. -/
noncomputable def lo (t : ℚ_[p]) : G p := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two_of]⟩

lemma up_c (t : ℚ_[p]) : (up p t : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![1, t; 0, 1] := rfl
lemma lo_c (t : ℚ_[p]) : (lo p t : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![1, 0; t, 1] := rfl

lemma up_add (s t : ℚ_[p]) : up p (s + t) = up p s * up p t := by
  apply slext
  rw [coem, up_c, up_c, up_c, Matrix.mul_fin_two]
  simp [add_comm]

lemma lo_add (s t : ℚ_[p]) : lo p (s + t) = lo p s * lo p t := by
  apply slext
  rw [coem, lo_c, lo_c, lo_c, Matrix.mul_fin_two]
  simp

lemma nsmul_mem {u : ℚ_[p] → G p} (hu : ∀ s t, u (s + t) = u s * u t) (t : ℚ_[p]) (n : ℕ) :
    u (n * t) = u t ^ n := by
  induction n with
  | zero =>
    have : u 0 = 1 := by
      have h := hu 0 0
      rw [add_zero] at h
      exact (mul_eq_left.1 h.symm)
    simp [this]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hu, ih, pow_succ]

lemma unip_mem {u : ℚ_[p] → G p} (hu : ∀ s t, u (s + t) = u s * u t) (N : Subgroup (G p))
    [N.Normal] (hN : N.FiniteIndex) (t : ℚ_[p]) : u t ∈ N := by
  have h0 : (N.index : ℚ_[p]) ≠ 0 := by exact_mod_cast hN.index_ne_zero
  have : u t = u (t / N.index) ^ N.index := by
    rw [← nsmul_mem p hu, mul_div_cancel₀ _ h0]
  rw [this]
  exact N.pow_index_mem _

lemma decomp (g : G p) (hc : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0) : ∃ a b c, g = up p a * lo p b * up p c := by
  have hd : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  refine ⟨(g 0 0 - 1) / g 1 0, g 1 0, (g 1 1 - 1) / g 1 0, ?_⟩
  apply slext
  rw [coem, coem, up_c, lo_c, up_c, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp
    field_simp
    ring
  · simp
    field_simp
    linear_combination -hd
  · simp
  · simp
    field_simp
    ring

lemma normal_top (N : Subgroup (G p)) [N.Normal] (hN : N.FiniteIndex) : N = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  have key : ∀ g : G p, (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 ≠ 0 → g ∈ N := by
    intro g hg
    obtain ⟨a, b, c, rfl⟩ := decomp p g hg
    exact N.mul_mem (N.mul_mem (unip_mem p (up_add p) N hN a) (unip_mem p (lo_add p) N hN b))
      (unip_mem p (up_add p) N hN c)
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 = 0
  · have hd : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.2
    have h1 : lo p 1 * g ∈ N := by
      apply key
      rw [coem]
      have : ((lo p 1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) * (g : Matrix (Fin 2) (Fin 2) ℚ_[p])) 1 0 =
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, hc]
        simp [lo_c]
      rw [this]
      intro h0
      rw [h0, hc] at hd
      simp at hd
    exact (N.mul_mem_cancel_left (unip_mem p (lo_add p) N hN 1)).1 h1
  · exact key g hc

lemma sub_top (H : Subgroup (G p)) (hH : H.FiniteIndex) : H = ⊤ := by
  have h1 : H.normalCore = ⊤ := normal_top p _ inferInstance
  rw [eq_top_iff, ← h1]
  exact H.normalCore_le

lemma to_finite (F : Type) [Group F] [Finite F] (f : G p →* F) : f = 1 := by
  have h1 : f.ker = ⊤ := normal_top p _ inferInstance
  ext g
  exact MonoidHom.mem_ker.1 (h1 ▸ Subgroup.mem_top g)

lemma to_resfin (E : Type) [Group E] (hE : ResFin E) (f : G p →* E) : f = 1 := by
  ext g
  by_contra hg
  obtain ⟨N, hN, hN', hgN⟩ := hE _ hg
  have h1 := DFunLike.congr_fun (to_finite p (E ⧸ N) ((QuotientGroup.mk' N).comp f)) g
  exact hgN ((QuotientGroup.eq_one_iff (N := N) (f g)).1 h1)

lemma profinite_resfin (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [TotallyDisconnectedSpace E] [T2Space E] : ResFin E := by
  intro e he
  have hU : ({e}ᶜ : Set E) ∈ nhds (1 : E) := isOpen_compl_singleton.mem_nhds (by simpa using he.symm)
  obtain ⟨V, hV, hV1, hVU⟩ := compact_exists_isClopen_in_isOpen
    (isOpen_compl_singleton (x := e)) (show (1 : E) ∈ ({e}ᶜ : Set E) by simpa using he.symm)
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hV hV1
  refine ⟨H.toSubgroup, H.isNormal', ?_, fun h => hVU (hH h) rfl⟩
  have : Finite (E ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen'
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The subgroup SL_2(Z_p). -/
noncomputable def K : Subgroup (G p) :=
  (SpecialLinearGroup.map (n := Fin 2) (PadicInt.Coe.ringHom (p := p))).range

lemma mem_K (g : G p) : g ∈ K p ↔ ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
  constructor
  · rintro ⟨h, rfl⟩ i j
    exact (h i j).2
  · intro h
    let M : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j => ⟨g i j, h i j⟩
    have hM : (PadicInt.Coe.ringHom (p := p)).mapMatrix M = (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
      ext i j; rfl
    have hdet : M.det = 1 := by
      apply Subtype.coe_injective
      change PadicInt.Coe.ringHom (p := p) M.det = PadicInt.Coe.ringHom (p := p) 1
      rw [RingHom.map_det, hM, map_one]
      exact g.2
    exact ⟨⟨M, hdet⟩, Subtype.ext hM⟩

lemma K_open : IsOpen (K p : Set (G p)) := by
  have : (K p : Set (G p)) = ⋂ i, ⋂ j, {g : G p | (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j ∈
      Metric.closedBall (0 : ℚ_[p]) 1} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    exact mem_K p g
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).preimage ?_
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

lemma K_ne : K p ≠ ⊤ := by
  intro h
  have h1 : up p (p : ℚ_[p])⁻¹ ∈ K p := h ▸ Subgroup.mem_top _
  have h2 := (mem_K p _).1 h1 0 1
  have h3 : (up p (p : ℚ_[p])⁻¹ : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 = (p : ℚ_[p])⁻¹ := by simp [up_c]
  rw [h3, norm_inv, Padic.norm_p, inv_inv] at h2
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  linarith

lemma K_index : (K p).index = 0 := by
  by_contra h
  exact K_ne p (sub_top p _ ⟨h⟩)

lemma nontriv : up p 1 ≠ 1 := by
  intro h
  have := congrArg (fun g : G p => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1) h
  simp [up_c] at this

end OMA.P332369

open OMA.P332369

theorem OMA.solution : type_of% @OMA.S_mo_332369.main := by
  intro p _
  refine ⟨⟨sub_top p, fun F _ _ => to_finite p F, fun E _ => to_resfin p E,
    fun E _ _ _ _ _ _ => ⟨profinite_resfin E, to_resfin p E (profinite_resfin E)⟩⟩,
    ⟨K p, mem_K p, K_open p, K_index p, ?_⟩, ?_, ?_⟩
  · intro P _ _ _ φ hφ hs
    refine ⟨(K_open p).preimage hφ, by rw [Subgroup.index_comap_of_surjective _ hs, K_index], ?_⟩
    intro H hH hfin
    have hker : φ.ker ≤ H := by
      intro x hx
      apply hH
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hx]
      exact Subgroup.one_mem _
    have h1 : H.map φ = ⊤ := by
      apply sub_top
      constructor
      rw [Subgroup.index_map_eq _ hs hker]
      exact hfin.index_ne_zero
    have h2 := Subgroup.comap_map_eq_self hker
    rw [← h2, h1, Subgroup.comap_top]
  · intro P E _ _ hE f i g
    exact DFunLike.congr_fun (to_resfin p E hE (f.comp i)) g
  · intro P A E _ _ _ φ ι hφ hι hE
    have hA : Subsingleton A := hι.subsingleton
    have key : ¬ ∃ f : A →* P, Function.Surjective f := by
      rintro ⟨f, hf⟩
      have hG : Subsingleton (G p) := (hφ.comp hf).subsingleton
      exact nontriv p (Subsingleton.elim _ _)
    exact ⟨key, ⟨fun e => key ⟨e.toMonoidHom, e.surjective⟩⟩⟩
