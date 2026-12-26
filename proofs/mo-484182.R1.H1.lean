import OMAReductions.R_mo_484182_R1

-- Credit: @bigdegenenergy

section
open Set MvPolynomial OMA.S_mo_484182

private abbrev V := Fin 4 → ℝ

private def proj (e : V ≃ₗ[ℝ] V) (x : NZVec) : RP3 :=
  Quotient.mk rpSetoid ⟨e x.1, e.map_ne_zero_iff.2 x.2⟩

private theorem proj_cont (e : V ≃ₗ[ℝ] V) : Continuous (proj e) :=
  continuous_quot_mk.comp
    ((e.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)

private theorem proj_scale (e : V ≃ₗ[ℝ] V) (x : NZVec) {c : ℝ} (hc : c ≠ 0) :
    proj e x = proj e ⟨c • x.1, smul_ne_zero hc x.2⟩ :=
  Quotient.sound ⟨c, hc, fun i => by simp⟩

private def cone (e : V ≃ₗ[ℝ] V) (T : Set V) : Set RP3 :=
  proj e '' {x : NZVec | x.1 ∈ T}

private theorem cone_eq (e : V ≃ₗ[ℝ] V) (T : Set V) (P : MvPolynomial (Fin 4) ℝ)
    (h : ∀ x, x ∈ T ↔ eval (e x) P = 0)
    (hs : ∀ (c : ℝ) (x : V), x ∈ T → c • x ∈ T) : cone e T = realZeroSet P := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩ y hy
    obtain ⟨c, _, hc⟩ := Quotient.exact hy.symm
    rw [show y.1 = e (c • x.1) from funext fun i => by simpa [proj] using hc i]
    exact (h _).1 (hs _ _ hx)
  · intro hq
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    exact ⟨⟨e.symm y, e.symm.map_ne_zero_iff.2 y.2⟩, (h _).2 (by simpa using hq y rfl),
      congrArg (Quotient.mk _) (Subtype.ext (e.apply_symm_apply _))⟩

-- Every point can be joined to the same projective point by a segment, after
-- choosing the sign of its representative so that the segment avoids zero.
private theorem cone_star (e : V ≃ₗ[ℝ] V) {T : Set V} {a : V} {j : Fin 4}
    (hj : 0 < a j) (hs : ∀ (c : ℝ) (x : V), x ∈ T → c • x ∈ T)
    (ha : ∀ x ∈ T, ∀ t : ℝ, x + t • a ∈ T) : IsPreconnected (cone e T) := by
  let a' : NZVec := ⟨a, fun h => hj.ne' (congrFun h j)⟩
  refine isPreconnected_of_forall (proj e a') ?_
  rintro q ⟨x, hx, rfl⟩
  have path (y : NZVec) (hy : y.1 ∈ T) (hyj : 0 ≤ y.1 j) :
      ∃ s ⊆ cone e T, proj e a' ∈ s ∧ proj e y ∈ s ∧ IsPreconnected s := by
    let f (t : unitInterval) : V := (1 - t.1) • y.1 + t.1 • a
    have hf (t : unitInterval) : f t ≠ 0 := by
      by_cases ht : t.1 = 0
      · simpa [f, ht] using y.2
      · exact fun h => (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hyj)
          (mul_pos (t.2.1.lt_of_ne' ht) hj)).ne' (congrFun h j)
    let g (t : unitInterval) := proj e ⟨f t, hf t⟩
    have hg : Continuous g := (proj_cont e).comp (Continuous.subtype_mk (by dsimp [f]; fun_prop) _)
    refine ⟨range g, ?_, ⟨1, congrArg (proj e) (Subtype.ext (by simp [f, a']))⟩,
      ⟨0, congrArg (proj e) (Subtype.ext (by simp [f]))⟩, isPreconnected_range hg⟩
    rintro q ⟨t, rfl⟩
    exact ⟨⟨f t, hf t⟩, ha _ (hs _ _ hy) _, rfl⟩
  rcases le_total 0 (x.1 j) with hp | hp
  · exact path x hx hp
  · rw [proj_scale e x (c := -1) (by norm_num)]
    exact path _ (hs _ _ hx) (by simpa using hp)

private theorem eval_euler {P : MvPolynomial (Fin 4) ℝ} {n : ℕ} (h : P.IsHomogeneous n)
    (x : V) : (∑ i, x i * eval x (pderiv i P)) = (n : ℝ) * eval x P := by
  simpa using congrArg (eval x) h.sum_X_mul_pderiv

private theorem eval_linear {P : MvPolynomial (Fin 4) ℝ} (h : P.IsHomogeneous 1) (x : V) :
    eval x P = ∑ i, x i * (pderiv i P).coeff 0 := by
  have hc (i : Fin 4) : eval x (pderiv i P) = (pderiv i P).coeff 0 :=
    (congrArg (eval x) (totalDegree_eq_zero_iff_eq_C.1
      ((totalDegree_zero_iff_isHomogeneous (p := pderiv i P)).2 h.pderiv))).trans (eval_C _)
  simpa only [hc, Nat.cast_one, one_mul] using (eval_euler h x).symm

private noncomputable def quad (P : MvPolynomial (Fin 4) ℝ) : QuadraticForm ℝ V :=
  Matrix.toQuadraticForm' (Matrix.of (fun i j => (pderiv j (pderiv i P)).coeff 0))

private theorem eval_quad {P : MvPolynomial (Fin 4) ℝ} (h : P.IsHomogeneous 2) (x : V) :
    quad P x = 2 * eval x P := by
  rw [show (2 : ℝ) * eval x P = ∑ i, x i * eval x (pderiv i P) by simpa using (eval_euler h x).symm]
  simp_rw [quad, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec]
  exact Finset.sum_congr rfl fun i _ => by
    rw [eval_linear (h.pderiv (i := i))]; congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private noncomputable def energy {ι : Type} [Fintype ι] (u : ι → ℝ) : ℝ := ∑ i, u i ^ 2

private theorem energy_scale {ι : Type} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    energy (c • u) = c ^ 2 * energy u := by
  simp [energy, mul_pow, Finset.mul_sum]

private theorem energy_zero {ι : Type} [Fintype ι] {u : ι → ℝ} (h : energy u = 0) : u = 0 :=
  funext fun i => sq_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (u i)).1 h i (Finset.mem_univ i))

private def patch (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {u | energy u = 1 ∧ (1 < Fintype.card ι ∨ u = 1)}

private theorem patch_preconnected (ι : Type) [Fintype ι] : IsPreconnected (patch ι) := by
  by_cases h : 1 < Fintype.card ι
  · have H := isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simpa using h)) (0 : EuclideanSpace ℝ ι) 1
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, one_pow] at H
    simp only [patch, h, true_or, and_true]
    exact (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.isPreconnected_preimage.2 H
  · exact Set.Subsingleton.isPreconnected
      (subsingleton_singleton.anti fun u hu => hu.2.resolve_left h)

private theorem sign_patch {ι : Type} [Fintype ι] {u : ι → ℝ} (hu : energy u = 1) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ c • u ∈ patch ι := by
  by_cases h : 1 < Fintype.card ι
  · exact ⟨1, one_pow 2, by simpa [patch, h] using hu⟩
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    obtain ⟨a⟩ : Nonempty ι := by
      by_contra! hn
      simp [energy] at hu
    have he : u a ^ 2 = 1 := by rwa [energy, Fintype.sum_subsingleton _ a] at hu
    exact ⟨u a, he, by rw [energy_scale, he, hu, one_mul], .inr (funext fun i => by
      rw [Subsingleton.elim i a]; simpa [pow_two] using he)⟩

private def glue (p : Fin 4 → Prop) [DecidablePred p]
    (uv : ({i // p i} → ℝ) × ({i // ¬ p i} → ℝ)) : V :=
  fun i => if h : p i then uv.1 ⟨i,h⟩ else uv.2 ⟨i,h⟩

private theorem glue_cont (p : Fin 4 → Prop) [DecidablePred p] : Continuous (glue p) :=
  continuous_pi fun i => by by_cases hi : p i <;> simp [glue, hi] <;> fun_prop

private def balanced (p : Fin 4 → Prop) [DecidablePred p] : Set V :=
  {x | energy (fun i : {i // p i} => x i) = energy (fun i : {i // ¬ p i} => x i)}

private theorem balanced_preconnected (e : V ≃ₗ[ℝ] V) (p : Fin 4 → Prop) [DecidablePred p] :
    IsPreconnected (cone e (balanced p)) := by
  let A := {i // p i}
  let B := {i // ¬ p i}
  let S := patch A ×ˢ patch B
  have g1 (uv : (A → ℝ) × (B → ℝ)) : (fun i : A => glue p uv i) = uv.1 :=
    funext fun i => dif_pos i.2
  have g2 (uv : (A → ℝ) × (B → ℝ)) : (fun i : B => glue p uv i) = uv.2 :=
    funext fun i => dif_neg i.2
  have ng (uv : S) : glue p uv.1 ≠ 0 := fun hz => by
    have := uv.2.1.1
    rw [← g1, hz] at this
    simp [energy] at this
  let f (uv : S) : RP3 := proj e ⟨glue p uv.1, ng uv⟩
  have hf : Continuous f :=
    (proj_cont e).comp (((glue_cont p).comp continuous_subtype_val).subtype_mk _)
  have he : range f = cone e (balanced p) := by
    ext q
    constructor
    · rintro ⟨uv, rfl⟩
      refine ⟨⟨glue p uv.1, ng uv⟩, ?_, rfl⟩
      change energy (fun i : A => glue p uv.1 i) = energy (fun i : B => glue p uv.1 i)
      rw [g1, g2, uv.2.1.1, uv.2.2.1]
    · rintro ⟨y, hy, rfl⟩
      let a : A → ℝ := fun i => y.1 i
      let b : B → ℝ := fun i => y.1 i
      have hab : energy a = energy b := hy
      have hpos : 0 < energy a := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 =>
          y.2 (funext fun i => ?_)
        by_cases hi : p i
        · exact congrFun (energy_zero h0.symm) ⟨i, hi⟩
        · exact congrFun (energy_zero (hab.symm.trans h0.symm)) ⟨i, hi⟩
      obtain ⟨t, ht, ha⟩ : ∃ t : ℝ, t ≠ 0 ∧ energy (t • a) = 1 :=
        ⟨(√(energy a))⁻¹, inv_ne_zero (Real.sqrt_pos.2 hpos).ne',
          by rw [energy_scale, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']⟩
      have hb : energy (t • b) = 1 := by rwa [energy_scale, ← hab, ← energy_scale]
      obtain ⟨c, hc, hca, hcb⟩ :
          ∃ c : ℝ, c ^ 2 = 1 ∧ c • t • a ∈ patch A ∧ c • t • b ∈ patch B := by
        by_cases h : 1 < Fintype.card A
        · obtain ⟨c, hc, hcb⟩ := sign_patch hb
          exact ⟨c, hc, by simp [patch, h, energy_scale, hc, ha], hcb⟩
        · have h' : 1 < Fintype.card B := by
            rw [show Fintype.card B = 4 - Fintype.card A by simp [A, B]]
            omega
          obtain ⟨c, hc, hca⟩ := sign_patch ha
          exact ⟨c, hc, hca, by simp [patch, h', energy_scale, hc, hb]⟩
      refine ⟨⟨(c • t • a, c • t • b), hca, hcb⟩, ?_⟩
      rw [proj_scale e y (c := c * t) (mul_ne_zero (by rintro rfl; simp at hc) ht)]
      exact congrArg (proj e) (Subtype.ext (funext fun i => by
        by_cases hi : p i <;> simp [glue, a, b, hi, mul_assoc]))
  rw [← he]
  have : PreconnectedSpace S :=
    Subtype.preconnectedSpace ((patch_preconnected A).prod (patch_preconnected B))
  exact isPreconnected_range hf

private noncomputable def diag (w : Fin 4 → ℝ) (x : V) : ℝ := ∑ i, w i * x i ^ 2

private theorem quad_case {P : MvPolynomial (Fin 4) ℝ} (h : P.IsHomogeneous 2) :
    IsPreconnected (realZeroSet P) := by
  classical
  obtain ⟨w, hw, ⟨E⟩⟩ :=
    Module.finrank_fin_fun ℝ ▸ (quad P).equivalent_one_zero_neg_one_weighted_sum_squared
  let e : V ≃ₗ[ℝ] V := E.symm.toLinearEquiv
  have he (x : V) : quad P (e x) = diag w x := (E.symm.map_app x).trans (by simp [diag, pow_two])
  have hs (c : ℝ) (x : V) (hx : diag w x = 0) : diag w (c • x) = 0 := by
    rw [← he, e.map_smul, QuadraticMap.map_smul, he, hx, smul_zero]
  rw [← cone_eq e {x | diag w x = 0} P (fun x => by simp [← he, eval_quad h]) hs]
  by_cases hz : ∃ j, w j = 0
  · obtain ⟨j, hj⟩ := hz
    have ha (x : V) (t : ℝ) : diag w (x + t • Pi.single j 1) = diag w x :=
      Finset.sum_congr rfl fun i _ => by by_cases hi : i = j <;> simp [hi, hj]
    exact cone_star e (a := Pi.single j 1) (j := j) (by simp) hs fun x hx t => (ha x t).trans hx
  · let p : Fin 4 → Prop := fun i => w i = 1
    have hp (i) (hi : ¬ p i) : w i = -1 :=
      (hw i).resolve_right fun h => h.elim (fun h0 => hz ⟨i, h0⟩) hi
    have he' (x : V) : diag w x = energy (fun i : {i // p i} => x i) -
        energy (fun i : {i // ¬p i} => x i) := by
      rw [diag, ← Fintype.sum_subtype_add_sum_subtype p]
      simp only [energy, fun i : {i // p i} => show w i = 1 from i.2,
        fun i : {i // ¬p i} => hp _ i.2, one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    simpa [balanced, he', sub_eq_zero] using balanced_preconnected e p

theorem OMA.solution : OMA.R_mo_484182_R1.H1 := by
  intro d P hd h
  rcases hd with rfl | rfl
  · simpa [realZeroSet] using quad_case (h.1.mul h.1)
  · exact quad_case h.1

end
