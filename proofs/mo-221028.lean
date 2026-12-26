import OMAStatements.S_mo_221028
import Mathlib

open Matrix CategoryTheory

namespace OMA_Helpers
open OMA.S_mo_221028

lemma rank_e : e.rank = 2 := by
  have h0 : e * e = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_four]
  have h1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero h0
  have h2 : (!![1,0,0,0;0,1,0,0] : Matrix (Fin 2) (Fin 4) ℂ) *
      (e * (!![0,0;0,0;1,0;0,1] : Matrix (Fin 4) (Fin 2) ℂ)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [e, Matrix.mul_apply, Fin.sum_univ_four]
  have h3 := (Matrix.rank_mul_le_right (!![1,0,0,0;0,1,0,0] : Matrix (Fin 2) (Fin 4) ℂ)
      (e * (!![0,0;0,0;1,0;0,1] : Matrix (Fin 4) (Fin 2) ℂ))).trans (Matrix.rank_mul_le_left _ _)
  rw [h2, Matrix.rank_one] at h3
  simp only [Fintype.card_fin] at h1 h3
  omega

noncomputable def av (t : ℝ) : Fin 4 → ℂ := ![(Real.cos t : ℂ), (Real.sin t : ℂ), 0, 0]
noncomputable def U (t : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  !![-(Real.sin t : ℂ), 0; (Real.cos t : ℂ), 0; 0, (Real.cos t : ℂ); 0, -(Real.sin t : ℂ)]

lemma proj_mul (V : Matrix (Fin 4) (Fin 2) ℂ) (c : Fin 2 → ℂ) :
    V * proj c * Vᴴ = proj (V *ᵥ c) := by
  unfold proj
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

noncomputable def H (t : ℝ) (r : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  (proj (av t), proj (av t) + U t * r * (U t)ᴴ)

lemma cont_av : Continuous av := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [av] <;> fun_prop

lemma cont_U : Continuous U := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop

lemma cont_H : Continuous (fun x : ℝ × Matrix (Fin 2) (Fin 2) ℂ => H x.1 x.2) := by
  have h1 := cont_av
  have h2 := cont_U
  have h3 : Continuous (fun x : ℝ × Matrix (Fin 2) (Fin 2) ℂ => proj (av x.1)) := by
    unfold proj
    exact Continuous.matrix_vecMulVec (by fun_prop) (by fun_prop)
  unfold H
  refine h3.prodMk (h3.add ?_)
  exact ((h2.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
    (h2.comp continuous_fst).matrix_conjTranspose

lemma cont_Ht (t : ℝ) : Continuous (fun x : P1 => H t x.1) := by
  have h : Continuous (fun x : P1 => ((t, x.1) : ℝ × Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_const.prodMk continuous_subtype_val
  have h' := cont_H.comp h
  exact h'

lemma cont_HI : Continuous (fun x : unitInterval × P1 => H (Real.pi / 2 * (x.1 : ℝ)) x.2.1) := by
  have h : Continuous (fun x : unitInterval × P1 =>
      ((Real.pi / 2 * (x.1 : ℝ), x.2.1) : ℝ × Matrix (Fin 2) (Fin 2) ℂ)) :=
    Continuous.prodMk (by fun_prop) (continuous_subtype_val.comp continuous_snd)
  have h' := cont_H.comp h
  exact h'

lemma H_mem (t : ℝ) {r : Matrix (Fin 2) (Fin 2) ℂ} (hr : r ∈ P1) : H t r ∈ FlagVar := by
  obtain ⟨c, hc, rfl⟩ := hr
  have hs : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  refine ⟨av t, U t *ᵥ c, ?_, ?_, ?_, ?_, ?_⟩
  · simp [av, dotProduct, Fin.sum_univ_four, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination hs
  · simp [dotProduct, Fin.sum_univ_two] at hc
    simp [U, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination hs * (c 0 * (starRingEnd ℂ) (c 0) + c 1 * (starRingEnd ℂ) (c 1)) + hc
  · simp [av, U, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  · simp [av, U, om, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  · rw [H, proj_mul]

lemma H0_eq (r : Matrix (Fin 2) (Fin 2) ℂ) : H 0 r =
    (!![1,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0], !![1,0,0,0;0,r 0 0,r 0 1,0;0,r 1 0,r 1 1,0;0,0,0,0]) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp only [H, proj, vecMulVec_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Pi.star_apply] <;>
    fin_cases i <;> fin_cases j <;> simp [av, U]

lemma H1_eq (r : Matrix (Fin 2) (Fin 2) ℂ) : H (Real.pi / 2) r =
    (!![0,0,0,0;0,1,0,0;0,0,0,0;0,0,0,0], !![r 0 0,0,0,r 0 1;0,1,0,0;0,0,0,0;r 1 0,0,0,r 1 1]) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp only [H, proj, vecMulVec_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Pi.star_apply] <;>
    fin_cases i <;> fin_cases j <;> simp [av, U, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma H0 {r : Matrix (Fin 2) (Fin 2) ℂ} (hr : r ∈ P1) : H 0 r ∈ Springer := by
  refine ⟨H_mem 0 hr, ?_, ?_⟩ <;> rw [H0_eq] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_four]

lemma H1 {r : Matrix (Fin 2) (Fin 2) ℂ} (hr : r ∈ P1) : H (Real.pi / 2) r ∈ Springer := by
  refine ⟨H_mem _ hr, ?_, ?_⟩ <;> rw [H1_eq] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, Fin.sum_univ_four]

lemma proj_fix {a : Fin 4 → ℂ} (ha : a ⬝ᵥ star a = 1) : proj a *ᵥ a = a := by
  unfold proj
  rw [Matrix.vecMulVec_mulVec, dotProduct_comm, ha]; simp

lemma pt_mem : proj ![(1:ℂ), 0] ∈ P1 := ⟨_, by simp [dotProduct], rfl⟩

lemma core (a b : Fin 4 → ℂ) (l m n : ℂ) (ha : a ⬝ᵥ star a = 1) (hb : b ⬝ᵥ star b = 1) (hab : a ⬝ᵥ star b = 0)
    (hba : b ⬝ᵥ star a = 0)
    (ho : a ⬝ᵥ om *ᵥ b = 0) (hl : e *ᵥ a = l • a) (hm : e *ᵥ b = m • a + n • b) :
    (proj a + proj b).submatrix ![1, 2] ![1, 2] ∈ P1 := by
  have l0 : a 2 = l * a 0 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hl 0
  have l1 : a 3 = l * a 1 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hl 1
  have l2 : l = 0 ∨ a 2 = 0 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hl 2
  have l3 : l = 0 ∨ a 3 = 0 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hl 3
  have a2 : a 2 = 0 := by
    rcases l2 with h | h
    · rw [l0, h, zero_mul]
    · exact h
  have a3 : a 3 = 0 := by
    rcases l3 with h | h
    · rw [l1, h, zero_mul]
    · exact h
  have m0 : b 2 = m * a 0 + n * b 0 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hm 0
  have m1 : b 3 = m * a 1 + n * b 1 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hm 1
  have m2 : n = 0 ∨ b 2 = 0 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four, a2] using congrFun hm 2
  have m3 : n = 0 ∨ b 3 = 0 := by
    simpa [e, Matrix.mulVec, dotProduct, Fin.sum_univ_four, a3] using congrFun hm 3
  clear hl hm l0 l1 l2 l3
  simp [om, Matrix.mulVec, dotProduct, Fin.sum_univ_four, a2, a3] at ha hb hab hba ho
  have key : (b 2 = 0 ∧ b 3 = 0) ∨ (a 1 = 0 ∧ b 3 = 0 ∧ b 0 = 0) ∨ (a 0 = 0 ∧ b 2 = 0 ∧ b 1 = 0) := by
    by_cases hn : n = 0
    · subst hn
      simp only [zero_mul, add_zero] at m0 m1
      have h : m * (a 0 * a 1) = 0 := by
        rw [m0, m1] at ho
        linear_combination ho / 2
      rcases mul_eq_zero.1 h with h | h
      · left; simp [m0, m1, h]
      · rcases mul_eq_zero.1 h with h | h
        · right; right
          simp only [h, zero_mul, zero_add, map_zero, mul_zero] at ha hba m0
          have h1 : (starRingEnd ℂ) (a 1) ≠ 0 := by intro h; simp [h] at ha
          exact ⟨h, m0, (mul_eq_zero.1 hba).resolve_right h1⟩
        · right; left
          simp only [h, zero_mul, add_zero, map_zero, mul_zero] at ha hba m1
          have h1 : (starRingEnd ℂ) (a 0) ≠ 0 := by intro h; simp [h] at ha
          exact ⟨h, m1, (mul_eq_zero.1 hba).resolve_right h1⟩
    · exact Or.inl ⟨m2.resolve_left hn, m3.resolve_left hn⟩
  rcases key with ⟨h2, h3⟩ | ⟨h1, h3, h0⟩ | ⟨h0, h2, h1⟩
  · have hV : !![a 0, a 1; b 0, b 1] * (!![a 0, a 1; b 0, b 1])ᴴ = 1 := by
      simp only [h2, h3, map_zero, mul_zero, add_zero] at hb hab hba
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hab, hba]
    have hV' : (!![a 0, a 1; b 0, b 1])ᴴ * !![a 0, a 1; b 0, b 1] = 1 := mul_eq_one_comm.1 hV
    have hW := congrFun (congrFun hV' 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at hW
    convert pt_mem using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj, vecMulVec_apply, a2, h2]
    linear_combination hW
  · refine ⟨![b 1, b 2], ?_, ?_⟩
    · simp [h0, h3] at hb
      simpa [dotProduct, Fin.sum_univ_two] using hb
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [proj, vecMulVec_apply, a2, h1]
  · simp [h0] at ha
    convert pt_mem using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj, vecMulVec_apply, a2, h2, h1, ha]

lemma r_mem {x : Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ} (hx : x ∈ Springer) :
    x.2.submatrix ![1, 2] ![1, 2] ∈ P1 := by
  obtain ⟨⟨a, b, ha, hb, hab, ho, rfl⟩, h1, h2⟩ := hx
  have hba : b ⬝ᵥ star a = 0 := by
    have := congrArg star hab
    rwa [← Matrix.star_dotProduct_star, star_star, star_zero] at this
  have fa := proj_fix ha
  have fb : (proj a + proj b) *ᵥ b = b := by
    rw [Matrix.add_mulVec, proj_fix hb]
    unfold proj
    rw [Matrix.vecMulVec_mulVec, dotProduct_comm, hba]; simp
  have pv : ∀ u v : Fin 4 → ℂ, proj u *ᵥ v = (star u ⬝ᵥ v) • u := by
    intro u v
    unfold proj
    rw [Matrix.vecMulVec_mulVec]; simp
  have e1 : e *ᵥ a = (star a ⬝ᵥ (e *ᵥ a)) • a := by
    have := congrArg (fun M => M *ᵥ a) h1
    simp only [← Matrix.mulVec_mulVec, fa] at this
    rw [← pv, this]
  have e2 : e *ᵥ b = (star a ⬝ᵥ (e *ᵥ b)) • a + (star b ⬝ᵥ (e *ᵥ b)) • b := by
    have := congrArg (fun M => M *ᵥ b) h2
    simp only [← Matrix.mulVec_mulVec, fb] at this
    rw [← pv, ← pv, ← Matrix.add_mulVec, this]
  exact core a b _ _ _ ha hb hab hba ho e1 e2

noncomputable def r : TopCat.of Springer ⟶ TopCat.of P1 :=
  TopCat.ofHom ⟨fun x => ⟨x.1.2.submatrix ![1, 2] ![1, 2], r_mem x.2⟩,
    Continuous.subtype_mk
      ((continuous_snd.comp continuous_subtype_val).matrix_submatrix _ _) _⟩

noncomputable def i1 : TopCat.of P1 ⟶ TopCat.of Springer :=
  TopCat.ofHom ⟨fun x => ⟨H 0 x.1, H0 x.2⟩, Continuous.subtype_mk (cont_Ht 0) _⟩

noncomputable def i2 : TopCat.of P1 ⟶ TopCat.of Springer :=
  TopCat.ofHom ⟨fun x => ⟨H (Real.pi / 2) x.1, H1 x.2⟩,
    Continuous.subtype_mk (cont_Ht (Real.pi / 2)) _⟩

noncomputable def c : TopCat.of PUnit.{1} ⟶ TopCat.of P1 :=
  TopCat.ofHom (ContinuousMap.const _ ⟨_, pt_mem⟩)

lemma homot : ContinuousMap.Homotopic (i1 ≫ incl).hom (i2 ≫ incl).hom := by
  refine ⟨⟨⟨fun x => ⟨H (Real.pi / 2 * (x.1 : ℝ)) x.2.1, H_mem _ x.2.2⟩,
    Continuous.subtype_mk cont_HI _⟩, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    change H (Real.pi / 2 * ((0 : unitInterval) : ℝ)) x.1 = H 0 x.1
    rw [Set.Icc.coe_zero, mul_zero]
  · intro x
    apply Subtype.ext
    change H (Real.pi / 2 * ((1 : unitInterval) : ℝ)) x.1 = H (Real.pi / 2) x.1
    rw [Set.Icc.coe_one, mul_one]

lemma k1 : i1 ≫ r = 𝟙 _ := by
  ext x : 1
  apply Subtype.ext
  change (H 0 x.1).2.submatrix ![1, 2] ![1, 2] = x.1
  rw [H0_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma k2 : i2 ≫ r = (TopCat.ofHom (ContinuousMap.const P1 PUnit.unit) :
    TopCat.of P1 ⟶ TopCat.of PUnit.{1}) ≫ c := by
  ext x : 1
  apply Subtype.ext
  change (H (Real.pi / 2) x.1).2.submatrix ![1, 2] ![1, 2] = proj ![(1:ℂ), 0]
  rw [H1_eq]
  ext i j
  rw [proj, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem main2 (F : TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0})
    (hF : ∀ (S T : TopCat.{0}) (f g : S ⟶ T), ContinuousMap.Homotopic f.hom g.hom → F.map f.op = F.map g.op)
    (hn : ¬ Function.Surjective (F.map (TopCat.ofHom (ContinuousMap.const P1 PUnit.unit) :
          TopCat.of P1 ⟶ TopCat.of PUnit.{1}).op)) :
      ¬ Function.Surjective (F.map incl.op) := by
  intro hs
  apply hn
  intro z
  have hom := hF _ _ _ _ homot
  obtain ⟨x, hx⟩ := hs (F.map r.op z)
  refine ⟨F.map c.op z, ?_⟩
  have q1 : F.map (i1 ≫ r).op z = z := by rw [k1]; simp
  have q2 := congrArg (fun f => f z) (congrArg (fun f => F.map f.op) k2)
  have q3 := congrArg (fun f => f x) hom
  simp only [op_comp, F.map_comp, AddCommGrpCat.comp_apply] at q1 q2 q3
  rw [hx] at q3
  rw [← q2, ← q3, q1]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_221028.main := by
  refine ⟨⟨?_, ?_, OMA_Helpers.rank_e⟩, fun F h1 h2 => OMA_Helpers.main2 F h1 h2⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_221028.e, OMA.S_mo_221028.om, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_221028.e, Matrix.mul_apply, Fin.sum_univ_four]
