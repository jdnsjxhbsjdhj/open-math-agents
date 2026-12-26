import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R9.H2.R1.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R1.H2.R2.H2.R2.H2.R1
-- H1 := five vectors with at most four on any plane through 0 contain a frame: some linear T sends
-- three of them to the standard basis, with a dual D preserving the dot product pairing.
-- Proof: if S did not span, a nonzero functional w vanishing on S would put all 5 on one plane.
-- So S contains a basis b (indexed by Fin 3). T = coordinates in b, (D w)_i = w . b_i; then
-- (D w) . (T v) = w . (sum_i (T v)_i b_i) = w . v, and D is injective (take v = w).

open scoped Classical
open Module

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro S hS hplane
  have hspan : Submodule.span ℝ (S : Set (Fin 3 → ℝ)) = ⊤ := by
    by_contra h
    obtain ⟨φ,hφ0,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    let w : Fin 3 → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
    have hφ (v) : φ v = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
      rw [LinearMap.pi_apply_eq_sum_univ φ v]
      simp only [Fin.sum_univ_three,smul_eq_mul,w]
      ring
    have hw : w ≠ 0 := by
      intro h0
      apply hφ0
      refine LinearMap.ext fun v => ?_
      rw [hφ,h0]
      simp
    have hall : S.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) = S := by
      refine Finset.filter_true_of_mem fun v hv => ?_
      rw [← hφ]
      exact hle (Submodule.subset_span hv)
    have := hplane w hw
    rw [hall,hS] at this
    omega
  obtain ⟨b,hbS,hbspan,hbli⟩ := exists_linearIndependent ℝ (S : Set (Fin 3 → ℝ))
  haveI : Fintype b := (S.finite_toSet.subset hbS).fintype
  let bb : Basis b ℝ (Fin 3 → ℝ) := Basis.mk hbli (by rw [Subtype.range_coe,hbspan,hspan])
  have hcard : Fintype.card b = 3 := by
    rw [← Module.finrank_eq_card_basis bb,Module.finrank_fin_fun]
  let bf := bb.reindex (Fintype.equivFinOfCardEq hcard)
  have hbfS (i) : bf i ∈ S := by
    simp only [bf,Basis.reindex_apply,bb,Basis.mk_apply]
    exact hbS ((Fintype.equivFinOfCardEq hcard).symm i).2
  let T := bf.equivFun
  let Dl : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun w i => w 0 * bf i 0 + w 1 * bf i 1 + w 2 * bf i 2
      map_add' := by intro x y; funext i; simp only [Pi.add_apply]; ring
      map_smul' := by intro c x; funext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have key (w v) : Dl w 0 * T v 0 + Dl w 1 * T v 1 + Dl w 2 * T v 2 =
      w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
    have e (i) : v i = ∑ j, bf.equivFun v j * bf j i := by
      simpa [Finset.sum_apply] using congrFun (bf.sum_equivFun v).symm i
    rw [e 0,e 1,e 2]
    simp only [Fin.sum_univ_three,Dl,T,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  have hinj : Function.Injective Dl := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro w hw
    funext i
    have h := key w (Pi.single i 1)
    rw [hw] at h
    fin_cases i <;> simpa using h.symm
  refine ⟨T,LinearEquiv.ofInjectiveEndo Dl hinj,key,fun i =>
    Finset.mem_image.2 ⟨bf i,hbfS i,?_⟩⟩
  funext j
  simp [T,Basis.equivFun_self,Pi.single_apply,eq_comm]
