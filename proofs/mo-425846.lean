import OMAStatements.S_mo_425846
import Mathlib
-- ID: mo-425846
-- UTC: 2026-12-25T20:35:44Z
-- SHA: 8b3708c636ff40042a7230642a34c3434515f45a
-- Model: GPT-6
open OMA.S_mo_425846 Filter Topology OnePoint

set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_425846.main := by
  classical
  rintro H htwo ⟨T⟩
  let j : OnePoint ℝ → OnePoint ℝ := fun z =>
    z.elim (↑(0 : ℝ)) (fun x => if x = 0 then ∞ else ↑x⁻¹)
  have jj : Function.Involutive j := by
    intro z
    induction z using OnePoint.rec with
    | infty => simp [j]
    | coe x =>
      by_cases hx : x = 0
      · subst x; simp [j]
      · simp [j, hx]
  have cj : Continuous j := by
    rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have aux : ∀ x : ℝ, x ≠ 0 → j ↑x = ↑x⁻¹ := by
      intro x hx; simp [j, hx]
    constructor
    · refine (OnePoint.continuous_coe.continuousAt.tendsto.comp
        (tendsto_inv₀_cobounded (α := ℝ))).congr' ?_
      filter_upwards [show {(0 : ℝ)}ᶜ ∈ Bornology.cobounded ℝ from
        Bornology.isBounded_singleton] with x hx using (aux x hx).symm
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds]
      have ht := OnePoint.tendsto_coe_infty (X := ℝ)
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at ht
      have hz : j ↑(0 : ℝ) = ∞ := by simp [j]
      simp only [hz]
      refine (ht.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (aux y hy).symm
    · apply (OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.inv₀ hx)).congr
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy using (aux y hy).symm
  let E := PUnit.{1} × (Fin 1 → ℝ)
  let d : ℝ ≃ₜ E :=
    { toFun := fun x => (PUnit.unit, fun _ => x)
      invFun := fun p => p.2 0
      left_inv := fun _ => rfl
      right_inv := by
        intro p; apply Prod.ext (Subsingleton.elim _ _)
        funext i; exact congrArg p.2 (Subsingleton.elim 0 i)
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_apply 0).comp continuous_snd }
  let X := onePointPt E
  let b := d.onePointCongr
  let J : OnePoint ℝ ≃ₜ OnePoint ℝ := ⟨⟨j,j,jj,jj⟩,cj,cj⟩
  let C := fun a : ℝ => J.trans ((Homeomorph.addRight a).onePointCongr.trans b)
  let W := fun a : ℝ => {z : OnePoint E | z ≠ (↑(d a) : OnePoint E)}
  have ex (a : ℝ) (z : W a) : ∃ t : ℝ, C a ↑t = z.val := by
    have ha : C a ∞ = (↑(d a) : OnePoint E) := by change (↑(d (0+a)) : OnePoint E) = _; rw [zero_add]
    have hn : (C a).symm z.val ≠ ∞ := by
      rw [Ne, Homeomorph.symm_apply_eq, ha]; exact z.property
    obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp hn
    exact ⟨t, by rw [ht, Homeomorph.apply_symm_apply]⟩
  choose u hu using ex
  have cu (a : ℝ) : Continuous (u a) := by
    apply OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    apply (C a).isEmbedding.continuous_iff.mpr
    convert (continuous_subtype_val (p := fun z => z ∈ W a)) using 1
    funext z; exact hu a z
  have mem (a t : ℝ) : C a ↑t ∈ W a := by
    change C a ↑t ≠ (↑(d a) : OnePoint E)
    have ha : C a ∞ = (↑(d a) : OnePoint E) := by change (↑(d (0+a)) : OnePoint E) = _; rw [zero_add]
    rw [← ha, (C a).injective.ne_iff]; simp
  have contr (a : ℝ) (hp : X.pt ∈ W a) (x : H.H 1 (subPt X (W a) hp)) : x = 0 := by
    apply H.vanish_contractible
    let o : W a := ⟨X.pt,hp⟩
    let L : unitInterval × W a → ℝ := fun p =>
      (1-p.1.val) * u a p.2 + p.1.val * u a o
    have cl : Continuous L := by unfold L; fun_prop
    refine ⟨⟨fun p => ⟨_,mem a (L p)⟩,
      ((C a).continuous.comp (OnePoint.continuous_coe.comp cl)).subtype_mk _⟩, ?_, ?_, ?_⟩
    · intro z; apply Subtype.ext
      change C a ↑(L (0,z)) = z.val
      simp [L]; exact hu a z
    · intro z; apply Subtype.ext
      change C a ↑(L (1,z)) = o.val
      simp [L, hu]
    · intro s; apply Subtype.ext
      change C a ↑(L (s,o)) = o.val
      rw [show L (s,o) = u a o by dsimp [L]; ring, hu]
  let U := W 1
  let V := W (-1)
  have ho (a : ℝ) : IsOpen (W a) := isClosed_singleton.isOpen_compl
  have cov : U ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    change z ≠ (↑(d 1) : OnePoint E) ∨ z ≠ (↑(d (-1)) : OnePoint E)
    by_contra! h
    have := d.injective (OnePoint.coe_injective (h.1.symm.trans h.2))
    norm_num at this
  have hp : X.pt ∈ U ∩ V := ⟨OnePoint.infty_ne_coe _, OnePoint.infty_ne_coe _⟩
  let A := ContinuousLinearEquiv.neg (M := Fin 1 → ℝ) ℝ
  let m := (Homeomorph.refl PUnit.{1}).prodCongr A.toHomeomorph
  let f : PointedMap X X := ⟨⟨_,m.onePointCongr.continuous⟩,rfl⟩
  have fd (x : ℝ) : f.toFun (↑(d x) : OnePoint E) = (↑(d (-x)) : OnePoint E) := rfl
  have ff (z : OnePoint E) : f.toFun (f.toFun z) = z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      obtain ⟨x,rfl⟩ := d.surjective p
      rw [fd,fd,neg_neg]
  have fu : ∀ z ∈ U, f.toFun z ∈ V := by
    intro z hz he
    have eq := congrArg f.toFun (show f.toFun z = (↑(d (-1)) : OnePoint E) from he)
    rw [ff,fd,neg_neg] at eq
    exact hz eq
  have fv : ∀ z ∈ V, f.toFun z ∈ U := by
    intro z hz he
    have eq := congrArg f.toFun (show f.toFun z = (↑(d 1) : OnePoint E) from he)
    rw [ff,fd] at eq
    exact hz eq
  let D := subPt X (U ∩ V) hp
  let B := subPt X (V ∩ U) ⟨hp.2,hp.1⟩
  let g : PointedMap B D :=
    ⟨⟨fun z => ⟨f.toFun z.val, fv _ z.property.1, fu _ z.property.2⟩,
      (f.toFun.continuous.comp continuous_subtype_val).subtype_mk _⟩,Subtype.ext f.map_pt⟩
  let k := g.comp (interSwapPt X U V hp)
  let w : D.carrier → ℝ := fun z => u 1 ⟨z.val,z.property.1⟩
  have cw : Continuous w := (cu 1).comp (continuous_subtype_val.subtype_mk _)
  have hw (z : D.carrier) : C 1 ↑(w z) = z.val := hu 1 _
  have coord (z : D.carrier) (x : ℝ) (hz : z.val = (↑(d x) : OnePoint E)) :
      w z = (x - 1)⁻¹ := by
    have hn : x - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro hx; exact z.property.1 (hz.trans (by rw [hx])))
    apply OnePoint.coe_injective
    apply (C 1).injective
    rw [hw, hz]
    change _ = OnePoint.map d (OnePoint.map (fun y : ℝ => y + 1) (j ↑((x-1)⁻¹)))
    simp [j,hn]
  have prod (z : D.carrier) : (2*w z+1)*(2*w (k.toFun z)+1) = 1 := by
    have hk : (k.toFun z).val = f.toFun z.val := rfl
    rcases eq_or_ne z.val (∞ : OnePoint E) with hz|hz
    · have h0 : C 1 ↑(0 : ℝ) = ∞ := by
        change OnePoint.map d (OnePoint.map (fun y : ℝ => y + 1) (j ↑(0 : ℝ))) = _
        simp [j]
      have wz : w z = 0 := OnePoint.coe_injective ((C 1).injective ((hw z).trans (hz.trans h0.symm)))
      have wk : w (k.toFun z) = 0 := by
        apply OnePoint.coe_injective
        apply (C 1).injective
        rw [hw,hk,hz,h0]; rfl
      simp [wz,wk]
    obtain ⟨p,hp'⟩ := OnePoint.ne_infty_iff_exists.mp hz
    obtain ⟨x,rfl⟩ := d.surjective p
    have hn : x - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro hx; exact z.property.1 (hp'.symm.trans (by rw [hx])))
    have hm : -x - 1 ≠ 0 := by
      intro hx; exact z.property.2 (hp'.symm.trans (by rw [show x = -1 by linarith]))
    rw [coord z x hp'.symm, coord (k.toFun z) (-x) (by rw [hk,← hp',fd])]
    field_simp
    <;> ring
  let L : unitInterval × D.carrier → ℝ := fun p =>
    (1-p.1.val)*w p.2 + p.1.val*w (k.toFun p.2)
  have cl : Continuous L := by unfold L; fun_prop
  have good (p : unitInterval × D.carrier) : C 1 ↑(L p) ∈ U ∩ V := by
    refine ⟨mem _ _, ?_⟩
    intro he
    have hm : C 1 ↑(-1/2 : ℝ) = (↑(d (-1)) : OnePoint E) := by
      change OnePoint.map d (OnePoint.map (fun y : ℝ => y + 1) (j ↑(-1/2 : ℝ))) = _
      norm_num [j]
    have eq : L p = -1/2 := OnePoint.coe_injective ((C 1).injective (he.trans hm.symm))
    have ha := prod p.2
    have hn : 2*w p.2+1 ≠ 0 := left_ne_zero_of_mul_eq_one ha
    have ident : (2*w p.2+1)*(2*L p+1) =
        (1-p.1.val)*(2*w p.2+1)^2+p.1.val := by
      dsimp [L]
      linear_combination p.1.val * ha
    rw [eq] at ident
    have hpos : 0 < (1-p.1.val)*(2*w p.2+1)^2+p.1.val := by
      rcases lt_or_eq_of_le p.1.property.2 with h|h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hn)) p.1.property.1
      · rw [h]; norm_num
    linarith
  have hom : PointedHomotopic (PointedMap.id D) k := by
    refine ⟨⟨fun p => ⟨_,good p⟩,
      ((C 1).continuous.comp (OnePoint.continuous_coe.comp cl)).subtype_mk _⟩, ?_, ?_, ?_⟩
    · intro z; apply Subtype.ext
      change C 1 ↑(L (0,z)) = z.val
      rw [show L (0,z) = w z by simp [L], hw]
    · intro z; apply Subtype.ext
      change C 1 ↑(L (1,z)) = (k.toFun z).val
      rw [show L (1,z) = w (k.toFun z) by simp [L], hw]
    · intro s; apply Subtype.ext
      change C 1 ↑(L (s,D.pt)) = D.pt.val
      rw [show L (s,D.pt) = w D.pt by dsimp [L]; rw [k.map_pt]; ring, hw]
  let β : H.H 1 X := T.thom PUnit 1
  have fixed : H.map f β = β :=
    T.thom_pullback PUnit PUnit 1 (ContinuousMap.id _) (fun _ => A) m.onePointCongr.continuous
  obtain ⟨α,hα⟩ := H.mv_exact 0 X U V (ho 1) (ho (-1)) cov hp β
    (contr 1 hp.1 _) (contr (-1) hp.2 _)
  have hid : H.map (interSwapPt X U V hp) (H.map g α) = α := by
    rw [← H.map_comp, ← H.map_homotopic hom, H.map_id]
  have nat := H.mv_natural 0 f V U U V (ho (-1)) (ho 1)
    ((Set.union_comm V U).trans cov) ⟨hp.2,hp.1⟩ (ho 1) (ho (-1)) cov hp fv fu α
  rw [hα, fixed, H.mv_swap 0 X U V (ho 1) (ho (-1)) cov hp (H.map g α), hid, hα] at nat
  obtain ⟨e,he⟩ := T.thom_fiber_basis
  apply htwo
  apply e.injective
  rw [map_zero, one_add_one_eq_two.symm, map_add, he]
  exact eq_neg_iff_add_eq_zero.mp nat

