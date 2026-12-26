import OMAStatements.S_mo_492804
-- ID: mo-492804
-- UTC: 2026-12-25T11:00:40Z
-- SHA: 9a623f9a7cc7bac9b732ea8d383610a781163ce7
-- Model: GPT-6
open OMA.S_mo_492804
open scoped IsMulCommutative ContDiff
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_492804.main := by
  classical
  intro n I
  constructor
  · rintro ⟨H, ng, ip, cp, π, sa, inj⟩
    let P := π.comp (Ideal.Quotient.mkₐ ℝ I)
    let s := Set.range P
    have comm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
      rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    have st (f : Smooth n) : star (P f) = P f := sa _
    have hc := StarAlgebra.isMulCommutative_adjoin ℂ comm (by
      rintro a ha _ ⟨g,rfl⟩
      rw [st]; exact comm a ha _ ⟨g,rfl⟩)
    let B := StarAlgebra.adjoin ℂ s
    let A := B.topologicalClosure
    have hA : IsClosed (A : Set (H →L[ℂ] H)) := B.isClosed_topologicalClosure
    let _ : CommRing A := B.commRingTopologicalClosure mul_comm
    let _ : CommCStarAlgebra A := {}
    let Q : Smooth n →+* A := P.toRingHom.codRestrict A.toSubring
      (fun f => B.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ s ⟨f,rfl⟩))
    let G := gelfandStarTransform A
    let D := WeakDual.characterSpace ℂ A
    let L (d : D) : Smooth n →+* ℂ :=
      (ContinuousMap.evalAlgHom ℂ ℂ d).toRingHom.comp (G.toRingEquiv.toRingHom.comp Q)
    have realv (d : D) (f : Smooth n) : ((L d f).re : ℂ) = L d f := by
      apply Complex.conj_eq_iff_re.mp
      have e : star (Q f) = Q f := Subtype.ext (st f)
      change (star (G (Q f))) d = G (Q f) d
      rw [← map_star, e]
    let c := algebraMap ℝ (Smooth n)
    have lc (d : D) (r : ℝ) : L d (c r) = (r : ℂ) := by
      have e : Q (c r) = algebraMap ℂ A (r : ℂ) := by
        apply Subtype.ext
        change P (algebraMap ℝ _ r) = algebraMap ℂ (H →L[ℂ] H) (r : ℂ)
        rw [P.commutes, IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H)]
        rfl
      change G (Q (c r)) d = _
      rw [e, AlgHomClass.commutes G]
      rfl
    let X : Fin n → Smooth n := fun i => ⟨fun y => y i, by change ContDiff ℝ ∞ (fun y : Space n => y i); exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff⟩
    let x : D → Space n := fun d => WithLp.toLp 2 fun i => (L d (X i)).re
    have hx : Continuous x := by
      apply (PiLp.continuous_toLp 2 _).comp
      exact continuous_pi fun i => Complex.continuous_re.comp (G (Q (X i))).continuous
    have ev (d : D) (f : Smooth n) : L d f = (f.val (x d) : ℂ) := by
      let g := f - c (L d f).re
      let t := fun i => X i - c (x d i)
      let u := g^2 + ∑ i, t i ^ 2
      have hu : L d u = 0 := by
        have ht (i) : L d (t i) = 0 := by
          unfold t
          rw [ map_sub, lc]
          exact sub_eq_zero.mpr (realv d (X i)).symm
        simp [u,g,lc,realv,ht]
      have ex : ∃ y, u.val y = 0 := by
        by_contra! h
        have hsm : ContDiff ℝ ∞ u.val := u.property
        let v : Smooth n := ⟨u.val⁻¹, by change ContDiff ℝ ∞ u.val⁻¹; exact hsm.inv h⟩
        have he : u * v = 1 := by
          apply Subtype.ext
          funext y
          exact mul_inv_cancel₀ (h y)
        have := congrArg (L d) he
        simp [hu] at this
      obtain ⟨y,hy⟩ := ex
      let E := (Pi.evalRingHom (fun _ : Space n => ℝ) y).comp (Smooth n).val.toRingHom
      change E u = 0 at hy
      simp only [u,map_add,map_pow,map_sum] at hy
      have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (E (t i)))
      have eq : y = x d := by
        ext i
        have hle := Finset.single_le_sum (f := fun i => E (t i)^2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i)
        change y i = x d i
        apply sub_eq_zero.mp
        change E (t i) = 0
        nlinarith [sq_nonneg (E g)]
      have hg : E g = 0 := by nlinarith
      change f.val y - (L d f).re = 0 at hg
      rw [← eq, sub_eq_zero.mp hg, realv]
    refine ⟨Set.range x, isCompact_range hx, ?_⟩
    ext f
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← inj.eq_iff, map_zero]
    change P f = 0 ↔ ∀ y ∈ Set.range x, f.val y = 0
    have he : P f = 0 ↔ Q f = 0 := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [he, ← G.injective.eq_iff, map_zero, ContinuousMap.ext_iff, Set.forall_mem_range]
    exact forall_congr' fun d => by
      change L d f = 0 ↔ _
      rw [ev, Complex.ofReal_eq_zero]
  · rintro ⟨K,hK,rfl⟩
    let H := lp (fun _ : K => ℂ) 2
    let T (f : Smooth n) : H →L[ℂ] H := by
      have hf : ContDiff ℝ ∞ f.val := f.property
      let C := (hK.exists_bound_of_continuousOn hf.continuous.continuousOn).choose
      have hb := (hK.exists_bound_of_continuousOn hf.continuous.continuousOn).choose_spec
      exact lp.mapCLM 2 (fun i : K => (f.val i : ℂ) • ContinuousLinearMap.id ℂ ℂ)
        (abs_nonneg C) (fun i => by
          rw [norm_smul, Complex.norm_real, ContinuousLinearMap.norm_id, mul_one]
          exact (hb i i.property).trans (le_abs_self C))
    have act (f : Smooth n) (v : H) (i : K) : T f v i = (f.val i : ℂ) * v i := rfl
    let P : Smooth n →ₐ[ℝ] (H →L[ℂ] H) :=
      { toFun := T
        map_zero' := by
          apply ContinuousLinearMap.ext; intro v; apply lp.ext; funext i
          rw [act]; change ((0 : ℝ) : ℂ) * v i = 0; simp
        map_one' := by
          apply ContinuousLinearMap.ext; intro v; apply lp.ext; funext i
          rw [act]; change ((1 : ℝ) : ℂ) * v i = v i; simp
        map_add' := by
          intro f g; apply ContinuousLinearMap.ext; intro v; apply lp.ext; funext i
          change T (f+g) v i = T f v i + T g v i
          rw [act,act,act]; simp [add_mul]
        map_mul' := by
          intro f g; apply ContinuousLinearMap.ext; intro v; apply lp.ext; funext i
          change T (f*g) v i = T f (T g v) i
          rw [act,act,act]; simp [mul_assoc]
        commutes' := by
          intro r; apply ContinuousLinearMap.ext; intro v; apply lp.ext; funext i
          rw [act]; exact Complex.real_smul.symm }
    have ker (f : Smooth n) : P f = 0 ↔ f ∈ vanishing K := by
      constructor
      · intro h y hy
        let i : K := ⟨y,hy⟩
        let v : H := lp.single 2 i 1
        have he : T f v i = 0 := by change P f v i = 0; rw [h]; rfl
        rw [act, show v i = 1 from lp.single_apply_self 2 i _, mul_one, Complex.ofReal_eq_zero] at he
        exact he
      · intro h
        apply ContinuousLinearMap.ext; intro v; apply lp.ext; funext i
        change T f v i = 0
        rw [act,h i i.property]; simp
    let R := Ideal.Quotient.liftₐ (vanishing K) P (fun f => (ker f).mpr)
    refine ⟨H, inferInstance, inferInstance, inferInstance, R, ?_, ?_⟩
    · intro a
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
      change IsSelfAdjoint (T f)
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro v w
      change inner ℂ (T f v) w = inner ℂ v (T f w)
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      apply tsum_congr; intro i
      rw [act,act]
      simp [RCLike.inner_apply, mul_assoc, mul_left_comm]
    · intro a b hab
      apply sub_eq_zero.mp
      have hh : R (a-b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
      obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (a-b)
      rw [← hf] at hh ⊢
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((ker f).mp hh)

