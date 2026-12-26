import OMAStatements.S_mo_393702
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_393702 Set

lemma mkBt_oq (A : Gauge) : IsOpenQuotientMap A.mkBt := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  change IsOpen (A.mkBt ⁻¹' (A.mkBt '' U))
  have : A.mkBt ⁻¹' (A.mkBt '' U) = ⋃ g : {g : A.G // A.ev g = 1}, (fun x : A.C => g.1 • x) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨g, hg, e⟩ := A.based.symm (Quotient.exact h)
      exact ⟨⟨g, hg⟩, by rw [e]; exact hy⟩
    · rintro ⟨⟨g, hg⟩, h⟩
      exact ⟨_, h, Quotient.sound (s := A.based) (A.based.symm ⟨g, hg, rfl⟩)⟩
  rw [this]
  exact isOpen_iUnion fun g => hU.preimage (continuous_const_smul g.1)

lemma mkB_oq (A : Gauge) : IsOpenQuotientMap A.mkB := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  change IsOpen (A.mkB ⁻¹' (A.mkB '' U))
  have : A.mkB ⁻¹' (A.mkB '' U) = ⋃ g : A.G, (fun x : A.C => g • x) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨g, e⟩ := A.full.symm (Quotient.exact h)
      exact ⟨g, by rw [e]; exact hy⟩
    · rintro ⟨g, h⟩
      exact ⟨_, h, Quotient.sound (s := A.full) (A.full.symm ⟨g, rfl⟩)⟩
  rw [this]
  exact isOpen_iUnion fun g => hU.preimage (continuous_const_smul g)

lemma proj_cont (A : Gauge) : Continuous A.proj :=
  (mkBt_oq A).isQuotientMap.continuous_iff.2 (mkB_oq A).continuous

lemma proj_open (A : Gauge) : IsOpenMap A.proj := by
  intro U hU
  have : A.proj '' U = A.mkB '' (A.mkBt ⁻¹' U) := by
    ext b
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨x, rfl⟩ := (mkBt_oq A).surjective e
      exact ⟨x, he, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [this]
  exact (mkB_oq A).isOpenMap _ (hU.preimage (mkBt_oq A).continuous)

lemma rot_cont (A : Gauge) : Continuous fun p : Circle × A.Bt => A.rot p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap (mkBt_oq A)).continuous_comp_iff]
  change Continuous fun p : Circle × A.C => A.mkBt (A.cst p.1 • p.2)
  exact (mkBt_oq A).continuous.comp ((A.cst_cont.comp continuous_fst).smul continuous_snd)

lemma rot_one (A : Gauge) (e : A.Bt) : A.rot 1 e = e := by
  obtain ⟨x, rfl⟩ := (mkBt_oq A).surjective e
  change A.mkBt (A.cst 1 • x) = _
  rw [map_one, one_smul]

lemma proj_rot (A : Gauge) (z : Circle) (e : A.Bt) : A.proj (A.rot z e) = A.proj e := by
  obtain ⟨x, rfl⟩ := (mkBt_oq A).surjective e
  exact Quotient.sound (s := A.full) (A.full.symm ⟨A.cst z, rfl⟩)

lemma exists_rot (A : Gauge) (e f : A.Bt) (h : A.proj e = A.proj f) : ∃ z, A.rot z e = f := by
  obtain ⟨x, rfl⟩ := (mkBt_oq A).surjective e
  obtain ⟨y, rfl⟩ := (mkBt_oq A).surjective f
  obtain ⟨g, hg⟩ := Quotient.exact h
  refine ⟨A.ev g, Quotient.sound (s := A.based) ⟨g * (A.cst (A.ev g))⁻¹, ?_, ?_⟩⟩
  · rw [map_mul, map_inv, A.ev_cst, mul_inv_cancel]
  · rw [mul_smul, inv_smul_smul, hg]

lemma rot_free (A : Gauge) (hA : A.Free) (z : Circle) (e : A.Bt) (h : A.rot z e = e) : z = 1 := by
  obtain ⟨x, rfl⟩ := (mkBt_oq A).surjective e
  obtain ⟨g, hg, h⟩ := Quotient.exact h
  have := hA (g * A.cst z) x (by rw [mul_smul]; exact h)
  have h2 := congrArg A.ev this
  rwa [map_mul, hg, A.ev_cst, one_mul, map_one] at h2

lemma rBt_cont {X K : Gauge} (R : Restr X K) : Continuous R.rBt :=
  (mkBt_oq X).isQuotientMap.continuous_iff.2 ((mkBt_oq K).continuous.comp R.cont)

lemma r_proj {X K : Gauge} (R : Restr X K) (e : X.Bt) : R.r (X.proj e) = K.proj (R.rBt e) := by
  obtain ⟨x, rfl⟩ := (mkBt_oq X).surjective e
  rfl

lemma rBt_rot {X K : Gauge} (R : Restr X K) (z : Circle) (e : X.Bt) :
    R.rBt (X.rot z e) = K.rot z (R.rBt e) := by
  obtain ⟨x, rfl⟩ := (mkBt_oq X).surjective e
  change K.mkBt (R.res (X.cst z • x)) = K.mkBt (K.cst z • R.res x)
  rw [R.equiv, R.ρ_cst]

lemma lift_ex {X K : Gauge} (R : Restr X K) (b : X.B) (f : K.Bt) (h : R.r b = K.proj f) :
    ∃ e, X.proj e = b ∧ R.rBt e = f := by
  obtain ⟨x, rfl⟩ := (mkB_oq X).surjective b
  obtain ⟨z, hz⟩ := exists_rot K (R.rBt (X.mkBt x)) f (by rw [← h, ← r_proj]; rfl)
  exact ⟨X.rot z (X.mkBt x), by rw [proj_rot]; rfl, by rw [rBt_rot, hz]⟩

lemma part1 {X K : Gauge} (R : Restr X K) (hK : K.Free) (hT : T2Space K.Bt) :
    ∃ Φ : X.Bt ≃ₜ {p : X.B × K.Bt // R.r p.1 = K.proj p.2}, ∀ e, (Φ e).1 = (X.proj e, R.rBt e) := by
  let F : X.Bt → {p : X.B × K.Bt // R.r p.1 = K.proj p.2} :=
    fun e => ⟨(X.proj e, R.rBt e), r_proj R e⟩
  have hF : Continuous F := ((proj_cont X).prodMk (rBt_cont R)).subtype_mk _
  have hb : Function.Bijective F := by
    constructor
    · intro e f h
      have h1 := congrArg (fun p => p.1.1) h
      have h2 : R.rBt e = R.rBt f := congrArg (fun p => p.1.2) h
      obtain ⟨z, rfl⟩ := exists_rot X e f h1
      rw [rBt_rot] at h2
      rw [rot_free K hK z _ h2.symm, rot_one]
    · rintro ⟨⟨b, f⟩, h⟩
      obtain ⟨e, h1, h2⟩ := lift_ex R b f h
      exact ⟨e, Subtype.ext (Prod.ext h1 h2)⟩
  have ho : IsOpenMap F := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨V, W, hV, hW, h1V, heW, hVW⟩ := isOpen_prod_iff.1 (hU.preimage (rot_cont X)) 1 e
      (by change X.rot 1 e ∈ U; rwa [rot_one])
    have hn : IsOpen {p : Circle × K.Bt × K.Bt | K.rot p.1 p.2.1 ≠ p.2.2} :=
      isOpen_ne_fun ((rot_cont K).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        (continuous_snd.comp continuous_snd)
    obtain ⟨S, T, -, hT', hS, hTe, hST⟩ := generalized_tube_lemma hV.isClosed_compl.isCompact
      (isCompact_singleton (x := (R.rBt e, R.rBt e))) hn (by
        rintro ⟨z, p⟩ ⟨hz, hp⟩ h
        obtain rfl : p = _ := hp
        exact hz (by rw [rot_free K hK z _ h]; exact h1V))
    obtain ⟨N1, N2, h1, h2, he1, he2, hN⟩ := isOpen_prod_iff.1 hT' _ _ (hTe rfl)
    have hP : IsOpen {p : {p : X.B × K.Bt // R.r p.1 = K.proj p.2} |
        p.1.1 ∈ X.proj '' (W ∩ R.rBt ⁻¹' N1) ∧ p.1.2 ∈ N2} :=
      ((proj_open X _ (hW.inter (h1.preimage (rBt_cont R)))).preimage
        (continuous_fst.comp continuous_subtype_val)).inter
        (h2.preimage (continuous_snd.comp continuous_subtype_val))
    refine Filter.mem_of_superset (hP.mem_nhds ⟨⟨e, ⟨heW, he1⟩, rfl⟩, he2⟩) ?_
    rintro ⟨⟨b, f⟩, h⟩ ⟨⟨e', ⟨hw, hn1⟩, hb'⟩, hf⟩
    dsimp only at h hb' hf
    subst hb'
    obtain ⟨z, hz⟩ := exists_rot K (R.rBt e') f (by rw [← h, r_proj])
    have hzV : z ∈ V := by
      by_contra hzV
      exact hST (show (z, R.rBt e', f) ∈ S ×ˢ T from ⟨hS hzV, hN ⟨hn1, hf⟩⟩) hz
    exact ⟨X.rot z e', hVW (show (z, e') ∈ V ×ˢ W from ⟨hzV, hw⟩),
      Subtype.ext (Prod.ext (proj_rot X z e') ((rBt_rot R z e').trans hz))⟩
  exact ⟨(Equiv.ofBijective F hb).toHomeomorphOfContinuousOpen hF ho, fun e => rfl⟩

/-- group acting on itself -/
noncomputable def GK : Gauge where
  G := Circle × ℤˣ
  C := Circle × ℤˣ
  grp := inferInstance
  topG := inferInstance
  topC := inferInstance
  act := Monoid.toMulAction _
  cont := ⟨continuous_mul⟩
  ev := MonoidHom.fst _ _
  cst := MonoidHom.inl _ _
  cst_cont := by
    change Continuous fun z : Circle => (z, (1 : ℤˣ))
    fun_prop
  ev_cst := fun _ => rfl
  cst_comm := fun _ _ => mul_comm _ _

/-- the circle acting on the first factor -/
noncomputable def aX : MulAction Circle (Circle × ℤˣ) where
  smul := fun z p => (z * p.1, p.2)
  one_smul := fun _ => Prod.ext (one_mul _) rfl
  mul_smul := fun _ _ _ => Prod.ext (mul_assoc _ _ _) rfl

/-- circle only -/
noncomputable def GX : Gauge where
  G := Circle
  C := Circle × ℤˣ
  grp := inferInstance
  topG := inferInstance
  topC := inferInstance
  act := aX
  cont := letI := aX; ⟨by
    change Continuous fun q : Circle × (Circle × ℤˣ) => (q.1 * q.2.1, q.2.2)
    fun_prop⟩
  ev := MonoidHom.id _
  cst := MonoidHom.id _
  cst_cont := continuous_id
  ev_cst := fun _ => rfl
  cst_comm := fun _ _ => mul_comm (G := Circle) _ _

/-- the inclusion -/
noncomputable def RR : Restr GX GK where
  ρ := MonoidHom.inl Circle ℤˣ
  res := fun x => x
  cont := continuous_id
  equiv := fun g x => Prod.ext rfl (one_mul (M := ℤˣ) _).symm
  ev_ρ := fun _ => rfl
  ρ_cst := fun _ => rfl

lemma part5 : ∃ (X K : Gauge) (R : Restr X K) (Sol : Set X.C), K.Free ∧ T2Space K.Bt ∧
      (∀ g : X.G, ∀ x ∈ Sol, g • x ∈ Sol) ∧
      Set.InjOn R.res Sol ∧ (X.mkB '' Sol).ncard = 2 ∧ (R.r '' (X.mkB '' Sol)).ncard = 1 := by
  refine ⟨GX, GK, RR, univ, ?_, ?_, fun _ _ _ => mem_univ _, fun _ _ _ _ h => h, ?_, ?_⟩
  · intro g x h
    exact mul_eq_right (M := Circle × ℤˣ) |>.1 h
  · let φ : GK.Bt → Circle := Quotient.lift (fun x : Circle × ℤˣ => x.1) (by
      rintro x y ⟨g, hg, e⟩
      have h1 : g.1 * x.1 = y.1 := congrArg Prod.fst e
      have h2 : g.1 = 1 := hg
      rw [← h1, h2, one_mul])
    have hφ : Continuous φ := (mkBt_oq GK).isQuotientMap.continuous_iff.2 continuous_fst
    refine T2Space.of_injective_continuous (f := φ) ?_ hφ
    intro a b h
    obtain ⟨x, rfl⟩ := (mkBt_oq GK).surjective a
    obtain ⟨y, rfl⟩ := (mkBt_oq GK).surjective b
    have h : x.1 = y.1 := h
    refine Quotient.sound (s := GK.based) ⟨((1 : Circle), y.2 * x.2⁻¹), rfl, ?_⟩
    exact Prod.ext ((one_mul _).trans h) (inv_mul_cancel_right (G := ℤˣ) _ _)
  · rw [ncard_eq_two]
    refine ⟨GX.mkB ((1 : Circle), (1 : ℤˣ)), GX.mkB ((1 : Circle), (-1 : ℤˣ)), ?_, ?_⟩
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      have h1 : (1 : ℤˣ) = -1 := congrArg Prod.snd hg
      exact absurd h1 (by decide)
    · ext b
      constructor
      · rintro ⟨⟨z, s⟩, -, rfl⟩
        rcases Int.units_eq_one_or s with rfl | rfl
        · exact Or.inl (Quotient.sound (s := GX.full)
            (GX.full.symm ⟨z, Prod.ext (mul_one (M := Circle) _) rfl⟩))
        · exact Or.inr (Quotient.sound (s := GX.full)
            (GX.full.symm ⟨z, Prod.ext (mul_one (M := Circle) _) rfl⟩))
      · rintro (rfl | rfl) <;> exact ⟨_, mem_univ _, rfl⟩
  · rw [ncard_eq_one]
    refine ⟨GK.mkB ((1 : Circle), (1 : ℤˣ)), ?_⟩
    ext b
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact Quotient.sound (s := GK.full)
        (GK.full.symm ⟨x, mul_one (M := Circle × ℤˣ) _⟩)
    · rintro rfl
      exact ⟨_, ⟨((1 : Circle), (1 : ℤˣ)), mem_univ _, rfl⟩, rfl⟩

end OMA_Helpers

open OMA.S_mo_393702 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_393702.main := by
  refine ⟨fun X K R hK hT => ⟨part1 R hK hT, rBt_rot R, ?_, ?_, ?_⟩, part5, ?_⟩
  · rintro m s ⟨hs, hz⟩
    refine ⟨⟨hs.comp (rBt_cont R), fun z e => ?_⟩, ?_⟩
    · rw [Function.comp_apply, rBt_rot, hz]; rfl
    · ext b
      constructor
      · rintro ⟨e, rfl, h⟩
        exact ⟨R.rBt e, (r_proj R e).symm, h⟩
      · rintro ⟨f, h, h0⟩
        obtain ⟨e, h1, rfl⟩ := lift_ex R b f h.symm
        exact ⟨e, h1, h0⟩
  · intro Sol hS hi
    constructor
    · intro h x hx y hy u hu
      obtain ⟨g, hg⟩ := Quotient.exact (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        (Quotient.sound (s := K.full) ⟨u, hu⟩))
      refine ⟨g, ?_⟩
      have := hK (u⁻¹ * R.ρ g) (R.res x) (by
        rw [mul_smul, ← R.equiv, hg, ← hu, inv_smul_smul])
      exact (inv_mul_eq_one.1 this).symm
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      obtain ⟨u, hu⟩ := Quotient.exact e
      obtain ⟨g, rfl⟩ := h x hx y hy u hu
      exact Quotient.sound (s := X.full) ⟨g, hi (hS g x hx) hy (by rw [R.equiv, hu])⟩
  · intro M D sgn sgn' hi h
    rw [← Set.image_inter_preimage, finsum_mem_image (hi.mono Set.inter_subset_left)]
    exact finsum_mem_congr rfl fun b hb => (h b hb.1).symm
  · intro X _ _ K hc h1 h2 u
    obtain ⟨a⟩ : Nonempty K := inferInstance
    obtain ⟨t, ht⟩ := Circle.exp_surjective (u a)
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts u a t ht
    obtain ⟨G, hG⟩ := F.exists_restrict_eq hc
    refine ⟨Circle.exp.comp G, ?_⟩
    ext x
    have h3 := congrFun hF x
    have h4 := DFunLike.congr_fun hG x
    rw [← h3, Function.comp_apply, ← h4]
    rfl
