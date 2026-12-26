import OMAStatements.S_mo_357431
import Mathlib

open CategoryTheory Opposite TopologicalSpace Abelian

namespace OMA_Helpers
open OMA.S_mo_357431

lemma lin {k T T' P P' L L' : Type*} [Field k] [AddCommGroup T] [AddCommGroup T'] [AddCommGroup P]
    [AddCommGroup P'] [AddCommGroup L] [AddCommGroup L'] [Module k T] [Module k T'] [Module k P]
    [Module k P'] [Module k L] [Module k L'] (d : L →ₗ[k] T) (p : T →ₗ[k] P)
    (d' : L' →ₗ[k] T') (p' : T' →ₗ[k] P') (eL : L ≃ₗ[k] L') (eP : P ≃ₗ[k] P')
    (h0 : ∀ l, p (d l) = 0) (h0' : ∀ l, p' (d' l) = 0)
    (h1 : ∀ t, p t = 0 → ∃ l, d l = t) (h1' : ∀ t, p' t = 0 → ∃ l, d' l = t)
    (hd : ∀ l, d l = 0 ↔ d' (eL l) = 0)
    (hp : ∀ y, (∃ t, p t = y) ↔ ∃ t, p' t = eP y) :
    ∃ e : T ≃ₗ[k] T', ∀ x, eP (p x) = p' (e x) := by
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨u, hu⟩ := p'.rangeRestrict.exists_rightInverse_of_surjective p'.range_rangeRestrict
  have hs' : ∀ y, p (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  have hu' : ∀ y, p' (u y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hu y)
  let g : LinearMap.range p →ₗ[k] LinearMap.range p' :=
    (eP.toLinearMap.comp (LinearMap.range p).subtype).codRestrict _
      (fun y => (hp y).1 y.2)
  have hg : ∀ y, (g y : P') = eP y := fun y => rfl
  let f : (L × LinearMap.range p) →ₗ[k] T := d.coprod s
  let f' : (L × LinearMap.range p) →ₗ[k] T' := (d'.comp eL.toLinearMap).coprod (u.comp g)
  have hf : ∀ l y, f (l, y) = d l + s y := fun l y => by simp [f]
  have hf' : ∀ l y, f' (l, y) = d' (eL l) + u (g y) := fun l y => by simp [f']
  have pf : ∀ w, p (f w) = w.2 := fun ⟨l, y⟩ => by rw [hf, map_add, h0, hs', zero_add]
  have pf' : ∀ w, p' (f' w) = eP w.2 := fun ⟨l, y⟩ => by
    rw [hf', map_add, h0', hu', zero_add, hg]
  have sf : Function.Surjective f := fun t => by
    obtain ⟨l, hl⟩ := h1 (t - s ⟨p t, t, rfl⟩) (by rw [map_sub, hs', sub_self])
    exact ⟨(l, ⟨p t, t, rfl⟩), by rw [hf, hl, sub_add_cancel]⟩
  have sf' : Function.Surjective f' := fun t => by
    obtain ⟨y, hy⟩ := eP.surjective (p' t)
    let y' : LinearMap.range p := ⟨y, (hp y).2 ⟨t, hy.symm⟩⟩
    obtain ⟨l, hl⟩ := h1' (t - u (g y')) (by rw [map_sub, hu', hg, ← hy, sub_self])
    obtain ⟨l, rfl⟩ := eL.surjective l
    exact ⟨(l, y'), by rw [hf', hl, sub_add_cancel]⟩
  have hk : LinearMap.ker f = LinearMap.ker f' := by
    ext ⟨l, y⟩
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      have hy : y = 0 := by
        have := pf (l, y)
        rw [h, map_zero] at this
        exact Subtype.ext this.symm
      subst hy
      rw [hf, map_zero, add_zero] at h
      rw [hf', map_zero, map_zero, add_zero, ← hd, h]
    · intro h
      have hy : y = 0 := by
        have := pf' (l, y)
        rw [h, map_zero] at this
        exact Subtype.ext (eP.map_eq_zero_iff.1 this.symm)
      subst hy
      rw [hf', map_zero, map_zero, add_zero, ← hd] at h
      rw [hf, map_zero, add_zero, h]
  let e : T ≃ₗ[k] T' := (f.quotKerEquivOfSurjective sf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (f'.quotKerEquivOfSurjective sf'))
  have he : ∀ w, e (f w) = f' w := fun w => by
    have : (f.quotKerEquivOfSurjective sf).symm (f w) = Submodule.Quotient.mk w := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [e, LinearEquiv.trans_apply, this]
    rfl
  refine ⟨e, fun x => ?_⟩
  obtain ⟨w, rfl⟩ := sf x
  rw [he, pf, pf']

variable {k : Type} [Field k] {X : TopCat.{0}} {F : Sh X}

/-- free sheaf -/
noncomputable abbrev fr (V : Opens X) : Sh X :=
  (presheafToSheaf _ _).obj (yoneda.obj V ⋙ AddCommGrpCat.free)

lemma scal_eq (r : k →+* End F) (n : ℕ) (V : Opens X) (c : k) (x : Ext (fr V) F n) :
    (scal r n V c).hom x = x.comp (Ext.mk₀ (r c)) (add_zero n) := rfl

/-- module structure -/
noncomputable abbrev modH (r : k →+* End F) (n : ℕ) (V : Opens X) : Module k (H F n V) where
  smul c x := scal r n V c x
  one_smul x := by
    refine (scal_eq r n V 1 x).trans ?_
    rw [map_one]; exact Ext.comp_mk₀_id _
  mul_smul c d x := by
    refine (scal_eq r n V (c * d) x).trans ?_
    rw [map_mul, End.mul_def, ← Ext.mk₀_comp_mk₀]
    exact (Ext.comp_assoc_of_third_deg_zero (show Ext (fr V) F n from x)
      (Ext.mk₀ (r d)) (Ext.mk₀ (r c)) (add_zero n)).symm
  smul_zero c := map_zero (scal r n V c).hom
  smul_add c := map_add (scal r n V c).hom
  add_smul c d x := by
    refine (scal_eq r n V (c + d) x).trans ?_
    rw [map_add, Ext.mk₀_add]
    exact Ext.comp_add (show Ext (fr V) F n from x) _ _ _
  zero_smul x := by
    refine (scal_eq r n V 0 x).trans ?_
    rw [map_zero, Ext.mk₀_zero]
    exact Ext.comp_zero (show Ext (fr V) F n from x) _ _ _ _

lemma scal_res (r : k →+* End F) (n : ℕ) {V W : Opens X} (h : V ≤ W) (c : k) (x : H F n W) :
    res F n h (scal r n W c x) = scal r n V c (res F n h x) :=
  (ConcreteCategory.congr_hom (((Sheaf.cohomologyPresheafFunctor
    (Opens.grothendieckTopology X) n).map (r c)).naturality (homOfLE h).op) x).symm

/-- The square. -/
noncomputable def sq (U V : Opens X) (h : U ⊔ V = ⊤) :
    (Opens.grothendieckTopology X).MayerVietorisSquare :=
  Opens.mayerVietorisSquare'
    { X₁ := U ⊓ V
      X₂ := U
      X₃ := V
      X₄ := ⊤
      f₁₂ := homOfLE inf_le_left
      f₁₃ := homOfLE inf_le_right
      f₂₄ := homOfLE le_top
      f₃₄ := homOfLE le_top
      fac := Subsingleton.elim _ _ } h.symm rfl

/-- connecting map -/
noncomputable def del (F : Sh X) (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) :
    H F n (U ⊓ V) ⟶ H F (n+1) ⊤ := (sq U V h).δ F n (n+1) rfl

lemma del_scal (r : k →+* End F) (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) (c : k)
    (x : H F n (U ⊓ V)) :
    del F U V h n (scal r n _ c x) = scal r (n+1) ⊤ c (del F U V h n x) :=
  (Ext.comp_assoc_of_third_deg_zero (sq U V h).shortComplex_shortExact.extClass
    (show Ext (fr (U ⊓ V)) F n from x) (Ext.mk₀ (r c)) (Nat.add_comm 1 n)).symm

/-- pairs -/
noncomputable def pr {A B : AddCommGrpCat.{0}} (x : A) (y : B) : ↑(A ⊞ B) :=
  (AddCommGrpCat.biprodIsoProd A B).inv (x, y)

lemma pr_zero {A B : AddCommGrpCat.{0}} : pr (0 : A) (0 : B) = 0 :=
  map_zero (AddCommGrpCat.biprodIsoProd A B).inv.hom

lemma toB (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) (z : H F n ⊤) :
    (sq U V h).toBiprod F n z = pr (A := H F n U) (B := H F n V)
      (res F n le_top z) (res F n le_top z) := (sq U V h).toBiprod_apply F z

lemma fromB (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) (x : H F n U) (y : H F n V) :
    (sq U V h).fromBiprod F n (pr x y) =
      res F n inf_le_left x - res F n inf_le_right y :=
  (sq U V h).fromBiprod_biprodIsoProd_inv_apply F x y

lemma pr_inj {A B : AddCommGrpCat.{0}} {x x' : A} {y y' : B}
    (h : pr x y = pr x' y') : x = x' ∧ y = y' :=
  Prod.ext_iff.1 ((AddCommGrpCat.biprodIsoProd A B).addCommGroupIsoToAddEquiv.symm.injective h)

lemma pr_surj {A B : AddCommGrpCat.{0}} (w : ↑(A ⊞ B)) : ∃ (x : A) (y : B), pr x y = w := by
  obtain ⟨⟨x, y⟩, h⟩ :=
    (AddCommGrpCat.biprodIsoProd A B).addCommGroupIsoToAddEquiv.symm.surjective w
  exact ⟨x, y, h⟩

lemma glue (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) (x : H F n U) (y : H F n V) :
    (∃ z : H F n ⊤, res F n le_top z = x ∧ res F n le_top z = y) ↔
      res F n inf_le_left x = res F n inf_le_right y := by
  have ex := ((ShortComplex.ab_exact_iff _).1 (((sq U V h).sequence_exact F n (n+1) rfl).exact 0))
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact sub_eq_zero.1 ((fromB U V h n _ _).symm.trans
      ((congrArg ((sq U V h).fromBiprod F n) (toB U V h n z).symm).trans
        (ConcreteCategory.congr_hom ((sq U V h).toBiprod_fromBiprod F n) z)))
  · intro e
    obtain ⟨z, hz⟩ := ex (pr x y) ((fromB U V h n x y).trans (sub_eq_zero.2 e))
    exact ⟨z, pr_inj ((toB U V h n z).symm.trans hz)⟩

lemma del_zero (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) (w : H F n (U ⊓ V)) :
    del F U V h n w = 0 ↔ ∃ x y, res F n inf_le_left x - res F n inf_le_right y = w := by
  have ex := ((ShortComplex.ab_exact_iff _).1 (((sq U V h).sequence_exact F n (n+1) rfl).exact 1))
  constructor
  · intro e
    obtain ⟨z, hz⟩ := ex w e
    obtain ⟨x, y, rfl⟩ := pr_surj (A := H F n U) (B := H F n V) z
    exact ⟨x, y, (fromB U V h n x y).symm.trans hz⟩
  · rintro ⟨x, y, rfl⟩
    exact (congrArg (del F U V h n) (fromB U V h n x y).symm).trans
      (ConcreteCategory.congr_hom ((sq U V h).fromBiprod_δ F n (n+1) rfl) (pr x y))

lemma toB_zero (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) (z : H F n ⊤) :
    (sq U V h).toBiprod F n z = 0 ↔
    (res F n (le_top : U ≤ ⊤) z = 0 ∧ res F n (le_top : V ≤ ⊤) z = 0) :=
  ⟨fun e => pr_inj ((toB U V h n z).symm.trans (e.trans pr_zero.symm)),
   fun e => (toB U V h n z).trans ((congrArg₂ pr e.1 e.2).trans pr_zero)⟩

lemma ker_res (U V : Opens X) (h : U ⊔ V = ⊤) (n : ℕ) (z : H F (n+1) ⊤) :
    (res F (n+1) (le_top : U ≤ ⊤) z = 0 ∧ res F (n+1) (le_top : V ≤ ⊤) z = 0) ↔
      ∃ w, del F U V h n w = z := by
  have ex := ((ShortComplex.ab_exact_iff _).1 (((sq U V h).sequence_exact F n (n+1) rfl).exact 2))
  rw [← toB_zero U V h]
  constructor
  · exact ex z
  · rintro ⟨w, rfl⟩
    exact ConcreteCategory.congr_hom ((sq U V h).δ_toBiprod F n (n+1) rfl) w

lemma ker_res0 (U V : Opens X) (h : U ⊔ V = ⊤) (z : H F 0 ⊤)
    (e1 : res F 0 (le_top : U ≤ ⊤) z = 0) (e2 : res F 0 (le_top : V ≤ ⊤) z = 0) : z = 0 := by
  have h0 := (toB_zero U V h 0 z).2 ⟨e1, e2⟩
  have h1 := (sq U V h).biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply F z
  rw [h0, map_zero] at h1
  replace h1 := (map_zero Ext.biprodAddEquiv.symm).symm.trans h1
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective _ _).2 (show Ext (sq U V h).shortComplex.X₃ F 0 from z)
  have h2 : (Ext.mk₀ (sq U V h).shortComplex.g).comp (Ext.mk₀ g) (zero_add 0) = 0 := by
    rw [hg]; exact h1.symm
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] at h2
  haveI := (sq U V h).shortComplex_shortExact.epi_g
  have h3 : g = 0 := (cancel_epi (sq U V h).shortComplex.g).1 (h2.trans Limits.comp_zero.symm)
  rw [h3, Ext.mk₀_zero] at hg
  exact hg.symm

lemma cover (S : TwoStrata X) : S.U ⊔ S.N = ⊤ := by
  ext x
  by_cases hx : x ∈ S.Z
  · simpa using Or.inr (S.subset hx)
  · simpa using Or.inl (show x ∈ S.U from hx)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_357431 in
theorem OMA.solution : type_of% @OMA.S_mo_357431.main := by
  intro k _ X X' S S' F F' r r' D n
  letI m1 := fun n V => modH r n V
  letI m2 := fun n V => modH r' n V
  let p : H F n ⊤ →ₗ[k] (H F n S.U × H F n S.N) :=
    { toFun := fun z => (res F n le_top z, res F n le_top z)
      map_add' := fun x y => Prod.ext (map_add (res F n le_top).hom x y)
        (map_add (res F n le_top).hom x y)
      map_smul' := fun c x => Prod.ext (scal_res r n le_top c x) (scal_res r n le_top c x) }
  let p' : H F' n ⊤ →ₗ[k] (H F' n S'.U × H F' n S'.N) :=
    { toFun := fun z => (res F' n le_top z, res F' n le_top z)
      map_add' := fun x y => Prod.ext (map_add (res F' n le_top).hom x y)
        (map_add (res F' n le_top).hom x y)
      map_smul' := fun c x => Prod.ext (scal_res r' n le_top c x) (scal_res r' n le_top c x) }
  let eP : (H F n S.U × H F n S.N) ≃ₗ[k] (H F' n S'.U × H F' n S'.N) :=
    LinearEquiv.prodCongr { D.a n with map_smul' := D.a_scal n }
      { D.b n with map_smul' := D.b_scal n }
  have hp : ∀ y, (∃ t, p t = y) ↔ ∃ t, p' t = eP y := by
    rintro ⟨x, y⟩
    have h1 := glue S.U S.N (cover S) n x y
    have h2 := glue S'.U S'.N (cover S') n (D.a n x) (D.b n y)
    rw [← D.a_res, ← D.b_res, (D.l n).injective.eq_iff, ← h1] at h2
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨z, hz⟩ := h2.2 ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
      exact ⟨z, Prod.ext hz.1 hz.2⟩
    · rintro ⟨t, ht⟩
      obtain ⟨z, hz⟩ := h2.1 ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
      exact ⟨z, Prod.ext hz.1 hz.2⟩
  have key : ∃ e : H F n ⊤ ≃ₗ[k] H F' n ⊤, ∀ x, eP (p x) = p' (e x) := by
    cases n with
    | zero =>
      refine lin (0 : PUnit →ₗ[k] _) p (0 : PUnit →ₗ[k] _) p' (LinearEquiv.refl k _) eP
        (fun l => map_zero p) (fun l => map_zero p') (fun t ht => ⟨0, ?_⟩) (fun t ht => ⟨0, ?_⟩)
        (fun l => by simp) hp
      · exact (ker_res0 _ _ (cover S) t (congrArg Prod.fst ht) (congrArg Prod.snd ht)).symm
      · exact (ker_res0 _ _ (cover S') t (congrArg Prod.fst ht) (congrArg Prod.snd ht)).symm
    | succ n =>
      let d : H F n (S.U ⊓ S.N) →ₗ[k] H F (n+1) ⊤ :=
        { (del F _ _ (cover S) n).hom with map_smul' := del_scal r _ _ (cover S) n }
      let d' : H F' n (S'.U ⊓ S'.N) →ₗ[k] H F' (n+1) ⊤ :=
        { (del F' _ _ (cover S') n).hom with map_smul' := del_scal r' _ _ (cover S') n }
      let eL : H F n (S.U ⊓ S.N) ≃ₗ[k] H F' n (S'.U ⊓ S'.N) :=
        { D.l n with map_smul' := D.l_scal n }
      refine lin d p d' p' eL eP (fun l => ?_) (fun l => ?_) (fun t ht => ?_) (fun t ht => ?_)
        (fun l => ?_) hp
      · have := (ker_res _ _ (cover S) n _).2 ⟨l, rfl⟩
        exact Prod.ext this.1 this.2
      · have := (ker_res _ _ (cover S') n _).2 ⟨l, rfl⟩
        exact Prod.ext this.1 this.2
      · exact (ker_res _ _ (cover S) n t).1 ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩
      · exact (ker_res _ _ (cover S') n t).1 ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩
      · refine (del_zero _ _ (cover S) n l).trans
          (Iff.trans ?_ (del_zero _ _ (cover S') n (D.l n l)).symm)
        constructor
        · rintro ⟨x, y, rfl⟩
          exact ⟨D.a n x, D.b n y, by rw [map_sub, D.a_res, D.b_res]⟩
        · rintro ⟨x, y, h⟩
          obtain ⟨x, rfl⟩ := (D.a n).surjective x
          obtain ⟨y, rfl⟩ := (D.b n).surjective y
          rw [← D.a_res, ← D.b_res, ← map_sub] at h
          exact ⟨x, y, (D.l n).injective h⟩
  obtain ⟨e, he⟩ := key
  exact ⟨e.toAddEquiv, fun c x => e.map_smul c x, fun x => congrArg Prod.fst (he x),
    fun x => congrArg Prod.snd (he x)⟩
