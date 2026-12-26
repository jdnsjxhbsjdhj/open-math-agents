import OMAStatements.S_mo_229004
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

open scoped unitInterval
open Topology

open OMA.S_mo_229004

namespace OMA.P_mo_229004

noncomputable section

abbrev lp (Z : PointedSpace) (γ : Path Z.pt Z.pt) : Path Z.pt Z.pt := γ

/-! ## Basic API -/

theorem pm_ext {X Y : PointedSpace} {f g : PointedMap X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have : f = g := ContinuousMap.ext h
  subst this
  rfl

theorem mkPH {X Y : PointedSpace} {f g : PointedMap X Y}
    (H : ContinuousMap.HomotopyRel f.toFun g.toFun {X.pt}) : PointedHomotopic f g :=
  Nonempty.intro H

theorem ph_refl {X Y : PointedSpace} (f : PointedMap X Y) : PointedHomotopic f f :=
  ContinuousMap.HomotopicRel.refl f.toFun

theorem ph_symm {X Y : PointedSpace} {f g : PointedMap X Y} (h : PointedHomotopic f g) :
    PointedHomotopic g f :=
  ContinuousMap.HomotopicRel.symm h

theorem ph_trans {X Y : PointedSpace} {f g k : PointedMap X Y} (h₁ : PointedHomotopic f g)
    (h₂ : PointedHomotopic g k) : PointedHomotopic f k :=
  ContinuousMap.HomotopicRel.trans h₁ h₂

theorem cls_eq {X Y : PointedSpace} {f g : PointedMap X Y} (h : PointedHomotopic f g) :
    pointedClass f = pointedClass g :=
  Quotient.sound h

theorem cls_exact {X Y : PointedSpace} {f g : PointedMap X Y}
    (h : pointedClass f = pointedClass g) : PointedHomotopic f g :=
  Quotient.exact h

theorem hpt {X Z : PointedSpace} {f g : PointedMap X Z}
    (F : ContinuousMap.HomotopyRel f.toFun g.toFun {X.pt}) (t : I) : F (t, X.pt) = Z.pt :=
  (F.eq_fst t (Set.mem_singleton _)).trans f.map_pt

theorem ph_post {X Z W : PointedSpace} (h : PointedMap Z W) {f g : PointedMap X Z}
    (hf : PointedHomotopic f g) : PointedHomotopic (h.comp f) (h.comp g) := by
  obtain ⟨H⟩ := hf
  exact mkPH
    { toFun := fun p => h.toFun (H p)
      continuous_toFun := h.toFun.continuous.comp H.continuous
      map_zero_left := fun x => congrArg h.toFun (H.map_zero_left x)
      map_one_left := fun x => congrArg h.toFun (H.map_one_left x)
      prop' := fun t x hx => congrArg h.toFun (H.prop' t x hx) }

theorem ph_pre {X X' Z : PointedSpace} (p : PointedMap X X') {f g : PointedMap X' Z}
    (hf : PointedHomotopic f g) : PointedHomotopic (f.comp p) (g.comp p) := by
  obtain ⟨H⟩ := hf
  exact mkPH
    { toFun := fun q => H (q.1, p.toFun q.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (p.toFun.continuous.comp continuous_snd))
      map_zero_left := fun x => H.apply_zero (p.toFun x)
      map_one_left := fun x => H.apply_one (p.toFun x)
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact H.eq_fst t (Set.mem_singleton_iff.2 p.map_pt) }

theorem comp_const {X Z W : PointedSpace} (h : PointedMap Z W) :
    h.comp (PointedMap.const X Z) = PointedMap.const X W :=
  pm_ext fun _ => h.map_pt

/-! ## Wedge API -/

theorem comp_cod {X Y Z W : PointedSpace} (h : PointedMap Z W) (f : PointedMap X Z)
    (g : PointedMap Y Z) : h.comp (wedgeCod f g) = wedgeCod (h.comp f) (h.comp g) :=
  pm_ext fun q => by rcases q with ⟨s | s⟩ <;> rfl

theorem cod_const_left {X Z : PointedSpace} (g : PointedMap X Z) :
    wedgeCod (PointedMap.const X Z) g = g.comp (wedgeProj₂ X X) :=
  pm_ext fun q => by
    rcases q with ⟨s | s⟩
    · exact g.map_pt.symm
    · rfl

theorem cod_const_right {X Z : PointedSpace} (f : PointedMap X Z) :
    wedgeCod f (PointedMap.const X Z) = f.comp (wedgeProj₁ X X) :=
  pm_ext fun q => by
    rcases q with ⟨s | s⟩
    · rfl
    · exact f.map_pt.symm

theorem ph_cod {X Y Z : PointedSpace} {f f' : PointedMap X Z} {g g' : PointedMap Y Z}
    (hf : PointedHomotopic f f') (hg : PointedHomotopic g g') :
    PointedHomotopic (wedgeCod f g) (wedgeCod f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let E : I → X.carrier ⊕ Y.carrier → Z.carrier := fun t s =>
    Sum.elim (fun x => F (t, x)) (fun y => G (t, y)) s
  have hE : ∀ t (a b : X.carrier ⊕ Y.carrier), wedgeRel X Y a b → E t a = E t b := by
    intro t a b h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hpt F t).trans (hpt G t).symm
    · exact (hpt G t).trans (hpt F t).symm
  let K : I × (WedgeSum X Y).carrier → Z.carrier := fun p =>
    Quotient.lift (s := wedgeSetoid X Y) (E p.1) (hE p.1) p.2
  have hK : Continuous K := by
    apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
    have h2 : Continuous (Sum.elim (fun q : I × X.carrier => F q) (fun q : I × Y.carrier => G q) ∘
        (Homeomorph.prodSumDistrib : I × (X.carrier ⊕ Y.carrier) ≃ₜ _)) :=
      (F.continuous.sumElim G.continuous).comp (Homeomorph.continuous _)
    refine h2.congr ?_
    rintro ⟨t, s | s⟩ <;> rfl
  exact mkPH
    { toFun := K
      continuous_toFun := hK
      map_zero_left := fun q => by
        rcases q with ⟨s | s⟩
        · exact F.apply_zero s
        · exact G.apply_zero s
      map_one_left := fun q => by
        rcases q with ⟨s | s⟩
        · exact F.apply_one s
        · exact G.apply_one s
      prop' := fun t q hq => by
        rw [Set.mem_singleton_iff] at hq
        subst hq
        exact (hpt F t).trans f.map_pt.symm }

/-! ## Pre-composition on classes -/

def preCls {X X' Z : PointedSpace} (p : PointedMap X X') :
    PointedHomotopyClasses X' Z → PointedHomotopyClasses X Z :=
  Quotient.lift (fun k => pointedClass (k.comp p)) (fun _ _ h => cls_eq (ph_pre p h))

theorem preCls_const {X X' Z : PointedSpace} (p : PointedMap X X') :
    preCls p (constClass X' Z) = constClass X Z :=
  congrArg pointedClass (pm_ext fun _ => rfl)

theorem preCls_post {X X' Z W : PointedSpace} (p : PointedMap X X') (h : PointedMap Z W)
    (a : PointedHomotopyClasses X' Z) :
    postCompClass h (preCls p a) = preCls p (postCompClass h a) :=
  Quotient.inductionOn a fun _ => rfl

theorem preCls_retract {X W Z : PointedSpace} {r : PointedMap W X} {s : PointedMap X W}
    (hs : PointedHomotopic (r.comp s) (PointedMap.id X)) (a : PointedHomotopyClasses X Z) :
    preCls s (preCls r a) = a :=
  Quotient.inductionOn a fun k => cls_eq (ph_post k hs)

def preEquiv {X X' : PointedSpace} (E : PointedHomotopyEquiv X X') (Z : PointedSpace) :
    PointedHomotopyClasses X Z ≃ PointedHomotopyClasses X' Z where
  toFun := preCls E.invFun
  invFun := preCls E.toFun
  left_inv a := preCls_retract E.left_inv a
  right_inv a := preCls_retract E.right_inv a

/-! ## Transport of natural group structures -/

def transportNG {X : PointedSpace} (G : PointedSpace → Type)
    (post : ∀ {Z W : PointedSpace}, PointedMap Z W → G Z → G W)
    (e : ∀ Z, PointedHomotopyClasses X Z ≃ G Z)
    (he : ∀ {Z W : PointedSpace} (h : PointedMap Z W) (a : PointedHomotopyClasses X Z),
      e W (postCompClass h a) = post h (e Z a))
    (one : ∀ Z, G Z) (hone : ∀ Z, e Z (constClass X Z) = one Z)
    (m : ∀ Z, G Z → G Z → G Z) (iv : ∀ Z, G Z → G Z)
    (h1m : ∀ Z a, m Z (one Z) a = a) (hm1 : ∀ Z a, m Z a (one Z) = a)
    (hnat : ∀ {Z W : PointedSpace} (h : PointedMap Z W) (a b : G Z),
      post h (m Z a b) = m W (post h a) (post h b))
    (hassoc : ∀ Z a b c, m Z (m Z a b) c = m Z a (m Z b c))
    (hiv1 : ∀ Z a, m Z (iv Z a) a = one Z) (hiv2 : ∀ Z a, m Z a (iv Z a) = one Z) :
    NaturalGroupStructure X where
  mul Z a b := (e Z).symm (m Z (e Z a) (e Z b))
  one_mul Z a := by simp only [hone, h1m, Equiv.symm_apply_apply]
  mul_one Z a := by simp only [hone, hm1, Equiv.symm_apply_apply]
  natural {Z W} h a b := by
    apply (e W).injective
    simp only [he, Equiv.apply_symm_apply, hnat]
  mul_assoc Z a b c := by simp only [Equiv.apply_symm_apply, hassoc]
  inv Z a := (e Z).symm (iv Z (e Z a))
  inv_mul_cancel Z a := by
    simp only [Equiv.apply_symm_apply, hiv1, ← hone, Equiv.symm_apply_apply]
  mul_inv_cancel Z a := by
    simp only [Equiv.apply_symm_apply, hiv2, ← hone, Equiv.symm_apply_apply]

def transportRep {X X' : PointedSpace} (E : PointedHomotopyEquiv X X')
    (N : NaturalGroupStructure X') : NaturalGroupStructure X :=
  transportNG (X := X) (fun Z => PointedHomotopyClasses X' Z) (fun h a => postCompClass h a)
    (fun Z => preEquiv E Z) (fun h a => (preCls_post E.invFun h a).symm)
    (fun Z => constClass X' Z) (fun Z => preCls_const E.invFun)
    N.mul N.inv N.one_mul N.mul_one (fun h a b => N.natural h a b) N.mul_assoc
    N.inv_mul_cancel N.mul_inv_cancel

def retractMagma {X W : PointedSpace} (N : NaturalUnitalMagma W) (r : PointedMap W X)
    (s : PointedMap X W) (hs : PointedHomotopic (r.comp s) (PointedMap.id X)) :
    NaturalUnitalMagma X where
  mul Z a b := preCls s (N.mul Z (preCls r a) (preCls r b))
  one_mul Z a := by simp only [preCls_const, N.one_mul, preCls_retract hs]
  mul_one Z a := by simp only [preCls_const, N.mul_one, preCls_retract hs]
  natural h a b := by simp only [preCls_post, N.natural]

/-! ## Loop multiplication -/

theorem evalc {A : Type} [TopologicalSpace A] {Z : PointedSpace} {F : A → Path Z.pt Z.pt}
    {T : A → I} (hF : Continuous F) (hT : Continuous T) : Continuous fun a => F a (T a) :=
  hF.eval hT

def pmul {Y Z : PointedSpace} (f g : PointedMap Y (LoopSpacePt Z)) :
    PointedMap Y (LoopSpacePt Z) where
  toFun := ⟨fun y => ((lp Z (f.toFun y)).trans (lp Z (g.toFun y)) :
      Path Z.pt Z.pt),
    Continuous.path_trans (f := fun y => (lp Z (f.toFun y)))
      (g := fun y => (lp Z (g.toFun y))) f.toFun.continuous g.toFun.continuous⟩
  map_pt := by
    show (lp Z (f.toFun Y.pt)).trans (lp Z (g.toFun Y.pt)) = Path.refl Z.pt
    rw [f.map_pt, g.map_pt]
    exact Path.refl_trans_refl

def psymm {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedMap Y (LoopSpacePt Z) where
  toFun := ⟨fun y => (lp Z ((lp Z (f.toFun y)).symm)),
    Path.continuous_symm.comp (f := fun y => (lp Z (f.toFun y))) f.toFun.continuous⟩
  map_pt := by
    show (lp Z (f.toFun Y.pt)).symm = Path.refl Z.pt
    rw [f.map_pt]
    rfl

theorem ph_pmul {Y Z : PointedSpace} {f f' g g' : PointedMap Y (LoopSpacePt Z)}
    (hf : PointedHomotopic f f') (hg : PointedHomotopic g g') :
    PointedHomotopic (pmul f g) (pmul f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact mkPH
    { toFun := fun p => (lp Z ((lp Z (F p)).trans (lp Z (G p))))
      continuous_toFun := Continuous.path_trans (f := fun p => (lp Z (F p)))
        (g := fun p => (lp Z (G p))) F.continuous G.continuous
      map_zero_left := fun y => by
        show (lp Z (F (0, y))).trans (lp Z (G (0, y))) = _
        rw [F.apply_zero, G.apply_zero]
        rfl
      map_one_left := fun y => by
        show (lp Z (F (1, y))).trans (lp Z (G (1, y))) = _
        rw [F.apply_one, G.apply_one]
        rfl
      prop' := fun t y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        show (lp Z (F (t, Y.pt))).trans (lp Z (G (t, Y.pt))) = _
        rw [hpt F t, hpt G t, (pmul f g).map_pt]
        exact Path.refl_trans_refl }

theorem ph_psymm {Y Z : PointedSpace} {f f' : PointedMap Y (LoopSpacePt Z)}
    (hf : PointedHomotopic f f') : PointedHomotopic (psymm f) (psymm f') := by
  obtain ⟨F⟩ := hf
  exact mkPH
    { toFun := fun p => (lp Z ((lp Z (F p)).symm))
      continuous_toFun :=
        Path.continuous_symm.comp (f := fun p => (lp Z (F p))) F.continuous
      map_zero_left := fun y => by
        show (lp Z (F (0, y))).symm = _
        rw [F.apply_zero]
        rfl
      map_one_left := fun y => by
        show (lp Z (F (1, y))).symm = _
        rw [F.apply_one]
        rfl
      prop' := fun t y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        show (lp Z (F (t, Y.pt))).symm = _
        rw [hpt F t, (psymm f).map_pt]
        rfl }

theorem famEval {Y Z : PointedSpace} (F A B : PointedMap Y (LoopSpacePt Z))
    (ψ : I × I → I) (hψ : Continuous ψ)
    (e0 : ∀ y s, (lp Z (F.toFun y)) (ψ (s, 0)) = Z.pt)
    (e1 : ∀ y s, (lp Z (F.toFun y)) (ψ (s, 1)) = Z.pt)
    (hA : ∀ y t, (lp Z (A.toFun y)) t = (lp Z (F.toFun y)) (ψ (0, t)))
    (hB : ∀ y t, (lp Z (B.toFun y)) t = (lp Z (F.toFun y)) (ψ (1, t))) :
    PointedHomotopic A B := by
  let P : I × Y.carrier → Path Z.pt Z.pt := fun p =>
    { toFun := fun t => (lp Z (F.toFun p.2)) (ψ (p.1, t))
      continuous_toFun := (lp Z (F.toFun p.2)).continuous.comp
        (hψ.comp (continuous_const.prodMk continuous_id))
      source' := e0 p.2 p.1
      target' := e1 p.2 p.1 }
  have hP : Continuous P := by
    rw [continuous_induced_rng]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact evalc (Z := Z) (F := fun q : (I × Y.carrier) × I => (lp Z (F.toFun q.1.2)))
      (T := fun q : (I × Y.carrier) × I => ψ (q.1.1, q.2))
      (F.toFun.continuous.comp (continuous_snd.comp continuous_fst))
      (hψ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  exact mkPH
    { toFun := P
      continuous_toFun := hP
      map_zero_left := fun y => Path.ext (funext fun t => (hA y t).symm)
      map_one_left := fun y => Path.ext (funext fun t => (hB y t).symm)
      prop' := fun s y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        refine Path.ext (funext fun t => ?_)
        show (lp Z (F.toFun Y.pt)) (ψ (s, t)) = (lp Z (A.toFun Y.pt)) t
        rw [F.map_pt, A.map_pt]
        rfl }

def cvx (φ : I → I) (p : I × I) : I :=
  ⟨(σ p.1 : ℝ) * p.2 + p.1 * φ p.2,
    show (σ p.1 : ℝ) • (p.2 : ℝ) + (p.1 : ℝ) • (φ p.2 : ℝ) ∈ I from
      convex_Icc _ _ p.2.2 (φ p.2).2 (by unit_interval) (by unit_interval) (by simp)⟩

theorem cvx_cont {φ : I → I} (hφ : Continuous φ) : Continuous (cvx φ) :=
  Continuous.subtype_mk (by fun_prop) _

theorem famReparam {Y Z : PointedSpace} (A B : PointedMap Y (LoopSpacePt Z)) (φ : I → I)
    (hφ : Continuous φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1)
    (h : ∀ y t, (lp Z (B.toFun y)) t = (lp Z (A.toFun y)) (φ t)) :
    PointedHomotopic A B := by
  refine famEval A A B (cvx φ) (cvx_cont hφ) ?_ ?_ ?_ ?_
  · intro y s
    have : cvx φ (s, 0) = 0 := Subtype.ext (by simp [cvx, h0])
    rw [this]
    exact (lp Z (A.toFun y)).source
  · intro y s
    have : cvx φ (s, 1) = 1 := Subtype.ext (by simp [cvx, h1])
    rw [this]
    exact (lp Z (A.toFun y)).target
  · intro y t
    have : cvx φ (0, t) = t := Subtype.ext (by simp [cvx])
    rw [this]
  · intro y t
    have : cvx φ (1, t) = φ t := Subtype.ext (by simp [cvx])
    rw [this, h]

def tau (t : I) : I :=
  ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩

theorem tau_cont : Continuous tau :=
  Continuous.subtype_mk Path.Homotopy.continuous_transReflReparamAux _

theorem tau0 : tau 0 = 0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
theorem tau1 : tau 1 = 1 := Subtype.ext Path.Homotopy.transReflReparamAux_one

def alph (t : I) : I :=
  ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩

theorem alph_cont : Continuous alph :=
  Continuous.subtype_mk Path.Homotopy.continuous_transAssocReparamAux _

theorem law_mul_one {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (pmul f (PointedMap.const Y (LoopSpacePt Z))) f := by
  refine ph_symm (famReparam f _ tau tau_cont tau0 tau1 ?_)
  intro y t
  show ((lp Z (f.toFun y)).trans (Path.refl Z.pt)) t = _
  rw [Path.Homotopy.trans_refl_reparam]
  rfl

theorem refl_trans_eq {Z : PointedSpace} (γ : Path Z.pt Z.pt) :
    (Path.refl Z.pt).trans γ = (γ.symm.trans (Path.refl Z.pt)).symm := by
  rw [Path.trans_symm, Path.symm_symm, Path.refl_symm]

theorem law_one_mul {Y Z : PointedSpace} (f : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (pmul (PointedMap.const Y (LoopSpacePt Z)) f) f := by
  refine ph_symm (famReparam f _ (fun t => σ (tau (σ t)))
    (unitInterval.continuous_symm.comp (tau_cont.comp unitInterval.continuous_symm)) ?_ ?_ ?_)
  · simp only [unitInterval.symm_zero, tau1, unitInterval.symm_one]
  · simp only [unitInterval.symm_one, tau0, unitInterval.symm_zero]
  intro y t
  show ((Path.refl Z.pt).trans (lp Z (f.toFun y))) t = _
  rw [refl_trans_eq, Path.Homotopy.trans_refl_reparam]
  rfl

theorem law_assoc {Y Z : PointedSpace} (f g h : PointedMap Y (LoopSpacePt Z)) :
    PointedHomotopic (pmul (pmul f g) h) (pmul f (pmul g h)) := by
  refine ph_symm (famReparam _ _ alph alph_cont
    (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one) ?_)
  intro y t
  show (((lp Z (f.toFun y)).trans (lp Z (g.toFun y))).trans
    (lp Z (h.toFun y))) t = _
  rw [Path.Homotopy.trans_assoc_reparam]
  rfl

def rts (p : I × I) : I :=
  ⟨Path.Homotopy.reflTransSymmAux (σ p.1, p.2), Path.Homotopy.reflTransSymmAux_mem_I _⟩

theorem rts_cont : Continuous rts :=
  Continuous.subtype_mk (Path.Homotopy.continuous_reflTransSymmAux.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)) _

theorem law_inv {Y Z : PointedSpace} (F A : PointedMap Y (LoopSpacePt Z))
    (hA : ∀ y, (lp Z (A.toFun y)) =
      (lp Z (F.toFun y)).trans (lp Z (F.toFun y)).symm) :
    PointedHomotopic A (PointedMap.const Y (LoopSpacePt Z)) := by
  refine famEval F A _ rts rts_cont ?_ ?_ ?_ ?_
  · intro y s
    have : rts (s, 0) = 0 := Subtype.ext (by simp [rts, Path.Homotopy.reflTransSymmAux])
    rw [this]
    exact (lp Z (F.toFun y)).source
  · intro y s
    have : rts (s, 1) = 0 := Subtype.ext (by norm_num [rts, Path.Homotopy.reflTransSymmAux])
    rw [this]
    exact (lp Z (F.toFun y)).source
  · intro y t
    rw [hA y]
    have h1 := (Path.Homotopy.reflTransSymm (lp Z (F.toFun y))).apply_one t
    refine h1.symm.trans ?_
    exact congrArg (fun u => (lp Z (F.toFun y)) u) (Subtype.ext (by simp [rts]))
  · intro y t
    have : rts (1, t) = 0 := Subtype.ext (by simp [rts, Path.Homotopy.reflTransSymmAux])
    rw [this]
    exact (lp Z (F.toFun y)).source.symm

def lmul {Y Z : PointedSpace} :
    PointedHomotopyClasses Y (LoopSpacePt Z) → PointedHomotopyClasses Y (LoopSpacePt Z) →
      PointedHomotopyClasses Y (LoopSpacePt Z) :=
  Quotient.map₂ pmul (fun _ _ hf _ _ hg => ph_pmul hf hg)

def linv {Y Z : PointedSpace} :
    PointedHomotopyClasses Y (LoopSpacePt Z) → PointedHomotopyClasses Y (LoopSpacePt Z) :=
  Quotient.map psymm (fun _ _ h => ph_psymm h)

theorem loop_nat {Y Z W : PointedSpace} (h : PointedMap Z W)
    (f g : PointedMap Y (LoopSpacePt Z)) :
    (loopMap h).comp (pmul f g) = pmul ((loopMap h).comp f) ((loopMap h).comp g) := by
  refine pm_ext fun y => Path.ext (funext fun t => ?_)
  have e1 := Path.trans_apply (lp Z (f.toFun y)) (lp Z (g.toFun y)) t
  have e2 := Path.trans_apply (lp W ((loopMap h).toFun (f.toFun y)))
    (lp W ((loopMap h).toFun (g.toFun y))) t
  refine (congrArg h.toFun e1).trans (Eq.trans ?_ e2.symm)
  split_ifs <;> rfl

/-! ## Adjunction on classes -/

theorem adj1 {Y Z : PointedSpace} (f : PointedMap (ReducedSusp Y) Z) :
    suspAdjFrom (suspAdjTo f) = f :=
  pm_ext fun q => by rcases q with ⟨⟨t, y⟩⟩; rfl

theorem adj2 {Y Z : PointedSpace} (g : PointedMap Y (LoopSpacePt Z)) :
    suspAdjTo (suspAdjFrom g) = g :=
  pm_ext fun y => Path.ext (funext fun t => rfl)

theorem susp_base {Y : PointedSpace} {t : I} {y : Y.carrier} (h : SuspBase Y (t, y)) :
    suspMk Y t y = (ReducedSusp Y).pt :=
  Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)

theorem ph_adjTo {Y Z : PointedSpace} {f f' : PointedMap (ReducedSusp Y) Z}
    (hf : PointedHomotopic f f') : PointedHomotopic (suspAdjTo f) (suspAdjTo f') := by
  obtain ⟨H⟩ := hf
  let P : I × Y.carrier → Path Z.pt Z.pt := fun p =>
    { toFun := fun t => H (p.1, suspMk Y t p.2)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk
        (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)))
      source' := by
        show H (p.1, suspMk Y 0 p.2) = Z.pt
        rw [susp_base (Or.inl rfl)]
        exact hpt H p.1
      target' := by
        show H (p.1, suspMk Y 1 p.2) = Z.pt
        rw [susp_base (Or.inr (Or.inl rfl))]
        exact hpt H p.1 }
  have hP : Continuous P := by
    rw [continuous_induced_rng]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_quotient_mk'.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  exact mkPH
    { toFun := P
      continuous_toFun := hP
      map_zero_left := fun y => Path.ext (funext fun t => H.apply_zero _)
      map_one_left := fun y => Path.ext (funext fun t => H.apply_one _)
      prop' := fun s y hy => by
        rw [Set.mem_singleton_iff] at hy
        subst hy
        refine Path.ext (funext fun t => ?_)
        show H (s, suspMk Y t Y.pt) = f.toFun (suspMk Y t Y.pt)
        rw [susp_base (Or.inr (Or.inr rfl)), hpt H s, f.map_pt] }

theorem ph_adjFrom {Y Z : PointedSpace} {g g' : PointedMap Y (LoopSpacePt Z)}
    (hg : PointedHomotopic g g') : PointedHomotopic (suspAdjFrom g) (suspAdjFrom g') := by
  obtain ⟨G⟩ := hg
  have hval : ∀ (s : I) (r : I × Y.carrier), SuspBase Y r →
      (lp Z (G (s, r.2))) r.1 = Z.pt := by
    intro s r hr
    rcases hr with h0 | h1 | hy
    · rw [h0]; exact (lp Z (G (s, r.2))).source
    · rw [h1]; exact (lp Z (G (s, r.2))).target
    · rw [hy, hpt G s]; rfl
  let K : I × (ReducedSusp Y).carrier → Z.carrier := fun p =>
    Quotient.lift (s := suspSetoid Y) (fun q : I × Y.carrier => (lp Z (G (p.1, q.2))) q.1)
      (fun a b h => by
        rcases h with rfl | ⟨ha, hb⟩
        · rfl
        · exact (hval p.1 a ha).trans (hval p.1 b hb).symm) p.2
  have hK : Continuous K := by
    apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
    exact evalc (Z := Z) (F := fun p : I × (I × Y.carrier) => (lp Z (G (p.1, p.2.2))))
      (T := fun p : I × (I × Y.carrier) => p.2.1)
      (G.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      (continuous_fst.comp continuous_snd)
  exact mkPH
    { toFun := K
      continuous_toFun := hK
      map_zero_left := fun q => by
        rcases q with ⟨⟨t, y⟩⟩
        exact congrArg (fun γ : Path Z.pt Z.pt => γ t) (G.apply_zero y)
      map_one_left := fun q => by
        rcases q with ⟨⟨t, y⟩⟩
        exact congrArg (fun γ : Path Z.pt Z.pt => γ t) (G.apply_one y)
      prop' := fun s q hq => by
        rw [Set.mem_singleton_iff] at hq
        subst hq
        exact (lp Z (G (s, Y.pt))).source.trans
          ((lp Z (g.toFun Y.pt)).source).symm }

def adjE (Y Z : PointedSpace) :
    PointedHomotopyClasses (ReducedSusp Y) Z ≃ PointedHomotopyClasses Y (LoopSpacePt Z) where
  toFun := Quotient.map suspAdjTo (fun _ _ h => ph_adjTo h)
  invFun := Quotient.map suspAdjFrom (fun _ _ h => ph_adjFrom h)
  left_inv q := Quotient.inductionOn q fun f => congrArg pointedClass (adj1 f)
  right_inv q := Quotient.inductionOn q fun g => congrArg pointedClass (adj2 g)

def NSusp (Y : PointedSpace) : NaturalGroupStructure (ReducedSusp Y) :=
  transportNG (X := ReducedSusp Y) (fun Z => PointedHomotopyClasses Y (LoopSpacePt Z))
    (fun h a => postCompClass (loopMap h) a) (fun Z => adjE Y Z)
    (fun h a => Quotient.inductionOn a fun f =>
      congrArg pointedClass (pm_ext fun y => Path.ext (funext fun t => rfl)))
    (fun Z => constClass Y (LoopSpacePt Z))
    (fun Z => congrArg pointedClass (pm_ext fun y => Path.ext (funext fun t => rfl)))
    (fun Z => lmul) (fun Z => linv)
    (fun Z a => Quotient.inductionOn a fun f => cls_eq (law_one_mul f))
    (fun Z a => Quotient.inductionOn a fun f => cls_eq (law_mul_one f))
    (fun h a b => Quotient.inductionOn₂ a b fun f g => congrArg pointedClass (loop_nat h f g))
    (fun Z a b c => Quotient.inductionOn₃ a b c fun f g h => cls_eq (law_assoc f g h))
    (fun Z a => Quotient.inductionOn a fun f => cls_eq (law_inv (psymm f) _ fun y => by
      show _ = (((lp Z (f.toFun y)).symm).trans ((lp Z (f.toFun y)).symm.symm))
      rw [Path.symm_symm]
      rfl))
    (fun Z a => Quotient.inductionOn a fun f => cls_eq (law_inv f _ fun y => rfl))

/-! ## Yoneda directions -/

def coHMagma {X : PointedSpace} (C : CoHSpace X) : NaturalUnitalMagma X where
  mul Z := Quotient.map₂ (fun f g => (wedgeCod f g).comp C.comul)
    (fun _ _ hf _ _ hg => ph_pre C.comul (ph_cod hf hg))
  one_mul Z a := Quotient.inductionOn a fun g => by
    show pointedClass ((wedgeCod (PointedMap.const X Z) g).comp C.comul) = pointedClass g
    rw [cod_const_left]
    exact cls_eq (ph_post g C.counit_right)
  mul_one Z a := Quotient.inductionOn a fun f => by
    show pointedClass ((wedgeCod f (PointedMap.const X Z)).comp C.comul) = pointedClass f
    rw [cod_const_right]
    exact cls_eq (ph_post f C.counit_left)
  natural h a b := Quotient.inductionOn₂ a b fun f g => by
    show pointedClass (h.comp ((wedgeCod f g).comp C.comul)) =
      pointedClass ((wedgeCod (h.comp f) (h.comp g)).comp C.comul)
    rw [← comp_cod]
    rfl

theorem lemA {X Z : PointedSpace} (comul : PointedMap X (WedgeSum X X))
    (f g h : PointedMap X Z) :
    wedgeCod ((wedgeCod f g).comp comul) h =
      (wedgeCod f (wedgeCod g h)).comp ((wedgeAssoc X X X).comp (wedgeMap comul (PointedMap.id X))) :=
  pm_ext fun w => by
    rcases w with ⟨w | w⟩
    · show (wedgeCod f g).toFun (comul.toFun w) =
        (wedgeCod f (wedgeCod g h)).toFun ((wedgeCod (wedgeInl X (WedgeSum X X))
          ((wedgeInr X (WedgeSum X X)).comp (wedgeInl X X))).toFun (comul.toFun w))
      generalize comul.toFun w = u
      rcases u with ⟨u | u⟩ <;> rfl
    · rfl

theorem lemB {X Z : PointedSpace} (comul : PointedMap X (WedgeSum X X))
    (f g h : PointedMap X Z) :
    wedgeCod f ((wedgeCod g h).comp comul) =
      (wedgeCod f (wedgeCod g h)).comp (wedgeMap (PointedMap.id X) comul) :=
  pm_ext fun w => by rcases w with ⟨w | w⟩ <;> rfl

theorem lemInv {X Z : PointedSpace} (f : PointedMap X Z) (c : PointedMap X X) :
    wedgeCod (f.comp c) f = f.comp ((wedgeFold X).comp (wedgeMap c (PointedMap.id X))) :=
  pm_ext fun w => by rcases w with ⟨w | w⟩ <;> rfl

theorem lemInv' {X Z : PointedSpace} (f : PointedMap X Z) (c : PointedMap X X) :
    wedgeCod f (f.comp c) = f.comp ((wedgeFold X).comp (wedgeMap (PointedMap.id X) c)) :=
  pm_ext fun w => by rcases w with ⟨w | w⟩ <;> rfl

def coGroupNG {X : PointedSpace} (C : HomotopyCoGroup X) : NaturalGroupStructure X where
  toNaturalUnitalMagma := coHMagma C.toCoHSpace
  mul_assoc Z a b c := Quotient.inductionOn₃ a b c fun f g h => by
    show pointedClass ((wedgeCod ((wedgeCod f g).comp C.comul) h).comp C.comul) =
      pointedClass ((wedgeCod f ((wedgeCod g h).comp C.comul)).comp C.comul)
    rw [lemA, lemB]
    exact cls_eq (ph_post (wedgeCod f (wedgeCod g h)) C.coassoc)
  inv Z := Quotient.map (fun f => f.comp C.coinv) (fun _ _ h => ph_pre C.coinv h)
  inv_mul_cancel Z a := Quotient.inductionOn a fun f => by
    show pointedClass ((wedgeCod (f.comp C.coinv) f).comp C.comul) = pointedClass _
    rw [lemInv]
    exact (cls_eq (ph_post f C.coinv_left)).trans (congrArg pointedClass (comp_const f))
  mul_inv_cancel Z a := Quotient.inductionOn a fun f => by
    show pointedClass ((wedgeCod f (f.comp C.coinv)).comp C.comul) = pointedClass _
    rw [lemInv']
    exact (cls_eq (ph_post f C.coinv_right)).trans (congrArg pointedClass (comp_const f))

def comulOf {X : PointedSpace} (N : NaturalUnitalMagma X) : PointedMap X (WedgeSum X X) :=
  Quotient.out (s := pointedHomotopicSetoid X (WedgeSum X X))
    (N.mul (WedgeSum X X) (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)))

theorem mul_eq {X Z : PointedSpace} (N : NaturalUnitalMagma X) (f g : PointedMap X Z) :
    N.mul Z (pointedClass f) (pointedClass g) = pointedClass ((wedgeCod f g).comp (comulOf N)) := by
  have h1 : pointedClass ((wedgeCod f g).comp (comulOf N)) =
      postCompClass (wedgeCod f g) (pointedClass (comulOf N)) := rfl
  have h2 : pointedClass (comulOf N) =
      N.mul (WedgeSum X X) (pointedClass (wedgeInl X X)) (pointedClass (wedgeInr X X)) :=
    Quotient.out_eq _
  rw [h1, h2, N.natural]
  rfl

def magmaCoH {X : PointedSpace} (N : NaturalUnitalMagma X) : CoHSpace X where
  comul := comulOf N
  counit_left := cls_exact ((mul_eq N (PointedMap.id X) (PointedMap.const X X)).symm.trans
    (N.mul_one X _))
  counit_right := cls_exact ((mul_eq N (PointedMap.const X X) (PointedMap.id X)).symm.trans
    (N.one_mul X _))

def i1 (X : PointedSpace) : PointedMap X (WedgeSum X (WedgeSum X X)) := wedgeInl X (WedgeSum X X)
def i2 (X : PointedSpace) : PointedMap X (WedgeSum X (WedgeSum X X)) :=
  (wedgeInr X (WedgeSum X X)).comp (wedgeInl X X)
def i3 (X : PointedSpace) : PointedMap X (WedgeSum X (WedgeSum X X)) :=
  (wedgeInr X (WedgeSum X X)).comp (wedgeInr X X)

theorem cod_id3 (X : PointedSpace) :
    wedgeCod (i1 X) (wedgeCod (i2 X) (i3 X)) = PointedMap.id _ :=
  pm_ext fun w => by
    rcases w with ⟨w | w⟩
    · rfl
    · rcases w with ⟨w | w⟩ <;> rfl

def coinvOf {X : PointedSpace} (N : NaturalGroupStructure X) : PointedMap X X :=
  Quotient.out (s := pointedHomotopicSetoid X X) (N.inv X (pointedClass (PointedMap.id X)))

def groupCoG {X : PointedSpace} (N : NaturalGroupStructure X) : HomotopyCoGroup X where
  toCoHSpace := magmaCoH N.toNaturalUnitalMagma
  coassoc := by
    apply cls_exact
    change pointedClass ((wedgeAssoc X X X).comp ((wedgeMap (comulOf N.toNaturalUnitalMagma)
      (PointedMap.id X)).comp (comulOf N.toNaturalUnitalMagma))) =
      pointedClass ((wedgeMap (PointedMap.id X) (comulOf N.toNaturalUnitalMagma)).comp
        (comulOf N.toNaturalUnitalMagma))
    have hL := lemA (comulOf N.toNaturalUnitalMagma) (i1 X) (i2 X) (i3 X)
    have hR := lemB (comulOf N.toNaturalUnitalMagma) (i1 X) (i2 X) (i3 X)
    rw [cod_id3] at hL hR
    have eL : (wedgeAssoc X X X).comp ((wedgeMap (comulOf N.toNaturalUnitalMagma)
        (PointedMap.id X)).comp (comulOf N.toNaturalUnitalMagma)) =
        (wedgeCod ((wedgeCod (i1 X) (i2 X)).comp (comulOf N.toNaturalUnitalMagma)) (i3 X)).comp
          (comulOf N.toNaturalUnitalMagma) := by
      rw [hL]; rfl
    have eR : (wedgeMap (PointedMap.id X) (comulOf N.toNaturalUnitalMagma)).comp
        (comulOf N.toNaturalUnitalMagma) =
        (wedgeCod (i1 X) ((wedgeCod (i2 X) (i3 X)).comp (comulOf N.toNaturalUnitalMagma))).comp
          (comulOf N.toNaturalUnitalMagma) := by
      rw [hR]; rfl
    rw [eL, eR, ← mul_eq, ← mul_eq, ← mul_eq, ← mul_eq]
    exact N.mul_assoc _ _ _ _
  coinv := coinvOf N
  coinv_left := by
    apply cls_exact
    have e : (wedgeFold X).comp ((wedgeMap (coinvOf N) (PointedMap.id X)).comp
          (comulOf N.toNaturalUnitalMagma)) =
        (wedgeCod (coinvOf N) (PointedMap.id X)).comp
          (comulOf N.toNaturalUnitalMagma) := by
      have : (wedgeFold X).comp (wedgeMap (coinvOf N) (PointedMap.id X)) =
          wedgeCod (coinvOf N) (PointedMap.id X) :=
        pm_ext fun w => by rcases w with ⟨w | w⟩ <;> rfl
      rw [← this]; rfl
    change pointedClass ((wedgeFold X).comp ((wedgeMap (coinvOf N) (PointedMap.id X)).comp
      (comulOf N.toNaturalUnitalMagma))) = constClass X X
    rw [e, ← mul_eq]
    have hq : pointedClass (coinvOf N) = N.inv X (pointedClass (PointedMap.id X)) :=
      Quotient.out_eq _
    rw [hq]
    exact N.inv_mul_cancel X _
  coinv_right := by
    apply cls_exact
    have e : (wedgeFold X).comp ((wedgeMap (PointedMap.id X) (coinvOf N)).comp
          (comulOf N.toNaturalUnitalMagma)) =
        (wedgeCod (PointedMap.id X) (coinvOf N)).comp
          (comulOf N.toNaturalUnitalMagma) := by
      have : (wedgeFold X).comp (wedgeMap (PointedMap.id X) (coinvOf N)) =
          wedgeCod (PointedMap.id X) (coinvOf N) :=
        pm_ext fun w => by rcases w with ⟨w | w⟩ <;> rfl
      rw [← this]; rfl
    change pointedClass ((wedgeFold X).comp ((wedgeMap (PointedMap.id X) (coinvOf N)).comp
      (comulOf N.toNaturalUnitalMagma))) = constClass X X
    rw [e, ← mul_eq]
    have hq : pointedClass (coinvOf N) = N.inv X (pointedClass (PointedMap.id X)) :=
      Quotient.out_eq _
    rw [hq]
    exact N.mul_inv_cancel X _

/-! ## Diagonal -/

theorem diag_fact {X : PointedSpace} (C : CoHSpace X) :
    PointedHomotopic ((wedgeIncl X X).comp C.comul) (diagMap X) := by
  obtain ⟨H1⟩ := C.counit_left
  obtain ⟨H2⟩ := C.counit_right
  have hincl : ∀ w, (wedgeIncl X X).toFun w =
      ((wedgeProj₁ X X).toFun w, (wedgeProj₂ X X).toFun w) := by
    intro w; rcases w with ⟨w | w⟩ <;> rfl
  exact mkPH
    { toFun := fun p => (H1 p, H2 p)
      continuous_toFun := H1.continuous.prodMk H2.continuous
      map_zero_left := fun x => by
        show (H1 (0, x), H2 (0, x)) = (wedgeIncl X X).toFun (C.comul.toFun x)
        rw [H1.apply_zero, H2.apply_zero, hincl]
        rfl
      map_one_left := fun x => by
        show (H1 (1, x), H2 (1, x)) = (x, x)
        rw [H1.apply_one, H2.apply_one]
        rfl
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff] at hx
        subst hx
        show (H1 (t, X.pt), H2 (t, X.pt)) = (wedgeIncl X X).toFun (C.comul.toFun X.pt)
        rw [hpt H1, hpt H2, C.comul.map_pt]
        rfl }

end

end OMA.P_mo_229004

open OMA.P_mo_229004 in
theorem OMA.solution : type_of% @OMA.S_mo_229004.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y Z
    exact ⟨adj1, adj2, ⟨adjE Y Z, fun f => rfl⟩⟩
  · intro Y
    exact pm_ext fun q => by rcases q with ⟨⟨t, y⟩⟩; rfl
  · intro X
    exact pm_ext fun γ => Path.ext (funext fun t => rfl)
  · rintro X Y ⟨E⟩
    exact ⟨groupCoG (transportRep E (NSusp Y))⟩
  · intro X
    exact ⟨⟨fun ⟨C⟩ => ⟨coHMagma C⟩, fun ⟨N⟩ => ⟨magmaCoH N⟩⟩,
      ⟨fun ⟨C⟩ => ⟨coGroupNG C⟩, fun ⟨N⟩ => ⟨groupCoG N⟩⟩⟩
  · intro X C
    refine ⟨diag_fact C, fun R a b => ?_⟩
    rw [R.cup_eq_diag, ← R.map_homotopic (diag_fact C), R.map_comp, R.wedge_vanish, R.map_zero]
  · rintro X Y ⟨E⟩
    refine ⟨(suspMap (loopMap E.invFun)).comp ((suspMap (suspUnit Y)).comp E.toFun), ?_⟩
    have : (suspCounit X).comp ((suspMap (loopMap E.invFun)).comp
        ((suspMap (suspUnit Y)).comp E.toFun)) = E.invFun.comp E.toFun := by
      refine pm_ext fun x => ?_
      show (suspCounit X).toFun ((suspMap (loopMap E.invFun)).toFun
        ((suspMap (suspUnit Y)).toFun (E.toFun.toFun x))) = E.invFun.toFun (E.toFun.toFun x)
      generalize E.toFun.toFun x = q
      rcases q with ⟨⟨t, y⟩⟩
      rfl
    rw [this]
    exact E.left_inv
  · rintro X ⟨s, hs⟩
    exact ⟨magmaCoH (retractMagma (NSusp (LoopSpacePt X)).toNaturalUnitalMagma
      (suspCounit X) s hs)⟩
