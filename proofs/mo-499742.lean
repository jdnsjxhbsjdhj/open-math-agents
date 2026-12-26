import OMAStatements.S_mo_499742

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OMA.S_mo_499742

namespace OMA.S_mo_499742

-- 对可表预层作层化。若每个层都逆转 p，则 p 的任意两个截面局部相等。
private lemma equalizer_cover {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) {A B : C} (p : A ⟶ B) (i j : B ⟶ A)
    (he : i ≫ p = j ≫ p)
    (hinv : ∀ F : Sheaf J (Type 1), IsIso (F.obj.map p.op)) :
    Sieve.equalizer i j ∈ J B := by
  let P : Cᵒᵖ ⥤ Type 1 := uliftYoneda.{1}.obj A
  let F : Sheaf J (Type 1) := ⟨J.sheafify P, J.sheafify_isSheaf P⟩
  have := hinv F
  have eq : F.obj.map i.op = F.obj.map j.op := by
    rw [← cancel_epi (F.obj.map p.op), ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, he]
  let η := J.toSheafify P
  have natural (k : B ⟶ A) :
      η.app (op B) (ULift.up k) = F.obj.map k.op (η.app (op A) (ULift.up (𝟙 A))) := by
    have hn := η.naturality_apply (CD := fun T => T) k.op (ULift.up (𝟙 A))
    change η.app (op B) (ULift.up (k ≫ 𝟙 A)) = _ at hn
    rw [Category.comp_id] at hn
    exact hn
  have hm := Presheaf.equalizerSieve_mem (CD := fun T => T) J η (X := op B)
    (ULift.up i) (ULift.up j)
    (by rw [natural, natural, eq])
  refine J.superset_covering ?_ hm
  intro Y f hf
  change ULift.up.{1} (f ≫ i) = ULift.up (f ≫ j) at hf
  exact congrArg ULift.down hf

-- 仿射直线是整系数一元多项式环的谱沿基底变换所得。
private lemma line_smooth (S : Scheme.{0}) : Smooth (𝔸(Unit; S) ↘ S) := by
  let R := ULift.{0} ℤ
  let g := Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial Unit R)))
  have hg : Smooth g := by
    dsimp only [g]
    rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    exact ⟨inferInstance, inferInstance⟩
  have h : Smooth (terminal.from (Spec (.of (MvPolynomial Unit R)))) := by
    have := isIso_of_isTerminal specULiftZIsTerminal.{0} terminalIsTerminal (terminal.from _)
    rw [← terminal.comp_from g]
    exact smooth_comp g _
  exact inferInstanceAs (Smooth (pullback.fst (terminal.from S)
    (terminal.from (Spec (.of (MvPolynomial Unit R))))))

private noncomputable def point {S : Scheme.{0}} (h : Smooth (𝔸(Unit; S) ↘ S))
    (a : Γ(S, ⊤)) : base S ⟶ line S h :=
  MorphismProperty.Over.homMk (AffineSpace.homOfVector (𝟙 S) (fun _ : Unit => a))
    (AffineSpace.homOfVector_over _ _)

private lemma pull_coord {T S : Scheme.{0}} (f : T ⟶ S) (a : Γ(S, ⊤)) :
    (f ≫ AffineSpace.homOfVector (𝟙 S) (fun _ : Unit => a)).appTop
      (AffineSpace.coord S ()) = f.appTop a :=
  congrArg (fun r : Γ(S, ⊤) => f.appTop r)
    (AffineSpace.homOfVector_appTop_coord (𝟙 S) (fun _ : Unit => a) ())

-- 将坐标函数拉回后，两个截面相等会迫使 0 = 1。
private lemma empty_of_equal {S : Scheme.{0}} (h : Smooth (𝔸(Unit; S) ↘ S))
    {X : Sm S} (f : X ⟶ base S) (hf : f ≫ point h 0 = f ≫ point h 1) :
    IsEmpty X.left := by
  have e := congrArg (fun g : X ⟶ line S h => g.left) hf
  change f.left ≫ AffineSpace.homOfVector (𝟙 S) (fun _ : Unit => 0) =
    f.left ≫ AffineSpace.homOfVector (𝟙 S) (fun _ : Unit => 1) at e
  have ec := congrArg (fun g : X.left ⟶ 𝔸(Unit; S) => g.appTop (AffineSpace.coord S ())) e
  have hz := (pull_coord f.left 0).trans (map_zero f.left.appTop.hom)
  have ho := (pull_coord f.left 1).trans (map_one f.left.appTop.hom)
  refine ⟨fun x => ?_⟩
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨x, trivial⟩⟩
  exact (zero_ne_one : (0 : Γ(X.left, ⊤)) ≠ 1) (hz.symm.trans (ec.trans ho))

end OMA.S_mo_499742

theorem OMA.solution : type_of% @OMA.S_mo_499742.main := by
  intro S
  let h := line_smooth S
  refine ⟨h, ?_⟩
  intro J hempty
  constructor
  · intro hinv
    have he : point h 0 ≫ toBase (line S h) = point h 1 ≫ toBase (line S h) := by
      apply MorphismProperty.Over.Hom.ext
      exact (MorphismProperty.Over.w (point h 0)).trans (MorphismProperty.Over.w (point h 1)).symm
    have hc := equalizer_cover J _ _ _ he hinv
    have hb : ⊥ ∈ J (base S) := by
      refine J.transitive hc ⊥ ?_
      intro X f hf
      rw [Sieve.pullback_bot]
      exact hempty X (empty_of_equal h f hf)
    apply J.eq_top_iff.mpr
    intro X
    simpa only [Sieve.pullback_bot] using J.pullback_stable (toBase X) hb
  · intro htop F
    have hb := J.eq_top_iff.mp htop
    exact isIso_of_isTerminal (F.isTerminalOfBotCover _ (hb (base S)))
      (F.isTerminalOfBotCover _ (hb (line S h))) _
