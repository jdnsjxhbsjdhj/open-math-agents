import OMAStatements.S_mo_101510

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Category CategoryTheory.Preadditive ZeroObject

namespace ConeCriterion

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

-- 给定逐对象的分解，只保留任意三角形态射的两个对角分量。
-- 公式只依赖于两端的态射，因而可以在普通箭头范畴上验证复合律。
set_option maxHeartbeats 600000 in
theorem diagonal {J : Type 1} [Category.{0} J] (B L : J ⥤ D) (Z : J → D)
    (i : ∀ x, B.obj x ⟶ Z x) (p : ∀ x, Z x ⟶ L.obj x)
    (s : ∀ x, Z x ⟶ B.obj x) (t : ∀ x, L.obj x ⟶ Z x)
    (hip : ∀ x, i x ≫ p x = 0) (hs : ∀ x, s x ≫ i x + p x ≫ t x = 𝟙 (Z x))
    (lift : ∀ {x y : J} (a : x ⟶ y), ∃ m : Z x ⟶ Z y,
      i x ≫ m = B.map a ≫ i y ∧ p x ≫ L.map a = m ≫ p y) :
    ∃ k : ∀ {x y : J}, (x ⟶ y) → (Z x ⟶ Z y),
      (∀ x, k (𝟙 x) = 𝟙 (Z x)) ∧
      (∀ {x y z : J} (a : x ⟶ y) (b : y ⟶ z), k (a ≫ b) = k a ≫ k b) ∧
      (∀ {x y : J} (a : x ⟶ y), B.map a ≫ i y = i x ≫ k a) ∧
      (∀ {x y : J} (a : x ⟶ y), k a ≫ p y = p x ≫ L.map a) := by
  let k := fun {x y : J} (a : x ⟶ y) => s x ≫ B.map a ≫ i y + p x ≫ L.map a ≫ t y
  have his (x : J) : (i x ≫ s x) ≫ i x = i x := by
    have h := congrArg (fun e : Z x ⟶ Z x => i x ≫ e) (hs x)
    simpa only [comp_add, ← assoc, hip, zero_comp, add_zero, comp_id] using h
  have hpt (x : J) : p x ≫ t x ≫ p x = p x := by
    have h := congrArg (fun e : Z x ⟶ Z x => e ≫ p x) (hs x)
    simpa only [add_comp, assoc, hip, comp_zero, zero_add, id_comp] using h
  have hi {x y : J} (a : x ⟶ y) : i x ≫ k a = B.map a ≫ i y := by
    obtain ⟨m, hm, _⟩ := lift a
    dsimp only [k]
    rw [← hm]
    simp only [comp_add, ← assoc, hip, zero_comp, add_zero, his]
  have hp {x y : J} (a : x ⟶ y) : k a ≫ p y = p x ≫ L.map a := by
    obtain ⟨m, _, hm⟩ := lift a
    dsimp only [k]
    rw [add_comp, assoc, assoc, hip, comp_zero, comp_zero, zero_add,
      ← assoc (p x), hm, assoc, assoc, hpt]
  refine ⟨@k, ?_, ?_, fun a => (hi a).symm, @hp⟩
  · intro x
    simp only [k, CategoryTheory.Functor.map_id, id_comp, hs]
  · intro x y z a b
    have h : p y ≫ t y ≫ k b = p y ≫ L.map b ≫ t z := by
      have h' := congrArg (fun e : Z y ⟶ Z y => e ≫ k b) (hs y)
      simp only [add_comp, assoc, hi, id_comp] at h'
      exact add_left_cancel (h'.trans (show k b = s y ≫ B.map b ≫ i z + p y ≫ L.map b ≫ t z from rfl))
    have hc : p x ≫ L.map a ≫ t y ≫ k b = p x ≫ L.map a ≫ L.map b ≫ t z := by
      rw [← assoc (p x), ← hp, assoc, h, ← assoc, hp, assoc]
    change k (a ≫ b) = (s x ≫ B.map a ≫ i y + p x ≫ L.map a ≫ t y) ≫ k b
    rw [add_comp, assoc, assoc, hi, assoc (p x), assoc (L.map a), hc]
    simp only [k, CategoryTheory.Functor.map_comp, assoc]

section
variable [HasZeroObject C]

-- 源范畴中 (W ⟶ 0) 到 (0 ⟶ V) 的方块必经零对象的恒等箭头。
-- 其锥是零对象，因此这里无需先假设 K 可加。
theorem zero_composite (K : Arrow C ⥤ D) (hK : IsZero (K.obj (Arrow.mk (𝟙 (0 : C)))))
    {W V : C} {a : Arrow C} (l : Arrow.mk (0 : W ⟶ 0) ⟶ a)
    (r : a ⟶ Arrow.mk (0 : 0 ⟶ V)) : K.map l ≫ K.map r = 0 := by
  let b : Arrow.mk (0 : W ⟶ 0) ⟶ Arrow.mk (𝟙 (0 : C)) := Arrow.homMk 0 0 (by simp)
  let c : Arrow.mk (𝟙 (0 : C)) ⟶ Arrow.mk (0 : 0 ⟶ V) := Arrow.homMk 0 0 (by simp)
  have e : l ≫ r = b ≫ c := Arrow.hom_ext _ _
    ((isZero_zero C).eq_of_tgt _ _) ((isZero_zero C).eq_of_src _ _)
  rw [← K.map_comp, e, K.map_comp, hK.eq_of_tgt (K.map b) 0, zero_comp]

end

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

-- 比较同一态射的两个锥。若两个方向的提升复合为零，则首箭头有广义逆。
theorem regular_of_lifts {X Y Z T : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    {i : Y ⟶ T} {p : T ⟶ X⟦(1 : ℤ)⟧}
    (d : Triangle.mk f g h ∈ distTriang D) (d' : Triangle.mk f i p ∈ distTriang D)
    (u : T ⟶ Z) (v : Z ⟶ T) (hu : i ≫ u = g) (hv : v ≫ p = h) (hz : v ≫ u = 0) :
    ∃ r : Y ⟶ X, f ≫ r ≫ f = f := by
  obtain ⟨m, hm, hm'⟩ : ∃ m : Z ⟶ T, g ≫ m = i ∧ h = m ≫ p := by
    obtain ⟨m, he, he'⟩ := complete_distinguished_triangle_morphism _ _ d d'
      (𝟙 X) (𝟙 Y) (by change f ≫ 𝟙 Y = 𝟙 X ≫ f; rw [comp_id, id_comp])
    change g ≫ m = 𝟙 Y ≫ i at he
    change h ≫ (𝟙 X)⟦(1 : ℤ)⟧' = m ≫ p at he'
    rw [id_comp] at he
    rw [CategoryTheory.Functor.map_id, comp_id] at he'
    exact ⟨m, he, he'⟩
  obtain ⟨s, hs⟩ : ∃ s : Z ⟶ Y, m - v = s ≫ i := Triangle.coyoneda_exact₃ _ d' (m - v)
    (by change (m - v) ≫ p = 0; rw [sub_comp, hv, hm', sub_self])
  have hg : g ≫ s ≫ g = g := by
    calc
      g ≫ s ≫ g = g ≫ (s ≫ i) ≫ u := by rw [assoc s, hu]
      _ = g ≫ m ≫ u := by rw [← hs, sub_comp, hz, sub_zero]
      _ = g := by rw [← assoc, hm, hu]
  obtain ⟨r, hr⟩ : ∃ r : Y ⟶ X, 𝟙 Y - g ≫ s = r ≫ f := Triangle.coyoneda_exact₂ _ d (𝟙 Y - g ≫ s)
    (by change (𝟙 Y - g ≫ s) ≫ g = 0; rw [sub_comp, id_comp, assoc, hg, sub_self])
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ d
  exact ⟨r, by rw [← hr, comp_sub, comp_id, ← assoc, hfg, zero_comp, sub_zero]⟩

variable (R : C ⥤ D) [R.CommShift ℤ] [R.IsTriangulated]

set_option maxHeartbeats 800000 in
theorem necessary (K : Arrow C ⥤ D) (i : Arrow.rightFunc ⋙ R ⟶ K)
    (p : K ⟶ Arrow.leftFunc ⋙ R ⋙ shiftFunctor D (1 : ℤ))
    (d : ∀ a : Arrow C, Triangle.mk (R.map a.hom) (i.app a) (p.app a) ∈ distTriang D)
    (X Y : C) (f : X ⟶ Y) : ∃ r : R.obj Y ⟶ R.obj X, R.map f ≫ r ≫ R.map f = R.map f := by
  obtain ⟨W, w, q, hT⟩ := distinguished_cocone_triangle₁ f
  have hw : w ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hq : f ≫ q = 0 := comp_distTriang_mor_zero₂₃ _ hT
  let a := Arrow.mk f
  let A := Arrow.mk (0 : W ⟶ 0)
  let B := Arrow.mk (0 : 0 ⟶ W⟦(1 : ℤ)⟧)
  let l : A ⟶ a := Arrow.homMk' w 0 (by rw [hw, zero_comp])
  let r : a ⟶ B := Arrow.homMk' 0 q (by rw [hq, zero_comp])
  have hK : IsZero (K.obj (Arrow.mk (𝟙 (0 : C)))) :=
    Triangle.isZero₃_of_isIso₁ _ (d _) (by change IsIso (R.map (𝟙 (0 : C))); infer_instance)
  have hz : K.map l ≫ K.map r = 0 := zero_composite K hK l r
  have : IsIso (p.app A) :=
    (Triangle.isZero₂_iff_isIso₃ _ (d A)).mp (R.map_isZero (isZero_zero C))
  have : IsIso (i.app B) :=
    (Triangle.isZero₁_iff_isIso₂ _ (d B)).mp (R.map_isZero (isZero_zero C))
  have hi : i.app a ≫ K.map r = R.map q ≫ i.app B := (i.naturality r).symm
  have hp : K.map l ≫ p.app a = p.app A ≫ (R.map w)⟦(1 : ℤ)⟧' := p.naturality l
  let e := (R.commShiftIso (1 : ℤ)).hom.app W
  -- 旋转实现后的三角形，末箭头带负号。
  have dr : Triangle.mk (R.map f) (R.map q ≫ e) (-(R.map w)⟦(1 : ℤ)⟧') ∈ distTriang D :=
    rot_of_distTriang _ (R.map_distinguished _ hT)
  refine regular_of_lifts dr (d a) (K.map r ≫ inv (i.app B) ≫ e)
    (-(inv (p.app A) ≫ K.map l)) ?_ ?_ ?_
  · erw [← assoc, hi, assoc, IsIso.hom_inv_id_assoc]
  · erw [neg_comp, assoc, hp, IsIso.inv_hom_id_assoc]
    rfl
  · erw [neg_comp, assoc, ← assoc (K.map l), hz, zero_comp, comp_zero, neg_zero]

-- 从广义逆构造锥恒等态射的分解，不需要假设幂等完备。
theorem split_cone {X Y Z : D} {f : X ⟶ Y} {i : Y ⟶ Z} {p : Z ⟶ X⟦(1 : ℤ)⟧}
    (d : Triangle.mk f i p ∈ distTriang D) (r : Y ⟶ X) (hr : f ≫ r ≫ f = f) :
    ∃ (s : Z ⟶ Y) (t : X⟦(1 : ℤ)⟧ ⟶ Z), s ≫ i + p ≫ t = 𝟙 Z := by
  obtain ⟨s, hs⟩ : ∃ s : Z ⟶ Y, 𝟙 Y - r ≫ f = i ≫ s :=
    Triangle.yoneda_exact₂ _ d (𝟙 Y - r ≫ f)
      (by change f ≫ (𝟙 Y - r ≫ f) = 0; rw [comp_sub, comp_id, hr, sub_self])
  have hfi : f ≫ i = 0 := comp_distTriang_mor_zero₁₂ _ d
  obtain ⟨t, ht⟩ : ∃ t : X⟦(1 : ℤ)⟧ ⟶ Z, 𝟙 Z - s ≫ i = p ≫ t :=
    Triangle.yoneda_exact₃ _ d (𝟙 Z - s ≫ i) (by
      change i ≫ (𝟙 Z - s ≫ i) = 0
      rw [comp_sub, comp_id, ← assoc, ← hs, sub_comp, id_comp, assoc, hfi, comp_zero,
        sub_zero, sub_self])
  exact ⟨s, t, by rw [← ht, add_sub_cancel]⟩

end ConeCriterion

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_101510.main := by
  intro C D _ _ _ _ _ _ _ _ _ _ _ _ R _ _
  constructor
  · rintro ⟨K, i, p, d⟩
    exact ConeCriterion.necessary R K i p d
  intro h
  choose Z i p d using fun a : Arrow C => distinguished_cocone_triangle (R.map a.hom)
  let B : Arrow C ⥤ D := Arrow.rightFunc ⋙ R
  let L : Arrow C ⥤ D := Arrow.leftFunc ⋙ R ⋙ shiftFunctor D (1 : ℤ)
  have split (a : Arrow C) : ∃ (s : Z a ⟶ B.obj a) (t : L.obj a ⟶ Z a),
      s ≫ i a + p a ≫ t = 𝟙 (Z a) := by
    obtain ⟨r, hr⟩ := h _ _ a.hom
    exact ConeCriterion.split_cone (d a) r hr
  choose s t hs using split
  have hip (a : Arrow C) : i a ≫ p a = 0 := comp_distTriang_mor_zero₂₃ _ (d a)
  have lift {a b : Arrow C} (u : a ⟶ b) : ∃ m : Z a ⟶ Z b,
      i a ≫ m = B.map u ≫ i b ∧ p a ≫ L.map u = m ≫ p b := by
    have w : R.map a.hom ≫ R.map u.right = R.map u.left ≫ R.map b.hom := by
      rw [← R.map_comp, ← R.map_comp, Arrow.w u]
    exact complete_distinguished_triangle_morphism _ _ (d a) (d b) (R.map u.left) (R.map u.right) w
  obtain ⟨k, kid, kcomp, hi, hp⟩ := ConeCriterion.diagonal B L Z i p s t hip hs (@lift)
  let K : Arrow C ⥤ D := { obj := Z, map := @k, map_id := kid, map_comp := @kcomp }
  exact ⟨K, { app := i, naturality := @hi }, { app := p, naturality := @hp }, d⟩
