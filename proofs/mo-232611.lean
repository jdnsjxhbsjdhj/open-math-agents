import OMAStatements.S_mo_232611

namespace OMA.P_mo_232611

open CategoryTheory

section Defs

variable {R₁ R₂ : Type} [Ring R₁] [Ring R₂]

structure Pt (e : R₁ × R₂) (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] : Type where
  val : M
  ann : e • val = 0

abbrev Part1 (R₁ R₂ : Type) [Ring R₁] [Ring R₂] (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :=
  Pt ((0 : R₁), (1 : R₂)) M

abbrev Part2 (R₁ R₂ : Type) [Ring R₁] [Ring R₂] (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :=
  Pt ((1 : R₁), (0 : R₂)) M

structure PairMod (M₁ M₂ : Type) : Type where
  fst : M₁
  snd : M₂

lemma Pt.ext {e : R₁ × R₂} {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    {x y : Pt e M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

lemma PairMod.ext {M₁ M₂ : Type} {x y : PairMod M₁ M₂}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

lemma smul_eq_inl {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (r : R₁ × R₂) (x : Part1 R₁ R₂ M) : r • x.val = (r.1, (0 : R₂)) • x.val := by
  conv_lhs => rw [show r = (r.1, (0 : R₂)) + ((0 : R₁), r.2) * ((0 : R₁), (1 : R₂)) by ext <;> simp]
  rw [add_smul, mul_smul, x.ann, smul_zero, add_zero]

lemma smul_eq_inr {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (r : R₁ × R₂) (x : Part2 R₁ R₂ M) : r • x.val = ((0 : R₁), r.2) • x.val := by
  conv_lhs => rw [show r = ((0 : R₁), r.2) + (r.1, (0 : R₂)) * ((1 : R₁), (0 : R₂)) by ext <;> simp]
  rw [add_smul, mul_smul, x.ann, smul_zero, add_zero]

lemma smul_one_zero_eq {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (x : Part1 R₁ R₂ M) : ((1 : R₁), (0 : R₂)) • x.val = x.val :=
  (smul_eq_inl 1 x).symm.trans (one_smul _ _)

lemma smul_zero_one_eq {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    (x : Part2 R₁ R₂ M) : ((0 : R₁), (1 : R₂)) • x.val = x.val :=
  (smul_eq_inr 1 x).symm.trans (one_smul _ _)

lemma ann_one_zero_smul {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M] (r : R₁) (m : M) :
    ((0 : R₁), (1 : R₂)) • ((r, (0 : R₂)) • m) = 0 := by
  rw [← mul_smul, show ((0 : R₁), (1 : R₂)) * (r, (0 : R₂)) = 0 by ext <;> simp, zero_smul]

lemma ann_zero_one_smul {M : Type} [AddCommGroup M] [Module (R₁ × R₂) M] (r : R₂) (m : M) :
    ((1 : R₁), (0 : R₂)) • (((0 : R₁), r) • m) = 0 := by
  rw [← mul_smul, show ((1 : R₁), (0 : R₂)) * ((0 : R₁), r) = 0 by ext <;> simp, zero_smul]

instance instAddCommGroupPt (e : R₁ × R₂) (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    AddCommGroup (Pt e M) :=
  Equiv.addCommGroup ⟨fun x => (⟨x.val, x.ann⟩ : (DistribSMul.toAddMonoidHom M e).ker),
    fun y => ⟨y.1, y.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instModulePart1 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    Module R₁ (Part1 R₁ R₂ M) where
  smul r a := ⟨(r, (0 : R₂)) • a.val, ann_one_zero_smul r a.val⟩
  one_smul a := Pt.ext (smul_one_zero_eq a)
  mul_smul r s a := Pt.ext (by
    change (r * s, (0 : R₂)) • a.val = (r, (0 : R₂)) • ((s, (0 : R₂)) • a.val)
    rw [← mul_smul]
    congr 1
    ext <;> simp)
  smul_zero r := Pt.ext (smul_zero _)
  smul_add r a b := Pt.ext (smul_add _ _ _)
  add_smul r s a := Pt.ext (by
    change (r + s, (0 : R₂)) • a.val = (r, (0 : R₂)) • a.val + (s, (0 : R₂)) • a.val
    rw [← add_smul]
    congr 1
    ext <;> simp)
  zero_smul a := Pt.ext (zero_smul _ _)

instance instModulePart2 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    Module R₂ (Part2 R₁ R₂ M) where
  smul r a := ⟨((0 : R₁), r) • a.val, ann_zero_one_smul r a.val⟩
  one_smul a := Pt.ext (smul_zero_one_eq a)
  mul_smul r s a := Pt.ext (by
    change ((0 : R₁), r * s) • a.val = ((0 : R₁), r) • (((0 : R₁), s) • a.val)
    rw [← mul_smul]
    congr 1
    ext <;> simp)
  smul_zero r := Pt.ext (smul_zero _)
  smul_add r a b := Pt.ext (smul_add _ _ _)
  add_smul r s a := Pt.ext (by
    change ((0 : R₁), r + s) • a.val = ((0 : R₁), r) • a.val + ((0 : R₁), s) • a.val
    rw [← add_smul]
    congr 1
    ext <;> simp)
  zero_smul a := Pt.ext (zero_smul _ _)

instance instAddCommGroupPairMod (M₁ M₂ : Type) [AddCommGroup M₁] [AddCommGroup M₂] :
    AddCommGroup (PairMod M₁ M₂) :=
  Equiv.addCommGroup ⟨fun p => (p.fst, p.snd), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instModulePairMod (M₁ M₂ : Type)
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂] :
    Module (R₁ × R₂) (PairMod M₁ M₂) where
  smul r a := ⟨r.1 • a.fst, r.2 • a.snd⟩
  one_smul a := PairMod.ext (one_smul _ _) (one_smul _ _)
  mul_smul r s a := PairMod.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero r := PairMod.ext (smul_zero _) (smul_zero _)
  smul_add r a b := PairMod.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul r s a := PairMod.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul a := PairMod.ext (zero_smul _ _) (zero_smul _ _)

def mapPart1 {M N : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    [AddCommGroup N] [Module (R₁ × R₂) N] (f : M →ₗ[R₁ × R₂] N) :
    Part1 R₁ R₂ M →ₗ[R₁] Part1 R₁ R₂ N where
  toFun a := ⟨f a.val, by rw [← map_smul, a.ann, map_zero]⟩
  map_add' a b := Pt.ext (map_add f a.val b.val)
  map_smul' r a := Pt.ext (map_smul f (r, (0 : R₂)) a.val)

def mapPart2 {M N : Type} [AddCommGroup M] [Module (R₁ × R₂) M]
    [AddCommGroup N] [Module (R₁ × R₂) N] (f : M →ₗ[R₁ × R₂] N) :
    Part2 R₁ R₂ M →ₗ[R₂] Part2 R₁ R₂ N where
  toFun a := ⟨f a.val, by rw [← map_smul, a.ann, map_zero]⟩
  map_add' a b := Pt.ext (map_add f a.val b.val)
  map_smul' r a := Pt.ext (map_smul f ((0 : R₁), r) a.val)

def mapPairMod {M₁ N₁ M₂ N₂ : Type}
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup N₁] [Module R₁ N₁]
    [AddCommGroup M₂] [Module R₂ M₂] [AddCommGroup N₂] [Module R₂ N₂]
    (f₁ : M₁ →ₗ[R₁] N₁) (f₂ : M₂ →ₗ[R₂] N₂) :
    PairMod M₁ M₂ →ₗ[R₁ × R₂] PairMod N₁ N₂ where
  toFun a := ⟨f₁ a.fst, f₂ a.snd⟩
  map_add' a b := PairMod.ext (map_add f₁ _ _) (map_add f₂ _ _)
  map_smul' r a := PairMod.ext (map_smul f₁ _ _) (map_smul f₂ _ _)

def unitHom (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    M →ₗ[R₁ × R₂] PairMod (Part1 R₁ R₂ M) (Part2 R₁ R₂ M) where
  toFun m := ⟨⟨((1 : R₁), (0 : R₂)) • m, ann_one_zero_smul 1 m⟩,
              ⟨((0 : R₁), (1 : R₂)) • m, ann_zero_one_smul 1 m⟩⟩
  map_add' a b := PairMod.ext (Pt.ext (smul_add _ a b)) (Pt.ext (smul_add _ a b))
  map_smul' r m := PairMod.ext
    (Pt.ext (by
      change ((1 : R₁), (0 : R₂)) • (r • m) = (r.1, (0 : R₂)) • (((1 : R₁), (0 : R₂)) • m)
      rw [← mul_smul, ← mul_smul]; congr 1; ext <;> simp))
    (Pt.ext (by
      change ((0 : R₁), (1 : R₂)) • (r • m) = ((0 : R₁), r.2) • (((0 : R₁), (1 : R₂)) • m)
      rw [← mul_smul, ← mul_smul]; congr 1; ext <;> simp))

def unitInv (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    PairMod (Part1 R₁ R₂ M) (Part2 R₁ R₂ M) →ₗ[R₁ × R₂] M where
  toFun p := p.fst.val + p.snd.val
  map_add' a b := add_add_add_comm a.fst.val b.fst.val a.snd.val b.snd.val
  map_smul' r p := by
    change (r.1, (0 : R₂)) • p.fst.val + ((0 : R₁), r.2) • p.snd.val = r • (p.fst.val + p.snd.val)
    rw [smul_add, smul_eq_inl r p.fst, smul_eq_inr r p.snd]

def counit1Hom (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    Part1 R₁ R₂ (PairMod M₁ M₂) →ₗ[R₁] M₁ where
  toFun x := x.val.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def counit2Hom (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    Part2 R₁ R₂ (PairMod M₁ M₂) →ₗ[R₂] M₂ where
  toFun x := x.val.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance projPart1 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M]
    [Module.Projective (R₁ × R₂) M] :
    Module.Projective R₁ (Part1 R₁ R₂ M) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  letI modF : Module (R₁ × R₂) (Part1 R₁ R₂ M →₀ R₁) :=
    Module.compHom _ (RingHom.fst R₁ R₂)
  letI modG : Module (R₁ × R₂) (Part1 R₁ R₂ M) :=
    Module.compHom _ (RingHom.fst R₁ R₂)
  let f' : (Part1 R₁ R₂ M →₀ R₁) →ₗ[R₁ × R₂] Part1 R₁ R₂ M :=
    { f with map_smul' := fun r x => f.map_smul' r.1 x }
  let g' : M →ₗ[R₁ × R₂] Part1 R₁ R₂ M :=
    { toFun := fun m => (unitHom M m).fst
      map_add' := fun a b => congrArg PairMod.fst (map_add (unitHom M) a b)
      map_smul' := fun r m => congrArg PairMod.fst (map_smul (unitHom M) r m) }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ toFun := fun a => h' a.val
            map_add' := fun a b => map_add h' a.val b.val
            map_smul' := fun r a => h'.map_smul' (r, (0 : R₂)) a.val }, ?_⟩
  ext a
  change f (h' a.val) = a
  exact (DFunLike.congr_fun hh' a.val).trans (Pt.ext (smul_one_zero_eq a))

instance projPart2 (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M]
    [Module.Projective (R₁ × R₂) M] :
    Module.Projective R₂ (Part2 R₁ R₂ M) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  letI modF : Module (R₁ × R₂) (Part2 R₁ R₂ M →₀ R₂) :=
    Module.compHom _ (RingHom.snd R₁ R₂)
  letI modG : Module (R₁ × R₂) (Part2 R₁ R₂ M) :=
    Module.compHom _ (RingHom.snd R₁ R₂)
  let f' : (Part2 R₁ R₂ M →₀ R₂) →ₗ[R₁ × R₂] Part2 R₁ R₂ M :=
    { f with map_smul' := fun r x => f.map_smul' r.2 x }
  let g' : M →ₗ[R₁ × R₂] Part2 R₁ R₂ M :=
    { toFun := fun m => (unitHom M m).snd
      map_add' := fun a b => congrArg PairMod.snd (map_add (unitHom M) a b)
      map_smul' := fun r m => congrArg PairMod.snd (map_smul (unitHom M) r m) }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{ toFun := fun a => h' a.val
            map_add' := fun a b => map_add h' a.val b.val
            map_smul' := fun r a => h'.map_smul' ((0 : R₁), r) a.val }, ?_⟩
  ext a
  change f (h' a.val) = a
  exact (DFunLike.congr_fun hh' a.val).trans (Pt.ext (smul_zero_one_eq a))

instance projPairMod (M₁ M₂ : Type)
    [AddCommGroup M₁] [Module R₁ M₁] [Module.Projective R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] [Module.Projective R₂ M₂] :
    Module.Projective (R₁ × R₂) (PairMod M₁ M₂) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  let f₁ := (counit1Hom M₁ M₂).comp (mapPart1 f)
  have hf₁ : Function.Surjective f₁ := fun m₁ => by
    obtain ⟨x, hx⟩ := hf ⟨m₁, 0⟩
    refine ⟨(unitHom _ x).fst, ?_⟩
    change (f (((1 : R₁), (0 : R₂)) • x)).fst = m₁
    rw [map_smul, hx]
    exact one_smul R₁ m₁
  let f₂ := (counit2Hom M₁ M₂).comp (mapPart2 f)
  have hf₂ : Function.Surjective f₂ := fun m₂ => by
    obtain ⟨x, hx⟩ := hf ⟨0, m₂⟩
    refine ⟨(unitHom _ x).snd, ?_⟩
    change (f (((0 : R₁), (1 : R₂)) • x)).snd = m₂
    rw [map_smul, hx]
    exact one_smul R₂ m₂
  obtain ⟨h₁, hh₁⟩ := Module.projective_lifting_property f₁ LinearMap.id hf₁
  obtain ⟨h₂, hh₂⟩ := Module.projective_lifting_property f₂ LinearMap.id hf₂
  have hf₁_snd : ∀ m₁ : M₁, (f (h₁ m₁).val).snd = 0 := fun m₁ =>
    (one_smul R₂ _).symm.trans (congrArg PairMod.snd (mapPart1 f (h₁ m₁)).ann)
  have hf₂_fst : ∀ m₂ : M₂, (f (h₂ m₂).val).fst = 0 := fun m₂ =>
    (one_smul R₁ _).symm.trans (congrArg PairMod.fst (mapPart2 f (h₂ m₂)).ann)
  refine ⟨(unitInv _).comp (mapPairMod h₁ h₂), ?_⟩
  refine LinearMap.ext fun p => PairMod.ext ?_ ?_
  · change (f ((h₁ p.fst).val + (h₂ p.snd).val)).fst = p.fst
    rw [map_add]
    change (f (h₁ p.fst).val).fst + (f (h₂ p.snd).val).fst = p.fst
    rw [hf₂_fst p.snd, add_zero]
    exact DFunLike.congr_fun hh₁ p.fst
  · change (f ((h₁ p.fst).val + (h₂ p.snd).val)).snd = p.snd
    rw [map_add]
    change (f (h₁ p.fst).val).snd + (f (h₂ p.snd).val).snd = p.snd
    rw [hf₁_snd p.fst, zero_add]
    exact DFunLike.congr_fun hh₂ p.snd

abbrev ProjCat (R : Type) [Ring R] :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R => Module.Projective R M)

def functorProd (R₁ R₂ : Type) [Ring R₁] [Ring R₂] :
    ProjCat (R₁ × R₂) ⥤ ProjCat R₁ × ProjCat R₂ where
  obj M :=
    (⟨ModuleCat.of R₁ (Part1 R₁ R₂ M.obj), by have := M.property; infer_instance⟩,
     ⟨ModuleCat.of R₂ (Part2 R₁ R₂ M.obj), by have := M.property; infer_instance⟩)
  map f :=
    (ObjectProperty.homMk (ModuleCat.ofHom (mapPart1 f.hom.hom)),
     ObjectProperty.homMk (ModuleCat.ofHom (mapPart2 f.hom.hom)))
  map_id _ := rfl
  map_comp _ _ := rfl

def inverseProd (R₁ R₂ : Type) [Ring R₁] [Ring R₂] :
    ProjCat R₁ × ProjCat R₂ ⥤ ProjCat (R₁ × R₂) where
  obj P :=
    ⟨ModuleCat.of (R₁ × R₂) (PairMod P.1.obj P.2.obj), by have := P.1.property; have := P.2.property; infer_instance⟩
  map f :=
    ObjectProperty.homMk (ModuleCat.ofHom (mapPairMod f.1.hom.hom f.2.hom.hom))
  map_id _ := rfl
  map_comp _ _ := rfl

def counit1Inv (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    M₁ →ₗ[R₁] Part1 R₁ R₂ (PairMod M₁ M₂) where
  toFun m₁ := ⟨⟨m₁, 0⟩, PairMod.ext (zero_smul _ _) (smul_zero _)⟩
  map_add' a b := Pt.ext (PairMod.ext rfl (add_zero 0).symm)
  map_smul' r a := Pt.ext (PairMod.ext rfl (smul_zero (0 : R₂)).symm)

def counit2Inv (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] :
    M₂ →ₗ[R₂] Part2 R₁ R₂ (PairMod M₁ M₂) where
  toFun m₂ := ⟨⟨0, m₂⟩, PairMod.ext (smul_zero _) (zero_smul _ _)⟩
  map_add' a b := Pt.ext (PairMod.ext (add_zero 0).symm rfl)
  map_smul' r a := Pt.ext (PairMod.ext (smul_zero (0 : R₁)).symm rfl)

def projEquiv (R₁ R₂ : Type) [Ring R₁] [Ring R₂] :
    ProjCat (R₁ × R₂) ≌ ProjCat R₁ × ProjCat R₂ :=
  CategoryTheory.Equivalence.mk (functorProd R₁ R₂) (inverseProd R₁ R₂)
    (NatIso.ofComponents
      (fun M => ObjectProperty.isoMk _
        { hom := ModuleCat.ofHom (unitHom M.obj)
          inv := ModuleCat.ofHom (unitInv M.obj)
          hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun m => by
            change ((1 : R₁), (0 : R₂)) • m + ((0 : R₁), (1 : R₂)) • m = m
            rw [← add_smul, show ((1 : R₁), (0 : R₂)) + ((0 : R₁), (1 : R₂)) = 1 by ext <;> simp,
              one_smul])
          inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun p => PairMod.ext
            (Pt.ext (by
              change ((1 : R₁), (0 : R₂)) • (p.fst.val + p.snd.val) = p.fst.val
              rw [smul_add, smul_one_zero_eq p.fst, p.snd.ann, add_zero]))
            (Pt.ext (by
              change ((0 : R₁), (1 : R₂)) • (p.fst.val + p.snd.val) = p.snd.val
              rw [smul_add, p.fst.ann, smul_zero_one_eq p.snd, zero_add]))) })
      (fun f => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun m =>
        PairMod.ext
          (Pt.ext (map_smul f.hom.hom ((1 : R₁), (0 : R₂)) m).symm)
          (Pt.ext (map_smul f.hom.hom ((0 : R₁), (1 : R₂)) m).symm)))))
    (NatIso.ofComponents
      (fun P => Iso.prod
        (ObjectProperty.isoMk _
          { hom := ModuleCat.ofHom (counit1Hom P.1.obj P.2.obj)
            inv := ModuleCat.ofHom (counit1Inv P.1.obj P.2.obj)
            hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
              Pt.ext (PairMod.ext rfl ((one_smul R₂ _).symm.trans (congrArg PairMod.snd x.ann)).symm))
            inv_hom_id := rfl })
        (ObjectProperty.isoMk _
          { hom := ModuleCat.ofHom (counit2Hom P.1.obj P.2.obj)
            inv := ModuleCat.ofHom (counit2Inv P.1.obj P.2.obj)
            hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x =>
              Pt.ext (PairMod.ext ((one_smul R₁ _).symm.trans (congrArg PairMod.fst x.ann)).symm rfl))
            inv_hom_id := rfl }))
      (fun _ => rfl))

end Defs

end OMA.P_mo_232611

theorem OMA.solution : type_of% @OMA.S_mo_232611.main := by
  intro R₁ R₂ _ _ D₁ D₂ _ _ ⟨e₁⟩ ⟨e₂⟩
  exact ⟨(OMA.P_mo_232611.projEquiv R₁ R₂).trans (e₁.prod e₂)⟩
