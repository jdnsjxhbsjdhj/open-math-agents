import OMAStatements.S_mo_256639

open OMA.S_mo_256639

namespace RelProof

private lemma relExt {A B : RelCat} {F G : RelFunctor A B}
    (ho : F.toFunctor.obj = G.toFunctor.obj)
    (hm : ∀ {x y} (f : A.cat.Hom x y), HEq (F.toFunctor.map f) (G.toFunctor.map f)) :
    F = G := by
  obtain ⟨⟨o, m, _, _⟩, _⟩ := F
  obtain ⟨⟨p, l, _, _⟩, _⟩ := G
  change o = p at ho
  subst p
  have h : @m = @l := by funext x y f; exact eq_of_heq (hm f)
  subst l
  rfl

private lemma simpExt {X Y : SimpCat} {F G : SimpFunctor X Y}
    (ho : F.obj = G.obj)
    (hm : ∀ {n x y} (f : X.Hom n x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G
  dsimp only at ho hm
  subst ho
  congr 1
  funext n x y f
  exact eq_of_heq (hm f)

private lemma objExt {A : RelCat} {a b : RObj A}
    (ho : a.obj = b.obj)
    (hm : ∀ {m n} (α : SimplexMap n m), HEq (a.map α) (b.map α)) : a = b := by
  cases a; cases b
  dsimp only at ho hm
  subst ho
  congr 1
  funext m n α
  exact eq_of_heq (hm α)

private lemma homExt {A : RelCat} {n : Nat} {a b : RObj A} {u v : RHom A n a b}
    (h : ∀ {k} (σ : SimplexMap k n), u.app σ = v.app σ) : u = v := by
  cases u; cases v
  congr 1
  funext k σ
  exact h σ

private lemma homHEq {A : RelCat} {n : Nat} {a b c d : RObj A}
    (ha : a = c) (hb : b = d) {u : RHom A n a b} {v : RHom A n c d}
    (h : ∀ {k} (σ : SimplexMap k n), HEq (u.app σ) (v.app σ)) : HEq u v := by
  subst c; subst d
  exact heq_of_eq (homExt (fun σ => eq_of_heq (h σ)))

section Adjunction

variable {X Y : SimpCat} {A : RelCat}

private def cart (X : SimpCat) {m n : Nat} (x : X.Obj) (α : SimplexMap n m) :
    (relCatOfSimp X).cat.Hom (m, x) (n, x) := (α, X.id n x)

private def vert (X : SimpCat) {n : Nat} {x y : X.Obj} (f : X.Hom n x y) :
    (relCatOfSimp X).cat.Hom (n, x) (n, y) := (SimplexMap.id n, f)

private lemma factor {m n : Nat} {x y : X.Obj} (α : SimplexMap n m) (f : X.Hom n x y) :
    (relCatOfSimp X).cat.comp (vert X f) (cart X x α) = (α, f) := by
  change (α, X.comp f (X.reindex (SimplexMap.id n) (X.id n x))) = (α, f)
  rw [X.reindex_id, X.comp_id]

private def liftR (F : RelFunctor (relCatOfSimp X) A) : SimpFunctor X (rightAdjOfRel A) where
  obj := fun x =>
    { obj := fun n => F.toFunctor.obj (n, x)
      map := fun α => F.toFunctor.map (cart X x α)
      map_W := fun α => F.map_W (RelW.cart _ _ x α)
      map_id := fun n => F.toFunctor.map_id (n, x)
      map_comp := fun {k m n} α β => by
        erw [← F.toFunctor.map_comp]
        apply congrArg (F.toFunctor.map (x := (m, x)) (y := (k, x)))
        change (SimplexMap.comp α β, X.id k x) =
          (SimplexMap.comp α β, X.comp (X.id k x) (X.reindex β (X.id n x)))
        rw [X.reindex_map_id, X.id_comp] }
  map := fun {n x y} f =>
    { app := fun σ => F.toFunctor.map (vert X (X.reindex σ f))
      nat := fun {j k} σ β => by
        erw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
        apply congrArg (F.toFunctor.map (x := (k, x)) (y := (j, y)))
        rw [factor]
        change (β, X.reindex (SimplexMap.comp σ β) f) =
          (β, X.comp (X.id j y) (X.reindex β (X.reindex σ f)))
        rw [X.reindex_comp, X.id_comp] }
  map_id := fun n x => by
    apply homExt
    intro k σ
    change F.toFunctor.map (vert X (X.reindex σ (X.id n x))) = _
    rw [X.reindex_map_id]
    exact F.toFunctor.map_id (k, x)
  map_comp := fun {n x y z} g f => by
    apply homExt
    intro k σ
    change F.toFunctor.map (vert X (X.reindex σ (X.comp g f))) =
      A.cat.comp (F.toFunctor.map (vert X (X.reindex σ g)))
        (F.toFunctor.map (vert X (X.reindex σ f)))
    erw [← F.toFunctor.map_comp, X.reindex_map_comp]
    apply congrArg (F.toFunctor.map (x := (k, x)) (y := (k, z)))
    change (SimplexMap.id k, X.comp (X.reindex σ g) (X.reindex σ f)) =
      (SimplexMap.id k, X.comp (X.reindex σ g) (X.reindex (SimplexMap.id k) (X.reindex σ f)))
    rw [X.reindex_id]
  map_reindex := fun α f => by
    apply homExt
    intro k ρ
    change F.toFunctor.map (vert X (X.reindex ρ (X.reindex α f))) =
      F.toFunctor.map (vert X (X.reindex (SimplexMap.comp α ρ) f))
    rw [X.reindex_comp]

private lemma flattenComp (G : SimpFunctor X (rightAdjOfRel A))
    {m n k : Nat} {x y z : X.Obj} (α : SimplexMap n m) (β : SimplexMap k n)
    (f : X.Hom n x y) (g : X.Hom k y z) :
    A.cat.comp ((G.map (X.comp g (X.reindex β f))).app (SimplexMap.id k))
        ((G.obj x).map (SimplexMap.comp α β)) =
      A.cat.comp (A.cat.comp ((G.map g).app (SimplexMap.id k)) ((G.obj y).map β))
        (A.cat.comp ((G.map f).app (SimplexMap.id n)) ((G.obj x).map α)) := by
  rw [G.map_comp, G.map_reindex, (G.obj x).map_comp]
  have h : A.cat.comp ((G.map f).app β) ((G.obj x).map β) =
      A.cat.comp ((G.obj y).map β) ((G.map f).app (SimplexMap.id n)) :=
    (G.map f).nat (SimplexMap.id n) β
  change A.cat.comp (A.cat.comp ((G.map g).app (SimplexMap.id k)) ((G.map f).app β))
    (A.cat.comp ((G.obj x).map β) ((G.obj x).map α)) = _
  rw [A.cat.assoc, ← A.cat.assoc ((G.map f).app β), h, A.cat.assoc, A.cat.assoc]

private def liftL (G : SimpFunctor X (rightAdjOfRel A)) : RelFunctor (relCatOfSimp X) A where
  toFunctor :=
    { obj := fun a => (G.obj a.2).obj a.1
      map := fun {a b} f =>
        A.cat.comp ((G.map f.2).app (SimplexMap.id b.1)) ((G.obj a.2).map f.1)
      map_id := fun a => by
        change A.cat.comp ((G.map (X.id a.1 a.2)).app (SimplexMap.id a.1))
          ((G.obj a.2).map (SimplexMap.id a.1)) = _
        rw [G.map_id, (G.obj a.2).map_id]
        exact A.cat.id_comp _
      map_comp := fun g f => flattenComp G f.1 g.1 f.2 g.2 }
  map_W := fun {a b f} hf => by
    cases hf with
    | cart m n x α =>
      change A.W (A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α))
      rw [G.map_id]
      change A.W (A.cat.comp (A.cat.id _) ((G.obj x).map α))
      rw [A.cat.id_comp]
      exact (G.obj x).map_W α

private lemma leftInv (F : RelFunctor (relCatOfSimp X) A) :
    liftL (liftR F) = F := by
  apply relExt
  · rfl
  · rintro ⟨m, x⟩ ⟨n, y⟩ ⟨α, f⟩
    apply heq_of_eq
    change A.cat.comp (F.toFunctor.map (vert X (X.reindex (SimplexMap.id n) f)))
      (F.toFunctor.map (cart X x α)) = F.toFunctor.map (x := (m, x)) (y := (n, y)) (α, f)
    erw [← F.toFunctor.map_comp, X.reindex_id, factor]

private lemma rightInv (G : SimpFunctor X (rightAdjOfRel A)) :
    liftR (liftL G) = G := by
  have ho : (liftR (liftL G)).obj = G.obj := by
    funext x
    apply objExt
    · rfl
    · intro m n α
      apply heq_of_eq
      change A.cat.comp ((G.map (X.id n x)).app (SimplexMap.id n)) ((G.obj x).map α) =
        (G.obj x).map α
      rw [G.map_id]
      exact A.cat.id_comp _
  apply simpExt ho
  intro n x y f
  apply homHEq (congrFun ho x) (congrFun ho y)
  intro k σ
  apply heq_of_eq
  change A.cat.comp ((G.map (X.reindex σ f)).app (SimplexMap.id k))
    ((G.obj x).map (SimplexMap.id k)) = (G.map f).app σ
  rw [G.map_reindex, (G.obj x).map_id, A.cat.comp_id]
  rfl

private lemma natural (H : SimpFunctor X Y) (F : RelFunctor (relCatOfSimp Y) A) :
    liftR (RelFunctor.comp F (relMapOfSimp H)) = SimpFunctor.comp (liftR F) H := by
  have ho : (liftR (RelFunctor.comp F (relMapOfSimp H))).obj =
      (SimpFunctor.comp (liftR F) H).obj := by
    funext x
    apply objExt
    · rfl
    · intro m n α
      apply heq_of_eq
      change F.toFunctor.map (x := (m, H.obj x)) (y := (n, H.obj x)) (α, H.map (X.id n x)) =
        F.toFunctor.map (cart Y (H.obj x) α)
      rw [H.map_id]
      rfl
  apply simpExt ho
  intro n x y f
  apply homHEq (congrFun ho x) (congrFun ho y)
  intro k σ
  apply heq_of_eq
  change F.toFunctor.map (vert Y (H.map (X.reindex σ f))) =
    F.toFunctor.map (vert Y (Y.reindex σ (H.map f)))
  rw [H.map_reindex]

private def adj : LeftAdjointToR where
  obj := relCatOfSimp
  map := relMapOfSimp
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  toRight := liftR
  toLeft := liftL
  left_inv := leftInv
  right_inv := rightInv
  nat_left := natural
  nat_right := fun _ _ => rfl

variable (L M : LeftAdjointToR)

private def compareAdj (X : SimpCat) : RelFunctor (L.obj X) (M.obj X) :=
  L.toLeft (M.toRight (RelFunctor.id (M.obj X)))

private lemma injectR {F G : RelFunctor (L.obj X) A} (h : L.toRight F = L.toRight G) :
    F = G :=
  (L.left_inv F).symm.trans ((congrArg L.toLeft h).trans (L.left_inv G))

private lemma compareInv (X : SimpCat) :
    RelFunctor.comp (compareAdj M L X) (compareAdj L M X) = RelFunctor.id (L.obj X) := by
  apply injectR L
  unfold compareAdj
  rw [L.nat_right, L.right_inv, ← M.nat_right]
  exact M.right_inv _

private def adjIso (X : SimpCat) : RelIso (L.obj X) (M.obj X) where
  toFun := compareAdj L M X
  invFun := compareAdj M L X
  left_inv := compareInv L M X
  right_inv := compareInv M L X

private lemma adjNat (F : SimpFunctor X Y) :
    RelFunctor.comp (adjIso L M Y).toFun (L.map F) =
      RelFunctor.comp (M.map F) (adjIso L M X).toFun := by
  apply injectR L
  dsimp only [adjIso, compareAdj]
  rw [L.nat_left, L.right_inv, L.nat_right, L.right_inv, ← M.nat_left, ← M.nat_right]
  rfl

end Adjunction

section Discrete

variable {C : SmallCat}

private def dropDim (n : Nat) : SimplexMap n 0 :=
  ⟨fun _ => ⟨0, Nat.zero_lt_succ 0⟩, fun _ _ _ => Nat.le_refl 0⟩

private def vertex (n : Nat) : SimplexMap 0 n :=
  ⟨fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ _ _ => Nat.le_refl 0⟩

private def fixedObj (C : SmallCat) (x : C.Obj) : RObj (minRelCat C) where
  obj := fun _ => x
  map := fun _ => C.id x
  map_W := fun _ => IsIdHom.refl x
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp _).symm

private lemma idFacts {x y : C.Obj} {f : C.Hom x y} (h : IsIdHom C f) :
    x = y ∧ HEq f (C.id x) := by
  cases h
  exact ⟨rfl, HEq.rfl⟩

private lemma fixed (a : RObj (minRelCat C)) : a = fixedObj C (a.obj 0) := by
  have h (n : Nat) : a.obj n = a.obj 0 :=
    (idFacts (C := C) (a.map_W (dropDim n))).1.symm
  apply objExt (funext h)
  intro m n α
  have hi : ∀ x y : C.Obj, x = y → HEq (C.id x) (C.id y) := by
    intro x y he
    subst y
    rfl
  exact (idFacts (C := C) (a.map_W α)).2.trans (hi _ _ (h m))

private lemma fixedApp {n : Nat} {a b : RObj (minRelCat C)}
    (f : RHom (minRelCat C) n a b) {k : Nat} (σ : SimplexMap k n) :
    HEq (f.app σ) (f.app (vertex n)) := by
  revert f
  rw [fixed a, fixed b]
  intro f
  have step {j : Nat} (τ : SimplexMap j n) : f.app τ = f.app (SimplexMap.id n) :=
    (C.comp_id (f.app τ)).symm.trans
      ((f.nat (SimplexMap.id n) τ).trans (C.id_comp _))
  exact heq_of_eq ((step σ).trans (step (vertex n)).symm)

private def evalZero (C : SmallCat) :
    SimpFunctor (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  obj := fun a => a.obj 0
  map := fun {n _ _} f => f.app (vertex n)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun {m n _ _} α f =>
    eq_of_heq (fixedApp (C := C) f (SimplexMap.comp α (vertex m)))

private def constant (C : SmallCat) :
    SimpFunctor (constSimpCat C) (rightAdjOfRel (minRelCat C)) where
  obj := fixedObj C
  map := fun f =>
    { app := fun _ => f
      nat := fun _ _ => (C.comp_id f).trans (C.id_comp f).symm }
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun _ _ => rfl

private def discreteIso (C : SmallCat) :
    SimpIso (rightAdjOfRel (minRelCat C)) (constSimpCat C) where
  toFun := evalZero C
  invFun := constant C
  left_inv := by
    apply simpExt
    · funext a
      exact (fixed (C := C) a).symm
    · intro n a b f
      apply homHEq (fixed (C := C) a).symm (fixed (C := C) b).symm
      intro k σ
      exact (fixedApp (C := C) f σ).symm
  right_inv := rfl

private def proj (C : SmallCat) :
    RelFunctor (relCatOfSimp (constSimpCat C)) (minRelCat C) where
  toFunctor :=
    { obj := fun a => a.2
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun hf => by cases hf; exact IsIdHom.refl _

private def incl (C : SmallCat) :
    RelFunctor (minRelCat C) (relCatOfSimp (constSimpCat C)) where
  toFunctor :=
    { obj := fun x => (0, x)
      map := fun f => (SimplexMap.id 0, f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_W := fun hf => by cases hf; exact RelW.cart 0 0 _ (SimplexMap.id 0)

private def retractW (C : SmallCat) :
    RelNatTransW (RelFunctor.comp (incl C) (proj C))
      (RelFunctor.id (relCatOfSimp (constSimpCat C))) where
  app := fun a => (dropDim a.1, C.id a.2)
  app_W := fun a => RelW.cart 0 a.1 a.2 (dropDim a.1)
  naturality := fun f => by
    apply Prod.ext
    · rfl
    · exact (C.id_comp f.2).trans (C.comp_id f.2).symm

end Discrete

section Perturbation

private lemma minZero {n : Nat} (s : SimplexMap n 1) :
    SimplexMap.minOne (SimplexMap.constZero n) s = SimplexMap.constZero n := rfl

private def dk (X : SimpCat) : StrongDKEquiv (perturbProj X) where
  obj_inv := fun x => x
  obj_left_inv := fun _ => rfl
  obj_right_inv := fun _ => rfl
  hom_equiv := fun x y =>
    ⟨{ toFun := homSimpSetMap (perturbProj X) x y
       invFun :=
         { app := fun n u => (u, SimplexMap.constZero n)
           nat := fun _ _ => rfl }
       left_homotopy :=
         { homotopy := fun _ p t => (p.1, SimplexMap.minOne t p.2)
           nat := fun _ _ _ => rfl
           at_zero := fun _ p => by
             apply Prod.ext
             · rfl
             · exact minZero p.2
           at_one := fun n p => by
             apply Prod.ext
             · rfl
             · have h := congrArg (fun u : (perturbSimpCat X).Hom n x y => u.2)
                 ((perturbSimpCat X).id_comp (n := n) (x := x) (y := y) p)
               exact h }
       right_homotopy :=
         { homotopy := fun _ u _ => u
           nat := fun _ _ _ => rfl
           at_zero := fun _ _ => rfl
           at_one := fun _ _ => rfl } }, rfl⟩

private lemma reflectEq {X : SimpCat} {n : Nat} {x y : X.Obj} {p q : X.Hom n x y}
    (F : SimpFunctor X X) (hi : F = SimpFunctor.id X) (h : F.map p = F.map q) :
    p = q := by
  subst F
  exact h

private lemma noRetract {X : SimpCat} (x : X.Obj)
    (F : SimpFunctor (perturbSimpCat X) (constSimpCat terminalCat))
    (G : SimpFunctor (constSimpCat terminalCat) (perturbSimpCat X))
    (hi : SimpFunctor.comp G F = SimpFunctor.id (perturbSimpCat X)) : False := by
  let p : (perturbSimpCat X).Hom 0 x x := (X.id 0 x, SimplexMap.constZero 0)
  let q : (perturbSimpCat X).Hom 0 x x := (X.id 0 x, SimplexMap.constOne 0)
  have he : p = q := reflectEq (X := perturbSimpCat X) (p := p) (q := q) (n := 0) (x := x) (y := x)
    (SimpFunctor.comp G F) hi
    (congrArg (fun u => G.map (n := 0) (x := F.obj x) (y := F.obj x) u)
      (show F.map p = F.map q from rfl))
  exact Nat.zero_ne_one (congrArg
    (fun u : (perturbSimpCat X).Hom 0 x x => (u.2.toFun ⟨0, Nat.zero_lt_succ 0⟩).val) he)

private lemma noIso {X : SimpCat} (e : SimpIso X (constSimpCat terminalCat)) :
    ¬ Nonempty (SimpIso (perturbSimpCat X) X) := by
  rintro ⟨h⟩
  apply noRetract (e.invFun.obj ()) (SimpFunctor.comp e.toFun h.toFun)
    (SimpFunctor.comp h.invFun e.invFun)
  change SimpFunctor.comp h.invFun
    (SimpFunctor.comp (SimpFunctor.comp e.invFun e.toFun) h.toFun) = _
  rw [e.left_inv]
  exact h.left_inv

end Perturbation

end RelProof

open RelProof

theorem OMA.solution : type_of% @OMA.S_mo_256639.main := by
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨adj, rfl, fun _ => HEq.rfl⟩, fun L => ⟨adjIso L adj, fun F => adjNat L adj F⟩⟩
  · exact ⟨⟨discreteIso, fun _ => rfl⟩, fun C => ⟨proj C, incl C, rfl, ⟨retractW C⟩⟩⟩
  · refine ⟨fun X => ⟨dk X⟩, fun _ => rfl, ?_, ?_⟩
    · rintro ⟨e⟩
      exact noRetract () e.toFun e.invFun e.left_inv
    · rintro L ⟨e⟩
      exact ⟨fun A => ⟨dk (L A)⟩, noIso e⟩
