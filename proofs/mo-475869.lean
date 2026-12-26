import OMAStatements.S_mo_475869

open OMA.S_mo_475869

namespace OMA.P_mo_475869

universe v v1 v2

def etaC {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) (X : D.Obj) : D.Hom X (R.obj (L.obj X)) := a.unit.app X

def epsC {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) (Y : C.Obj) : C.Hom (L.obj (R.obj Y)) Y := a.counit.app Y

theorem eta_nat {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) {X Y : D.Obj} (f : D.Hom X Y) :
    D.comp f (etaC a Y) = D.comp (etaC a X) (R.map (L.map f)) := a.unit.naturality f

theorem eps_nat {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (L.map (R.map f)) (epsC a Y) = C.comp (epsC a X) f := a.counit.naturality f

theorem tri_R {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) (Y : C.Obj) :
    D.comp (etaC a (R.obj Y)) (R.map (epsC a Y)) = D.id (R.obj Y) := a.right_triangle Y

theorem tA {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) {X : D.Obj} {Y : C.Obj} (f : D.Hom X (R.obj Y)) :
    D.comp (etaC a X) (R.map (C.comp (L.map f) (epsC a Y))) = f := by
  rw [R.map_comp, ← D.assoc, ← eta_nat a f, D.assoc, tri_R a Y, D.comp_id]

theorem tB {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) {X : D.Obj} {Y Y' : C.Obj} (f : D.Hom X (R.obj Y)) (k : C.Hom Y Y') :
    C.comp (L.map (D.comp f (R.map k))) (epsC a Y') = C.comp (C.comp (L.map f) (epsC a Y)) k := by
  rw [L.map_comp, C.assoc, eps_nat a k, ← C.assoc]

theorem tinj {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) {X : D.Obj} {Y : C.Obj} (f g : D.Hom X (R.obj Y))
    (h : C.comp (L.map f) (epsC a Y) = C.comp (L.map g) (epsC a Y)) : f = g :=
  (tA a f).symm.trans ((congrArg (fun k => D.comp (etaC a X) (R.map k)) h).trans (tA a g))

theorem R_term {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) (T : C.Obj) (hT : IsTerminal C T) : IsTerminal D (R.obj T) := by
  intro X
  obtain ⟨h0⟩ := (hT (L.obj X)).1
  exact ⟨⟨D.comp (etaC a X) (R.map h0)⟩, fun f g => tinj a f g ((hT _).2 _ _)⟩

theorem R_pb {C : Cat.{v1}} {D : Cat.{v2}} {L : CatFunctor D C} {R : CatFunctor C D}
    (a : CatAdjunction L R) : PreservesPullbacks R := by
  intro P X Y Z p1 p2 f g hpb
  obtain ⟨hc, hu⟩ := hpb
  refine ⟨by rw [← R.map_comp, ← R.map_comp, hc], fun W u v huv => ?_⟩
  have key : C.comp (C.comp (L.map u) (epsC a X)) f =
      C.comp (C.comp (L.map v) (epsC a Y)) g := by
    rw [← tB a u f, ← tB a v g, huv]
  obtain ⟨⟨h, h1, h2⟩, huniq⟩ := hu _ _ _ key
  refine ⟨⟨D.comp (etaC a W) (R.map h), ?_, ?_⟩,
    fun k1 k2 e1 e2 e3 e4 => tinj a k1 k2 (huniq _ _ ?_ ?_ ?_ ?_)⟩
  · rw [D.assoc, ← R.map_comp, h1, tA a u]
  · rw [D.assoc, ← R.map_comp, h2, tA a v]
  · rw [← tB a k1 p1, e1]
  · rw [← tB a k1 p2, e2]
  · rw [← tB a k2 p1, e3]
  · rw [← tB a k2 p2, e4]

theorem part1 {E : Cat.{v1}} {S : Cat.{v2}} (t : GeomMorphism E S) :
    PreservesTerminal (shapeCatMonad t).endofunctor ∧
      PreservesPullbacks (shapeCatMonad t).endofunctor := by
  refine ⟨fun T hT => R_term t.adj _ (t.invImg_preserves_terminal T hT), ?_⟩
  intro P X Y Z p1 p2 f g hpb
  exact R_pb t.adj _ _ _ _ (t.invImg_preserves_pullbacks _ _ _ _ hpb)

theorem emhom_ext {S : Cat.{v}} {M : CatMonad S} {A B : EMObj M} (f g : EMHom M A B)
    (h : f.hom = g.hom) : f = g := by
  obtain ⟨a, ca⟩ := f
  obtain ⟨b, cb⟩ := g
  change a = b at h
  subst h
  rfl

def emAdj {S : Cat.{v}} (M : CatMonad S) : CatAdjunction (emFree M) (emForget M) where
  unit := { app := fun X => M.unit.app X, naturality := fun f => M.unit.naturality f }
  counit := { app := fun A => EMHom.mk (EMObj.act A) (EMObj.act_mult A).symm,
              naturality := fun f => emhom_ext _ _ (EMHom.comm f).symm }
  left_triangle := fun X => emhom_ext _ _ (M.right_unit X)
  right_triangle := fun A => EMObj.act_unit A

theorem free_term {S : Cat.{v}} (M : CatMonad S) (hT : PreservesTerminal M.endofunctor) :
    PreservesTerminal (emFree M) := by
  intro X hX A
  have h := hT X hX
  obtain ⟨h0⟩ := (h (EMObj.carrier A)).1
  exact ⟨⟨EMHom.mk h0 ((h _).2 _ _)⟩, fun f g => emhom_ext _ _ ((h _).2 _ _)⟩

def muC {S : Cat.{v}} (M : CatMonad S) (X : S.Obj) :
    S.Hom (M.endofunctor.obj (M.endofunctor.obj X)) (M.endofunctor.obj X) := M.mult.app X

theorem mu_step {S : Cat.{v}} (M : CatMonad S) {A : EMObj M} {P X : S.Obj}
    (h : S.Hom A.carrier (M.endofunctor.obj P)) (p : S.Hom P X)
    (uh : S.Hom A.carrier (M.endofunctor.obj X))
    (hcu : S.comp A.act uh = S.comp (M.endofunctor.map uh) (muC M X))
    (h1 : S.comp h (M.endofunctor.map p) = uh) :
    S.comp (S.comp (M.endofunctor.map h) (muC M P)) (M.endofunctor.map p) = S.comp A.act uh :=
  calc S.comp (S.comp (M.endofunctor.map h) (muC M P)) (M.endofunctor.map p)
      = S.comp (M.endofunctor.map h) (S.comp (muC M P) (M.endofunctor.map p)) := S.assoc _ _ _
    _ = S.comp (M.endofunctor.map h)
          (S.comp (M.endofunctor.map (M.endofunctor.map p)) (muC M X)) :=
        congrArg (S.comp (M.endofunctor.map h)) (M.mult.naturality p).symm
    _ = S.comp (S.comp (M.endofunctor.map h) (M.endofunctor.map (M.endofunctor.map p)))
          (muC M X) := (S.assoc _ _ _).symm
    _ = S.comp (M.endofunctor.map (S.comp h (M.endofunctor.map p))) (muC M X) :=
        congrArg (fun k => S.comp k (muC M X)) (M.endofunctor.map_comp h (M.endofunctor.map p)).symm
    _ = S.comp (M.endofunctor.map uh) (muC M X) :=
        congrArg (fun k => S.comp (M.endofunctor.map k) (muC M X)) h1
    _ = S.comp A.act uh := hcu.symm

theorem free_pb {S : Cat.{v}} (M : CatMonad S) (hP : PreservesPullbacks M.endofunctor) :
    PreservesPullbacks (emFree M) := by
  intro P X Y Z p1 p2 f g hpb
  obtain ⟨hc, hu⟩ := hP p1 p2 f g hpb
  refine ⟨emhom_ext _ _ hc, fun W u v huv => ?_⟩
  have huv' : S.comp (EMHom.hom u) (M.endofunctor.map f) =
      S.comp (EMHom.hom v) (M.endofunctor.map g) := congrArg EMHom.hom huv
  obtain ⟨⟨h, h1, h2⟩, huniq⟩ := hu _ _ _ huv'
  have hw : S.comp (S.comp (EMObj.act W) (EMHom.hom u)) (M.endofunctor.map f) =
      S.comp (S.comp (EMObj.act W) (EMHom.hom v)) (M.endofunctor.map g) :=
    (S.assoc _ _ _).trans ((congrArg (S.comp (EMObj.act W)) huv').trans (S.assoc _ _ _).symm)
  have hcomm : S.comp (EMObj.act W) h = S.comp (M.endofunctor.map h) (muC M P) := by
    apply (hu _ _ _ hw).2
    · exact (S.assoc _ _ _).trans (congrArg (S.comp (EMObj.act W)) h1)
    · exact (S.assoc _ _ _).trans (congrArg (S.comp (EMObj.act W)) h2)
    · exact mu_step M h p1 (EMHom.hom u) (EMHom.comm u) h1
    · exact mu_step M h p2 (EMHom.hom v) (EMHom.comm v) h2
  exact ⟨⟨EMHom.mk h hcomm, emhom_ext _ _ h1, emhom_ext _ _ h2⟩,
    fun k1 k2 e1 e2 e3 e4 => emhom_ext _ _ (huniq (EMHom.hom k1) (EMHom.hom k2)
      (congrArg EMHom.hom e1) (congrArg EMHom.hom e2) (congrArg EMHom.hom e3)
      (congrArg EMHom.hom e4))⟩

theorem part2 {S : Cat.{v}} (T : LexMonad S) :
    ∃ g : GeomMorphism (EMCat T.monad) S,
      g.invImg = emFree T.monad ∧ g.dirImg = emForget T.monad ∧ shapeCatMonad g = T.monad :=
  ⟨⟨emFree T.monad, emForget T.monad, emAdj T.monad, free_term T.monad T.preserves_terminal,
    free_pb T.monad T.preserves_pullbacks⟩, rfl, rfl, rfl⟩

def compK {E : Cat.{v1}} {S : Cat.{v2}} (t : GeomMorphism E S) :
    CatFunctor E (EMCat (shapeCatMonad t)) where
  obj := fun A => ({
    carrier := t.dirImg.obj A
    act := t.dirImg.map (t.adj.counit.app A)
    act_unit := t.adj.right_triangle A
    act_mult := by
      have h := congrArg t.dirImg.map (t.adj.counit.naturality (t.adj.counit.app A))
      rw [t.dirImg.map_comp, t.dirImg.map_comp] at h
      exact h } : EMObj (shapeCatMonad t))
  map := fun {A B} f => EMHom.mk (t.dirImg.map f) (by
      have h := congrArg t.dirImg.map (t.adj.counit.naturality f)
      rw [t.dirImg.map_comp, t.dirImg.map_comp] at h
      exact h.symm)
  map_id := fun A => emhom_ext _ _ (t.dirImg.map_id A)
  map_comp := fun f g => emhom_ext _ _ (t.dirImg.map_comp f g)

theorem inv_lemma {S : Cat.{v}} {X Y : S.Obj} (e : S.Hom X Y) (i a : S.Hom Y X)
    (h2 : S.comp i e = S.id Y) (hu : S.comp e a = S.id X) : S.comp a e = S.id Y := by
  calc S.comp a e = S.comp (S.comp (S.comp i e) a) e := by rw [h2, S.id_comp]
    _ = S.comp i (S.comp (S.comp e a) e) := by simp only [S.assoc]
    _ = S.id Y := by rw [hu, S.id_comp, h2]

theorem conn_equiv {E : Cat.{v1}} {S : Cat.{v2}} (t : GeomMorphism E S) (hc : IsConnected t) :
    IsCatEquivalence (emForget (shapeCatMonad t)) := by
  obtain ⟨ηI, h1, h2⟩ := hc
  have claim : ∀ A : EMObj (shapeCatMonad t),
      S.comp A.act ((shapeCatMonad t).unit.app A.carrier) =
        S.id ((shapeCatMonad t).endofunctor.obj A.carrier) :=
    fun A => inv_lemma ((shapeCatMonad t).unit.app A.carrier) (ηI.app A.carrier) A.act
      (h2 A.carrier) A.act_unit
  exact ⟨emFree (shapeCatMonad t),
    { app := fun A => EMHom.mk ((shapeCatMonad t).unit.app (EMObj.carrier A))
          ((claim A).trans ((shapeCatMonad t).right_unit _).symm),
      naturality := fun f => emhom_ext _ _ ((shapeCatMonad t).unit.naturality (EMHom.hom f)) },
    (emAdj (shapeCatMonad t)).counit,
    ⟨ηI.app, fun f => ηI.naturality f⟩,
    (emAdj (shapeCatMonad t)).unit,
    fun A => emhom_ext _ _ (EMObj.act_unit A),
    fun A => emhom_ext _ _ (claim A),
    fun Y => h2 Y,
    fun Y => h1 Y⟩

theorem pext {α β : Type} : ∀ {p q : α × β}, p.1 = q.1 → p.2 = q.2 → p = q
  | (a, b), (c, d), h1, h2 => by
    change a = c at h1
    change b = d at h2
    subst h1
    subst h2
    rfl

def diagF : CatFunctor SetCat SetProdCat where
  obj := fun X => (X, X)
  map := fun f => (f, f)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def prodF : CatFunctor SetProdCat SetCat where
  obj := fun A => Prod.fst A × Prod.snd A
  map := fun f p => (Prod.fst f (Prod.fst p), Prod.snd f (Prod.snd p))
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

theorem diag_term : PreservesTerminal diagF := by
  intro T hT X
  obtain ⟨a⟩ := (hT (Prod.fst X)).1
  obtain ⟨b⟩ := (hT (Prod.snd X)).1
  exact ⟨⟨(a, b)⟩, fun f g => pext ((hT (Prod.fst X)).2 _ _) ((hT (Prod.snd X)).2 _ _)⟩

theorem diag_pb : PreservesPullbacks diagF := by
  intro P X Y Z p1 p2 f g hpb
  obtain ⟨hc, hu⟩ := hpb
  refine ⟨pext hc hc, fun W u v huv => ?_⟩
  obtain ⟨⟨h1, a1, b1⟩, q1⟩ :=
    hu (Prod.fst W) (Prod.fst u) (Prod.fst v) (congrArg Prod.fst huv)
  obtain ⟨⟨h2, a2, b2⟩, q2⟩ :=
    hu (Prod.snd W) (Prod.snd u) (Prod.snd v) (congrArg Prod.snd huv)
  exact ⟨⟨(h1, h2), pext a1 a2, pext b1 b2⟩, fun k1 k2 e1 e2 e3 e4 =>
    pext (q1 _ _ (congrArg Prod.fst e1) (congrArg Prod.fst e2) (congrArg Prod.fst e3)
        (congrArg Prod.fst e4))
      (q2 _ _ (congrArg Prod.snd e1) (congrArg Prod.snd e2) (congrArg Prod.snd e3)
        (congrArg Prod.snd e4))⟩

def gmEx : GeomMorphism SetProdCat SetCat where
  invImg := diagF
  dirImg := prodF
  adj := {
    unit := { app := fun X x => (x, x), naturality := fun _ => rfl }
    counit := { app := fun A => (fun p => Prod.fst p, fun p => Prod.snd p),
                naturality := fun _ => rfl }
    left_triangle := fun _ => rfl
    right_triangle := fun _ => rfl }
  invImg_preserves_terminal := diag_term
  invImg_preserves_pullbacks := diag_pb

theorem notConn : ¬ IsConnected gmEx := by
  rintro ⟨ηI, _, h2⟩
  have e : (ηI.app Bool (true, false), ηI.app Bool (true, false)) = (true, false) :=
    congrFun (h2 Bool) (true, false)
  have e1 : ηI.app Bool (true, false) = true := congrArg Prod.fst e
  have e2 : ηI.app Bool (true, false) = false := congrArg Prod.snd e
  have e3 : true = false := e1.symm.trans e2
  cases e3

def optJ {X : Type} : Option (Option X) → Option X
  | none => none
  | some a => a

def optF : CatFunctor SetCat SetCat where
  obj := fun X => Option X
  map := fun f o => Option.map f o
  map_id := fun X => by funext o; cases o <;> rfl
  map_comp := fun f g => by funext o; cases o <;> rfl

def optM : CatMonad SetCat where
  endofunctor := optF
  unit := { app := fun X x => some x, naturality := fun _ => rfl }
  mult := { app := fun X o => optJ o, naturality := fun _ => by funext o; cases o <;> rfl }
  assoc := fun X => by funext o; cases o <;> rfl
  left_unit := fun X => rfl
  right_unit := fun X => by funext o; cases o <;> rfl

theorem optNotTerm : ¬ PreservesTerminal optM.endofunctor := by
  intro h
  have hU : IsTerminal SetCat Unit := fun X => ⟨⟨fun _ => ()⟩, fun f g => funext fun _ => rfl⟩
  have h3 := (h Unit hU Unit).2 (fun _ => (none : Option Unit)) (fun _ => some ())
  have h4 : (none : Option Unit) = some () := congrFun h3 ()
  cases h4

end OMA.P_mo_475869

open OMA.P_mo_475869

theorem OMA.solution : type_of% @OMA.S_mo_475869.main := by
  refine ⟨fun t => part1 t, fun T => part2 T,
    fun t => ⟨⟨compK t, rfl, rfl⟩, conn_equiv t⟩, ⟨gmEx, notConn⟩, ⟨optM, optNotTerm, ?_⟩⟩
  intro E t h
  apply optNotTerm
  rw [← h]
  exact (part1 t).1
