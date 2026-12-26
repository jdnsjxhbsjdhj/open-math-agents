import OMAStatements.S_mo_173220
import Mathlib.Tactic.Choose

open OMA.S_mo_173220

namespace OMA.P_mo_173220

/-! A. cast utilities -/

def tH {C : SmallCat} {x y x' y' : C.Obj} (hx : x = x') (hy : y = y') (f : C.Hom x y) :
    C.Hom x' y' :=
  C.comp (castHom hx.symm) (C.comp f (castHom hy))

theorem castHom_self {C : SmallCat} {a : C.Obj} (e : a = a) : castHom e = C.id a := by
  cases e; rfl

theorem cast_comp_cast {C : SmallCat} {a b d : C.Obj} (e1 : a = b) (e2 : b = d) :
    C.comp (castHom e1) (castHom e2) = castHom (e1.trans e2) := by
  cases e1; cases e2; exact C.id_comp _

theorem map_castHom {C D : SmallCat} (G : CatFunctor C D) {a b : C.Obj} (e : a = b) :
    G.map (castHom e) = castHom (congrArg G.obj e) := by
  cases e; exact G.map_id a

theorem tH_self {C : SmallCat} {x y : C.Obj} (hx : x = x) (hy : y = y) (f : C.Hom x y) :
    tH hx hy f = f := by
  cases hx; cases hy
  show C.comp (C.id x) (C.comp f (C.id y)) = f
  rw [C.id_comp, C.comp_id]

theorem tH_tH {C : SmallCat} {x y x' y' x'' y'' : C.Obj} (hx : x = x') (hy : y = y')
    (hx' : x' = x'') (hy' : y' = y'') (f : C.Hom x y) :
    tH hx' hy' (tH hx hy f) = tH (hx.trans hx') (hy.trans hy') f := by
  cases hx; cases hy; cases hx'; cases hy'
  simp only [tH_self]

theorem tH_comp {C : SmallCat} {x y z x' y' z' : C.Obj} (hx : x = x') (hy : y = y')
    (hy2 : y = y') (hz : z = z') (f : C.Hom x y) (g : C.Hom y z) :
    C.comp (tH hx hy f) (tH hy2 hz g) = tH hx hz (C.comp f g) := by
  cases hx; cases hy; cases hz
  simp only [tH_self]

theorem tH_id {C : SmallCat} {x x' : C.Obj} (hx : x = x') (hx2 : x = x') :
    tH hx hx2 (C.id x) = C.id x' := by
  cases hx; rw [tH_self]

theorem map_tH {C D : SmallCat} (G : CatFunctor C D) {x y x' y' : C.Obj} (hx : x = x')
    (hy : y = y') (f : C.Hom x y) :
    G.map (tH hx hy f) = tH (congrArg G.obj hx) (congrArg G.obj hy) (G.map f) := by
  cases hx; cases hy; rw [tH_self, tH_self]

theorem tH_of_comp_cast {C : SmallCat} {x y x' y' : C.Obj} (hx : x = x') (hy : y = y')
    (f : C.Hom x y) (g : C.Hom x' y')
    (h : C.comp f (castHom hy) = C.comp (castHom hx) g) : g = tH hx hy f := by
  cases hx; cases hy
  rw [tH_self]
  rw [castHom_self, castHom_self, C.comp_id, C.id_comp] at h
  exact h.symm

theorem cast_comp_tH {C : SmallCat} {x y x' y' x0 : C.Obj} (e : x0 = x') (hx : x = x')
    (hy : y = y') (f : C.Hom x y) :
    C.comp (castHom e) (tH hx hy f) = tH (hx.trans e.symm) hy f := by
  cases e; cases hx; cases hy
  rw [castHom_self, C.id_comp]

theorem castHom_comp_eq_tH {C : SmallCat} {x x' y : C.Obj} (e : x = x') (f : C.Hom x' y) :
    C.comp (castHom e) f = tH e.symm rfl f := by
  cases e; rw [castHom_self, C.id_comp, tH_self]

theorem comp_castHom_eq_tH {C : SmallCat} {x y y' : C.Obj} (e : y = y') (f : C.Hom x y) :
    C.comp f (castHom e) = tH rfl e f := by
  cases e; rw [castHom_self, C.comp_id, tH_self]

theorem tH_inj {C : SmallCat} {x y x' y' : C.Obj} (hx : x = x') (hy : y = y')
    (f g : C.Hom x y) (h : tH hx hy f = tH hx hy g) : f = g := by
  cases hx; cases hy; rwa [tH_self, tH_self] at h

theorem tH_congr {C : SmallCat} {x y x' y' : C.Obj} (hx hx2 : x = x') (hy hy2 : y = y')
    (f g : C.Hom x y) (h : f = g) : tH hx hy f = tH hx2 hy2 g := by
  subst h; rfl

/-! isos -/

def isoOfEq {C : SmallCat} {a b : C.Obj} (e : a = b) : CatIso C a b where
  hom := castHom e
  inv := castHom e.symm
  hom_inv := by rw [cast_comp_cast]; exact castHom_self _
  inv_hom := by rw [cast_comp_cast]; exact castHom_self _

def isoTrans {C : SmallCat} {a b d : C.Obj} (e1 : CatIso C a b) (e2 : CatIso C b d) :
    CatIso C a d where
  hom := C.comp e1.hom e2.hom
  inv := C.comp e2.inv e1.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e2.hom, e2.hom_inv, C.id_comp, e1.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e1.inv, e1.inv_hom, C.id_comp, e2.inv_hom]

def isoSymm {C : SmallCat} {a b : C.Obj} (e : CatIso C a b) : CatIso C b a where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

def isoRefl (C : SmallCat) (a : C.Obj) : CatIso C a a where
  hom := C.id a
  inv := C.id a
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

def natTrans' {C D : SmallCat} {P Q R : CatFunctor C D} (α : NatIso P Q) (β : NatIso Q R) :
    NatIso P R where
  app c := isoTrans (α.app c) (β.app c)
  naturality f := by
    show D.comp (P.map f) (D.comp (α.app _).hom (β.app _).hom) =
      D.comp (D.comp (α.app _).hom (β.app _).hom) (R.map f)
    rw [← D.comp_assoc, α.naturality, D.comp_assoc, β.naturality, D.comp_assoc]

def natIsoOfEq {C D : SmallCat} {P Q : CatFunctor C D} (e : ∀ c, P.obj c = Q.obj c)
    (hm : ∀ {x y : C.Obj} (f : C.Hom x y), Q.map f = tH (e x) (e y) (P.map f)) :
    NatIso P Q where
  app c := isoOfEq (e c)
  naturality f := by
    show D.comp (P.map f) (castHom (e _)) = D.comp (castHom (e _)) (Q.map f)
    rw [hm, cast_comp_tH, comp_castHom_eq_tH]

/-! B. fully faithful + essentially surjective gives an equivalence -/

theorem equiv_of_ff_es {C D : SmallCat} (F : CatFunctor C D) (hff : IsFullyFaithful F)
    (hes : ∀ d : D.Obj, ∃ c : C.Obj, Nonempty (CatIso D (F.obj c) d)) : IsEquivFunctor F := by
  choose g hg using hes
  have e : ∀ d, CatIso D (F.obj (g d)) d := fun d => Classical.choice (hg d)
  choose pf hpf using fun x y (h : D.Hom (F.obj x) (F.obj y)) => (hff x y).2 h
  have inj : ∀ {x y : C.Obj} (f f' : C.Hom x y), F.map f = F.map f' → f = f' :=
    fun f f' h => (hff _ _).1 f f' h
  let G : CatFunctor D C :=
    { obj := g
      map := fun {d d'} h => pf (g d) (g d') (D.comp (e d).hom (D.comp h (e d').inv))
      map_id := fun d => by
        apply inj
        rw [hpf, F.map_id, D.id_comp, (e d).hom_inv]
      map_comp := fun {d d' d''} h k => by
        apply inj
        rw [hpf, F.map_comp, hpf, hpf]
        simp only [D.comp_assoc]
        rw [← D.comp_assoc (e d').inv (e d').hom, (e d').inv_hom, D.id_comp] }
  refine ⟨{ inv := G, unit := ?_, counit := ?_ }⟩
  · exact
    { app := fun x =>
        { hom := pf (g (F.obj x)) x (e (F.obj x)).hom
          inv := pf x (g (F.obj x)) (e (F.obj x)).inv
          hom_inv := by
            apply inj
            show F.map (C.comp (pf (g (F.obj x)) x (e (F.obj x)).hom)
              (pf x (g (F.obj x)) (e (F.obj x)).inv)) = F.map (C.id (g (F.obj x)))
            rw [F.map_comp, hpf, hpf, F.map_id, (e _).hom_inv]
          inv_hom := by
            apply inj
            show F.map (C.comp (pf x (g (F.obj x)) (e (F.obj x)).inv)
              (pf (g (F.obj x)) x (e (F.obj x)).hom)) = F.map (C.id x)
            rw [F.map_comp, hpf, hpf, F.map_id, (e _).inv_hom] }
      naturality := fun {x y} f => by
        apply inj
        show F.map (C.comp (pf (g (F.obj x)) (g (F.obj y))
            (D.comp (e (F.obj x)).hom (D.comp (F.map f) (e (F.obj y)).inv)))
            (pf (g (F.obj y)) y (e (F.obj y)).hom)) =
          F.map (C.comp (pf (g (F.obj x)) x (e (F.obj x)).hom) f)
        rw [F.map_comp, F.map_comp, hpf, hpf, hpf]
        simp only [D.comp_assoc]
        rw [(e _).inv_hom, D.comp_id] }
  · exact
    { app := fun d => e d
      naturality := fun {d d'} h => by
        show D.comp (F.map (pf _ _ _)) (e d').hom = D.comp (e d).hom h
        rw [hpf]
        simp only [D.comp_assoc]
        rw [(e d').inv_hom, D.comp_id] }

/-! C. an equivalence gives a Joyal equivalence -/

section HomotopyOfNatIso
variable {C D : SmallCat} {P Q : CatFunctor C D} (α : NatIso P Q)

def hObj : Bool → C.Obj → D.Obj
  | false, c => P.obj c
  | true, c => Q.obj c

def hMap : ∀ (b1 b2 : Bool) {x y : C.Obj}, C.Hom x y →
    D.Hom (hObj (P := P) (Q := Q) b1 x) (hObj (P := P) (Q := Q) b2 y)
  | false, false, _, _, f => P.map f
  | false, true, _, y, f => D.comp (P.map f) (α.app y).hom
  | true, false, _, y, f => D.comp (Q.map f) (α.app y).inv
  | true, true, _, _, f => Q.map f

theorem natInv {x y : C.Obj} (g : C.Hom x y) :
    D.comp (α.app x).inv (P.map g) = D.comp (Q.map g) (α.app y).inv := by
  have h := α.naturality g
  calc D.comp (α.app x).inv (P.map g)
      = D.comp (α.app x).inv (D.comp (P.map g) (D.comp (α.app y).hom (α.app y).inv)) := by
        rw [(α.app y).hom_inv, D.comp_id]
    _ = D.comp (D.comp (α.app x).inv (α.app x).hom) (D.comp (Q.map g) (α.app y).inv) := by
        rw [← D.comp_assoc (P.map g), h]; simp only [D.comp_assoc]
    _ = D.comp (Q.map g) (α.app y).inv := by rw [(α.app x).inv_hom, D.id_comp]

theorem hMap_id (b : Bool) (x : C.Obj) : hMap α b b (C.id x) = D.id _ := by
  cases b
  · exact P.map_id x
  · exact Q.map_id x

theorem hMap_comp (b1 b2 b3 : Bool) {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z) :
    D.comp (hMap α b1 b2 f) (hMap α b2 b3 g) = hMap α b1 b3 (C.comp f g) := by
  have nat := α.naturality g
  cases b1 <;> cases b2 <;> cases b3
  · show D.comp (P.map f) (P.map g) = P.map (C.comp f g); rw [P.map_comp]
  · show D.comp (P.map f) (D.comp (P.map g) (α.app z).hom) = D.comp (P.map (C.comp f g)) (α.app z).hom
    rw [P.map_comp, D.comp_assoc]
  · show D.comp (D.comp (P.map f) (α.app y).hom) (D.comp (Q.map g) (α.app z).inv) = P.map (C.comp f g)
    rw [P.map_comp, D.comp_assoc, ← D.comp_assoc (α.app y).hom, ← nat, D.comp_assoc, (α.app z).hom_inv, D.comp_id]
  · show D.comp (D.comp (P.map f) (α.app y).hom) (Q.map g) = D.comp (P.map (C.comp f g)) (α.app z).hom
    rw [P.map_comp, D.comp_assoc, D.comp_assoc, nat]
  · show D.comp (D.comp (Q.map f) (α.app y).inv) (P.map g) = D.comp (Q.map (C.comp f g)) (α.app z).inv
    rw [Q.map_comp, D.comp_assoc, natInv α g, D.comp_assoc]
  · show D.comp (D.comp (Q.map f) (α.app y).inv) (D.comp (P.map g) (α.app z).hom) = Q.map (C.comp f g)
    rw [Q.map_comp, D.comp_assoc, ← D.comp_assoc (α.app y).inv, natInv α g, D.comp_assoc, (α.app z).inv_hom, D.comp_id]
  · show D.comp (Q.map f) (D.comp (Q.map g) (α.app z).inv) = D.comp (Q.map (C.comp f g)) (α.app z).inv
    rw [Q.map_comp, D.comp_assoc]
  · show D.comp (Q.map f) (Q.map g) = Q.map (C.comp f g); rw [Q.map_comp]

def homotopyOfNatIso : JHomotopy (nerveMap P) (nerveMap Q) where
  homotopy :=
    { app := fun n p =>
        { vert := fun i => hObj (P := P) (Q := Q) (p.2.vert i) (p.1.vert i)
          edge := fun i j h => hMap α (p.2.vert i) (p.2.vert j) (p.1.edge i j h)
          edge_id := fun i => by rw [p.1.edge_id]; exact hMap_id α _ _
          edge_comp := fun i j k hij hjk => by
            refine (hMap_comp α _ _ _ _ _).trans ?_; rw [p.1.edge_comp] }
      naturality := fun _ _ => rfl }
  at_false _ _ := rfl
  at_true _ _ := rfl

end HomotopyOfNatIso

theorem joyal_of_equiv {C D : SmallCat} (F : CatFunctor C D) (h : IsEquivFunctor F) :
    IsJoyalEquiv (nerveMap F) := by
  obtain ⟨d⟩ := h
  exact ⟨{ inv := nerveMap d.inv
           unit := homotopyOfNatIso d.unit
           counit := homotopyOfNatIso d.counit }⟩

/-! D. a Joyal equivalence of nerves gives an equivalence -/

theorem ns_edge_of_eq {C : SmallCat} {n : Nat} {s t : NerveSimplex C n} (e : s = t)
    (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
    t.edge i j h = tH (congrArg (fun r => r.vert i) e) (congrArg (fun r => r.vert j) e)
      (s.edge i j h) := by
  subst e; exact (tH_self _ _ _).symm

theorem ns_ext {C : SmallCat} {n : Nat} (s t : NerveSimplex C n)
    (hv : ∀ i, s.vert i = t.vert i)
    (he : ∀ i j h, t.edge i j h = tH (hv i) (hv j) (s.edge i j h)) : s = t := by
  cases s with
  | mk sv se sid scomp =>
  cases t with
  | mk tv te tid tcomp =>
  have hvv : sv = tv := funext hv
  subst hvv
  have hee : se = te := by
    funext i j h; exact ((he i j h).trans (tH_self _ _ _)).symm
  subst hee; rfl

theorem js_ext {n : Nat} (s t : walkingIsoSSet.obj n) (hv : ∀ i, s.vert i = t.vert i) :
    s = t :=
  ns_ext (C := walkingIsoCat) s t hv (fun _ _ _ => rfl)

def cst {C : SmallCat} (c : C.Obj) (n : Nat) : NerveSimplex C n where
  vert _ := c
  edge _ _ _ := C.id c
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := C.id_comp _

def v2 {α : Type} (a b : α) (i : Fin 2) : α :=
  match i with
  | ⟨0, _⟩ => a
  | ⟨_ + 1, _⟩ => b

def e2 {C : SmallCat} {a b : C.Obj} (f : C.Hom a b) :
    ∀ i j : Fin 2, i.val ≤ j.val → C.Hom (v2 a b i) (v2 a b j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => C.id a
  | ⟨0, _⟩, ⟨_ + 1, _⟩, _ => f
  | ⟨_ + 1, _⟩, ⟨0, _⟩, h => (Nat.not_succ_le_zero _ h).elim
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _ => C.id b

def arr {C : SmallCat} {a b : C.Obj} (f : C.Hom a b) : NerveSimplex C 1 where
  vert := v2 a b
  edge := e2 f
  edge_id i := by
    rcases i with ⟨_ | i, hi⟩ <;> rfl
  edge_comp i j k hij hjk := by
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩ <;> rcases k with ⟨_ | k, hk⟩
    all_goals first
      | exact C.id_comp _
      | exact C.comp_id _
      | exact (Nat.not_succ_le_zero _ hij).elim
      | exact (Nat.not_succ_le_zero _ hjk).elim

def v3 {α : Type} (a b c : α) (i : Fin 3) : α :=
  match i with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨_ + 2, _⟩ => c

def e3 {C : SmallCat} {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) :
    ∀ i j : Fin 3, i.val ≤ j.val → C.Hom (v3 a b c i) (v3 a b c j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => C.id a
  | ⟨0, _⟩, ⟨1, _⟩, _ => f
  | ⟨0, _⟩, ⟨_ + 2, _⟩, _ => C.comp f g
  | ⟨1, _⟩, ⟨0, _⟩, h => (Nat.not_succ_le_zero _ h).elim
  | ⟨1, _⟩, ⟨1, _⟩, _ => C.id b
  | ⟨1, _⟩, ⟨_ + 2, _⟩, _ => g
  | ⟨_ + 2, _⟩, ⟨0, _⟩, h => (Nat.not_succ_le_zero _ h).elim
  | ⟨_ + 2, _⟩, ⟨1, _⟩, h => (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
  | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩, _ => C.id c

def tri {C : SmallCat} {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) : NerveSimplex C 2 where
  vert := v3 a b c
  edge := e3 f g
  edge_id i := by
    rcases i with ⟨_ | _ | i, hi⟩ <;> rfl
  edge_comp i j k hij hjk := by
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
      rcases k with ⟨_ | _ | k, hk⟩
    all_goals first
      | exact C.id_comp _
      | exact C.comp_id _
      | rfl
      | exact (Nat.not_succ_le_zero _ hij).elim
      | exact (Nat.not_succ_le_zero _ hjk).elim
      | exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hij)).elim
      | exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hjk)).elim

def jseg (b1 b2 : Bool) : walkingIsoSSet.obj 1 where
  vert := v2 b1 b2
  edge _ _ _ := ()
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := rfl

def jtri (b1 b2 b3 : Bool) : walkingIsoSSet.obj 2 where
  vert := v3 b1 b2 b3
  edge _ _ _ := ()
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := rfl

def vtx (n : Nat) (k : Fin (n + 1)) : SimplexHom 0 n where
  toFun _ := k
  mono _ := Nat.le_refl _

def seg {n : Nat} (i j : Fin (n + 1)) (h : i.val ≤ j.val) : SimplexHom 1 n where
  toFun := v2 i j
  mono {a b} hab := by
    rcases a with ⟨_ | a, ha⟩ <;> rcases b with ⟨_ | b, hb⟩
    · exact Nat.le_refl _
    · exact h
    · exact (Nat.not_succ_le_zero _ hab).elim
    · exact Nat.le_refl _

theorem nerve_vtx {C : SmallCat} {n : Nat} (s : NerveSimplex C n) (k : Fin (n + 1)) :
    (nerve C).map (vtx n k) s = cst (s.vert k) 0 := by
  refine ns_ext _ _ (fun _ => rfl) ?_
  intro i j h
  show C.id (s.vert k) = tH rfl rfl (s.edge k k _)
  rw [tH_self, s.edge_id]

theorem j_vtx {n : Nat} (t : walkingIsoSSet.obj n) (k : Fin (n + 1)) :
    walkingIsoSSet.map (vtx n k) t = walkingIsoEndpoint (t.vert k) 0 :=
  js_ext _ _ (fun _ => rfl)

theorem nerve_seg {C : SmallCat} {n : Nat} (s : NerveSimplex C n) (i j : Fin (n + 1))
    (h : i.val ≤ j.val) : (nerve C).map (seg i j h) s = arr (s.edge i j h) := by
  have hv : ∀ a : Fin 2, ((nerve C).map (seg i j h) s).vert a = (arr (s.edge i j h)).vert a := by
    intro a; rcases a with ⟨_ | a, ha⟩ <;> rfl
  refine ns_ext _ _ hv ?_
  intro a b hab
  rcases a with ⟨_ | a, ha⟩ <;> rcases b with ⟨_ | b, hb⟩
  · exact ((tH_self _ _ _).trans (s.edge_id i)).symm
  · exact (tH_self _ _ _).symm
  · exact (Nat.not_succ_le_zero _ hab).elim
  · exact ((tH_self _ _ _).trans (s.edge_id j)).symm

theorem j_seg {n : Nat} (t : walkingIsoSSet.obj n) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
    walkingIsoSSet.map (seg i j h) t = jseg (t.vert i) (t.vert j) := by
  refine js_ext _ _ ?_
  intro a; rcases a with ⟨_ | a, ha⟩ <;> rfl

theorem jseg_const (b : Bool) : jseg b b = walkingIsoEndpoint b 1 := by
  refine js_ext _ _ ?_
  intro a; rcases a with ⟨_ | a, ha⟩ <;> rfl

abbrev PH (C D : SmallCat) := SSetHom (sSetProd (nerve C) walkingIsoSSet) (nerve D)

def pr {C : SmallCat} {n : Nat} (s : NerveSimplex C n) (t : walkingIsoSSet.obj n) :
    (sSetProd (nerve C) walkingIsoSSet).obj n := (s, t)

section PHsec
variable {C D : SmallCat} (H : PH C D)

def objH (c : C.Obj) (b : Bool) : D.Obj :=
  (H.app 0 (pr (cst c 0) (walkingIsoEndpoint b 0))).vert 0

theorem vertH {n : Nat} (s : NerveSimplex C n) (t : walkingIsoSSet.obj n) (k : Fin (n + 1)) :
    (H.app n (pr s t)).vert k = objH H (s.vert k) (t.vert k) := by
  have h1 := H.naturality (vtx n k) (pr s t)
  have h2 : (sSetProd (nerve C) walkingIsoSSet).map (vtx n k) (pr s t) =
      pr (cst (s.vert k) 0) (walkingIsoEndpoint (t.vert k) 0) := by
    show ((nerve C).map (vtx n k) s, walkingIsoSSet.map (vtx n k) t) = _
    rw [nerve_vtx, j_vtx]; rfl
  rw [h2] at h1
  unfold objH; rw [h1]; rfl

def mapH {a b : C.Obj} (f : C.Hom a b) (b1 b2 : Bool) : D.Hom (objH H a b1) (objH H b b2) :=
  tH (vertH H (arr f) (jseg b1 b2) 0) (vertH H (arr f) (jseg b1 b2) 1)
    ((H.app 1 (pr (arr f) (jseg b1 b2))).edge 0 1 (by decide))

theorem edgeH {n : Nat} (s : NerveSimplex C n) (t : walkingIsoSSet.obj n) (i j : Fin (n + 1))
    (h : i.val ≤ j.val) :
    tH (vertH H s t i) (vertH H s t j) ((H.app n (pr s t)).edge i j h) =
      mapH H (s.edge i j h) (t.vert i) (t.vert j) := by
  have h1 := H.naturality (seg i j h) (pr s t)
  have h2 : (sSetProd (nerve C) walkingIsoSSet).map (seg i j h) (pr s t) =
      pr (arr (s.edge i j h)) (jseg (t.vert i) (t.vert j)) := by
    show ((nerve C).map (seg i j h) s, walkingIsoSSet.map (seg i j h) t) = _
    rw [nerve_seg, j_seg]; rfl
  rw [h2] at h1
  unfold mapH
  rw [ns_edge_of_eq h1.symm]
  exact (tH_tH _ _ _ _ _).symm

theorem mapH_id (a : C.Obj) (b : Bool) : mapH H (C.id a) b b = D.id (objH H a b) := by
  have k := edgeH H (cst a 0) (walkingIsoEndpoint b 0) 0 0 (Nat.le_refl _)
  have p := vertH H (cst a 0) (walkingIsoEndpoint b 0) 0
  have e0 := (H.app 0 (pr (cst a 0) (walkingIsoEndpoint b 0))).edge_id 0
  exact k.symm.trans ((tH_congr p p p p _ _ e0).trans (tH_id p p))

theorem mapH_comp {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) (b1 b2 b3 : Bool) :
    D.comp (mapH H f b1 b2) (mapH H g b2 b3) = mapH H (C.comp f g) b1 b3 := by
  have k1 := edgeH H (tri f g) (jtri b1 b2 b3) 0 1 (by decide)
  have k2 := edgeH H (tri f g) (jtri b1 b2 b3) 1 2 (by decide)
  have k3 := edgeH H (tri f g) (jtri b1 b2 b3) 0 2 (by decide)
  have e1 : mapH H f b1 b2 = _ := k1.symm
  have e2 : mapH H g b2 b3 = _ := k2.symm
  have e3 : mapH H (C.comp f g) b1 b3 = _ := k3.symm
  rw [e1, e2, e3]
  exact (tH_comp _ _ _ _ _ _).trans (tH_congr _ _ _ _ _ _ ((H.app 2 _).edge_comp 0 1 2 _ _))

theorem mapH_idid (c : C.Obj) (b1 b2 : Bool) :
    D.comp (mapH H (C.id c) b1 b2) (mapH H (C.id c) b2 b1) = D.id (objH H c b1) := by
  have h := mapH_comp H (C.id c) (C.id c) b1 b2 b1
  rw [C.id_comp, mapH_id] at h
  exact h

def fH (b : Bool) : CatFunctor C D where
  obj c := objH H c b
  map f := mapH H f b b
  map_id a := mapH_id H a b
  map_comp f g := (mapH_comp H f g b b b).symm

def natIsoH : NatIso (fH H false) (fH H true) where
  app c :=
    { hom := mapH H (C.id c) false true
      inv := mapH H (C.id c) true false
      hom_inv := mapH_idid H c false true
      inv_hom := mapH_idid H c true false }
  naturality f := by
    show D.comp (mapH H f false false) (mapH H (C.id _) false true) =
      D.comp (mapH H (C.id _) false true) (mapH H f true true)
    rw [mapH_comp, mapH_comp, C.comp_id, C.id_comp]

end PHsec

def natIsoOfAgree {C D : SmallCat} (H H' : PH C D) (b b' : Bool)
    (hag : ∀ (n : Nat) (s : NerveSimplex C n),
      H.app n (pr s (walkingIsoEndpoint b n)) = H'.app n (pr s (walkingIsoEndpoint b' n))) :
    NatIso (fH H b) (fH H' b') := by
  refine natIsoOfEq (fun c => congrArg (fun r => r.vert 0) (hag 0 (cst c 0))) ?_
  intro x y f
  have E : H.app 1 (pr (arr f) (jseg b b)) = H'.app 1 (pr (arr f) (jseg b' b')) := by
    rw [jseg_const, jseg_const]; exact hag 1 (arr f)
  show mapH H' f b' b' = tH _ _ (mapH H f b b)
  unfold mapH
  rw [ns_edge_of_eq E]
  exact (tH_tH _ _ _ _ _).trans (tH_tH _ _ _ _ _).symm

def proj1 (C : SmallCat) : SSetHom (sSetProd (nerve C) walkingIsoSSet) (nerve C) where
  app _ p := p.1
  naturality _ _ := rfl

def functorOf {C D : SmallCat} (φ : SSetHom (nerve C) (nerve D)) : CatFunctor C D :=
  fH (sSetComp (proj1 C) φ) false

def natIsoOfJH {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)} (H : JHomotopy φ ψ) :
    NatIso (functorOf φ) (functorOf ψ) :=
  natTrans'
    (natIsoOfAgree (sSetComp (proj1 C) φ) H.homotopy false false
      (fun n s => (H.at_false n s).symm))
    (natTrans' (natIsoH H.homotopy)
      (natIsoOfAgree H.homotopy (sSetComp (proj1 C) ψ) true false
        (fun n s => H.at_true n s)))

theorem equiv_of_joyal {C D : SmallCat} (F : CatFunctor C D) (h : IsJoyalEquiv (nerveMap F)) :
    IsEquivFunctor F := by
  obtain ⟨d⟩ := h
  let G := functorOf d.inv
  have n1 : NatIso (compFunctor F G) (functorOf (sSetComp (nerveMap F) d.inv)) := by
    refine natIsoOfEq (fun c => (vertH (sSetComp (proj1 D) d.inv)
      ((nerveMap F).app 0 (cst c 0)) (walkingIsoEndpoint false 0) 0).symm) ?_
    intro x y f
    have key := edgeH (sSetComp (proj1 D) d.inv) ((nerveMap F).app 1 (arr f)) (jseg false false)
      0 1 (by decide)
    refine Eq.trans ?_ (congrArg (tH _ _) key)
    show mapH (sSetComp (proj1 C) (sSetComp (nerveMap F) d.inv)) f false false = _
    unfold mapH
    exact (tH_tH _ _ _ _ _).symm
  have n2 : NatIso (functorOf (sSetId (nerve C))) (idFunctor C) := by
    refine natIsoOfEq (fun c => rfl) ?_
    intro x y f
    show f = tH rfl rfl (mapH (sSetComp (proj1 C) (sSetId (nerve C))) f false false)
    unfold mapH
    exact ((tH_tH _ _ _ _ _).trans (tH_self _ _ _)).symm
  have n3 : NatIso (compFunctor G F) (functorOf (sSetComp d.inv (nerveMap F))) := by
    refine natIsoOfEq (fun c => rfl) ?_
    intro x y f
    show mapH (sSetComp (proj1 D) (sSetComp d.inv (nerveMap F))) f false false =
      tH rfl rfl (F.map (mapH (sSetComp (proj1 D) d.inv) f false false))
    unfold mapH
    exact ((congrArg (tH rfl rfl) (map_tH F _ _ _)).trans (tH_tH _ _ _ _ _)).symm
  have n4 : NatIso (functorOf (sSetId (nerve D))) (idFunctor D) := by
    refine natIsoOfEq (fun c => rfl) ?_
    intro x y f
    show f = tH rfl rfl (mapH (sSetComp (proj1 D) (sSetId (nerve D))) f false false)
    unfold mapH
    exact ((tH_tH _ _ _ _ _).trans (tH_self _ _ _)).symm
  exact ⟨{ inv := G
           unit := natTrans' n1 (natTrans' (natIsoOfJH d.unit) n2)
           counit := natTrans' n3 (natTrans' (natIsoOfJH d.counit) n4) }⟩

theorem part1 (C D : SmallCat) (F : CatFunctor C D) :
    IsJoyalEquiv (nerveMap F) ↔ IsEquivFunctor F :=
  ⟨equiv_of_joyal F, joyal_of_equiv F⟩

/-! E. descent: fully faithful, strictification, gaunt, binary covers -/

section Desc
variable {S : MeetSite}

theorem descHom_ext {F : PresheafOfCat S} {u : S.OpenSet} {c : S.Cov u} {X Y : DescObj F c}
    (f g : DescHom X Y) (h : ∀ i, f.mor i = g.mor i) : f = g := by
  cases f with
  | mk fm fc =>
  cases g with
  | mk gm gc =>
  have hfg : fm = gm := funext h
  subst hfg; rfl

theorem swap_alg {E : SmallCat} {A A' B B' : E.Obj} (a : E.Hom A A') (a' : E.Hom A' A)
    (b : E.Hom B B') (b' : E.Hom B' B) (p : E.Hom A B) (q : E.Hom A' B')
    (h1 : E.comp a' a = E.id A') (h2 : E.comp b b' = E.id B) (h : E.comp a q = E.comp p b) :
    E.comp a' p = E.comp q b' := by
  calc E.comp a' p = E.comp a' (E.comp p (E.comp b b')) := by rw [h2, E.comp_id]
    _ = E.comp (E.comp a' a) (E.comp q b') := by
        rw [← E.comp_assoc p, ← h]; simp only [E.comp_assoc]
    _ = E.comp q b' := by rw [h1, E.id_comp]

theorem map_inv_hom {C D : SmallCat} (G : CatFunctor C D) {x y : C.Obj} (e : CatIso C x y) :
    D.comp (G.map e.inv) (G.map e.hom) = D.id _ := by
  rw [← G.map_comp, e.inv_hom, G.map_id]

theorem map_hom_inv {C D : SmallCat} (G : CatFunctor C D) {x y : C.Obj} (e : CatIso C x y) :
    D.comp (G.map e.hom) (G.map e.inv) = D.id _ := by
  rw [← G.map_comp, e.hom_inv, G.map_id]

def descIsoOfComp {F : PresheafOfCat S} {u : S.OpenSet} {c : S.Cov u} {X Y : DescObj F c}
    (f : DescHom X Y) (κ : ∀ i, CatIso (F.cat (S.covObj c i)) (X.obj i) (Y.obj i))
    (hk : ∀ i, (κ i).hom = f.mor i) : CatIso (DescCat F c) X Y where
  hom := f
  inv :=
    { mor := fun i => (κ i).inv
      compat := fun i j => by
        have h := f.compat i j
        dsimp only at h ⊢
        rw [← hk i, ← hk j] at h
        exact swap_alg _ _ _ _ _ _ (map_inv_hom _ (κ i)) (map_hom_inv _ (κ j)) h }
  hom_inv := descHom_ext _ _ (fun i => by
    show (F.cat _).comp (f.mor i) (κ i).inv = (F.cat _).id _
    rw [← hk]; exact (κ i).hom_inv)
  inv_hom := descHom_ext _ _ (fun i => by
    show (F.cat _).comp (κ i).inv (f.mor i) = (F.cat _).id _
    rw [← hk]; exact (κ i).inv_hom)

theorem totalMor_eq {C : SmallCat} {x1 y1 x2 y2 : C.Obj} {f : C.Hom x1 y1} {g : C.Hom x2 y2}
    (h : TotalMor.mk x1 y1 f = TotalMor.mk x2 y2 g) :
    x1 = x2 ∧ y1 = y2 ∧ ∀ (hx : x1 = x2) (hy : y1 = y2), g = tH hx hy f := by
  cases h; exact ⟨rfl, rfl, fun _ _ => (tH_self _ _ _).symm⟩

theorem mk_eq' {C : SmallCat} {x1 y1 x2 y2 : C.Obj} {f : C.Hom x1 y1} {g : C.Hom x2 y2}
    (hx : x1 = x2) (hy : y1 = y2) (hm : C.comp f (castHom hy) = C.comp (castHom hx) g) :
    TotalMor.mk x1 y1 f = TotalMor.mk x2 y2 g := by
  cases hx; cases hy
  rw [castHom_self, castHom_self, C.comp_id, C.id_comp] at hm
  rw [hm]

theorem desc_phi_hom (F : PresheafOfCat S) (u : S.OpenSet) (c : S.Cov u) (x : (F.cat u).Obj)
    (i j : S.covIdx c) :
    (((descComparison F u c).obj x).phi i j).hom =
      castHom ((F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm) := rfl

theorem descFF (F : SheafOfCat S) (u : S.OpenSet) (c : S.Cov u) :
    IsFullyFaithful (descComparison F.toPresheafOfCat u c) := by
  intro x y
  constructor
  · intro f g hfg
    have hm : ∀ i, (F.res (S.covLe c i)).map f = (F.res (S.covLe c i)).map g := fun i =>
      congrArg (fun k => DescHom.mor k i) hfg
    have h2 := F.morSheaf.glue_unique c ⟨x, y, f⟩ ⟨x, y, g⟩ (fun i => by
      show TotalMor.mk _ _ ((F.res (S.covLe c i)).map f) =
        TotalMor.mk _ _ ((F.res (S.covLe c i)).map g)
      rw [hm i])
    obtain ⟨_, _, h3⟩ := totalMor_eq h2
    rw [h3 rfl rfl, tH_self]
  · intro h
    let m : MatchingFamily (morPresheaf F.toPresheafOfCat) c :=
      { fam := fun i => ⟨_, _, h.mor i⟩
        compat := fun i j => mk_eq' _ _ (h.compat i j) }
    let M := F.morSheaf.glue c m
    have gr : ∀ i, TotalMor.mk ((F.res (S.covLe c i)).obj M.src) ((F.res (S.covLe c i)).obj M.tgt)
        ((F.res (S.covLe c i)).map M.mor) = TotalMor.mk _ _ (h.mor i) :=
      fun i => F.morSheaf.glue_res c m i
    have hs : M.src = x :=
      F.objSheaf.glue_unique c M.src x (fun i => (totalMor_eq (gr i)).1)
    have ht : M.tgt = y :=
      F.objSheaf.glue_unique c M.tgt y (fun i => (totalMor_eq (gr i)).2.1)
    refine ⟨tH hs ht M.mor, ?_⟩
    refine descHom_ext _ _ (fun i => ?_)
    show (F.res (S.covLe c i)).map (tH hs ht M.mor) = h.mor i
    rw [map_tH, (totalMor_eq (gr i)).2.2 (congrArg _ hs) (congrArg _ ht)]
    rfl

theorem cast_cast_comp {C : SmallCat} {a b d e : C.Obj} (e0 : a = d) (e1 : a = b) (e2 : b = d)
    (f : C.Hom d e) : C.comp (castHom e0) f = C.comp (castHom e1) (C.comp (castHom e2) f) := by
  cases e1; cases e2
  simp only [castHom_self, C.id_comp]

theorem es_of_strict_one (F : SheafOfCat S) {u : S.OpenSet} (c : S.Cov u)
    (X : DescObj F.toPresheafOfCat c)
    (y : ∀ i, (F.cat (S.covObj c i)).Obj)
    (hy : ∀ i j, (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (y i) =
      (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj (y j))
    (κ : ∀ i, CatIso (F.cat (S.covObj c i)) (y i) (X.obj i))
    (hc : ∀ i j, (F.cat (S.meet (S.covObj c i) (S.covObj c j))).comp
      ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map (κ i).hom) (X.phi i j).hom =
      (F.cat (S.meet (S.covObj c i) (S.covObj c j))).comp (castHom (hy i j))
      ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map (κ j).hom)) :
    ∃ x, Nonempty (CatIso (DescCat F.toPresheafOfCat c)
      ((descComparison F.toPresheafOfCat u c).obj x) X) := by
  obtain ⟨x, gr⟩ : ∃ x : (F.cat u).Obj, ∀ i, (F.res (S.covLe c i)).obj x = y i :=
    ⟨F.objSheaf.glue c ⟨y, hy⟩, fun i => F.objSheaf.glue_res c ⟨y, hy⟩ i⟩
  refine ⟨x, ⟨?_⟩⟩
  let f : DescHom ((descComparison F.toPresheafOfCat u c).obj x) X :=
    { mor := fun i => (F.cat _).comp (castHom (gr i)) (κ i).hom
      compat := fun i j => by
        dsimp only
        rw [CatFunctor.map_comp, CatFunctor.map_comp]
        erw [map_castHom, map_castHom]
        rw [desc_phi_hom,
          (F.cat _).comp_assoc, hc i j, ← (F.cat _).comp_assoc, cast_comp_cast]
        exact cast_cast_comp _ _ _ _ }
  exact descIsoOfComp f (fun i => isoTrans (isoOfEq (gr i)) (κ i)) (fun i => rfl)

theorem joyal_of_es (F : SheafOfCat S) (u : S.OpenSet) (c : S.Cov u)
    (h : ∀ X : DescObj F.toPresheafOfCat c, ∃ x, Nonempty (CatIso (DescCat F.toPresheafOfCat c)
      ((descComparison F.toPresheafOfCat u c).obj x) X)) :
    IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c)) :=
  joyal_of_equiv _ (equiv_of_ff_es _ (descFF F u c) h)

theorem part3 (F : SheafOfCat S) :
    SatisfiesHomotopyDescent F ↔ (∀ (u : S.OpenSet) (c : S.Cov u), HasStrictification F u c) := by
  constructor
  · intro hd u c
    obtain ⟨d⟩ := equiv_of_joyal _ (hd u c)
    exact ⟨{ strictFam := fun X =>
                ⟨fun i => (F.res (S.covLe c i)).obj (d.inv.obj X),
                 fun i j => (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm⟩
             splitIso := fun X i =>
                ⟨(d.counit.app X).hom.mor i, (d.counit.app X).inv.mor i,
                 congrArg (fun k => DescHom.mor k i) (d.counit.app X).hom_inv,
                 congrArg (fun k => DescHom.mor k i) (d.counit.app X).inv_hom⟩
             splitCompat := fun X i j => (d.counit.app X).hom.compat i j }⟩
  · intro hs u c
    obtain ⟨sd⟩ := hs u c
    exact joyal_of_es F u c
      (fun X => es_of_strict_one F c X (sd.strictFam X).fam (sd.strictFam X).compat
        (sd.splitIso X) (sd.splitCompat X))

theorem part4 (F : SheafOfCat S) (hg : ∀ u : S.OpenSet, IsGaunt (F.cat u)) :
    SatisfiesHomotopyDescent F := by
  intro u c
  refine joyal_of_es F u c (fun X => ?_)
  refine es_of_strict_one F c X X.obj (fun i j => (hg _ (X.phi i j)).fst)
    (fun i => isoRefl _ _) ?_
  intro i j
  obtain ⟨h, hh⟩ := hg _ (X.phi i j)
  dsimp only [isoRefl]
  rw [CatFunctor.map_id, CatFunctor.map_id, (F.cat _).id_comp, (F.cat _).comp_id]
  exact hh

/-! binary covers -/

theorem rcm (F : PresheafOfCat S) {u v w : S.OpenSet} (h1 : S.le v u) (h2 : S.le w v)
    (h3 : S.le w u) {x y : (F.cat u).Obj} (f : (F.cat u).Hom x y) :
    (F.res h3).map f = tH (F.res_comp_obj h1 h2 x) (F.res_comp_obj h1 h2 y)
      ((F.res h2).map ((F.res h1).map f)) :=
  tH_of_comp_cast _ _ _ _ (F.res_comp_map h1 h2 f)

theorem res_faithful (F : PresheafOfCat S) {w v : S.OpenSet} (e : w = v) (h : S.le w v)
    {x y : (F.cat v).Obj} (f g : (F.cat v).Hom x y)
    (hfg : (F.res h).map f = (F.res h).map g) : f = g := by
  subst e
  have k1 := tH_of_comp_cast _ _ _ _ (F.res_id_map w f)
  have k2 := tH_of_comp_cast _ _ _ _ (F.res_id_map w g)
  have hfg' : (F.res (S.le_refl w)).map f = (F.res (S.le_refl w)).map g := hfg
  rw [k1, k2, hfg']

theorem cc_tH {C : SmallCat} {A B B' C' D' : C.Obj} (e1 : A = B) (e2 : B = B')
    (g : C.Hom B' C') (e3 : C' = D') :
    C.comp (castHom e1) (C.comp (castHom e2) (C.comp g (castHom e3))) =
      tH (e1.trans e2).symm e3 g := by
  cases e1; cases e2; cases e3
  simp only [castHom_self, tH_self, C.id_comp, C.comp_id]

theorem tH_cast_comp {C : SmallCat} {x x' y X Y : C.Obj} (e : x = x') (hx : x = X)
    (hy : y = Y) (f : C.Hom x' y) :
    tH hx hy (C.comp (castHom e) f) = tH (e.symm.trans hx) hy f := by
  cases e; rw [castHom_self, C.id_comp]

theorem alg1 {E : SmallCat} {A B B1 C1 D1 : E.Obj} (q : E.Hom A B) (c1 : E.Hom B B1)
    (p : E.Hom B1 C1) (p' : E.Hom C1 B1) (c1' : E.Hom B1 B) (c2 : E.Hom C1 D1)
    (c2' : E.Hom D1 C1) (z : E.Hom A D1)
    (h : E.comp (E.comp q c1) (E.comp p c2) = z) (hp : E.comp p p' = E.id _)
    (hc1 : E.comp c1 c1' = E.id _) (hc2 : E.comp c2 c2' = E.id _) :
    q = E.comp z (E.comp c2' (E.comp p' c1')) := by
  rw [← h]; simp only [E.comp_assoc]
  rw [← E.comp_assoc c2 c2', hc2, E.id_comp, ← E.comp_assoc p p', hp, E.id_comp, hc1, E.comp_id]

theorem alg1c {E : SmallCat} {A B B1 C1 D1 : E.Obj} (q : E.Hom A B) (e1 : B = B1)
    (p : E.Hom B1 C1) (p' : E.Hom C1 B1) (e2 : C1 = D1) (z : E.Hom A D1)
    (h : E.comp (E.comp q (castHom e1)) (E.comp p (castHom e2)) = z)
    (hp : E.comp p p' = E.id _) :
    q = E.comp z (E.comp (castHom e2.symm) (E.comp p' (castHom e1.symm))) :=
  alg1 q _ p p' _ _ _ z h hp ((cast_comp_cast _ _).trans (castHom_self _))
    ((cast_comp_cast _ _).trans (castHom_self _))

theorem rcm_inv (F : PresheafOfCat S) {u v w : S.OpenSet} (h1 : S.le v u) (h2 : S.le w v)
    (h3 : S.le w u) {x y : (F.cat u).Obj} (f : (F.cat u).Hom x y) :
    (F.res h2).map ((F.res h1).map f) = tH (F.res_comp_obj h1 h2 x).symm
      (F.res_comp_obj h1 h2 y).symm ((F.res h3).map f) := by
  rw [rcm F h1 h2 h3 f, tH_tH, tH_self]

theorem phi_swap (F : PresheafOfCat S) {u : S.OpenSet} {c : S.Cov u} (X : DescObj F c)
    (a b : S.covIdx c) :
    (X.phi b a).hom =
      tH (F.res_comp_obj (S.meet_le_right (S.covObj c a) (S.covObj c b))
            (S.le_meet (S.meet_le_right (S.covObj c b) (S.covObj c a))
              (S.meet_le_left (S.covObj c b) (S.covObj c a))) (X.obj b))
        (F.res_comp_obj (S.meet_le_left (S.covObj c a) (S.covObj c b))
            (S.le_meet (S.meet_le_right (S.covObj c b) (S.covObj c a))
              (S.meet_le_left (S.covObj c b) (S.covObj c a))) (X.obj a))
        ((F.res (S.le_meet (S.meet_le_right (S.covObj c b) (S.covObj c a))
              (S.meet_le_left (S.covObj c b) (S.covObj c a)))).map (X.phi a b).inv) := by
  have hcoc := X.phi_cocycle b a b
  dsimp only [tripleOverlap] at hcoc
  rw [X.phi_diag, CatFunctor.map_id, SmallCat.comp_id] at hcoc
  have key := alg1c _ _ _ _ _ _ hcoc (map_hom_inv _ (X.phi a b))
  rw [cc_tH] at key
  apply res_faithful F (S.le_antisymm (S.meet_le_left _ _)
    (S.le_meet (S.le_refl _) (S.meet_le_left (S.covObj c b) (S.covObj c a))))
    (S.meet_le_left (S.meet (S.covObj c b) (S.covObj c a)) (S.covObj c b))
  rw [key, map_tH, rcm_inv F _ (S.meet_le_left (S.meet (S.covObj c b) (S.covObj c a)) (S.covObj c b))
    (S.le_trans (S.meet_le_left (S.meet (S.covObj c b) (S.covObj c a)) (S.covObj c b))
      (S.le_meet (S.meet_le_right (S.covObj c b) (S.covObj c a))
        (S.meet_le_left (S.covObj c b) (S.covObj c a))))]
  exact (tH_tH _ _ _ _ _).symm

theorem swapObj (F : PresheafOfCat S) {va vb : S.OpenSet} (x : (F.cat va).Obj)
    (y : (F.cat vb).Obj)
    (E : (F.res (S.meet_le_left va vb)).obj x = (F.res (S.meet_le_right va vb)).obj y) :
    (F.res (S.meet_le_left vb va)).obj y = (F.res (S.meet_le_right vb va)).obj x :=
  (F.res_comp_obj (S.meet_le_right va vb)
      (S.le_meet (S.meet_le_right vb va) (S.meet_le_left vb va)) y).symm.trans
    ((congrArg (F.res (S.le_meet (S.meet_le_right vb va) (S.meet_le_left vb va))).obj E.symm).trans
      (F.res_comp_obj (S.meet_le_left va vb)
        (S.le_meet (S.meet_le_right vb va) (S.meet_le_left vb va)) x))

theorem swapCompat (F : PresheafOfCat S) {u : S.OpenSet} {c : S.Cov u} (X : DescObj F c)
    (a b : S.covIdx c) (ya : (F.cat (S.covObj c a)).Obj) (yb : (F.cat (S.covObj c b)).Obj)
    (ka : (F.cat (S.covObj c a)).Hom ya (X.obj a)) (kb : (F.cat (S.covObj c b)).Hom yb (X.obj b))
    (E : (F.res (S.meet_le_left (S.covObj c a) (S.covObj c b))).obj ya =
      (F.res (S.meet_le_right (S.covObj c a) (S.covObj c b))).obj yb)
    (E' : (F.res (S.meet_le_left (S.covObj c b) (S.covObj c a))).obj yb =
      (F.res (S.meet_le_right (S.covObj c b) (S.covObj c a))).obj ya)
    (hE : (F.cat _).comp ((F.res (S.meet_le_left (S.covObj c a) (S.covObj c b))).map ka)
        (X.phi a b).hom =
      (F.cat _).comp (castHom E) ((F.res (S.meet_le_right (S.covObj c a) (S.covObj c b))).map kb)) :
    (F.cat _).comp ((F.res (S.meet_le_left (S.covObj c b) (S.covObj c a))).map kb)
        (X.phi b a).hom =
      (F.cat _).comp (castHom E') ((F.res (S.meet_le_right (S.covObj c b) (S.covObj c a))).map ka) := by
  have s := S.le_meet (S.meet_le_right (S.covObj c b) (S.covObj c a))
    (S.meet_le_left (S.covObj c b) (S.covObj c a))
  have hU : (F.cat _).comp ((F.res (S.meet_le_right (S.covObj c a) (S.covObj c b))).map kb)
      (X.phi a b).inv =
      (F.cat _).comp (castHom E.symm) ((F.res (S.meet_le_left (S.covObj c a) (S.covObj c b))).map ka) :=
    (swap_alg (castHom E) (castHom E.symm) (X.phi a b).hom (X.phi a b).inv _ _
      ((cast_comp_cast _ _).trans (castHom_self _)) (X.phi a b).hom_inv hE.symm).symm
  rw [phi_swap F X a b, rcm F (S.meet_le_right (S.covObj c a) (S.covObj c b)) s _ kb,
    rcm F (S.meet_le_left (S.covObj c a) (S.covObj c b)) s _ ka, tH_comp, cast_comp_tH,
    ← CatFunctor.map_comp, hU, CatFunctor.map_comp, map_castHom, tH_cast_comp]

theorem quad {ι : Type} {a b : ι} (hcov : ∀ i, i = a ∨ i = b) {P : ι → ι → Prop}
    (h1 : P a a) (h2 : P a b) (h3 : P b a) (h4 : P b b) : ∀ i j, P i j := by
  intro i j
  rcases hcov i with rfl | rfl <;> rcases hcov j with rfl | rfl <;> assumption

theorem bElim_ex {ι : Type} {a b : ι} (hab : a ≠ b) (hcov : ∀ i, i = a ∨ i = b)
    (P : ι → Type) (pa : P a) (pb : P b) : ∃ f : ∀ i, P i, f a = pa ∧ f b = pb := by
  classical
  refine ⟨fun i => if h : i = a then h ▸ pa else ((hcov i).resolve_left h) ▸ pb, ?_, ?_⟩
  · show (if h : a = a then h ▸ pa else _) = pa
    rw [dif_pos rfl]
  · show (if h : b = a then h ▸ pa else _) = pb
    rw [dif_neg (Ne.symm hab)]

theorem binary_es (F : SheafOfCat S) {u : S.OpenSet} (c : S.Cov u)
    (X : DescObj F.toPresheafOfCat c) (a b : S.covIdx c) (hab : a ≠ b)
    (hcov : ∀ i, i = a ∨ i = b)
    (ya : (F.cat (S.covObj c a)).Obj) (yb : (F.cat (S.covObj c b)).Obj)
    (κa : CatIso (F.cat (S.covObj c a)) ya (X.obj a))
    (κb : CatIso (F.cat (S.covObj c b)) yb (X.obj b))
    (E : (F.res (S.meet_le_left (S.covObj c a) (S.covObj c b))).obj ya =
      (F.res (S.meet_le_right (S.covObj c a) (S.covObj c b))).obj yb)
    (hE : (F.cat _).comp ((F.res (S.meet_le_left (S.covObj c a) (S.covObj c b))).map κa.hom)
        (X.phi a b).hom =
      (F.cat _).comp (castHom E)
        ((F.res (S.meet_le_right (S.covObj c a) (S.covObj c b))).map κb.hom)) :
    ∃ x, Nonempty (CatIso (DescCat F.toPresheafOfCat c)
      ((descComparison F.toPresheafOfCat u c).obj x) X) := by
  obtain ⟨y, ya', yb'⟩ := bElim_ex hab hcov (fun i => (F.cat (S.covObj c i)).Obj) ya yb
  obtain ⟨κ, κa', κb'⟩ := bElim_ex hab hcov
    (fun i => CatIso (F.cat (S.covObj c i)) (y i) (X.obj i))
    (isoTrans (isoOfEq ya') κa) (isoTrans (isoOfEq yb') κb)
  have Eab : (F.res (S.meet_le_left (S.covObj c a) (S.covObj c b))).obj (y a) =
      (F.res (S.meet_le_right (S.covObj c a) (S.covObj c b))).obj (y b) := by
    rw [ya', yb']; exact E
  have hy : ∀ i j, (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (y i) =
      (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj (y j) :=
    quad hcov rfl Eab (swapObj F.toPresheafOfCat (y a) (y b) Eab) rfl
  have hab' : (F.cat _).comp ((F.res (S.meet_le_left (S.covObj c a) (S.covObj c b))).map (κ a).hom)
        (X.phi a b).hom =
      (F.cat _).comp (castHom (hy a b))
        ((F.res (S.meet_le_right (S.covObj c a) (S.covObj c b))).map (κ b).hom) := by
    rw [κa', κb']
    show (F.cat _).comp ((F.res _).map ((F.cat _).comp (castHom ya') κa.hom)) (X.phi a b).hom =
      (F.cat _).comp (castHom _) ((F.res _).map ((F.cat _).comp (castHom yb') κb.hom))
    rw [CatFunctor.map_comp, CatFunctor.map_comp, map_castHom, map_castHom, (F.cat _).comp_assoc,
      hE, ← (F.cat _).comp_assoc, cast_comp_cast, ← (F.cat _).comp_assoc, cast_comp_cast]
  refine es_of_strict_one F c X y hy κ (quad hcov ?_ hab' ?_ ?_)
  · rw [X.phi_diag, (F.cat _).comp_id, castHom_self, (F.cat _).id_comp]
  · exact swapCompat F.toPresheafOfCat X a b (y a) (y b) (κ a).hom (κ b).hom
      (hy a b) (hy b a) hab'
  · rw [X.phi_diag, (F.cat _).comp_id, castHom_self, (F.cat _).id_comp]

theorem part5 (F : SheafOfCat S) (u v0 v1 : S.OpenSet) (c : S.Cov u)
    (hb : IsBinaryCover S c v0 v1)
    (hiso : IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∨
      IsIsoFibration (F.res (S.meet_le_right v0 v1))) :
    IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c)) := by
  obtain ⟨⟨toB, ofB, linv, rinv, hf, ht⟩⟩ := hb
  subst hf; subst ht
  have hab : ofB false ≠ ofB true := fun h => by
    have h2 := congrArg toB h
    rw [rinv, rinv] at h2
    exact Bool.noConfusion h2
  have hcov : ∀ i, i = ofB false ∨ i = ofB true := fun i => by
    have hi := linv i
    cases h : toB i
    · left; rw [← hi, h]
    · right; rw [← hi, h]
  refine joyal_of_es F u c (fun X => ?_)
  rcases hiso with hL | hR
  · obtain ⟨L⟩ : Nonempty (IsoFibrationData (F.res (S.meet_le_left (S.covObj c (ofB false))
      (S.covObj c (ofB true))))) := hL
    refine binary_es F c X _ _ hab hcov
      (L.liftObj _ _ (X.phi (ofB false) (ofB true))) (X.obj _)
      (isoSymm (L.liftIso _ _ (X.phi (ofB false) (ofB true)))) (isoRefl _ _)
      (L.liftObj_eq _ _ (X.phi (ofB false) (ofB true))) ?_
    show (F.cat _).comp ((F.res _).map (L.liftIso _ _ (X.phi _ _)).inv) (X.phi _ _).hom =
      (F.cat _).comp (castHom _) ((F.res _).map ((F.cat _).id _))
    rw [CatFunctor.map_id, (F.cat _).comp_id, ← L.liftIso_eq _ _ (X.phi _ _),
      ← (F.cat _).comp_assoc, map_inv_hom, (F.cat _).id_comp]
  · obtain ⟨R⟩ : Nonempty (IsoFibrationData (F.res (S.meet_le_right (S.covObj c (ofB false))
      (S.covObj c (ofB true))))) := hR
    have h := R.liftIso_eq _ _ (isoSymm (X.phi (ofB false) (ofB true)))
    refine binary_es F c X _ _ hab hcov
      (X.obj _) (R.liftObj _ _ (isoSymm (X.phi (ofB false) (ofB true))))
      (isoRefl _ _) (isoSymm (R.liftIso _ _ (isoSymm (X.phi (ofB false) (ofB true)))))
      (R.liftObj_eq _ _ (isoSymm (X.phi (ofB false) (ofB true)))).symm ?_
    show (F.cat _).comp ((F.res _).map ((F.cat _).id _)) (X.phi _ _).hom =
      (F.cat _).comp (castHom _) ((F.res _).map (R.liftIso _ _ _).inv)
    rw [CatFunctor.map_id, (F.cat _).id_comp]
    have k : (F.cat _).comp ((F.cat _).comp ((F.res _).map (R.liftIso _ _
        (isoSymm (X.phi (ofB false) (ofB true)))).hom)
          (castHom (R.liftObj_eq _ _ (isoSymm (X.phi (ofB false) (ofB true))))))
        ((F.cat _).comp (castHom (R.liftObj_eq _ _
          (isoSymm (X.phi (ofB false) (ofB true)))).symm)
          ((F.res _).map (R.liftIso _ _ (isoSymm (X.phi (ofB false) (ofB true)))).inv)) =
        (F.cat _).id _ := by
      rw [(F.cat _).comp_assoc, ← (F.cat _).comp_assoc (castHom _), cast_comp_cast,
        castHom_self, (F.cat _).id_comp, map_hom_inv]
    rw [h] at k
    calc (X.phi _ _).hom
        = (F.cat _).comp (X.phi _ _).hom ((F.cat _).comp (X.phi _ _).inv
            ((F.cat _).comp (castHom _) ((F.res _).map (R.liftIso _ _ _).inv))) := by
          rw [show (isoSymm (X.phi (ofB false) (ofB true))).hom =
            (X.phi (ofB false) (ofB true)).inv from rfl] at k
          rw [k, (F.cat _).comp_id]
      _ = _ := by rw [← (F.cat _).comp_assoc, (X.phi _ _).hom_inv, (F.cat _).id_comp]

end Desc

/-! F. the two sharpness examples -/

inductive Op where
  | top | v0 | v1 | w

def leB : Op → Op → Bool
  | Op.w, _ => true
  | _, Op.top => true
  | Op.v0, Op.v0 => true
  | Op.v1, Op.v1 => true
  | _, _ => false

def opMeet : Op → Op → Op
  | Op.top, x => x
  | x, Op.top => x
  | Op.v0, Op.v0 => Op.v0
  | Op.v1, Op.v1 => Op.v1
  | _, _ => Op.w

def opCov : Op → Type
  | Op.top => Unit
  | _ => Empty

def bobj : Bool → Op
  | false => Op.v0
  | true => Op.v1

def site : MeetSite where
  OpenSet := Op
  le u v := leB u v = true
  meet := opMeet
  le_refl u := by cases u <;> rfl
  le_trans {u v z} h1 h2 := by
    cases u <;> cases v <;> cases z <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  le_antisymm {u v} h1 h2 := by
    cases u <;> cases v <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  meet_le_left u v := by cases u <;> cases v <;> rfl
  meet_le_right u v := by cases u <;> cases v <;> rfl
  le_meet {z u v} h1 h2 := by
    cases z <;> cases u <;> cases v <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  Cov := opCov
  covIdx _ := Bool
  covObj _ i := bobj i
  covLe {u} c i := by
    cases u
    · cases i <;> rfl
    all_goals exact (c : Empty).elim

theorem leB_false {u v : Op} (h : leB u v = true) (hf : leB u v = false) : False := by
  rw [hf] at h; exact Bool.noConfusion h

def OT (β0 β1 : Bool) : Op → Type
  | Op.top => {_x : Unit // β0 = β1}
  | Op.v0 => Unit
  | Op.v1 => Unit
  | Op.w => Bool

def indisc (T : Type) : SmallCat where
  Obj := T
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def robj (β0 β1 : Bool) : (u v : Op) → leB v u = true → OT β0 β1 u → OT β0 β1 v
  | Op.top, Op.top, _, x => x
  | Op.top, Op.v0, _, _ => ()
  | Op.top, Op.v1, _, _ => ()
  | Op.top, Op.w, _, _ => β0
  | Op.v0, Op.v0, _, x => x
  | Op.v0, Op.w, _, _ => β0
  | Op.v1, Op.v1, _, x => x
  | Op.v1, Op.w, _, _ => β1
  | Op.w, Op.w, _, x => x
  | Op.v0, Op.top, h, _ => absurd h (by decide)
  | Op.v0, Op.v1, h, _ => absurd h (by decide)
  | Op.v1, Op.top, h, _ => absurd h (by decide)
  | Op.v1, Op.v0, h, _ => absurd h (by decide)
  | Op.w, Op.top, h, _ => absurd h (by decide)
  | Op.w, Op.v0, h, _ => absurd h (by decide)
  | Op.w, Op.v1, h, _ => absurd h (by decide)

def pcat (β0 β1 : Bool) : PresheafOfCat site where
  cat u := indisc (OT β0 β1 u)
  res {u v} h :=
    { obj := robj β0 β1 u v h
      map := fun _ => ()
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  res_id_obj u x := by cases u <;> rfl
  res_id_map _ := fun _ => rfl
  res_comp_obj {u v z} h1 h2 x := by
    cases u <;> cases v <;> cases z <;>
      first
        | rfl
        | exact (leB_false h1 rfl).elim
        | exact (leB_false h2 rfl).elim
        | exact (x : {_x : Unit // β0 = β1}).2.symm
  res_comp_map _ _ := fun _ => rfl

def objSh (β0 β1 : Bool) : SheafCond (objPresheaf (pcat β0 β1)) where
  glue {u} c m := by
    cases u
    · exact ⟨(), m.compat false true⟩
    all_goals exact (c : Empty).elim
  glue_res {u} c m i := by
    cases u
    · cases i <;> rfl
    all_goals exact (c : Empty).elim
  glue_unique {u} c x y _ := by
    cases u
    · exact Subtype.ext rfl
    all_goals exact (c : Empty).elim

theorem tm_unit (t : TotalMor (indisc Unit)) : t = ⟨(), (), ()⟩ := by
  cases t; rfl

theorem tm_sub (p : Prop) (x y : TotalMor (indisc {_x : Unit // p})) : x = y := by
  cases x with
  | mk s t m =>
  cases y with
  | mk s' t' m' =>
  cases s; cases t; cases s'; cases t'; rfl

def morSh (β0 β1 : Bool) : SheafCond (morPresheaf (pcat β0 β1)) where
  glue {u} c m := by
    cases u
    · have e : β0 = β1 := congrArg TotalMor.src (m.compat false true)
      exact ⟨⟨(), e⟩, ⟨(), e⟩, ()⟩
    all_goals exact (c : Empty).elim
  glue_res {u} c m i := by
    cases u
    · cases i
      · exact (tm_unit _).symm
      · exact (tm_unit _).symm
    all_goals exact (c : Empty).elim
  glue_unique {u} c x y _ := by
    cases u
    · exact tm_sub _ x y
    all_goals exact (c : Empty).elim

def shf (β0 β1 : Bool) : SheafOfCat site where
  toPresheafOfCat := pcat β0 β1
  objSheaf := objSh β0 β1
  morSheaf := morSh β0 β1

def trivDesc (β0 β1 : Bool) (c : site.Cov Op.top) : DescObj (pcat β0 β1) c where
  obj i := by cases i <;> exact ()
  phi _ _ := ⟨(), (), rfl, rfl⟩
  phi_diag _ := rfl
  phi_cocycle _ _ _ := rfl

theorem part6a : ∃ (S : MeetSite) (F : SheafOfCat S),
    (∀ u : S.OpenSet, IsGroupoid (F.cat u)) ∧ ¬ SatisfiesHomotopyDescent F := by
  refine ⟨site, shf false true, fun u x y f => ⟨(), rfl, rfl⟩, ?_⟩
  intro hd
  obtain ⟨d⟩ := hd Op.top ()
  have v := (d.inv.app 0 (cst (trivDesc false true ()) 0)).vert 0
  exact Bool.noConfusion (v : {_x : Unit // false = true}).2

theorem part6b : ∃ (S : MeetSite) (F : SheafOfCat S) (u v0 v1 : S.OpenSet) (c : S.Cov u),
      IsBinaryCover S c v0 v1 ∧
      SatisfiesHomotopyDescent F ∧
      ¬ IsGaunt (F.cat (S.meet v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_right v0 v1)) := by
  refine ⟨site, shf false false, Op.top, Op.v0, Op.v1, (), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨{ toBool := fun b => b
             ofBool := fun b => b
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl
             obj_false := rfl
             obj_true := rfl }⟩
  · intro u c
    cases u
    · refine joyal_of_es (shf false false) Op.top c (fun X => ?_)
      refine ⟨⟨(), rfl⟩, ⟨?_⟩⟩
      exact
        { hom := ⟨fun _ => (), fun _ _ => rfl⟩
          inv := ⟨fun _ => (), fun _ _ => rfl⟩
          hom_inv := descHom_ext _ _ (fun _ => rfl)
          inv_hom := descHom_ext _ _ (fun _ => rfl) }
    all_goals exact (c : Empty).elim
  · intro hg
    obtain ⟨h, _⟩ := @hg false true ⟨(), (), rfl, rfl⟩
    exact Bool.noConfusion h
  · intro hL
    obtain ⟨L⟩ : Nonempty (IsoFibrationData ((shf false false).res
      (site.meet_le_left Op.v0 Op.v1))) := hL
    have h := L.liftObj_eq () true ⟨(), (), rfl, rfl⟩
    exact Bool.noConfusion (h : false = true)
  · intro hL
    obtain ⟨L⟩ : Nonempty (IsoFibrationData ((shf false false).res
      (site.meet_le_right Op.v0 Op.v1))) := hL
    have h := L.liftObj_eq () true ⟨(), (), rfl, rfl⟩
    exact Bool.noConfusion (h : false = true)

end OMA.P_mo_173220

theorem OMA.solution : type_of% @OMA.S_mo_173220.main := by
  exact ⟨OMA.P_mo_173220.part1,
    fun _ F u c => OMA.P_mo_173220.descFF F u c,
    fun _ F => OMA.P_mo_173220.part3 F,
    fun _ F hg => OMA.P_mo_173220.part4 F hg,
    fun _ F u v0 v1 c hb hi => OMA.P_mo_173220.part5 F u v0 v1 c hb hi,
    OMA.P_mo_173220.part6a, OMA.P_mo_173220.part6b⟩
