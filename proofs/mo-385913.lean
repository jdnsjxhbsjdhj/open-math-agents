import OMAStatements.S_mo_385913
import Mathlib

open CategoryTheory Opposite OMA.S_mo_385913

namespace Aux385913

section general
variable {C : Type 1} [Category.{0} C] {K : GrothendieckTopology C} {G : Cᵒᵖ ⥤ CommGrpCat.{1}}

theorem isoExt {P Q : Torsor K G} {T : C} {x y : IsoOver P Q T} (h : x.app = y.app) : x = y := by
  obtain ⟨_, _, _, _⟩ := x
  obtain ⟨_, _, _, _⟩ := y
  obtain rfl := h
  rfl

theorem glue {F : Cᵒᵖ ⥤ Type 1} (hF : Presieve.IsSheaf K F) {U : C} (R : Sieve U) (hR : R ∈ K U)
    (s : ∀ (V : C) (f : V ⟶ U), R f → F.obj (op V))
    (hs : ∀ (V W : C) (f : V ⟶ U) (hf : R f) (h : W ⟶ V), F.map h.op (s V f hf) = s W (h ≫ f) (R.downward_closed hf h)) :
    ∃ x : F.obj (op U), ∀ V f hf, F.map f.op x = s V f hf := by
  let x : Presieve.FamilyOfElements F R.arrows := fun V f hf => s V f hf
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W f g hf
    exact (hs V W f hf g).symm
  obtain ⟨y, hy, -⟩ := hF R hR x hx
  exact ⟨y, fun V f hf => hy f hf⟩

theorem sep {F : Cᵒᵖ ⥤ Type 1} (hF : Presieve.IsSheaf K F) {U : C} (R : Sieve U) (hR : R ∈ K U)
    {x y : F.obj (op U)} (h : ∀ (V : C) (f : V ⟶ U), R f → F.map f.op x = F.map f.op y) : x = y :=
  (hF.isSeparated R hR).ext fun V f hf => h V f hf

theorem mc {F : Cᵒᵖ ⥤ Type 1} {U V W : C} (f : V ⟶ U) (h : W ⟶ V) (x : F.obj (op U)) :
    F.map (h ≫ f).op x = F.map h.op (F.map f.op x) := by
  rw [op_comp, F.map_comp]; rfl
theorem mi {F : Cᵒᵖ ⥤ Type 1} {U : C} (x : F.obj (op U)) : F.map (𝟙 U).op x = x := by
  rw [op_id, F.map_id]; rfl
theorem gc {U V W : C} (f : V ⟶ U) (h : W ⟶ V) (x : G.obj (op U)) :
    G.map (h ≫ f).op x = G.map h.op (G.map f.op x) := by
  rw [op_comp, G.map_comp]; rfl
theorem gi {U : C} (x : G.obj (op U)) : G.map (𝟙 U).op x = x := by
  rw [op_id, G.map_id]; rfl

theorem act_inj (P : Torsor K G) {U : C} {g h : G.obj (op U)} {p : P.sec.obj (op U)} (e : P.act g p = P.act h p) :
    g = h := (P.simplyTransitive p (P.act h p)).unique e rfl

/-- natural equivariant maps of torsors are bijective -/
theorem equiv_bij (P Q : Torsor K G) {T : C} (φ : ∀ U : C, (U ⟶ T) → P.sec.obj (op U) → Q.sec.obj (op U))
    (hm : ∀ (U V : C) (h : V ⟶ U) (f : U ⟶ T) (p : P.sec.obj (op U)),
      Q.sec.map h.op (φ U f p) = φ V (h ≫ f) (P.sec.map h.op p))
    (ha : ∀ (U : C) (f : U ⟶ T) (g : G.obj (op U)) (p : P.sec.obj (op U)), φ U f (P.act g p) = Q.act g (φ U f p))
    (U : C) (f : U ⟶ T) : Function.Bijective (φ U f) := by
  have inj : ∀ (U : C) (f : U ⟶ T), Function.Injective (φ U f) := by
    intro U f p q e
    obtain ⟨g, hg, -⟩ := P.simplyTransitive p q
    rw [← hg, ha] at e
    have : g = 1 := by
      apply act_inj Q (p := φ U f p)
      rw [← e, Q.one_act]
    rw [← hg, this, P.one_act]
  refine ⟨inj U f, fun q => ?_⟩
  obtain ⟨R, hR, hne⟩ := P.locallyNonempty U
  have ex : ∀ (V : C) (h : V ⟶ U), R h → ∃ p : P.sec.obj (op V), φ V (h ≫ f) p = Q.sec.map h.op q := by
    intro V h hh
    obtain ⟨p⟩ := hne h hh
    obtain ⟨g, hg, -⟩ := Q.simplyTransitive (φ V (h ≫ f) p) (Q.sec.map h.op q)
    exact ⟨P.act g p, by rw [ha, hg]⟩
  choose s hs using ex
  obtain ⟨p, hp⟩ := glue P.isSheaf R hR s (by
    intro V W h hh k
    apply inj W ((k ≫ h) ≫ f)
    rw [hs, mc, ← hs V h hh, hm]
    simp only [Category.assoc])
  refine ⟨p, sep Q.isSheaf R hR fun V h hh => ?_⟩
  rw [hm, hp V h hh, hs]

def mkIso (P Q : Torsor K G) {T : C} (φ : ∀ U : C, (U ⟶ T) → P.sec.obj (op U) → Q.sec.obj (op U))
    (hm : ∀ (U V : C) (h : V ⟶ U) (f : U ⟶ T) (p : P.sec.obj (op U)),
      Q.sec.map h.op (φ U f p) = φ V (h ≫ f) (P.sec.map h.op p))
    (ha : ∀ (U : C) (f : U ⟶ T) (g : G.obj (op U)) (p : P.sec.obj (op U)), φ U f (P.act g p) = Q.act g (φ U f p)) :
    IsoOver P Q T := ⟨φ, equiv_bij P Q φ hm ha, hm, ha⟩

/-- the action on Isom -/
def iact (P Q : Torsor K G) {T : C} (g : G.obj (op T)) (φ : IsoOver P Q T) : IsoOver P Q T :=
  mkIso P Q (fun U f p => Q.act (G.map f.op g) (φ.app U f p))
    (fun U V h f p => by rw [Q.map_act, φ.map_app, gc])
    (fun U f a p => by rw [φ.app_act, ← Q.mul_act, ← Q.mul_act, mul_comm])

theorem isom_map_app (P Q : Torsor K G) {T T' : C} (t : T' ⟶ T) (φ : IsoOver P Q T) (U : C) (f : U ⟶ T')
    (p : P.sec.obj (op U)) : (show IsoOver P Q T' from (isom P Q).map t.op φ).app U f p = φ.app U (f ≫ t) p := rfl

theorem app_congr (P Q : Torsor K G) {T : C} (φ : IsoOver P Q T) {U : C} {f f' : U ⟶ T} (h : f = f') 
    (p : P.sec.obj (op U)) : φ.app U f p = φ.app U f' p := by rw [h]

theorem isom_sheaf (P Q : Torsor K G) : Presieve.IsSheaf K (isom P Q) := by
  intro T R hR x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  have key : ∀ (V W : C) (f : V ⟶ T) (hf : R f) (h : W ⟶ V) (U : C) (k : U ⟶ W) (p : P.sec.obj (op U)),
      (show IsoOver P Q W from x (h ≫ f) (R.downward_closed hf h)).app U k p =
      (show IsoOver P Q V from x f hf).app U (k ≫ h) p := by
    intro V W f hf h U k p
    have := hx f h hf
    rw [this]
    rfl
  have xc : ∀ (V : C) (f f' : V ⟶ T) (_ : f = f') (hf : R f) (hf' : R f') (U : C) (k : U ⟶ V) (p : P.sec.obj (op U)),
      (show IsoOver P Q V from x f hf).app U k p = (show IsoOver P Q V from x f' hf').app U k p := by
    intro V f f' e hf hf' U k p
    subst e
    rfl
  have ex : ∀ (U : C) (f : U ⟶ T) (p : P.sec.obj (op U)), ∃ q : Q.sec.obj (op U), ∀ (V : C) (h : V ⟶ U) (hh : R (h ≫ f)),
      Q.sec.map h.op q = (show IsoOver P Q V from x (h ≫ f) hh).app V (𝟙 V) (P.sec.map h.op p) := by
    intro U f p
    refine glue Q.isSheaf (R.pullback f) (K.pullback_stable f hR)
      (fun V h hh => (show IsoOver P Q V from x (h ≫ f) hh).app V (𝟙 V) (P.sec.map h.op p)) ?_
    intro V W h hh k
    rw [IsoOver.map_app, mc]
    have := key V W (h ≫ f) hh k W (𝟙 W) (P.sec.map k.op (P.sec.map h.op p))
    refine (app_congr P Q _ ((Category.comp_id k).trans (Category.id_comp k).symm) _).trans (this.symm.trans ?_)
    exact xc _ _ _ (Category.assoc _ _ _).symm _ _ _ _ _
  choose φ hφ using ex
  let Φ : IsoOver P Q T := mkIso P Q φ
    (by
      intro U V h f p
      apply sep Q.isSheaf (R.pullback (h ≫ f)) (K.pullback_stable _ hR)
      intro W k hk
      have hk' : R ((k ≫ h) ≫ f) := by simpa using hk
      rw [hφ V (h ≫ f) _ W k hk, ← mc, hφ U f p W (k ≫ h) hk', mc]
      exact xc _ _ _ (Category.assoc _ _ _) _ _ _ _ _)
    (by
      intro U f g p
      apply sep Q.isSheaf (R.pullback f) (K.pullback_stable _ hR)
      intro W k hk
      rw [hφ U f _ W k hk, Q.map_act, hφ U f p W k hk, P.map_act, IsoOver.app_act])
  refine ⟨Φ, ?_, ?_⟩
  · intro V f hf
    apply isoExt
    funext U k p
    change φ U (k ≫ f) p = _
    have h1 := hφ U (k ≫ f) p U (𝟙 U) (by simpa using R.downward_closed hf k)
    rw [mi, mi] at h1
    rw [h1]
    have h2 := key V U f hf k U (𝟙 U) p
    rw [Category.id_comp] at h2
    exact (xc _ _ _ (Category.id_comp _) _ _ _ _ _).trans h2
  · intro Ψ hΨ
    apply isoExt
    funext U f p
    change (show IsoOver P Q T from Ψ).app U f p = φ U f p
    apply sep Q.isSheaf (R.pullback f) (K.pullback_stable _ hR)
    intro W k hk
    rw [hφ U f p W k hk, ← hΨ _ hk, IsoOver.map_app]
    exact (app_congr P Q Ψ (Category.id_comp _) _).symm

def isomTorsor (hG : Presieve.IsSheaf K (G ⋙ forget CommGrpCat.{1})) (P Q : Torsor K G) : Torsor K G where
  sec := isom P Q
  isSheaf := isom_sheaf P Q
  act {T} g φ := iact P Q g φ
  one_act {T} φ := by
    apply isoExt
    funext U f p
    change Q.act (G.map f.op 1) (IsoOver.app φ U f p) = IsoOver.app φ U f p
    rw [map_one, Q.one_act]
  mul_act {T} g h φ := by
    apply isoExt
    funext U f p
    change Q.act (G.map f.op (g * h)) (IsoOver.app φ U f p) = Q.act (G.map f.op g) (Q.act (G.map f.op h) (IsoOver.app φ U f p))
    rw [map_mul, Q.mul_act]
  map_act {T T'} t g φ := by
    apply isoExt
    funext U f p
    change Q.act (G.map (f ≫ t).op g) (IsoOver.app φ U (f ≫ t) p) = Q.act (G.map f.op (G.map t.op g)) (IsoOver.app φ U (f ≫ t) p)
    rw [gc]
  simplyTransitive {T} φ ψ := by
    change IsoOver P Q T at φ ψ
    obtain ⟨R, hR, hne⟩ := P.locallyNonempty T
    have one : ∀ (U : C) (f : U ⟶ T) (g : G.obj (op U)) (p : P.sec.obj (op U)), Q.act g (φ.app U f p) = ψ.app U f p →
        ∀ p', Q.act g (φ.app U f p') = ψ.app U f p' := by
      intro U f g p h p'
      obtain ⟨a, rfl, -⟩ := P.simplyTransitive p p'
      rw [φ.app_act, ψ.app_act, ← h, ← Q.mul_act, ← Q.mul_act, mul_comm]
    have ex : ∀ (V : C) (f : V ⟶ T), R f → ∃ g : (G ⋙ forget CommGrpCat.{1}).obj (op V), ∀ p, Q.act (show G.obj (op V) from g) (φ.app V f p) = ψ.app V f p := by
      intro V f hf
      obtain ⟨p⟩ := hne f hf
      obtain ⟨g, hg, -⟩ := Q.simplyTransitive (φ.app V f p) (ψ.app V f p)
      exact ⟨g, one V f g p hg⟩
    choose s hs using ex
    obtain ⟨g, hg⟩ := glue hG R hR s (by
      intro V W f hf h
      obtain ⟨p⟩ := hne f hf
      have e1 := congrArg (Q.sec.map h.op) (hs V f hf p)
      rw [Q.map_act, φ.map_app, ψ.map_app] at e1
      have e2 := hs W (h ≫ f) (R.downward_closed hf h) (P.sec.map h.op p)
      exact act_inj Q (e1.trans e2.symm))
    change G.obj (op T) at g
    refine ⟨g, ?_, ?_⟩
    · apply isoExt
      funext U f p
      change Q.act (G.map f.op g) (φ.app U f p) = ψ.app U f p
      apply sep Q.isSheaf (R.pullback f) (K.pullback_stable _ hR)
      intro W k hk
      rw [Q.map_act, φ.map_app, ψ.map_app, ← gc, ← hs W (k ≫ f) hk]
      congr 1
      exact hg W (k ≫ f) hk
    · intro g' hg'
      refine sep (F := G ⋙ forget CommGrpCat.{1}) hG R hR (fun V f hf => ?_)
      obtain ⟨p⟩ := hne f hf
      have h1 : Q.act (G.map f.op g') (φ.app V f p) = ψ.app V f p :=
        congrArg (fun χ : IsoOver P Q T => χ.app V f p) hg'
      refine Eq.trans ?_ (hg V f hf).symm
      exact act_inj Q (h1.trans (hs V f hf p).symm)
  locallyNonempty T := by
    obtain ⟨R, hR, hne⟩ := P.locallyNonempty T
    obtain ⟨R', hR', hne'⟩ := Q.locallyNonempty T
    refine ⟨R ⊓ R', K.intersection_covering hR hR', fun V f hf => ?_⟩
    obtain ⟨p0⟩ := hne f hf.1
    obtain ⟨q0⟩ := hne' f hf.2
    have ex : ∀ (U : C) (k : U ⟶ V) (p : P.sec.obj (op U)), ∃ g : G.obj (op U), P.act g (P.sec.map k.op p0) = p :=
      fun U k p => (P.simplyTransitive _ p).exists
    choose c hc using ex
    refine ⟨mkIso P Q (fun U k p => Q.act (c U k p) (Q.sec.map k.op q0)) ?_ ?_⟩
    · intro U W h k p
      rw [Q.map_act, ← mc]
      congr 1
      apply act_inj P (p := P.sec.map (h ≫ k).op p0)
      rw [hc, mc, ← P.map_act, hc]
    · intro U k g p
      rw [← Q.mul_act]
      congr 1
      apply act_inj P (p := P.sec.map k.op p0)
      rw [hc, P.mul_act, hc]

/-- the trivial torsor -/
def triv (hG : Presieve.IsSheaf K (G ⋙ forget CommGrpCat.{1})) : Torsor K G where
  sec := G ⋙ forget CommGrpCat.{1}
  isSheaf := hG
  act {U} g h := (show G.obj (op U) from g * h)
  one_act {U} p := one_mul (show G.obj (op U) from p)
  mul_act {U} g h p := mul_assoc g h (show G.obj (op U) from p)
  map_act {U V} f g p := map_mul (G.map f.op).hom g (show G.obj (op U) from p)
  simplyTransitive {U} p q := by
    change ∃! g : G.obj (op U), g * (show G.obj (op U) from p) = (show G.obj (op U) from q)
    exact ⟨(show G.obj (op U) from q) * (show G.obj (op U) from p)⁻¹, by simp, fun g h => by rw [← h]; simp⟩
  locallyNonempty U := ⟨⊤, K.top_mem U, fun V _ _ => ⟨(1 : G.obj (op V))⟩⟩

theorem rep_congr {F F' : Cᵒᵖ ⥤ Type 1} (e : ∀ T : C, F.obj (op T) → F'.obj (op T)) (he : ∀ T, Function.Bijective (e T))
    (hn : ∀ (T T' : C) (t : T' ⟶ T) (x : F.obj (op T)), F'.map t.op (e T x) = e T' (F.map t.op x)) :
    Representable F ↔ Representable F' := by
  constructor
  · rintro ⟨X, x, hx⟩
    refine ⟨X, e X x, fun T y => ?_⟩
    obtain ⟨y, rfl⟩ := (he T).2 y
    obtain ⟨f, hf, hu⟩ := hx T y
    refine ⟨f, ?_, fun f' hf' => hu f' ((he T).1 ?_)⟩
    · change F'.map f.op (e X x) = e T y
      rw [hn, hf]
    · change F'.map f'.op (e X x) = e T y at hf'
      rw [← hn, hf']
  · rintro ⟨X, x, hx⟩
    obtain ⟨x, rfl⟩ := (he X).2 x
    refine ⟨X, x, fun T y => ?_⟩
    obtain ⟨f, hf, hu⟩ := hx T (e T y)
    refine ⟨f, (he T).1 (by rw [← hn, hf]), fun f' hf' => hu f' ?_⟩
    change F'.map f'.op (e X x) = e T y
    rw [hn, hf']

theorem rep_triv (hG : Presieve.IsSheaf K (G ⋙ forget CommGrpCat.{1})) (P : Torsor K G) :
    Representable P.sec ↔ Representable (isom (triv hG) P) := by
  let e : ∀ T : C, P.sec.obj (op T) → IsoOver (triv hG) P T := fun T p =>
    mkIso (triv hG) P (fun U f g => P.act (show G.obj (op U) from g) (P.sec.map f.op p))
      (fun U V h f g => by rw [P.map_act, ← mc]; rfl)
      (fun U f g h => P.mul_act g (show G.obj (op U) from h) _)
  refine rep_congr (F' := isom (triv hG) P) e (fun T => ⟨?_, ?_⟩) ?_
  · intro p q h
    have h1 := congrArg (fun χ : IsoOver (triv hG) P T => χ.app T (𝟙 T) (1 : G.obj (op T))) h
    change P.act 1 (P.sec.map (𝟙 T).op p) = P.act 1 (P.sec.map (𝟙 T).op q) at h1
    rwa [P.one_act, P.one_act, mi, mi] at h1
  · intro φ
    change IsoOver (triv hG) P T at φ
    refine ⟨φ.app T (𝟙 T) (1 : G.obj (op T)), isoExt ?_⟩
    funext U f g
    change P.act (show G.obj (op U) from g) (P.sec.map f.op (φ.app T (𝟙 T) (1 : G.obj (op T)))) = φ.app U f g
    refine (congrArg (P.act (show G.obj (op U) from g)) (φ.map_app T U f (𝟙 T) (1 : G.obj (op T)))).trans ?_
    refine (φ.app_act U _ _ _).symm.trans ((app_congr _ _ φ (Category.comp_id f) _).trans ?_)
    refine congrArg (φ.app U f) ?_
    change (show G.obj (op U) from g) * (G.map f.op 1) = g
    rw [map_one, mul_one]
  · intro T T' t p
    apply isoExt
    funext U f g
    change P.act (show G.obj (op U) from g) (P.sec.map (f ≫ t).op p) = P.act (show G.obj (op U) from g) (P.sec.map f.op (P.sec.map t.op p))
    rw [mc]

end general

theorem restrict_sheaf (J : GrothendieckTopology AlgebraicGeometry.Scheme.{0})
    (G : AlgebraicGeometry.Scheme.{0}ᵒᵖ ⥤ CommGrpCat.{1}) (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat.{1}))
    (S : AlgebraicGeometry.Scheme.{0}) : Presieve.IsSheaf (J.over S) (restrict G S ⋙ forget CommGrpCat.{1}) := by
  rw [← isSheaf_iff_isSheaf_of_type] at hG ⊢
  exact ((J.overPullback (Type 1) S).obj ⟨_, hG⟩).2

end Aux385913

open Aux385913 in
theorem OMA.solution : type_of% @OMA.S_mo_385913.main := by
  intro J G hG
  refine ⟨fun S => ⟨triv (restrict_sheaf J G hG S), rfl, fun P => rep_triv _ P⟩, ?_, ?_⟩
  · intro h S P
    exact (rep_triv (restrict_sheaf J G hG S) P).2 (h S _ P)
  · intro h S P Q
    exact h S (isomTorsor (restrict_sheaf J G hG S) P Q)
