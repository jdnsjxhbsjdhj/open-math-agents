import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Closure of Grothendieck topos models of synthetic domain theory under internal presheaves

Source: https://mathoverflow.net/questions/393246

Let `E` be a Grothendieck topos model of synthetic domain theory (an SDT-topos) and let `C` be an
internal category in `E`. This file formalizes the first question of MO 393246: is the internal
presheaf topos on `C` over `E` again an SDT-topos?

Following Rosolini, Phoa, Hyland, Fiore-Plotkin, Reus-Streicher, and Sterling-Harper, a
Grothendieck SDT-topos is a category equivalent to the category of set-valued sheaves on a small
Grothendieck site that carries a synthetic domain theory structure consisting of:
- a Rosolini dominance `truth : term ⟶ sig` uniquely classifying a composition-closed class of
  monomorphisms (so `sig` embeds into the subobject classifier);
- finite joins (empty and binary) of classified subobjects preserved by inclusion into the
  subobject lattice;
- Phoa's principle, asserting that boundary evaluation at `(bot, truth)` identifies the internal
  endomorphism object of `sig` with the implication-ordered pairs in `sig × sig`;
- a partial map classifier (lifting endofunctor) `lift` for the dominance, with an inductive
  initial `lift`-algebra `omegaAlg` (colimit of `0 ⟶ L 0 ⟶ L^2 0 ⟶ ...`), a final `lift`-coalgebra
  `omegaBar`, and internal orthogonality of both `sig` and `lift.obj sig` (so `sig` is a complete
  predomain) with respect to the canonical comparison morphism `iota : omegaAlg.a ⟶ omegaBar.V`.
-/

namespace OMA.S_mo_393246

open CategoryTheory CategoryTheory.Limits

universe u v

/-- A category `E` is a Grothendieck `u`-topos if it is equivalent to the category of `Type u`
sheaves on some small site `(S, J)`. -/
def IsGrothendieckTopos (E : Type v) [Category.{u} E] : Prop :=
  ∃ (S : Type u) (_ : SmallCategory S) (J : GrothendieckTopology S),
    Nonempty (E ≌ Sheaf J (Type u))

/-- An internal category `C` in a category `E`, with objects `obj`, morphisms `mor`, source and
target morphisms `src, tgt`, identity `idMor`, a pullback `compObj` of `tgt` against `src`
representing composable pairs `(g, f)` with `tgt g = src f`, and an associative unital composition
morphism `comp`. -/
structure InternalCategory (E : Type v) [Category.{u} E] where
  obj : E
  mor : E
  src : mor ⟶ obj
  tgt : mor ⟶ obj
  idMor : obj ⟶ mor
  id_src : idMor ≫ src = 𝟙 obj
  id_tgt : idMor ≫ tgt = 𝟙 obj
  compObj : E
  fst : compObj ⟶ mor
  snd : compObj ⟶ mor
  isPullback : IsPullback fst snd tgt src
  comp : compObj ⟶ mor
  comp_src : comp ≫ src = fst ≫ src
  comp_tgt : comp ≫ tgt = snd ≫ tgt
  id_comp :
    ∀ {W : E} (f : W ⟶ mor) (l : W ⟶ compObj),
      l ≫ fst = f ≫ src ≫ idMor → l ≫ snd = f → l ≫ comp = f
  comp_id :
    ∀ {W : E} (f : W ⟶ mor) (r : W ⟶ compObj),
      r ≫ fst = f → r ≫ snd = f ≫ tgt ≫ idMor → r ≫ comp = f
  assoc :
    ∀ {W : E} (h g f : W ⟶ mor) (hg gf hg_f h_gf : W ⟶ compObj),
      hg ≫ fst = h → hg ≫ snd = g →
      gf ≫ fst = g → gf ≫ snd = f →
      hg_f ≫ fst = hg ≫ comp → hg_f ≫ snd = f →
      h_gf ≫ fst = h → h_gf ≫ snd = gf ≫ comp →
      hg_f ≫ comp = h_gf ≫ comp

/-- An internal presheaf (contravariant internal diagram) on an internal category `C` in `E`. -/
structure InternalPresheaf {E : Type v} [Category.{u} E] (C : InternalCategory E) where
  carrier : E
  proj : carrier ⟶ C.obj
  actObj : E
  actMor : actObj ⟶ C.mor
  actVal : actObj ⟶ carrier
  isPullback : IsPullback actMor actVal C.tgt proj
  act : actObj ⟶ carrier
  act_proj : act ≫ proj = actMor ≫ C.src
  id_act :
    ∀ {W : E} (x : W ⟶ carrier) (a : W ⟶ actObj),
      a ≫ actMor = x ≫ proj ≫ C.idMor → a ≫ actVal = x → a ≫ act = x
  comp_act :
    ∀ {W : E} (g f : W ⟶ C.mor) (x : W ⟶ carrier) (gf : W ⟶ C.compObj)
      (fx g_fx gf_x : W ⟶ actObj),
      gf ≫ C.fst = g → gf ≫ C.snd = f →
      fx ≫ actMor = f → fx ≫ actVal = x →
      g_fx ≫ actMor = g → g_fx ≫ actVal = fx ≫ act →
      gf_x ≫ actMor = gf ≫ C.comp → gf_x ≫ actVal = x →
      gf_x ≫ act = g_fx ≫ act

/-- A morphism of internal presheaves on `C` in `E`. -/
structure InternalPresheaf.Hom {E : Type v} [Category.{u} E] {C : InternalCategory E}
    (P Q : InternalPresheaf C) where
  hom : P.carrier ⟶ Q.carrier
  hom_proj : hom ≫ Q.proj = P.proj
  hom_act :
    ∀ (qx : P.actObj ⟶ Q.actObj),
      qx ≫ Q.actMor = P.actMor → qx ≫ Q.actVal = P.actVal ≫ hom →
      P.act ≫ hom = qx ≫ Q.act

/-- The category of internal presheaves on an internal category `C` in `E`. -/
instance InternalPresheaf.instCategory {E : Type v} [Category.{u} E] (C : InternalCategory E) :
    Category.{u} (InternalPresheaf C) where
  Hom := InternalPresheaf.Hom
  id P :=
    { hom := 𝟙 P.carrier
      hom_proj := Category.id_comp P.proj
      hom_act := fun _ hqm hqv =>
        (Category.comp_id P.act).trans
          ((Category.id_comp P.act).symm.trans
            (congrArg (· ≫ P.act)
              (P.isPullback.hom_ext ((Category.id_comp P.actMor).trans hqm.symm)
                ((Category.id_comp P.actVal).trans
                  ((Category.comp_id P.actVal).symm.trans hqv.symm))))) }
  comp {P Q R} α β :=
    { hom := α.hom ≫ β.hom
      hom_proj :=
        (Category.assoc α.hom β.hom R.proj).trans
          ((congrArg (α.hom ≫ ·) β.hom_proj).trans α.hom_proj)
      hom_act := fun rx hrm hrv =>
        let hq : P.actMor ≫ C.tgt = (P.actVal ≫ α.hom) ≫ Q.proj :=
          P.isPullback.w.trans
            ((congrArg (P.actVal ≫ ·) α.hom_proj.symm).trans
              (Category.assoc P.actVal α.hom Q.proj).symm)
        let qx : P.actObj ⟶ Q.actObj := Q.isPullback.lift P.actMor (P.actVal ≫ α.hom) hq
        let hqm : qx ≫ Q.actMor = P.actMor := Q.isPullback.lift_fst P.actMor (P.actVal ≫ α.hom) hq
        let hqv : qx ≫ Q.actVal = P.actVal ≫ α.hom :=
          Q.isPullback.lift_snd P.actMor (P.actVal ≫ α.hom) hq
        let hr : Q.actMor ≫ C.tgt = (Q.actVal ≫ β.hom) ≫ R.proj :=
          Q.isPullback.w.trans
            ((congrArg (Q.actVal ≫ ·) β.hom_proj.symm).trans
              (Category.assoc Q.actVal β.hom R.proj).symm)
        let rq : Q.actObj ⟶ R.actObj := R.isPullback.lift Q.actMor (Q.actVal ≫ β.hom) hr
        let hrm' : rq ≫ R.actMor = Q.actMor :=
          R.isPullback.lift_fst Q.actMor (Q.actVal ≫ β.hom) hr
        let hrv' : rq ≫ R.actVal = Q.actVal ≫ β.hom :=
          R.isPullback.lift_snd Q.actMor (Q.actVal ≫ β.hom) hr
        let hqr : qx ≫ rq = rx :=
          R.isPullback.hom_ext
            ((Category.assoc qx rq R.actMor).trans ((congrArg (qx ≫ ·) hrm').trans
              (hqm.trans hrm.symm)))
            ((Category.assoc qx rq R.actVal).trans ((congrArg (qx ≫ ·) hrv').trans
              ((Category.assoc qx Q.actVal β.hom).symm.trans
                ((congrArg (· ≫ β.hom) hqv).trans
                  ((Category.assoc P.actVal α.hom β.hom).trans hrv.symm)))))
        (Category.assoc P.act α.hom β.hom).symm.trans
          ((congrArg (· ≫ β.hom) (α.hom_act qx hqm hqv)).trans
            ((Category.assoc qx Q.act β.hom).trans
              ((congrArg (qx ≫ ·) (β.hom_act rq hrm' hrv')).trans
                ((Category.assoc qx rq R.act).symm.trans (congrArg (· ≫ R.act) hqr))))) }
  id_comp α :=
    match α with
    | ⟨h, hp, ha⟩ =>
      (fun (e : 𝟙 _ ≫ h = h) =>
        Eq.ndrec (motive := fun k => ∀ hp' ha', InternalPresheaf.Hom.mk k hp' ha' = ⟨h, hp, ha⟩)
          (fun _ _ => rfl) e.symm _ _) (Category.id_comp h)
  comp_id α :=
    match α with
    | ⟨h, hp, ha⟩ =>
      (fun (e : h ≫ 𝟙 _ = h) =>
        Eq.ndrec (motive := fun k => ∀ hp' ha', InternalPresheaf.Hom.mk k hp' ha' = ⟨h, hp, ha⟩)
          (fun _ _ => rfl) e.symm _ _) (Category.comp_id h)
  assoc α β γ :=
    (fun (e : (α.hom ≫ β.hom) ≫ γ.hom = α.hom ≫ β.hom ≫ γ.hom) =>
      Eq.ndrec (motive := fun k =>
        ∀ hp₁ ha₁ hp₂ ha₂,
          InternalPresheaf.Hom.mk k hp₂ ha₂ =
            InternalPresheaf.Hom.mk (α.hom ≫ β.hom ≫ γ.hom) hp₁ ha₁)
        (fun _ _ _ _ => rfl) e.symm _ _ _ _) (Category.assoc α.hom β.hom γ.hom)

/-- A morphism `m : U ⟶ X` is classified by `truth : term ⟶ sig` if it arises as a pullback of
`truth` along some characteristic morphism `chi : X ⟶ sig`. -/
def IsClassifiedBy {E : Type v} [Category.{u} E] {term sig : E} (truth : term ⟶ sig)
    {U X : E} (m : U ⟶ X) : Prop :=
  ∃ (chi : X ⟶ sig) (u : U ⟶ term), IsPullback m u chi truth

/-- A Rosolini dominance on `E`: a monomorphism `truth : term ⟶ sig` out of a terminal object that
classifies a composition-closed class of monomorphisms with unique characteristic morphisms. -/
structure Dominance (E : Type v) [Category.{u} E] where
  term : E
  isTerminal : IsTerminal term
  sig : E
  truth : term ⟶ sig
  mono_truth : Mono truth
  char_unique :
    ∀ {U X : E} {m : U ⟶ X} {u₁ u₂ : U ⟶ term} {chi₁ chi₂ : X ⟶ sig},
      IsPullback m u₁ chi₁ truth → IsPullback m u₂ chi₂ truth → chi₁ = chi₂
  comp_classified :
    ∀ {W V X : E} (g : W ⟶ V) (f : V ⟶ X),
      IsClassifiedBy truth g → IsClassifiedBy truth f → IsClassifiedBy truth (g ≫ f)

/-- A dominance `D` has finite joins preserved by `sig ⊆ Omega` if initial subobjects and binary
joins in the subobject lattice of classified subobjects are again classified by `D.truth`. -/
def Dominance.HasFiniteJoins {E : Type v} [Category.{u} E] (D : Dominance E) : Prop :=
  (∀ (init : E) (hI : IsInitial init) (X : E), IsClassifiedBy D.truth (hI.to X)) ∧
  (∀ {X U₁ U₂ J : E} (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X) (j : J ⟶ X)
    [Mono m₁] [Mono m₂] [Mono j],
    IsClassifiedBy D.truth m₁ → IsClassifiedBy D.truth m₂ →
    IsLeast {S : Subobject X | Subobject.mk m₁ ≤ S ∧ Subobject.mk m₂ ≤ S} (Subobject.mk j) →
    IsClassifiedBy D.truth j)

/-- The internal implication order `p ≤ q` between generalized elements `p, q : W ⟶ D.sig`,
meaning that any subobject classified by `p` factors through any subobject classified by `q`. -/
def Dominance.ImpLe {E : Type v} [Category.{u} E] (D : Dominance E)
    {W : E} (p q : W ⟶ D.sig) : Prop :=
  ∀ {U V : E} (m : U ⟶ W) (u : U ⟶ D.term) (n : V ⟶ W) (vt : V ⟶ D.term),
    IsPullback m u p D.truth → IsPullback n vt q D.truth →
    ∃ i : U ⟶ V, i ≫ n = m

/-- Phoa's principle for a dominance `D`: boundary evaluation at `(bot, truth)` identifies the
internal endomorphism space of `D.sig` with the implication-ordered pairs `(p, q)` of `D.sig`. -/
def Dominance.SatisfiesPhoaPrinciple {E : Type v} [Category.{u} E] (D : Dominance E) : Prop :=
  ∃ (init : E) (hI : IsInitial init) (bot : D.term ⟶ D.sig) (u₀ : init ⟶ D.term),
    IsPullback (hI.to D.term) u₀ bot D.truth ∧
    ∀ {W WS : E} (fst : WS ⟶ W) (snd : WS ⟶ D.sig) (i₀ i₁ : W ⟶ WS),
      IsLimit (BinaryFan.mk fst snd) →
      i₀ ≫ fst = 𝟙 W → i₀ ≫ snd = D.isTerminal.from W ≫ bot →
      i₁ ≫ fst = 𝟙 W → i₁ ≫ snd = D.isTerminal.from W ≫ D.truth →
      (∀ g : WS ⟶ D.sig, D.ImpLe (i₀ ≫ g) (i₁ ≫ g)) ∧
      (∀ p q : W ⟶ D.sig, D.ImpLe p q →
        ∃! g : WS ⟶ D.sig, i₀ ≫ g = p ∧ i₁ ≫ g = q)

/-- A partial map classifier (lifting endofunctor) `(lift, eta)` for a dominance `D`. -/
structure PartialMapClassifier {E : Type v} [Category.{u} E] (D : Dominance E) where
  lift : E ⥤ E
  eta : 𝟭 E ⟶ lift
  eta_classified : ∀ X : E, IsClassifiedBy D.truth (eta.app X)
  eta_cartesian :
    ∀ {X Y : E} (f : X ⟶ Y), IsPullback (eta.app X) f (lift.map f) (eta.app Y)
  classify_partial :
    ∀ {X Y U : E} (m : U ⟶ Y) (h : U ⟶ X),
      IsClassifiedBy D.truth m →
      ∃! k : Y ⟶ lift.obj X, IsPullback m h k (eta.app X)

/-- Iterated application `L^n(init)` of an endofunctor `L` to an initial object `init`. -/
def iterLiftObj {E : Type v} [Category.{u} E] (L : E ⥤ E) (init : E) : ℕ → E
  | 0 => init
  | n + 1 => L.obj (iterLiftObj L init n)

/-- Connecting morphisms `L^n(init) ⟶ L^(n+1)(init)` of the initial-algebra chain of `L`. -/
def iterLiftStep {E : Type v} [Category.{u} E] (L : E ⥤ E) {init : E} (hI : IsInitial init) :
    ∀ n : ℕ, iterLiftObj L init n ⟶ iterLiftObj L init (n + 1)
  | 0 => hI.to (L.obj init)
  | n + 1 => L.map (iterLiftStep L hI n)

/-- Canonical cocone legs `L^n(init) ⟶ A.a` into any `L`-algebra `A`. -/
def iterLiftIncl {E : Type v} [Category.{u} E] (L : E ⥤ E) {init : E} (hI : IsInitial init)
    (A : Endofunctor.Algebra L) : ∀ n : ℕ, iterLiftObj L init n ⟶ A.a
  | 0 => hI.to A.a
  | n + 1 => L.map (iterLiftIncl L hI A n) ≫ A.str

/-- Inductiveness of an `L`-algebra `A`: `A.a` equipped with `iterLiftIncl` is the sequential
colimit of `init ⟶ L init ⟶ L^2 init ⟶ ...`. -/
def IsInductiveChain {E : Type v} [Category.{u} E] (L : E ⥤ E) {init : E} (hI : IsInitial init)
    (A : Endofunctor.Algebra L) : Prop :=
  ∀ {X : E} (f : ∀ n : ℕ, iterLiftObj L init n ⟶ X),
    (∀ n : ℕ, iterLiftStep L hI n ≫ f (n + 1) = f n) →
    ∃! u : A.a ⟶ X, ∀ n : ℕ, iterLiftIncl L hI A n ≫ u = f n

/-- Internal orthogonality (completeness) of an object `A` with respect to a morphism `f : X ⟶ Y`:
in every context `Z`, every morphism `Z × X ⟶ A` extends uniquely along `id_Z × f` to `Z × Y ⟶ A`
(equivalently, the internal precomposition morphism `A^Y ⟶ A^X` is an isomorphism). -/
def IsInternallyComplete {E : Type v} [Category.{u} E] {X Y : E} (f : X ⟶ Y) (A : E) : Prop :=
  ∀ {Z ZX ZY : E} (pX : ZX ⟶ Z) (qX : ZX ⟶ X) (pY : ZY ⟶ Z) (qY : ZY ⟶ Y) (zf : ZX ⟶ ZY),
    IsLimit (BinaryFan.mk pX qX) →
    IsLimit (BinaryFan.mk pY qY) →
    zf ≫ pY = pX →
    zf ≫ qY = qX ≫ f →
    ∀ g : ZX ⟶ A, ∃! gHat : ZY ⟶ A, zf ≫ gHat = g

/-- A synthetic domain theory structure on a category `E`: a Rosolini dominance `dom` with finite
joins satisfying Phoa's principle, a partial map classifier `pmc`, an inductive initial
`pmc.lift`-algebra `omegaAlg`, a final `pmc.lift`-coalgebra `omegaBar`, and internal completeness
of both `dom.sig` and `pmc.lift.obj dom.sig` (so `dom.sig` is a complete predomain) along the
canonical comparison morphism `iota : omegaAlg.a ⟶ omegaBar.V`. -/
structure SDTStructure (E : Type v) [Category.{u} E] where
  dom : Dominance E
  hasFiniteJoins : dom.HasFiniteJoins
  phoa : dom.SatisfiesPhoaPrinciple
  pmc : PartialMapClassifier dom
  init : E
  isInitial : IsInitial init
  omegaAlg : Endofunctor.Algebra pmc.lift
  omegaAlg_isInitial : IsInitial omegaAlg
  omegaAlg_inductive : IsInductiveChain pmc.lift isInitial omegaAlg
  omegaBar : Endofunctor.Coalgebra pmc.lift
  omegaBar_isTerminal : IsTerminal omegaBar
  iota : omegaAlg.a ⟶ omegaBar.V
  iota_comm : omegaAlg.str ≫ iota ≫ omegaBar.str = pmc.lift.map iota
  sig_complete : IsInternallyComplete iota dom.sig
  sig_predomain : IsInternallyComplete iota (pmc.lift.obj dom.sig)

/-- A category `E` is a Grothendieck SDT-topos if it is a Grothendieck `u`-topos admitting an
`SDTStructure`. -/
def IsSDTTopos (E : Type v) [Category.{u} E] : Prop :=
  IsGrothendieckTopos.{u} E ∧ Nonempty (SDTStructure E)

/-- For every Grothendieck SDT-topos `E` and every internal category `C` in `E`, the internal
presheaf category `InternalPresheaf C` is again a Grothendieck SDT-topos. -/
theorem main :
    ∀ (E : Type v) [Category.{u} E],
      IsSDTTopos.{u} E →
      ∀ (C : InternalCategory E),
        IsSDTTopos.{u} (InternalPresheaf C) := by
  sorry

end OMA.S_mo_393246
