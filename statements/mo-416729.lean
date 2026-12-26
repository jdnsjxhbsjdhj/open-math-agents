import Mathlib

/-!
# Condensed Cohomology and Sheaves over a Condensed Set: Slice Site $\mathrm{El}(X)$, Compactly Generated Embedding, Gleason Projectivity, and Čech $H^1$-Vanishing

Source: https://mathoverflow.net/questions/416729
- Question: "Appropriate notion of derived category over condensed set"
  Given a compactly generated topological space $S$ (not necessarily compact) and its associated
  condensed set $\underline{S}$, what is the appropriate site for sheaves of abelian groups over
  $\underline{S}$ so that condensed cohomology $H^i_{\mathrm{cond}}(\underline{S}; A)$ agrees
  with $\mathrm{Ext}^i_{\mathrm{CondAb}}(\mathbb{Z}[\underline{S}], A)$?

Conventions & Scope:
This file formalizes four core theorems of Clausen–Scholze condensed mathematics answering `mo-416729`:
1. **Slice Site $\mathrm{El}(X)$ and the Free-Condensed-Abelian Adjunction**:
   For any condensed presheaf $X$ on $\mathrm{CHaus}$ and any abelian presheaf $A$ on $\mathrm{CHaus}$,
   defining the category of elements $\mathrm{El}(X) = \mathrm{CHaus}/X$ and the pullback $p^* A$
   of $A$ to $\mathrm{El}(X)$:
   - Global sections of $p^* A$ on $\mathrm{El}(X)$ are canonically isomorphic to condensed maps
     $X \to A$ and to abelian morphisms $\mathbb{Z}[X] \to A$:
     $$\Gamma(\mathrm{El}(X), p^* A) \;\simeq\; \mathrm{Hom}_{\mathrm{PSh}}(X, A) \;\simeq\; \mathrm{Hom}_{\mathrm{PShAb}}(\mathbb{Z}[X], A),$$
     with the latter an isomorphism of abelian groups (giving the $H^0$-adjunction underlying
     $H^i_{\mathrm{cond}}(X; A) = \mathrm{Ext}^i_{\mathrm{CondAb}}(\mathbb{Z}[X], A)$).
   - Moreover, pulling back $p^* : \mathrm{PShAb}(\mathrm{CHaus}) \to \mathrm{PShAb}(\mathrm{El}(X))$
     is exact on every short exact sequence of abelian presheaves.
2. **Condensed Sheaf Condition & Fully Faithful Embedding of Compactly Generated Spaces (Clausen–Scholze Prop. 1.7)**:
   - For every topological space $S$, the functor $\underline{S}(T) = C(T, S)$ satisfies the
     condensed sheaf condition for every finite jointly surjective cover $\{f_k : T_k \to T\}_{k \in \mathrm{Fin}\,n}$
     in $\mathrm{CHaus}$: compatible continuous maps $g_k : T_k \to S$ glue uniquely to a continuous
     map $g : T \to S$.
   - For any compactly generated topological space $S_1$ and any topological space $S_2$,
     the condensed functor $S \mapsto \underline{S}$ induces a bijection
     $C(S_1, S_2) \simeq \mathrm{Hom}_{\mathrm{PSh}}(\underline{S_1}, \underline{S_2})$.
3. **Stone–Čech Projective Covers in $\mathrm{CHaus}$ (Gleason Projectivity)**:
   - Every compact Hausdorff space $T$ admits a continuous surjection
     $\varepsilon_T : \mathrm{Ultrafilter}\,T \twoheadrightarrow T$ from a compact Hausdorff space.
   - For every type $\alpha$, $\mathrm{Ultrafilter}\,\alpha$ is projective in $\mathrm{CHaus}$:
     every continuous map $f : \mathrm{Ultrafilter}\,\alpha \to L$ lifts continuously through every
     continuous surjection $q : K \twoheadrightarrow L$ between compact Hausdorff spaces.
   - Consequently, every finite jointly surjective cover $\{f_k : T_k \to \mathrm{Ultrafilter}\,\alpha\}_{k \in \mathrm{Fin}\,n}$
     admits a continuous section $s : \mathrm{Ultrafilter}\,\alpha \to \Sigma_k T_k$.
4. **Vanishing of Čech $H^1$ on Stone–Čech Projectives**:
   For every abelian presheaf $A$ on $\mathrm{CHaus}$, every type $\alpha$, and every finite
   jointly surjective cover $\{f_k : T_k \to \mathrm{Ultrafilter}\,\alpha\}_{k \in \mathrm{Fin}\,n}$
   with total space $K = \Sigma_k T_k$, every Čech $1$-cocycle $\theta \in A(K \times_E K)$
   is a Čech $1$-coboundary ($\exists \eta \in A(K),\; \theta = \pi_2^* \eta - \pi_1^* \eta$).
-/

namespace OMA.S_mo_416729

/-- An object of the category $\mathrm{CHaus}$ of compact Hausdorff spaces. -/
structure CompHausObj where
  carrier : Type
  top : TopologicalSpace carrier
  compact : @CompactSpace carrier top
  t2 : @T2Space carrier top

instance (T : CompHausObj) : TopologicalSpace T.carrier := T.top
instance (T : CompHausObj) : CompactSpace T.carrier := T.compact
instance (T : CompHausObj) : T2Space T.carrier := T.t2

/-- A presheaf of sets on $\mathrm{CHaus}$. -/
structure CHPresheaf where
  obj : CompHausObj → Type
  map : ∀ {S T : CompHausObj}, C(S.carrier, T.carrier) → obj T → obj S
  map_id : ∀ (T : CompHausObj) (x : obj T), map (ContinuousMap.id T.carrier) x = x
  map_comp : ∀ {R S T : CompHausObj} (g : C(S.carrier, T.carrier)) (f : C(R.carrier, S.carrier))
    (x : obj T), map (g.comp f) x = map f (map g x)

/-- A natural transformation between presheaves on $\mathrm{CHaus}$. -/
structure CHNat (X Y : CHPresheaf) where
  app : ∀ (T : CompHausObj), X.obj T → Y.obj T
  naturality : ∀ {S T : CompHausObj} (f : C(S.carrier, T.carrier)) (x : X.obj T),
    app S (X.map f x) = Y.map f (app T x)

/-- A presheaf of abelian groups on $\mathrm{CHaus}$. -/
structure CHAbPresheaf where
  obj : CompHausObj → Type
  addCommGroup : ∀ T, AddCommGroup (obj T)
  map : ∀ {S T : CompHausObj}, C(S.carrier, T.carrier) →
    @AddMonoidHom (obj T) (obj S) (addCommGroup T).toAddZeroClass.toAddZero (addCommGroup S).toAddZeroClass.toAddZero
  map_id : ∀ (T : CompHausObj) (x : obj T), map (ContinuousMap.id T.carrier) x = x
  map_comp : ∀ {R S T : CompHausObj} (g : C(S.carrier, T.carrier)) (f : C(R.carrier, S.carrier))
    (x : obj T), map (g.comp f) x = map f (map g x)

instance (A : CHAbPresheaf) (T : CompHausObj) : AddCommGroup (A.obj T) := A.addCommGroup T

/-- Underlying presheaf of sets of a `CHAbPresheaf`. -/
def forgetAb (A : CHAbPresheaf) : CHPresheaf where
  obj := A.obj
  map f x := A.map f x
  map_id := A.map_id
  map_comp := A.map_comp

/-- A morphism of abelian presheaves on $\mathrm{CHaus}$. -/
structure CHAbNat (A B : CHAbPresheaf) where
  app : ∀ (T : CompHausObj), A.obj T →+ B.obj T
  naturality : ∀ {S T : CompHausObj} (f : C(S.carrier, T.carrier)) (x : A.obj T),
    app S (A.map f x) = B.map f (app T x)

instance (A B : CHAbPresheaf) : AddCommGroup (CHAbNat A B) where
  zero :=
    { app := fun _ => 0
      naturality := fun _ _ => by simp }
  add φ ψ :=
    { app := fun T => φ.app T + ψ.app T
      naturality := fun f x => by
        simp only [AddMonoidHom.add_apply, φ.naturality, ψ.naturality, map_add] }
  neg φ :=
    { app := fun T => -φ.app T
      naturality := fun f x => by
        simp only [AddMonoidHom.neg_apply, φ.naturality, map_neg] }
  sub φ ψ :=
    { app := fun T => φ.app T - ψ.app T
      naturality := fun f x => by
        simp only [AddMonoidHom.sub_apply, φ.naturality, ψ.naturality, map_sub] }
  nsmul n φ :=
    { app := fun T => n • φ.app T
      naturality := fun f x => by
        simp only [AddMonoidHom.smul_apply, φ.naturality, map_nsmul] }
  zsmul n φ :=
    { app := fun T => n • φ.app T
      naturality := fun f x => by
        simp only [AddMonoidHom.smul_apply, φ.naturality, map_zsmul] }
  add_assoc a b c := by
    cases a; cases b; cases c; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact add_assoc _ _ _
  zero_add a := by
    cases a; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact zero_add _
  add_zero a := by
    cases a; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact add_zero _
  add_comm a b := by
    cases a; cases b; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact add_comm _ _
  neg_add_cancel a := by
    cases a; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact neg_add_cancel _
  sub_eq_add_neg a b := by
    cases a; cases b; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact sub_eq_add_neg _ _
  nsmul_zero a := by
    cases a; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact zero_nsmul _
  nsmul_succ n a := by
    cases a; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact succ_nsmul _ _
  zsmul_zero' a := by
    cases a; change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T; exact zero_zsmul _
  zsmul_succ' n a := by
    cases a with
    | mk app nat =>
      change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T
      apply AddMonoidHom.ext; intro x
      change ((n.succ : ℕ) : ℤ) • app T x = ((n : ℕ) : ℤ) • app T x + app T x
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    cases a with
    | mk app nat =>
      change CHAbNat.mk _ _ = CHAbNat.mk _ _; congr 1; funext T
      apply AddMonoidHom.ext; intro x
      change Int.negSucc n • app T x = -(((n.succ : ℕ) : ℤ) • app T x)
      rw [negSucc_zsmul, natCast_zsmul]

/-- The free abelian presheaf $\mathbb{Z}[X]$ on a presheaf $X$ on $\mathrm{CHaus}$. -/
noncomputable def FreeAbPresheaf (X : CHPresheaf) : CHAbPresheaf where
  obj T := X.obj T →₀ ℤ
  addCommGroup _ := inferInstance
  map f := Finsupp.mapDomain.addMonoidHom (X.map f)
  map_id T x := by
    change Finsupp.mapDomain (X.map (ContinuousMap.id T.carrier)) x = x
    have hid : X.map (ContinuousMap.id T.carrier) = id := funext (X.map_id T)
    rw [hid, Finsupp.mapDomain_id]
  map_comp g f x := by
    change Finsupp.mapDomain (X.map (g.comp f)) x =
      Finsupp.mapDomain (X.map f) (Finsupp.mapDomain (X.map g) x)
    have hcomp : X.map (g.comp f) = X.map f ∘ X.map g := funext (X.map_comp g f)
    rw [hcomp, Finsupp.mapDomain_comp]

/-- Objects of the category of elements $\mathrm{El}(X) = \mathrm{CHaus}/X$. -/
structure ElObj (X : CHPresheaf) where
  base : CompHausObj
  sec : X.obj base

/-- Morphisms in $\mathrm{El}(X)$. -/
structure ElHom {X : CHPresheaf} (a b : ElObj X) where
  map : C(a.base.carrier, b.base.carrier)
  comm : X.map map b.sec = a.sec

/-- An abelian presheaf on the slice site $\mathrm{El}(X)$. -/
structure ElAbPresheaf (X : CHPresheaf) where
  obj : ElObj X → Type
  addCommGroup : ∀ e, AddCommGroup (obj e)
  map : ∀ {a b : ElObj X}, ElHom a b →
    @AddMonoidHom (obj b) (obj a) (addCommGroup b).toAddZeroClass.toAddZero (addCommGroup a).toAddZeroClass.toAddZero

instance {X : CHPresheaf} (F : ElAbPresheaf X) (e : ElObj X) : AddCommGroup (F.obj e) :=
  F.addCommGroup e

/-- Pullback $p^* A$ of an abelian presheaf $A$ on $\mathrm{CHaus}$ to $\mathrm{El}(X)$. -/
def pullbackToEl (X : CHPresheaf) (A : CHAbPresheaf) : ElAbPresheaf X where
  obj e := A.obj e.base
  addCommGroup e := A.addCommGroup e.base
  map f := A.map f.map

/-- Pullback of a morphism of abelian presheaves along $p : \mathrm{El}(X) \to \mathrm{CHaus}$. -/
def pullbackMap (X : CHPresheaf) {A B : CHAbPresheaf} (φ : CHAbNat A B) (e : ElObj X) :
    (pullbackToEl X A).obj e →+ (pullbackToEl X B).obj e :=
  φ.app e.base

/-- Global sections $\Gamma(\mathrm{El}(X), F)$ of an abelian presheaf $F$ on $\mathrm{El}(X)$. -/
structure ElGlobalSec {X : CHPresheaf} (F : ElAbPresheaf X) where
  val : ∀ e : ElObj X, F.obj e
  compat : ∀ {a b : ElObj X} (f : ElHom a b), F.map f (val b) = val a

instance {X : CHPresheaf} (F : ElAbPresheaf X) : AddCommGroup (ElGlobalSec F) where
  zero :=
    { val := fun _ => 0
      compat := fun _ => map_zero _ }
  add s t :=
    { val := fun e => s.val e + t.val e
      compat := fun f => by rw [map_add, s.compat, t.compat] }
  neg s :=
    { val := fun e => -s.val e
      compat := fun f => by rw [map_neg, s.compat] }
  sub s t :=
    { val := fun e => s.val e - t.val e
      compat := fun f => by rw [map_sub, s.compat, t.compat] }
  nsmul n s :=
    { val := fun e => n • s.val e
      compat := fun f => by rw [map_nsmul, s.compat] }
  zsmul n s :=
    { val := fun e => n • s.val e
      compat := fun f => by rw [map_zsmul, s.compat] }
  add_assoc a b c := by
    cases a; cases b; cases c; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact add_assoc _ _ _
  zero_add a := by
    cases a; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact zero_add _
  add_zero a := by
    cases a; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact add_zero _
  add_comm a b := by
    cases a; cases b; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact add_comm _ _
  neg_add_cancel a := by
    cases a; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact neg_add_cancel _
  sub_eq_add_neg a b := by
    cases a; cases b; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact sub_eq_add_neg _ _
  nsmul_zero a := by
    cases a; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact zero_nsmul _
  nsmul_succ n a := by
    cases a; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact succ_nsmul _ _
  zsmul_zero' a := by
    cases a; change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e; exact zero_zsmul _
  zsmul_succ' n a := by
    cases a with
    | mk val compat =>
      change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e
      change ((n.succ : ℕ) : ℤ) • val e = ((n : ℕ) : ℤ) • val e + val e
      rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    cases a with
    | mk val compat =>
      change ElGlobalSec.mk _ _ = ElGlobalSec.mk _ _; congr 1; funext e
      change Int.negSucc n • val e = -(((n.succ : ℕ) : ℤ) • val e)
      rw [negSucc_zsmul, natCast_zsmul]

/-- The condensed presheaf $\underline{S}(T) = C(T, S)$ associated to a topological space $S$. -/
def condensedOfTop (S : Type) [TopologicalSpace S] : CHPresheaf where
  obj T := C(T.carrier, S)
  map f g := g.comp f
  map_id _ _ := ContinuousMap.comp_id _
  map_comp _ _ _ := ContinuousMap.comp_assoc _ _ _

/-- Compactly generated ($k$-)space: closed subsets are detected by continuous maps from compact Hausdorff spaces. -/
def IsCompactlyGenerated (S : Type) [TopologicalSpace S] : Prop :=
  ∀ C : Set S, (∀ (T : CompHausObj) (h : C(T.carrier, S)), IsClosed (h ⁻¹' C)) → IsClosed C

/-- The Stone–Čech compactification $\beta(\alpha) = \mathrm{Ultrafilter}\,\alpha$ as a compact Hausdorff space. -/
def ultrCH (α : Type) : CompHausObj where
  carrier := Ultrafilter α
  top := inferInstance
  compact := inferInstance
  t2 := inferInstance

/-- Finite disjoint union of compact Hausdorff spaces as a compact Hausdorff space. -/
def sigmaCH {n : ℕ} (T : Fin n → CompHausObj) : CompHausObj where
  carrier := Σ k : Fin n, (T k).carrier
  top := inferInstance
  compact := inferInstance
  t2 := inferInstance

/-- The compact Hausdorff fiber product $K \times_E K$ of a continuous map $q : K \to E$. -/
def fiberProd2 {K E : CompHausObj} (q : C(K.carrier, E.carrier)) : CompHausObj where
  carrier := {p : K.carrier × K.carrier // q p.1 = q p.2}
  top := inferInstance
  compact := by
    have hcl : IsClosed {p : K.carrier × K.carrier | q p.1 = q p.2} :=
      isClosed_eq (q.continuous.comp continuous_fst) (q.continuous.comp continuous_snd)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  t2 := inferInstance

/-- The compact Hausdorff triple fiber product $K \times_E K \times_E K$ of $q : K \to E$. -/
def fiberProd3 {K E : CompHausObj} (q : C(K.carrier, E.carrier)) : CompHausObj where
  carrier := {p : K.carrier × K.carrier × K.carrier // q p.1 = q p.2.1 ∧ q p.2.1 = q p.2.2}
  top := inferInstance
  compact := by
    have hcl1 : IsClosed {p : K.carrier × K.carrier × K.carrier | q p.1 = q p.2.1} :=
      isClosed_eq (q.continuous.comp continuous_fst)
        (q.continuous.comp (continuous_fst.comp continuous_snd))
    have hcl2 : IsClosed {p : K.carrier × K.carrier × K.carrier | q p.2.1 = q p.2.2} :=
      isClosed_eq (q.continuous.comp (continuous_fst.comp continuous_snd))
        (q.continuous.comp (continuous_snd.comp continuous_snd))
    exact isCompact_iff_compactSpace.mp (hcl1.inter hcl2).isCompact
  t2 := inferInstance

/-- Projections out of $K \times_E K$ and $K \times_E K \times_E K$. -/
def fp2_fst {K E : CompHausObj} (q : C(K.carrier, E.carrier)) : C((fiberProd2 q).carrier, K.carrier) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

def fp2_snd {K E : CompHausObj} (q : C(K.carrier, E.carrier)) : C((fiberProd2 q).carrier, K.carrier) :=
  ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩

def fp3_12 {K E : CompHausObj} (q : C(K.carrier, E.carrier)) :
    C((fiberProd3 q).carrier, (fiberProd2 q).carrier) :=
  ⟨fun p => ⟨(p.1.1, p.1.2.1), p.2.1⟩,
    Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) _⟩

def fp3_13 {K E : CompHausObj} (q : C(K.carrier, E.carrier)) :
    C((fiberProd3 q).carrier, (fiberProd2 q).carrier) :=
  ⟨fun p => ⟨(p.1.1, p.1.2.2), p.2.1.trans p.2.2⟩,
    Continuous.subtype_mk
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _⟩

def fp3_23 {K E : CompHausObj} (q : C(K.carrier, E.carrier)) :
    C((fiberProd3 q).carrier, (fiberProd2 q).carrier) :=
  ⟨fun p => ⟨(p.1.2.1, p.1.2.2), p.2.2⟩,
    Continuous.subtype_mk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _⟩

theorem main :
    -- Pillar 1: Slice site El(X) global-section / free-condensed-abelian adjunction & exactness of pullback p*
    (∀ (X : CHPresheaf) (A : CHAbPresheaf),
      Nonempty (ElGlobalSec (pullbackToEl X A) ≃ CHNat X (forgetAb A)) ∧
      Nonempty (ElGlobalSec (pullbackToEl X A) ≃+ CHAbNat (FreeAbPresheaf X) A)) ∧
    (∀ (X : CHPresheaf) (A B C : CHAbPresheaf) (φ : CHAbNat A B) (ψ : CHAbNat B C),
      (∀ T, Function.Injective (φ.app T) ∧
        AddMonoidHom.ker (ψ.app T) = AddMonoidHom.range (φ.app T) ∧
        Function.Surjective (ψ.app T)) →
      ∀ e : ElObj X, Function.Injective (pullbackMap X φ e) ∧
        AddMonoidHom.ker (pullbackMap X ψ e) = AddMonoidHom.range (pullbackMap X φ e) ∧
        Function.Surjective (pullbackMap X ψ e)) ∧
    -- Pillar 2: Condensed sheaf condition for finite jointly surjective CHaus covers & fully faithful embedding of compactly generated spaces
    (∀ (S : Type) [TopologicalSpace S] (T : CompHausObj) (n : ℕ) (U : Fin n → CompHausObj)
        (f : ∀ k : Fin n, C((U k).carrier, T.carrier)),
      (∀ t : T.carrier, ∃ (k : Fin n) (x : (U k).carrier), f k x = t) →
      ∀ (g : ∀ k : Fin n, C((U k).carrier, S)),
        (∀ (k l : Fin n) (x : (U k).carrier) (y : (U l).carrier), f k x = f l y → g k x = g l y) →
        ∃! h : C(T.carrier, S), ∀ k : Fin n, h.comp (f k) = g k) ∧
    (∀ (S₁ S₂ : Type) [TopologicalSpace S₁] [TopologicalSpace S₂],
      IsCompactlyGenerated S₁ →
      Nonempty (C(S₁, S₂) ≃ CHNat (condensedOfTop S₁) (condensedOfTop S₂))) ∧
    -- Pillar 3: Stone–Čech projective covers & Gleason projectivity in CHaus
    (∀ T : CompHausObj,
      ∃ ε : C((ultrCH T.carrier).carrier, T.carrier), Function.Surjective ε) ∧
    (∀ (α : Type) (K L : CompHausObj) (q : C(K.carrier, L.carrier)),
      Function.Surjective q →
      ∀ f : C((ultrCH α).carrier, L.carrier),
        ∃ fLift : C((ultrCH α).carrier, K.carrier), q.comp fLift = f) ∧
    (∀ (α : Type) (n : ℕ) (U : Fin n → CompHausObj)
        (f : ∀ k : Fin n, C((U k).carrier, (ultrCH α).carrier)),
      (∀ t : (ultrCH α).carrier, ∃ (k : Fin n) (x : (U k).carrier), f k x = t) →
      ∃ s : C((ultrCH α).carrier, (sigmaCH U).carrier),
        ∀ t : (ultrCH α).carrier, f (s t).1 (s t).2 = t) ∧
    -- Pillar 4: Exact vanishing of Čech H¹ on Stone–Čech projectives for any finite jointly surjective cover
    (∀ (A : CHAbPresheaf) (α : Type) (n : ℕ) (U : Fin n → CompHausObj)
        (f : ∀ k : Fin n, C((U k).carrier, (ultrCH α).carrier)),
      (∀ t : (ultrCH α).carrier, ∃ (k : Fin n) (x : (U k).carrier), f k x = t) →
      let q : C((sigmaCH U).carrier, (ultrCH α).carrier) :=
        ⟨fun p => f p.1 p.2, continuous_sigma (fun k => (f k).continuous)⟩
      ∀ θ : A.obj (fiberProd2 q),
        A.map (fp3_23 q) θ - A.map (fp3_13 q) θ + A.map (fp3_12 q) θ = 0 →
        ∃ η : A.obj (sigmaCH U), θ = A.map (fp2_snd q) η - A.map (fp2_fst q) η) := by
  sorry

end OMA.S_mo_416729
