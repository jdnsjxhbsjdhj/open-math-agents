import OMAStatements.S_mo_422578
import Mathlib.Logic.Basic

-- Problem: Set theory for category theory
-- Upstream: formal-conjectures statements/mo-422578.lean:0 (declaration OMA.S_mo_422578.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/422578 (Alec Rhea, CC BY-SA)
-- Background: Muller, Sets, Classes and Categories, and Lévy–Vaught (1961),
-- on the existence of finite grades. Here we collect all grades at once.
-- Crux: overspill the safe predicate Wide. Compare levels even when
-- regularity is unavailable on one side. Make two nested bounds before
-- separating the object class, so that class itself lies in the outer bound.

namespace OMA.S_mo_422578
universe u
variable {C : Type u} [Membership C C] {V a b c x y z d f g : C}

private theorem uniqueExt {P : C → Prop} (h : SC V) (hx : Extends P x)
    (hy : Extends P y) : x = y :=
  h.ext x y (fun t => (hx t).trans (hy t).symm)

private theorem fullPow (h : SC V) (hx : x ∈ V) :
    ∃ p, p ∈ V ∧ PowCls x p :=
  h.savePow x hx (h.complete x hx)

private theorem firstBox (h : SC V) : Box V := ⟨h.trans, fun _ => fullPow h⟩

private theorem nextFlat (hx : Flat x) (hp : PowCls x y) : Flat y := by
  intro t ht u hu
  exact (hp u).mpr (hx u ((hp t).mp ht u hu))

private theorem boxSub (hd : Box d) (hx : x ∈ d) (hy : Incl y x) : y ∈ d := by
  obtain ⟨p,hp,H⟩ := hd.2 x hx
  exact hd.1 p hp y ((H y).mpr hy)

private theorem successor (h : SC V) (hd : Box d) (hx : x ∈ d)
    (hp : PowCls x y) : y ∈ d := by
  obtain ⟨p,pm,H⟩ := hd.2 x hx
  exact (uniqueExt h H hp) ▸ pm

/-- The intersection is a set by safe set existence, since V itself
is one of the classes being intersected. -/
private theorem smallBox (h : SC V) (ha : a ∈ V) :
    ∃ b, b ∈ V ∧ Box b ∧ a ∈ b := by
  obtain ⟨b,hb,e⟩ := h.saveHull a ha (fun _ hz => hz V (firstBox h) ha)
  refine ⟨b,hb,⟨?_,?_⟩,(e a).mpr (fun _ _ m => m)⟩
  · intro t ht w hw
    exact (e w).mpr (fun D H m => H.1 t ((e t).mp ht D H m) w hw)
  · intro t ht
    obtain ⟨p,_,P⟩ := fullPow h (h.trans b hb t ht)
    exact ⟨p,(e p).mpr (fun D H m => successor h H ((e t).mp ht D H m) P),P⟩

private theorem adjoin (h : SC V) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ k, k ∈ V ∧ Extends (fun z => z = a ∨ z ∈ b) k := by
  apply h.saveInsert a b ha hb
  intro t ht
  rcases ht with e | e
  · exact e.symm ▸ ha
  · exact h.trans b hb t e

private theorem stage (hx : Level x) :
    Flat x ∧ (∀ t, t ∈ x → ∀ u, Incl u t → u ∈ x) ∧
    ∀ t, t ∈ x → ∃ w, Level w ∧ w ∈ x ∧ Incl t w := by
  obtain ⟨A,H,m⟩ := hx
  obtain ⟨F,L,S⟩ := H x m
  refine ⟨F,L,?_⟩
  intro t ht
  obtain ⟨w,hw,q,i⟩ := S t ht
  exact ⟨w,⟨A,H,hw⟩,q,i⟩

/-- Only the first argument of comparison must be a set. -/
private theorem compareLevel (h : SC V) (hy : y ∈ V) (ly : Level y)
    (lx : Level x) (no : y ∉ x) : Incl x y := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨b,hb,B⟩ := adjoin h hy hy
  obtain ⟨r,hr,⟨lr,t,lt,nr,nt⟩,mi⟩ :=
    h.minBad b hb ⟨y,(B y).mpr (.inl rfl),ly,x,lx,no,fail⟩
  have br : Incl r b := by
    rcases (B r).mp hr with e | e
    · exact fun a ha => (B a).mpr (.inr (e ▸ ha))
    · exact fun a ha => (B a).mpr (.inr ((stage ly).1 r e a ha))
  obtain ⟨z,hz,nz⟩ : ∃ z, z ∈ t ∧ z ∉ r := by
    apply Classical.byContradiction
    intro noZ
    exact nt (fun z hz => Classical.byContradiction (fun n => noZ ⟨z,hz,n⟩))
  obtain ⟨v,lv,hv,zv⟩ := (stage lt).2.2 z hz
  apply nr
  apply (stage lt).2.1 v hv
  intro u hu
  obtain ⟨w,lw,hw,uw⟩ := (stage lr).2.2 u hu
  have wv : w ∈ v := by
    apply Classical.byContradiction
    intro n
    exact mi w hw (br w hw) ⟨lw,v,lv,n,fun i =>
      nz ((stage lr).2.1 w hw z (fun a ha => i a (zv a ha)))⟩
  exact (stage lv).2.1 w wv u uw

/-- Given small levels covering each member of s separately, collect all
levels omitting at least one member. Each is small by comparison. -/
private theorem assemble (h : SC V) (hs : a ∈ V)
    (each : ∀ t, t ∈ a → ∃ k, k ∈ V ∧ Level k ∧ t ∈ k) :
    ∃ k, k ∈ V ∧ Level k ∧ a ∈ k := by
  obtain ⟨b,hb,B⟩ : ∃ b, b ∈ V ∧ Extends (Low a) b := by
    apply h.saveLow a hs
    rintro y ⟨ly,t,ht,nt⟩
    obtain ⟨k,hk,lk,tk⟩ := each t ht
    have n : k ∉ y := fun m => nt ((stage ly).1 k m t tk)
    exact h.complete k hk y (compareLevel h hk lk ly n)
  have old : Levels b := by
    intro y hy
    obtain ⟨ly,t,ht,nt⟩ := (B y).mp hy
    obtain ⟨F,L,S⟩ := stage ly
    refine ⟨F,L,?_⟩
    intro u hu
    obtain ⟨w,lw,m,i⟩ := S u hu
    exact ⟨w,(B w).mpr ⟨lw,t,ht,fun e => nt (F w m t e)⟩,m,i⟩
  obtain ⟨j,hj,J⟩ := h.saveJoin b hb (by
    rintro t ⟨z,hz,i⟩
    exact h.complete z (h.trans b hb z hz) t i)
  have cover : Incl a j := by
    intro t ht
    obtain ⟨k,hk,lk,tk⟩ := each t ht
    obtain ⟨r,hr,R⟩ := adjoin h hk hk
    obtain ⟨u,hu,⟨lu,tu⟩,mu⟩ :=
      h.minCover t r hr ⟨k,(R k).mpr (.inl rfl),lk,tk⟩
    obtain ⟨w,lw,m,i⟩ := (stage lu).2.2 t tu
    have wm : w ∈ r := by
      apply (R w).mpr
      right
      rcases (R u).mp hu with e | e
      · exact e ▸ m
      · exact (stage lk).1 u e w m
    exact (J t).mpr ⟨w,(B w).mpr ⟨lw,t,ht,fun e => mu w m wm ⟨lw,e⟩⟩,i⟩
  have flatJ : Flat j := by
    intro t ht u hu
    obtain ⟨w,hw,tw⟩ := (J t).mp ht
    exact (J u).mpr ⟨w,hw,(old w hw).1 u (tw u hu)⟩
  obtain ⟨p,hp,P⟩ := fullPow h hj
  obtain ⟨m,hm,M⟩ := adjoin h hj hb
  obtain ⟨n,_,N⟩ := adjoin h hp hm
  refine ⟨p,hp,⟨n,?_,(N p).mpr (.inl rfl)⟩,(P a).mpr cover⟩
  intro y hy
  rcases (N y).mp hy with e | ym
  · subst y
    refine ⟨nextFlat flatJ P,?_,?_⟩
    · intro t ht z i
      exact (P z).mpr (fun u hu => (P t).mp ht u (i u hu))
    · exact fun t ht => ⟨j,(N j).mpr (.inr ((M j).mpr (.inl rfl))),
        (P j).mpr (fun _ q => q),(P t).mp ht⟩
  rcases (M y).mp ym with e | yb
  · subst y
    refine ⟨flatJ,?_,?_⟩
    · intro t ht z i
      obtain ⟨w,hw,tw⟩ := (J t).mp ht
      exact (J z).mpr ⟨w,hw,fun u hu => tw u (i u hu)⟩
    · intro t ht
      obtain ⟨w,hw,tw⟩ := (J t).mp ht
      exact ⟨w,(N w).mpr (.inr ((M w).mpr (.inr hw))),
        (J w).mpr ⟨w,hw,fun _ q => q⟩,tw⟩
  · obtain ⟨F,L,S⟩ := old y yb
    refine ⟨F,L,?_⟩
    intro t ht
    obtain ⟨w,hw,mw,i⟩ := S t ht
    exact ⟨w,(N w).mpr (.inr ((M w).mpr (.inr hw))),mw,i⟩

private theorem cofinal (h : SC V) (ha : a ∈ V) :
    ∃ k, k ∈ V ∧ Level k ∧ a ∈ k := by
  obtain ⟨b,hb,B,ab⟩ := smallBox h ha
  apply Classical.byContradiction
  intro n
  obtain ⟨t,tm,nt,mi⟩ := h.minUnranked b hb ⟨a,ab,n⟩
  apply nt
  apply assemble h (h.trans b hb t tm)
  intro w hw
  exact Classical.byContradiction (mi w hw (B.1 t tm w hw))

private theorem bounds (h : SC V) :
    ∃ b d : C, Box b ∧ Box d ∧ V ∈ b ∧ b ∈ d := by
  obtain ⟨x,⟨lx,b,d,B,D,xb,bd⟩,nx⟩ : ∃ x : C, Wide x ∧ x ∉ V := by
    apply Classical.byContradiction
    intro no
    obtain ⟨s,hs,S⟩ := h.saveWide (fun x hx =>
      Classical.byContradiction (fun n => no ⟨x,hx,n⟩))
    obtain ⟨k,hk,lk,sk⟩ := cofinal h hs
    obtain ⟨b,hb,B,kb⟩ := smallBox h hk
    obtain ⟨d,_,D,bd⟩ := smallBox h hb
    have kk : k ∈ k := (stage lk).1 s sk k ((S k).mpr ⟨lk,b,d,B,D,kb,bd⟩)
    obtain ⟨u,um,uu,mi⟩ := h.minSelf k hk ⟨k,kk,kk⟩
    exact mi u uu um uu
  refine ⟨b,d,B,D,boxSub B xb ?_,bd⟩
  intro t ht
  obtain ⟨k,hk,lk,tk⟩ := cofinal h ht
  have kx : k ∈ x :=
    Classical.byContradiction (fun n => nx (h.complete k hk x (compareLevel h hk lk lx n)))
  exact (stage lx).1 k kx t tk

private theorem collect {P : C → Prop} (sep : Sep P)
    (bound : ∀ z, P z → z ∈ b) : ∃ t, Extends P t ∧ Incl t b := by
  obtain ⟨t,H⟩ := sep b
  exact ⟨t,fun z => (H z).trans ⟨And.right,fun hz => ⟨bound z hz,hz⟩⟩,
    fun z hz => ((H z).mp hz).1⟩

private theorem nextIter (i : Iter V x) (p : PowCls x y) : Iter V y :=
  fun a h s => s x (i a h s) y p

/-- The iterate induction is internal. For example, take the subcollection
of transitive elements of b to prove transitivity at every grade. -/
private theorem objects (h : SC V) (B : Box b) (D : Box d)
    (vb : V ∈ b) (bd : b ∈ d) :
    ∃ G, Extends (Good V) G ∧ Flat G ∧ V ∈ G ∧ G ∉ G ∧ G ∈ d := by
  have inside : ∀ t, Iter V t → t ∈ b :=
    fun _ e => e b vb (fun _ m _ p => successor h B m p)
  obtain ⟨f,F⟩ := h.sepFlat b
  have tr : ∀ t, Iter V t → Flat t := by
    intro t ht
    apply And.right ((F t).mp (ht f ((F V).mpr ⟨vb,h.trans⟩) ?_))
    intro x hx p hp
    obtain ⟨m,r⟩ := (F x).mp hx
    exact (F p).mpr ⟨successor h B m hp,nextFlat r hp⟩
  obtain ⟨G,E,I⟩ := collect h.sepGood (b := b) (by
    rintro z ⟨w,i,m⟩
    exact B.1 w (inside w i) z m)
  have incl : ∀ y, Iter V y → Incl y G :=
    fun y i z m => (E z).mpr ⟨y,i,m⟩
  have base : Iter V V := fun _ hv _ => hv
  obtain ⟨pv,_,P⟩ := B.2 V vb
  refine ⟨G,E,?_,incl pv (nextIter base P) V ((P V).mpr (fun _ m => m)),?_,boxSub D bd I⟩
  · intro z hz t ht
    obtain ⟨w,i,m⟩ := (E z).mp hz
    exact incl w i t (tr w i z m t ht)
  · intro self
    obtain ⟨w,i,m⟩ := (E G).mp self
    obtain ⟨p,_,Q⟩ := B.2 w (inside w i)
    obtain ⟨r,R⟩ := h.sepRussell G
    have rr : r ∈ G := incl p (nextIter i Q) r ((Q r).mpr
      (fun z hz => tr w i G m z ((R z).mp hz).1))
    have no : r ∉ r := fun e => ((R r).mp e).2 e
    exact no ((R r).mpr ⟨rr,no⟩)

private theorem probe {q : C} (p : Op x y q) (r : Op a b q) :
    a = x ∧ (b = x ∨ b = y) := by
  obtain ⟨s,t,S,T,Q⟩ := p
  obtain ⟨u,v,U,W,R⟩ := r
  constructor
  · have m : a ∈ s := by
      rcases (R s).mp ((Q s).mpr (.inl rfl)) with e | e
      · exact e.symm ▸ (U a).mpr (.inl rfl)
      · exact e.symm ▸ (W a).mpr (.inl rfl)
    exact ((S a).mp m).elim id id
  · have m := (W b).mpr (.inr rfl)
    rcases (Q v).mp ((R v).mpr (.inr rfl)) with e | e
    · exact .inl (((S b).mp (e ▸ m)).elim id id)
    · exact (T b).mp (e ▸ m)

private theorem readOp {q : C} (p : Op x y q) (r : Op a b q) : a = x ∧ b = y := by
  obtain ⟨e,w⟩ := probe p r
  refine ⟨e,w.elim (fun v => ?_) id⟩
  rcases (probe r p).2 with m | m
  · exact v.trans (m.trans e).symm
  · exact m.symm

private theorem twoMem (P : PowCls c a) (hx : x ∈ c) (hy : y ∈ c)
    (T : Two x y z) : z ∈ a := by
  apply (P z).mpr
  intro u hu
  rcases (T u).mp hu with e | e
  · exact e.symm ▸ hx
  · exact e.symm ▸ hy

private theorem makeTwo (h : SC V) (hx : x ∈ c) (hy : y ∈ c) :
    ∃ t, Two x y t := by
  obtain ⟨t,T,_⟩ := collect (h.sepTwo x y) (b := c) (by
    rintro u (e | e)
    · exact e.symm ▸ hx
    · exact e.symm ▸ hy)
  exact ⟨t,T⟩

private theorem opMem (P : PowCls c a) (R : PowCls a b) (hx : x ∈ c)
    (hy : y ∈ c) (O : Op x y z) : z ∈ b := by
  obtain ⟨s,t,S,T,Q⟩ := O
  exact twoMem R (twoMem P hx hx S) (twoMem P hx hy T) Q

private theorem makeOp (h : SC V) (P : PowCls c a) (hx : x ∈ c) (hy : y ∈ c) :
    ∃ t, Op x y t := by
  obtain ⟨s,S⟩ := makeTwo h hx hx
  obtain ⟨t,T⟩ := makeTwo h hx hy
  obtain ⟨q,Q⟩ := makeTwo h (twoMem P hx hx S) (twoMem P hx hy T)
  exact ⟨q,s,t,S,T,Q⟩

private theorem liftMem (F : Flat c) (P : PowCls c a) : Incl c a :=
  fun x m => (P x).mpr (F x m)

private theorem typing {w : C} (F : Maps x y f) (m : At f z w) :
    z ∈ x ∧ w ∈ y := by
  obtain ⟨q,hq,Q⟩ := m
  obtain ⟨u,v,ux,vy,R⟩ := F.1 q hq
  obtain ⟨e,j⟩ := readOp Q R
  exact ⟨e ▸ ux,j ▸ vy⟩

private theorem arrows (h : SC V) (D : Box d) (cd : c ∈ d) (F : Flat c) :
    HasArrows d c := by
  obtain ⟨a,ma,P⟩ := D.2 c cd
  obtain ⟨b,mb,Q⟩ := D.2 a ma
  have pairBound : ∀ {x y o : C}, x ∈ c → y ∈ c → Op x y o → o ∈ b :=
    fun m n w => opMem P Q m n w
  refine ⟨?_,?_,?_⟩
  · -- Three grades to bound graphs of functions, then four for the tags.
    obtain ⟨e,me,R⟩ := D.2 b mb
    obtain ⟨j,mj,S⟩ := D.2 e me
    obtain ⟨k,mk,T⟩ := D.2 j mj
    obtain ⟨r,mr,U⟩ := D.2 k mk
    obtain ⟨s,_,W⟩ := D.2 r mr
    have A := nextFlat F P
    have B := nextFlat A Q
    have E := nextFlat B R
    have J := nextFlat E S
    have ce : Incl c e :=
      fun z m => liftMem B R z (liftMem A Q z (liftMem F P z m))
    have tag : ∀ {x y f : C}, x ∈ c → y ∈ c → Maps x y f → f ∈ k := by
      intro x y f hx hy u
      apply liftMem J T
      apply liftMem E S
      apply (R f).mpr
      intro q hq
      obtain ⟨v,w,m,n,O⟩ := u.1 q hq
      exact pairBound (F x hx v m) (F y hy w n) O
    obtain ⟨l,L,I⟩ := collect (h.sepArr c) (b := s) (by
      rintro t ⟨x,y,f,p,hx,hy,u,o,o'⟩
      exact opMem U W (opMem S T (ce x hx) (ce y hy) o) (tag hx hy u) o')
    refine ⟨l,boxSub D (successor h D mr W) I,L,?_⟩
    intro x y f hx hy u
    obtain ⟨p,o⟩ := makeOp h S (ce x hx) (ce y hy)
    obtain ⟨t,o'⟩ := makeOp h U (opMem S T (ce x hx) (ce y hy) o) (tag hx hy u)
    exact ⟨p,t,o,o',(L t).mpr ⟨x,y,f,p,hx,hy,u,o,o'⟩⟩
  · intro x hx
    obtain ⟨f,H,I⟩ := collect (h.sepId x) (b := b) (by
      rintro q ⟨u,ux,p⟩
      exact pairBound (F x hx u ux) (F x hx u ux) p)
    refine ⟨f,boxSub D mb I,⟨?_,?_⟩,H⟩
    · intro q hq
      obtain ⟨u,ux,o⟩ := (H q).mp hq
      exact ⟨u,u,ux,ux,o⟩
    · intro u ux
      obtain ⟨p,o⟩ := makeOp h P (F x hx u ux) (F x hx u ux)
      refine ⟨u,⟨ux,p,(H p).mpr ⟨u,ux,o⟩,o⟩,?_⟩
      rintro v ⟨_,q,hq,Q'⟩
      obtain ⟨w,_,W⟩ := (H q).mp hq
      obtain ⟨e,j⟩ := readOp W Q'
      exact j.trans e.symm
  · intro x y z f g hx _ hz fm gm
    obtain ⟨w,H,I⟩ := collect (h.sepComp f g) (b := b) (by
      rintro q ⟨t,u,v,tu,uv,o⟩
      exact pairBound (F x hx t (typing fm tu).1) (F z hz v (typing gm uv).2) o)
    refine ⟨w,boxSub D mb I,⟨?_,?_⟩,H⟩
    · intro q hq
      obtain ⟨t,u,v,tu,uv,o⟩ := (H q).mp hq
      exact ⟨t,v,(typing fm tu).1,(typing gm uv).2,o⟩
    · intro t tx
      obtain ⟨u,⟨uy,tu⟩,uf⟩ := fm.2 t tx
      obtain ⟨v,⟨vz,uv⟩,vg⟩ := gm.2 u uy
      obtain ⟨p,o⟩ := makeOp h P (F x hx t tx) (F z hz v vz)
      refine ⟨v,⟨vz,p,(H p).mpr ⟨t,u,v,tu,uv,o⟩,o⟩,?_⟩
      rintro l ⟨lz,q,hq,O⟩
      obtain ⟨t',u',l',tu',ul',o'⟩ := (H q).mp hq
      obtain ⟨e,j⟩ := readOp O o'
      subst t' l'
      have e' := uf u' ⟨(typing fm tu').2,tu'⟩
      subst u'
      exact vg l ⟨lz,ul'⟩

end OMA.S_mo_422578

open OMA.S_mo_422578

theorem OMA.solution : type_of% @OMA.S_mo_422578.main := by
  intro C inst V h
  obtain ⟨b,d,B,D,m,n⟩ := bounds h
  obtain ⟨G,E,F,J,K,L⟩ := objects h B D m n
  exact ⟨G,d,E,F,J,K,D,L,fun _ => arrows h D⟩
