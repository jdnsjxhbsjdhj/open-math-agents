import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1

-- Reduction opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1.R1.H1.R1 of step opg-seymours-self-minor-conjecture.R3.H3.R3.H2.R1.H1.R1.H1
-- Credit: @tjark

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1_H1_R1

/-!
Choose an infinite region of finite boundary with a smallest possible palette.
Every infinite subregion of finite boundary then contains every retained color.
If some such region has only cofinite subregions, grow connected finite layers
in it, absorbing the finite components at each cut. Otherwise any finite set can
be avoided while splitting into two nonadjacent infinite connected regions.
In either case fix the finite interface before extending by singleton branches.
-/
open SimpleGraph Set
open OMA.S_opg_seymours_self_minor_conjecture

variable {V A : Type} {G : SimpleGraph V} {X Y : Set V}

/-- Connected subsets cannot cross a closed cut. -/
lemma trapped (hc : (G.induce X).Connected) (h : (X ∩ Y).Nonempty)
    (step : ∀ a ∈ X, a ∈ Y → ∀ b ∈ X, G.Adj a b → b ∈ Y) : X ⊆ Y := by
  obtain ⟨u,hu,hy⟩ := h
  have move {a b : X} (p : (G.induce X).Walk a b) (ha : a.val ∈ Y) : b.val ∈ Y := by
    induction p with
    | nil => exact ha
    | @cons a b c e p ih => exact ih (step _ a.property ha _ b.property e)
  intro v hv
  obtain ⟨p⟩ := hc.preconnected (⟨u,hu⟩ : X) ⟨v,hv⟩
  exact move p hy

lemma component (G : SimpleGraph V) (x : V) (hx : x ∈ X) :
    ∃ Y ⊆ X, x ∈ Y ∧ (G.induce Y).Connected ∧
      ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y := by
  let C := (G.induce X).connectedComponentMk ⟨x,hx⟩
  let Y : Set V := Subtype.val '' C.supp
  refine ⟨Y, ?_, ⟨⟨x,hx⟩,ConnectedComponent.connectedComponentMk_mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · let f : C.toSimpleGraph →g G.induce Y :=
      ⟨fun v => ⟨v.val.val, v.val, v.property, rfl⟩, fun h => h⟩
    exact C.connected_toSimpleGraph.map f (by rintro ⟨_,v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩)
  · rintro _ ⟨v,hv,rfl⟩ b hb e
    exact ⟨⟨b,hb⟩,(C.mem_supp_congr_adj (show (G.induce X).Adj v ⟨b,hb⟩ from e)).mp hv,rfl⟩

lemma hull (hc : (G.induce X).Connected) (F : Set V) (hF : F.Finite) (sub : F ⊆ X) :
    ∃ B ⊆ X, B.Finite ∧ F ⊆ B ∧ (G.induce B).Connected := by
  obtain ⟨z⟩ := hc.nonempty
  suffices ∃ B ⊆ X, B.Finite ∧ F ⊆ B ∧ (G.induce B).Connected ∧ z.val ∈ B by
    obtain ⟨B,hB,f,t,c,_⟩ := this
    exact ⟨B,hB,f,t,c⟩
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨{z.val}, singleton_subset_iff.mpr z.property, finite_singleton _,
      empty_subset _, Connected.of_subsingleton, rfl⟩
  | @insert a F _ _ ih =>
    obtain ⟨ha,hsub⟩ := insert_subset_iff.mp sub
    obtain ⟨B,b,f,t,c,hz⟩ := ih hsub
    obtain ⟨p⟩ := hc.preconnected z ⟨a,ha⟩
    let T := {v | v ∈ p.support}
    let P : Set V := Subtype.val '' T
    let φ : ((G.induce X).induce T) →g G.induce P :=
      ⟨fun x => ⟨x.val.val,x.val,x.property,rfl⟩,fun e => e⟩
    have cp : (G.induce P).Connected :=
      p.connected_induce_support.map φ (by rintro ⟨_,v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩)
    have hP : P ⊆ X := by rintro _ ⟨v,_,rfl⟩; exact v.property
    refine ⟨B ∪ P,union_subset b hP,f.union ((List.finite_toSet p.support).image Subtype.val),
      insert_subset_iff.mpr ⟨Or.inr ⟨_,p.end_mem_support,rfl⟩,t.trans subset_union_left⟩,
      induce_union_connected c.preconnected cp.preconnected ⟨_,hz,z,p.start_mem_support,rfl⟩,
      Or.inl hz⟩

variable {R : Set V → Prop}

section
variable (G) (R)
    (cut : ∀ X, R X ↔ X.Infinite ∧ ∃ F : Set V, F.Finite ∧
      ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ F)
    (ray : ∀ X, R X → ∃ r : ℕ ↪ V, ∀ i, r i ∈ X ∧ G.Adj (r i) (r (i+1)))

include cut in
lemma trim (hX : R X) {F : Set V} (hF : F.Finite) : R (X \ F) := by
  obtain ⟨i,S,f,e⟩ := (cut X).mp hX
  refine (cut _).mpr ⟨i.sdiff hF,S ∪ F,f.union hF,fun x hx y h ny => ?_⟩
  by_cases m : y ∈ F
  · exact Or.inr m
  exact Or.inl (e x hx.1 y h (fun t => ny ⟨t,m⟩))

include cut ray in
lemma core (hX : R X) : ∃ Y ⊆ X, R Y ∧ (G.induce Y).Connected ∧
    ∀ a ∈ Y, ∀ b ∈ X, G.Adj a b → b ∈ Y := by
  obtain ⟨r,hr⟩ := ray X hX
  obtain ⟨Y,s,m,c,t⟩ := component G _ (hr 0).1
  have inside (n : ℕ) : r n ∈ Y := by
    induction n with
    | zero => exact m
    | succ k ih => exact t _ ih _ (hr _).1 (hr k).2
  obtain ⟨_,F,f,e⟩ := (cut X).mp hX
  refine ⟨Y,s,(cut _).mpr ⟨(infinite_range_of_injective r.injective).mono
    (range_subset_iff.mpr inside),F,f,?_⟩,c,t⟩
  exact fun a ha b h nb => e a (s ha) b h (fun hb => nb (t _ ha _ hb h))

include cut in
lemma interface (loc : ∀ v, (G.neighborSet v).Finite) (hX : R X) :
    {x ∈ X | ∃ y ∉ X, G.Adj x y}.Finite := by
  obtain ⟨_,F,f,e⟩ := (cut X).mp hX
  apply (f.biUnion (fun i _ => loc i)).subset
  rintro x ⟨hx,y,ny,h⟩
  exact mem_biUnion (e x hx y h ny) h.symm

include cut in
lemma split_cut (loc : ∀ v, (G.neighborSet v).Finite) (hX : R X) (hY : R Y)
    (i : (X \ Y).Infinite) : R (X \ Y) := by
  obtain ⟨_,F,f,e⟩ := (cut X).mp hX
  refine (cut _).mpr ⟨i,_,f.union (interface G R cut loc hY),?_⟩
  intro x hx y h ny
  by_cases hy : y ∈ Y
  · exact Or.inr ⟨hy,x,hx.2,h.symm⟩
  exact Or.inl (e x hx.1 y h (fun a => ny ⟨a,hy⟩))

include cut ray in
lemma band (hX : R X) (c : (G.induce X).Connected)
    (single : ∀ Y ⊆ X, R Y → (X \ Y).Finite)
    {F : Set V} (hf : F.Finite) (sf : F ⊆ X) :
    ∃ Y ⊆ X, R Y ∧ (G.induce Y).Connected ∧ (X \ Y).Finite ∧
      (G.induce (X \ Y)).Connected ∧ F ⊆ X \ Y := by
  obtain ⟨B,sb,fb,t,cb⟩ := hull c F hf sf
  obtain ⟨Y,sy,hy,cy,closed⟩ := core G R cut ray (trim G R cut hX fb)
  have ss : Y ⊆ X := fun _ h => (sy h).1
  have sub : B ⊆ X \ Y := fun v h => ⟨sb h,fun a => (sy a).2 h⟩
  obtain ⟨b⟩ := cb.nonempty
  obtain ⟨P,sp,hp,cp,last⟩ := component G _ (sub b.property)
  have bp : B ⊆ P := trapped cb ⟨_,b.property,hp⟩
    (fun _ _ ha _ hv => last _ ha _ (sub hv))
  have all : X ⊆ P ∪ Y := by
    refine trapped c ⟨_,sb b.property,Or.inl hp⟩ ?_
    rintro a _ (ha|ha) z hz h
    · by_cases k : z ∈ Y
      · exact Or.inr k
      exact Or.inl (last _ ha _ ⟨hz,k⟩ h)
    · by_cases k : z ∈ B
      · exact Or.inl (bp k)
      exact Or.inr (closed _ ha _ ⟨hz,k⟩ h)
  have eq : X \ Y = P := Subset.antisymm (fun _ h => (all h.1).resolve_right h.2) sp
  exact ⟨Y,ss,hy,cy,single Y ss hy,eq.symm ▸ cp,t.trans sub⟩

include cut ray in
lemma layers [Countable V] [Finite A] (loc : ∀ v, (G.neighborSet v).Finite)
    (c : V → A) (hX : R X) (conn : (G.induce X).Connected)
    (single : ∀ Y ⊆ X, R Y → (X \ Y).Finite)
    (full : ∀ Y ⊆ X, R Y → c '' Y = c '' X) :
    ∃ T : ℕ → Set V, T 0 = X ∧ (∀ v, ∃ n, v ∉ T n) ∧
      ∀ i, T (i+1) ⊆ T i ∧ (G.induce (T i)).Connected ∧
        (T i \ T (i+1)).Finite ∧ (G.induce (T i \ T (i+1))).Connected ∧
        c '' (T i \ T (i+1)) = c '' X ∧
        ∀ x ∈ T (i+1), ∀ y, G.Adj x y → y ∈ T i := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat V
  let D := {Y : Set V // Y ⊆ X ∧ R Y ∧ (G.induce Y).Connected}
  have next (i : ℕ) (Y : D) : ∃ Z : D, Z.val ⊆ Y.val ∧
      (Y.val \ Z.val).Finite ∧ (G.induce (Y.val \ Z.val)).Connected ∧
      c '' (Y.val \ Z.val) = c '' X ∧
      (∀ x ∈ Z.val, ∀ y, G.Adj x y → y ∈ Y.val) ∧ ∀ x ∈ Z.val, e x ≠ i := by
    obtain ⟨s,r,h⟩ := Y.property
    obtain ⟨L,sl,fl,el⟩ := (Set.toFinite (c '' Y.val)).exists_subset_finite_image_eq
      (Subset.rfl : c '' Y.val ⊆ c '' Y.val)
    have fi : {x ∈ Y.val | e x = i}.Finite :=
      (finite_singleton i).preimage he.injOn |>.subset (fun _ hx => hx.2)
    have ft := ((interface G R cut loc r).union fi).union fl
    obtain ⟨Z,sz,rz,cz,fz,bz,k⟩ := band G R cut ray r h
      (fun Z hz rr => (single Z (hz.trans s) rr).subset (fun _ t => ⟨s t.1,t.2⟩))
      ft (union_subset (union_subset (fun _ t => t.1) (fun _ t => t.1)) sl)
    refine ⟨⟨Z,sz.trans s,rz,cz⟩,sz,fz,bz,?_,?_,?_⟩
    · refine Subset.antisymm (image_mono (sdiff_subset.trans s)) ?_
      rw [← full _ s r, ← el]
      exact image_mono (fun _ t => k (Or.inr t))
    · intro x hx y hxy
      by_contra ny
      exact (k (Or.inl (Or.inl ⟨sz hx,y,ny,hxy⟩))).2 hx
    · intro x hx eq
      exact (k (Or.inl (Or.inr ⟨sz hx,eq⟩))).2 hx
  choose step hs using next
  let run (n : ℕ) : D := Nat.rec (motive := fun _ => D) ⟨X,Subset.rfl,hX,conn⟩ step n
  exact ⟨fun i => (run i).val,rfl,
    fun v => ⟨e v+1,fun h => (hs (e v) (run (e v))).2.2.2.2.2 v h rfl⟩,
    fun i => by
      obtain ⟨s,f,b,k,m,_⟩ := hs i (run i)
      exact ⟨s,(run i).property.2.2,f,b,k,m⟩⟩

include cut ray in
lemma fork (loc : ∀ v, (G.neighborSet v).Finite) (hX : R X)
    (branch : ∀ Y ⊆ X, R Y → ∃ Z ⊆ Y, R Z ∧ (Y \ Z).Infinite)
    (F : Set V) (hf : F.Finite) :
    ∃ U ⊆ X \ F, ∃ W ⊆ X \ F, R U ∧ R W ∧
      (G.induce U).Connected ∧ (G.induce W).Connected ∧ Disjoint U W ∧
      ∀ u ∈ U, ∀ w ∈ W, ¬G.Adj u w := by
  have r := trim G R cut hX hf
  obtain ⟨Z,s,z,i⟩ := branch _ sdiff_subset r
  obtain ⟨U,su,ru,cu,_⟩ := core G R cut ray z
  have t := split_cut G R cut loc r z i
  obtain ⟨W,sw,rw,cw,_⟩ := core G R cut ray (trim G R cut t (interface G R cut loc z |>.biUnion
    (fun v _ => loc v)))
  refine ⟨U,su.trans s,W,fun _ h => (sw h).1.1,ru,rw,cu,cw,
    disjoint_left.mpr (fun _ h k => (sw k).1.2 (su h)),?_⟩
  intro u hu w hw h
  exact (sw hw).2 (mem_biUnion (show u ∈ {x ∈ Z | ∃ y ∉ Z, G.Adj x y} from
    ⟨su hu,w,(sw hw).1.2,h⟩) h)

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4bdb2dcd6b95061bed4358fc5dd10eff50622b60/reductions/opg-seymours-self-minor-conjecture.R2.lean#L18-L80 (via LTS Wiki)
-- Adapted from @rautej1's component extension via @tjark's parent reduction.
-- Preserve the color witnesses as well as the crossing edges.
lemma lift_color {V : Type} (G : SimpleGraph V) (X : Set V)
    {B : X → Set X} (hB : IsSelfMinorModel (G.induce X) B)
    (hP : IsProperModel (G.induce X) B)
    (c : V → A) (color : ∀ u : X, ∃ x ∈ B u, c u.val = c x.val)
    (cross : ∀ u : X, ∃ x ∈ B u, ∀ v ∉ X, G.Adj u.val v → G.Adj x.val v) :
    ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D ∧
      ∀ v, ∃ w ∈ D v, c v = c w := by
  classical
  let D (v : V) : Set V :=
    if hv : v ∈ X then Subtype.val '' B ⟨v,hv⟩ else {v}
  have ins (v : X) : D v.val = Subtype.val '' B v := dif_pos v.property
  have outs {v : V} (hv : v ∉ X) : D v = {v} := dif_neg hv
  have same {u v w : V} (hu : w ∈ D u) (hv : w ∈ D v) : u = v := by
    by_cases a : u ∈ X <;> by_cases b : v ∈ X
    · rw [ins ⟨_,a⟩] at hu
      rw [ins ⟨_,b⟩] at hv
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,e⟩ := hv
      have hxy : y = x := Subtype.ext e
      subst y
      by_contra ne
      exact Set.disjoint_left.mp (hB.2.1 (show (⟨u,a⟩ : X) ≠ ⟨v,b⟩ from fun eq => ne (congrArg Subtype.val eq))) hx hy
    · rw [ins ⟨_,a⟩] at hu
      rw [outs b, Set.mem_singleton_iff] at hv
      obtain ⟨x,_,rfl⟩ := hu
      exact False.elim (b (hv ▸ x.property))
    · rw [ins ⟨_,b⟩] at hv
      rw [outs a, Set.mem_singleton_iff] at hu
      obtain ⟨x,_,rfl⟩ := hv
      exact False.elim (a (hu ▸ x.property))
    · simp_all
  refine ⟨D, ⟨?_, fun u v huv => Set.disjoint_left.mpr fun w hu hv => huv (same hu hv), ?_⟩, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ X
    · rw [ins ⟨_,hv⟩]
      let S := B ⟨v,hv⟩
      let φ : ((G.induce X).induce S) →g (G.induce (Subtype.val '' S)) :=
        ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
      exact (hB.1 ⟨v,hv⟩).map φ (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
    · rw [outs hv]
      exact Connected.of_subsingleton
  · intro u v hadj
    by_cases hu : u ∈ X
    · by_cases hv : v ∈ X
      · obtain ⟨x,hx,y,hy,hxy⟩ := hB.2.2 ⟨u,hu⟩ ⟨v,hv⟩ hadj
        rw [ins ⟨_,hu⟩,ins ⟨_,hv⟩]
        exact ⟨x,⟨x,hx,rfl⟩,y,⟨y,hy,rfl⟩,hxy⟩
      · obtain ⟨x,hx,e⟩ := cross ⟨u,hu⟩
        rw [ins ⟨_,hu⟩,outs hv]
        exact ⟨x,⟨x,hx,rfl⟩,v,rfl,e v hv hadj⟩
    · by_cases hv : v ∈ X
      · obtain ⟨y,hy,e⟩ := cross ⟨v,hv⟩
        rw [outs hu,ins ⟨_,hv⟩]
        exact ⟨u,rfl,y,⟨y,hy,rfl⟩,(e u hu hadj.symm).symm⟩
      · rw [outs hu,outs hv]
        exact ⟨u,rfl,v,rfl,hadj⟩
  · rcases hP with ⟨w,hw⟩ | ⟨v,x,hx,y,hy,hne⟩ | ⟨u,v,x,y,huv,hna,hx,hy,hxy⟩
    · left
      refine ⟨w,fun v hv => ?_⟩
      by_cases h : v ∈ X
      · rw [ins ⟨_,h⟩] at hv
        obtain ⟨z,hz,he⟩ := hv
        exact hw ⟨v,h⟩ ((Subtype.ext he : z = w) ▸ hz)
      · rw [outs h, Set.mem_singleton_iff] at hv
        exact h (hv ▸ w.property)
    · right; left
      refine ⟨v, x, ?_, y, ?_, fun h => hne (Subtype.ext h)⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
    · right; right
      refine ⟨u,v,x,y,fun h => huv (Subtype.ext h), hna, ?_, ?_,hxy⟩
      · rw [ins]; exact ⟨x,hx,rfl⟩
      · rw [ins]; exact ⟨y,hy,rfl⟩
  · intro v
    by_cases h : v ∈ X
    · obtain ⟨x,hx,e⟩ := color ⟨v,h⟩
      rw [ins ⟨_,h⟩]
      exact ⟨x,⟨x,hx,rfl⟩,e⟩
    · rw [outs h]
      exact ⟨v,rfl,rfl⟩

/-- A chain of finite connected layers, each containing every color.
The tails are connected and no edge skips a layer. -/
def H1 : Prop :=
  ∀ (V A : Type) [Countable V] [Finite A] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).Finite) →
    ∀ (c : V → A) (X : Set V), X.Infinite → (G.induce X).Connected →
    (∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a i, r (a,i) ∈ X ∧ G.Adj (r (a,i)) (r (a,i+1))) →
    (∃ T : ℕ → Set V, T 0 = X ∧ (∀ v, ∃ n, v ∉ T n) ∧
      ∀ i, T (i+1) ⊆ T i ∧ (G.induce (T i)).Connected ∧
        (T i \ T (i+1)).Finite ∧ (G.induce (T i \ T (i+1))).Connected ∧
        c '' (T i \ T (i+1)) = c '' X ∧
        ∀ x ∈ T (i+1), ∀ y, G.Adj x y → y ∈ T i) →
    ∀ P : Set V, P.Finite → P ⊆ X →
    ∃ B : X → Set X, IsSelfMinorModel (G.induce X) B ∧ IsProperModel (G.induce X) B ∧
      (∀ u : X, ∃ v ∈ B u, c u.val = c v.val) ∧ ∀ u : X, u.val ∈ P → u ∈ B u

/-- In each infinite region with finite boundary, every color is present
and two separated connected subregions can be found beyond any finite set. -/
def H2 : Prop :=
  ∀ (V A : Type) [Countable V] [Finite A] (G : SimpleGraph V),
    (∀ v, (G.neighborSet v).Finite) →
    ∀ (c : V → A) (X : Set V), X.Infinite → (G.induce X).Connected →
    let R := fun Y : Set V => Y.Infinite ∧ ∃ F : Set V, F.Finite ∧
      ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ F
    R X →
    (∀ Y ⊆ X, R Y → ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a i,
      r (a,i) ∈ Y ∧ G.Adj (r (a,i)) (r (a,i+1))) →
    (∀ Y ⊆ X, R Y → c '' Y = c '' X) →
    (∀ Y ⊆ X, R Y → ∀ F : Set V, F.Finite →
      ∃ U ⊆ Y \ F, ∃ W ⊆ Y \ F, R U ∧ R W ∧
        (G.induce U).Connected ∧ (G.induce W).Connected ∧ Disjoint U W ∧
        ∀ u ∈ U, ∀ w ∈ W, ¬G.Adj u w) →
    ∀ P : Set V, P.Finite → P ⊆ X →
    ∃ B : X → Set X, IsSelfMinorModel (G.induce X) B ∧ IsProperModel (G.induce X) B ∧
      (∀ u : X, ∃ v ∈ B u, c u.val = c v.val) ∧ ∀ u : X, u.val ∈ P → u ∈ B u

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1.H1 := by
  classical
  intro chain tree V A _ _ _ G loc pack c
  let R := fun Y : Set V => Y.Infinite ∧ ∃ F : Set V, F.Finite ∧
      ∀ x ∈ Y, ∀ y, G.Adj x y → y ∉ Y → y ∈ F
  have cut : ∀ X, R X ↔ X.Infinite ∧ ∃ F : Set V, F.Finite ∧
      ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ X → y ∈ F := fun _ => Iff.rfl
  have many (Y) (h : R Y) : ∀ m : ℕ, ∃ r : Fin m × ℕ ↪ V, ∀ a i,
      r (a,i) ∈ Y ∧ G.Adj (r (a,i)) (r (a,i+1)) := by
    obtain ⟨i,F,f,e⟩ := h
    exact pack Y i F f e
  have ray (Y) (h : R Y) : ∃ r : ℕ ↪ V, ∀ i, r i ∈ Y ∧ G.Adj (r i) (r (i+1)) := by
    obtain ⟨r,hr⟩ := many Y h 1
    exact ⟨⟨fun n => r (0,n),fun _ _ e => congrArg Prod.snd (r.injective e)⟩,hr 0⟩
  have start : R univ := ⟨infinite_univ,∅,finite_empty,fun _ _ _ _ no => (no trivial).elim⟩
  have chooseMin : ∃ n : ℕ, ∃ W, R W ∧ (c '' W).ncard = n := ⟨_,_,start,rfl⟩
  obtain ⟨W,rW,eq⟩ := Nat.find_spec chooseMin
  have uniform (Y) (s : Y ⊆ W) (h : R Y) : c '' Y = c '' W := by
    have le : (c '' W).ncard ≤ (c '' Y).ncard := by
      rw [eq]
      exact Nat.find_min' chooseMin ⟨Y,h,rfl⟩
    exact Set.eq_of_subset_of_ncard_le (image_mono s) le
  have finish (X : Set V) (rX : R X)
      (model : ∀ P : Set V, P.Finite → P ⊆ X →
        ∃ B : X → Set X, IsSelfMinorModel (G.induce X) B ∧ IsProperModel (G.induce X) B ∧
          (∀ u : X, ∃ v ∈ B u, c u.val = c v.val) ∧ ∀ u : X, u.val ∈ P → u ∈ B u) :
      ∃ D : V → Set V, IsSelfMinorModel G D ∧ IsProperModel G D ∧
        ∀ v, ∃ w ∈ D v, c v = c w := by
    obtain ⟨B,h,p,col,fix⟩ := model _ (interface G R cut loc rX) (fun _ hx => hx.1)
    apply lift_color G X h p c col
    intro u
    by_cases bd : ∃ v ∉ X, G.Adj u.val v
    · exact ⟨u,fix u ⟨u.property,bd⟩,fun _ _ e => e⟩
    obtain ⟨x,hx,_⟩ := col u
    exact ⟨x,hx,fun v hv e => (bd ⟨v,hv,e⟩).elim⟩
  by_cases thin : ∃ Z ⊆ W, R Z ∧ ∀ Y ⊆ Z, R Y → (Z \ Y).Finite
  · obtain ⟨Z,sz,rz,one⟩ := thin
    obtain ⟨X,sx,rx,cx,_⟩ := core G R cut ray rz
    have sub := sx.trans sz
    apply finish X rx
    apply chain V A G loc c X rx.1 cx (many X rx)
    refine layers G R cut ray loc c rx cx ?_ ?_
    · exact fun Y s h => (one _ (s.trans sx) h).subset (fun _ t => ⟨sx t.1,t.2⟩)
    · exact fun Y s h => (uniform Y (s.trans sub) h).trans (uniform X sub rx).symm
  · push Not at thin
    obtain ⟨X,sx,rx,cx,_⟩ := core G R cut ray rW
    apply finish X rx
    apply tree V A G loc c X rx.1 cx rx (fun Y _ => many Y)
    · exact fun Y s h => (uniform Y (s.trans sx) h).trans (uniform X sx rx).symm
    · intro Y s h
      exact fork G R cut ray loc h (fun Z t r => thin Z (t.trans (s.trans sx)) r)



end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H2_R1_H1_R1_H1_R1
