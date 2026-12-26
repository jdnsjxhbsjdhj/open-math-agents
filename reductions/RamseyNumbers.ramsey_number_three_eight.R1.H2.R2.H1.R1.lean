import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2
import Mathlib.Order.Preorder.Finite

-- Credit: @GTXFerrari

/-!
# A marked extremal problem for the five-neighbour test

Enlarge the independent marked set until it dominates. Then, keeping
it fixed, add edges outside it and remove edges across the cut, subject
to the Ramsey conditions and domination. A witness centred at a marked
vertex transfers backwards along both kinds of modification. This is
why an ordinary edge-maximal completion would not suffice here.

The two remaining tests ask for a collision at a marked vertex of degree
six. Their split reflects the fact that a seventh marked vertex forces
domination even without a separate hypothesis.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2_H1_R1
open Finset SimpleGraph
open scoped Classical

/-- Maximal independent sets of size five or six. Outside nonedges
must have a common neighbour. Any crossing edge whose unmarked
endpoint has a second marked neighbour must have an independent
six among the common nonneighbours of its endpoints. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 27)), G.CliqueFree 3 → Gᶜ.CliqueFree 8 →
    ∀ T : Finset (Fin 27), Gᶜ.IsClique T → 5 ≤ T.card → T.card ≤ 6 →
    (∀ x ∉ T, ∃ t ∈ T, G.Adj t x) →
    (∀ t ∈ T, (G.neighborFinset t).card ≤ 6) →
    (∀ x ∉ T, ∀ y ∉ T, x ≠ y → ¬G.Adj x y →
      ∃ z, G.Adj z x ∧ G.Adj z y) →
    (∀ x ∉ T, ∀ t ∈ T, G.Adj t x → (∃ u ∈ T, u ≠ t ∧ G.Adj u x) →
      ∃ A : Finset (Fin 27), A.card = 6 ∧ Gᶜ.IsClique A ∧
        ∀ a ∈ A, Gᶜ.Adj a t ∧ Gᶜ.Adj a x) →
    ∃ t ∈ T, (G.neighborFinset t).card = 6 ∧
      ∃ w ∈ G.neighborFinset t, ∃ x y, x ≠ y ∧ x ∉ T ∧ y ∉ T ∧
        ¬G.Adj t x ∧ ¬G.Adj t y ∧
        G.neighborFinset t ∩ G.neighborFinset x = {w} ∧
        G.neighborFinset t ∩ G.neighborFinset y = {w}

/-- A maximum independent set. The same tests use the tighter budget
of twenty outside vertices. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 27)), G.CliqueFree 3 → Gᶜ.CliqueFree 8 →
    ∀ T : Finset (Fin 27), Gᶜ.IsClique T → T.card = 7 →
    (∀ x ∉ T, ∃ t ∈ T, G.Adj t x) →
    (∀ t ∈ T, (G.neighborFinset t).card ≤ 6) →
    (∀ x ∉ T, ∀ y ∉ T, x ≠ y → ¬G.Adj x y →
      ∃ z, G.Adj z x ∧ G.Adj z y) →
    (∀ x ∉ T, ∀ t ∈ T, G.Adj t x → (∃ u ∈ T, u ≠ t ∧ G.Adj u x) →
      ∃ A : Finset (Fin 27), A.card = 6 ∧ Gᶜ.IsClique A ∧
        ∀ a ∈ A, Gᶜ.Adj a t ∧ Gᶜ.Adj a x) →
    ∃ t ∈ T, (G.neighborFinset t).card = 6 ∧
      ∃ w ∈ G.neighborFinset t, ∃ x y, x ≠ y ∧ x ∉ T ∧ y ∉ T ∧
        ¬G.Adj t x ∧ ¬G.Adj t y ∧
        G.neighborFinset t ∩ G.neighborFinset x = {w} ∧
        G.neighborFinset t ∩ G.neighborFinset y = {w}

section

private theorem enlarge (G : SimpleGraph (Fin 27)) (free : Gᶜ.CliqueFree 8)
    (T : Finset (Fin 27)) (ht : Gᶜ.IsClique T)
    (deg : ∀ v, (G.neighborFinset v \ T).card < 7) :
    ∃ U : Finset (Fin 27), T ⊆ U ∧ Gᶜ.IsClique U ∧ U.card ≤ 7 ∧
      (∀ x ∉ U, ∃ t ∈ U, G.Adj t x) ∧ (∀ t ∈ U, (G.neighborFinset t).card ≤ 6) := by
  obtain ⟨U,le,hu,maximal⟩ :=
    Finite.exists_le_maximal (p := fun S : Finset (Fin 27) => Gᶜ.IsClique S) (a := T) ht
  refine ⟨U,le,hu,?_,?_,?_⟩
  · by_contra! big
    exact (CliqueFree.mono (show 8 ≤ U.card by omega) free) U ⟨hu,rfl⟩
  · intro x hx
    by_contra h
    have hi : Gᶜ.IsClique (↑(insert x U) : Set (Fin 27)) := by
      rw [coe_insert]
      apply hu.insert
      intro t htu ne
      exact (compl_adj _ _ _).mpr ⟨ne,fun e => h ⟨t,htu,e.symm⟩⟩
    exact hx (maximal hi (subset_insert x U) (mem_insert_self x U))
  · intro t ht'
    apply Nat.le_trans _ (Nat.le_of_lt_succ (deg t))
    apply card_le_card
    intro x hx
    refine mem_sdiff.mpr ⟨hx,fun e => ?_⟩
    have adj := (G.mem_neighborFinset t x).mp hx
    exact ((compl_adj _ _ _).mp (hu ht' (le e) adj.ne)).2 adj

private theorem extremal (G : SimpleGraph (Fin 27)) (tri : G.CliqueFree 3)
    (free : Gᶜ.CliqueFree 8) (U : Finset (Fin 27)) (ind : Gᶜ.IsClique U)
    (dom : ∀ x ∉ U, ∃ t ∈ U, G.Adj t x) :
    ∃ H : SimpleGraph (Fin 27), H.CliqueFree 3 ∧ Hᶜ.CliqueFree 8 ∧ Hᶜ.IsClique U ∧
      (∀ x ∉ U, ∃ t ∈ U, H.Adj t x) ∧
      (∀ t ∈ U, ∀ x, H.Adj t x → G.Adj t x) ∧
      (∀ x ∉ U, ∀ y ∉ U, G.Adj x y → H.Adj x y) ∧
      (∀ J : SimpleGraph (Fin 27), H ≤ J → J.CliqueFree 3 →
        (∀ t ∈ U, ∀ x, J.Adj t x → H.Adj t x) → J ≤ H) ∧
      (∀ J : SimpleGraph (Fin 27), J ≤ H → Jᶜ.CliqueFree 8 →
        (∀ x ∉ U, ∃ t ∈ U, J.Adj t x) →
        (∀ x ∉ U, ∀ y ∉ U, H.Adj x y → J.Adj x y) → H ≤ J) := by
  let score (J : SimpleGraph (Fin 27)) := (univ : Finset (Fin 27 × Fin 27)).filter
    (fun p => (p.1 ∈ U ∧ ¬J.Adj p.1 p.2) ∨ (p.1 ∉ U ∧ p.2 ∉ U ∧ J.Adj p.1 p.2))
  have cmp (A B : SimpleGraph (Fin 27)) :
      score A ⊆ score B ↔
        (∀ t ∈ U, ∀ x, B.Adj t x → A.Adj t x) ∧
        (∀ x ∉ U, ∀ y ∉ U, A.Adj x y → B.Adj x y) := by
    constructor
    · intro sub
      constructor
      · intro t ht x e
        by_contra h
        have m : (t,x) ∈ score A := mem_filter.mpr ⟨mem_univ _,Or.inl ⟨ht,h⟩⟩
        exact (mem_filter.mp (sub m)).2.elim (fun a => a.2 e) (fun a => a.1 ht)
      · intro x hx y hy e
        have m : (x,y) ∈ score A := mem_filter.mpr ⟨mem_univ _,Or.inr ⟨hx,hy,e⟩⟩
        exact (mem_filter.mp (sub m)).2.elim (fun a => (hx a.1).elim) (fun a => a.2.2)
    · rintro ⟨cross,out⟩ ⟨x,y⟩ h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp h).2 with ⟨hx,e⟩|⟨hx,hy,e⟩
      · exact Or.inl ⟨hx,fun a => e (cross x hx y a)⟩
      · exact Or.inr ⟨hx,hy,out x hx y hy e⟩
  let P (s : Finset (Fin 27 × Fin 27)) :=
    ∃ J : SimpleGraph (Fin 27), J.CliqueFree 3 ∧ Jᶜ.CliqueFree 8 ∧
      (∀ x ∉ U, ∃ t ∈ U, J.Adj t x) ∧ score J = s
  obtain ⟨s,le,⟨H,htri,hfree,hdom,rfl⟩,maximal⟩ :=
    Finite.exists_le_maximal (p := P) (a := score G) ⟨G,tri,free,dom,rfl⟩
  obtain ⟨cross,out⟩ := (cmp G H).mp le
  have hi : Hᶜ.IsClique U := by
    intro t ht u hu ne
    exact (compl_adj _ _ _).mpr ⟨ne,fun e =>
      ((compl_adj _ _ _).mp (ind ht hu ne)).2 (cross t ht u e)⟩
  refine ⟨H,htri,hfree,hi,hdom,cross,out,?_,?_⟩
  · intro J hj tj matchU
    have le' := (cmp H J).mpr ⟨matchU,fun _ _ _ _ a => hj a⟩
    have jf : Jᶜ.CliqueFree 8 := by
      intro W w
      exact hfree W ⟨w.1.mono (compl_le_compl hj),w.2⟩
    have jd : ∀ x ∉ U, ∃ t ∈ U, J.Adj t x := by
      intro x hx
      obtain ⟨t,ht,a⟩ := hdom x hx
      exact ⟨t,ht,hj a⟩
    have rev := (cmp J H).mp (maximal ⟨J,tj,jf,jd,rfl⟩ le')
    intro x y e
    by_cases hx : x ∈ U
    · exact matchU x hx y e
    by_cases hy : y ∈ U
    · exact (matchU y hy x e.symm).symm
    exact rev.2 x hx y hy e
  · intro J hj jf jd matchX
    have le' := (cmp H J).mpr ⟨fun _ _ _ a => hj a,matchX⟩
    have tj : J.CliqueFree 3 := fun W w => htri W ⟨w.1.mono hj,w.2⟩
    have rev := (cmp J H).mp (maximal ⟨J,tj,jf,jd,rfl⟩ le')
    intro x y e
    by_cases hx : x ∈ U
    · exact rev.1 x hx y e
    by_cases hy : y ∈ U
    · exact (rev.1 y hy x e.symm).symm
    exact matchX x hx y hy e


/-- If adding one edge creates a forbidden clique, its other vertices
form a smaller clique of common neighbours in the original graph.
We use this for triangles and for eights in the complement. -/
private theorem newClique (G : SimpleGraph (Fin 27)) (n : ℕ)
    (h : G.CliqueFree (n+2)) (x y : Fin 27) (ne : x ≠ y)
    (bad : ¬(G ⊔ edge x y).CliqueFree (n+2)) :
    ∃ A : Finset (Fin 27), A.card = n ∧ G.IsClique A ∧
      ∀ a ∈ A, G.Adj a x ∧ G.Adj a y := by
  unfold CliqueFree at bad
  push Not at bad
  obtain ⟨W,cl,c⟩ := bad
  have inside : x ∈ W ∧ y ∈ W := by
    by_contra no
    apply h W
    refine ⟨?_,c⟩
    intro a ha b hb ab
    rcases (sup_adj _ _ _ _).mp (cl ha hb ab) with e|e
    · exact e
    rcases ((edge_adj _ _ _ _).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (no ⟨ha,hb⟩).elim
    · exact (no ⟨hb,ha⟩).elim
  let A := (W.erase x).erase y
  have keep (a) (ha : a ∈ A) (b) (hb : b ∈ W) (ab : a ≠ b) : G.Adj a b := by
    obtain ⟨ay,m⟩ := mem_erase.mp ha
    obtain ⟨ax,ma⟩ := mem_erase.mp m
    rcases (sup_adj _ _ _ _).mp (cl ma hb ab) with e|e
    · exact e
    exact (((edge_adj _ _ _ _).mp e).1.elim (fun u => ax u.1) (fun u => ay u.1)).elim
  refine ⟨A,?_,?_,?_⟩
  · have my := mem_erase.mpr ⟨ne.symm,inside.2⟩
    unfold A
    rw [card_erase_of_mem my,card_erase_of_mem inside.1,c]
    omega
  · intro a ha b hb ab
    exact keep a ha b (mem_erase.mp (mem_erase.mp hb).2).2 ab
  · intro a ha
    exact ⟨keep a ha x inside.1 (mem_erase.mp (mem_erase.mp ha).2).1,
      keep a ha y inside.2 (mem_erase.mp ha).1⟩

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2.H1 := by
  intro small full G tri free T ind lo _ deg
  obtain ⟨U,le,hu,upper,dom,d⟩ := enlarge G free T ind deg
  obtain ⟨H,ht,hf,hi,hd,cross,out,add,drop⟩ := extremal G tri free U hu dom
  have bound (t) (mt : t ∈ U) : (H.neighborFinset t).card ≤ 6 := by
    apply le_trans _ (d t mt)
    apply card_le_card
    intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact cross t mt x hx
  have sat : ∀ x ∉ U, ∀ y ∉ U, x ≠ y → ¬H.Adj x y →
      ∃ z, H.Adj z x ∧ H.Adj z y := by
    intro x hx y hy ne miss
    have bad : ¬(H ⊔ edge x y).CliqueFree 3 := by
      intro ok
      have fix : ∀ t ∈ U, ∀ a, (H ⊔ edge x y).Adj t a → H.Adj t a := by
        intro t mt a adj
        rcases (sup_adj _ _ _ _).mp adj with e|e
        · exact e
        rcases ((edge_adj _ _ _ _).mp e).1 with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact (hx mt).elim
        · exact (hy mt).elim
      exact miss (add _ le_sup_left ok fix
        ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))))
    obtain ⟨A,c,_,p⟩ := newClique H 1 ht x y ne bad
    obtain ⟨z,rfl⟩ := card_eq_one.mp c
    exact ⟨z,p z (mem_singleton_self _)⟩
  have tight : ∀ x ∉ U, ∀ t ∈ U, H.Adj t x → (∃ u ∈ U, u ≠ t ∧ H.Adj u x) →
      ∃ A : Finset (Fin 27), A.card = 6 ∧ Hᶜ.IsClique A ∧
        ∀ a ∈ A, Hᶜ.Adj a t ∧ Hᶜ.Adj a x := by
    rintro x _ t mt adj ⟨u,mu,ne,e⟩
    apply newClique _ 6 hf t x adj.ne
    let J := (Hᶜ ⊔ edge t x)ᶜ
    have sub : J ≤ H := by
      simp [J]
    have keep (a b) (ab : H.Adj a b) (left : a ≠ t ∨ b ≠ x) (right : a ≠ x ∨ b ≠ t) :
        J.Adj a b := by
      refine (compl_adj _ _ _).mpr ⟨ab.ne,?_⟩
      intro f
      rcases (sup_adj _ _ _ _).mp f with h|h
      · exact ((compl_adj _ _ _).mp h).2 ab
      rcases ((edge_adj _ _ _ _).mp h).1 with h|h
      · exact left.elim (fun p => p h.1) (fun p => p h.2)
      · exact right.elim (fun p => p h.1) (fun p => p h.2)
    have jd : ∀ a ∉ U, ∃ b ∈ U, J.Adj b a := by
      intro a ha
      by_cases eq : a = x
      · subst a
        exact ⟨u,mu,keep _ _ e (.inl ne) (.inl e.ne)⟩
      obtain ⟨b,mb,ba⟩ := hd a ha
      exact ⟨b,mb,keep _ _ ba (.inr eq) (.inr (fun f => ha (f.symm ▸ mt)))⟩
    have matchX : ∀ a ∉ U, ∀ b ∉ U, H.Adj a b → J.Adj a b := by
      intro a ha b hb ab
      exact keep a b ab (.inl (fun f => ha (f.symm ▸ mt))) (.inr (fun f => hb (f.symm ▸ mt)))
    intro ok
    have jfree : Jᶜ.CliqueFree 8 := by simpa [J] using ok
    have f := drop J sub jfree jd matchX adj
    exact ((compl_adj _ _ _).mp f).2
      ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,adj.ne⟩)))
  have collision : ∃ t ∈ U, (H.neighborFinset t).card = 6 ∧
      ∃ w ∈ H.neighborFinset t, ∃ x y, x ≠ y ∧ x ∉ U ∧ y ∉ U ∧
        ¬H.Adj t x ∧ ¬H.Adj t y ∧
        H.neighborFinset t ∩ H.neighborFinset x = {w} ∧
        H.neighborFinset t ∩ H.neighborFinset y = {w} := by
    by_cases h : U.card = 7
    · exact full H ht hf U hi h hd bound sat tight
    exact small H ht hf U hi (le_trans lo (card_le_card le)) (by omega) hd bound sat tight
  obtain ⟨t,mt,c,w,hw,x,y,xy,bx,by',tx,ty,ix,iy⟩ := collision
  let A := (H.neighborFinset t).erase w
  have avoid (z) (hz : z ∈ H.neighborFinset t) : z ∉ U := by
    have e := (H.mem_neighborFinset t z).mp hz
    exact fun m => ((compl_adj _ _ _).mp (hi mt m e.ne)).2 e
  refine ⟨t,A,?_,?_,?_⟩
  · intro a ha
    have h := (mem_erase.mp ha).2
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr
      (cross t mt a ((H.mem_neighborFinset t a).mp h)),fun m => avoid a h (le m)⟩
  · simp [A,card_erase_of_mem hw,c]
  · have ew := (H.mem_neighborFinset _ _).mp hw
    have wx : w ≠ x := fun h => tx (h ▸ ew)
    have wy : w ≠ y := fun h => ty (h ▸ ew)
    have triple : ({w,x,y} : Finset (Fin 27)).card = 3 := by simp [wx,wy,xy]
    rw [← triple]
    apply card_le_card
    have good (z) (bz : z ∉ U) (az : z ∉ A)
        (nz : ∀ a ∈ A, ¬H.Adj z a) :
        z ∈ univ.filter (fun u => u ∉ T ∧ u ∉ A ∧ ∀ a ∈ A, ¬G.Adj u a) := by
      refine mem_filter.mpr ⟨mem_univ _,fun m => bz (le m),az,?_⟩
      exact fun a ha e => nz a ha (out z bz a (avoid a (mem_erase.mp ha).2) e)
    have single (z) (iz : H.neighborFinset t ∩ H.neighborFinset z = {w}) :
        ∀ a ∈ A, ¬H.Adj z a := by
      intro a ha e
      obtain ⟨ne,m⟩ := mem_erase.mp ha
      have ha' := mem_inter.mpr ⟨m,(H.mem_neighborFinset z a).mpr e⟩
      exact ne (mem_singleton.mp (iz ▸ ha'))
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · apply good _ (avoid _ hw) (notMem_erase _ _)
      intro a ha
      obtain ⟨ne,m⟩ := mem_erase.mp ha
      exact H.isIndepSet_neighborSet_of_triangleFree ht t ew
        ((H.mem_neighborFinset t a).mp m) (Ne.symm ne)
    · exact good _ bx (fun m => tx ((H.mem_neighborFinset t _).mp (mem_erase.mp m).2)) (single _ ix)
    · exact good _ by' (fun m => ty ((H.mem_neighborFinset t _).mp (mem_erase.mp m).2)) (single _ iy)

end

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2_H1_R1
