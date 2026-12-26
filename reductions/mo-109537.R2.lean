import OMAStatements.S_mo_109537

-- Credit: @EosSinope
-- Source: https://mathoverflow.net/q/109537
-- Credit: @TheBeems for horizontal_mean_eq in mo-109537.R1 (#285706)

open OMA.S_mo_109537 Filter Finset
open scoped Classical

/-!
# A sparse pinning criterion for the signed pivotal problem

The finite single-edge calculation builds on the contact identity in
https://github.com/EosSinope/lean-proofs/tree/7a612922f8684dc05c98499648866c86e8a08485/Proofs/Percolation

Replace a uniformly chosen set of k horizontal edges by eastward arrows,
regardless of their old states. All other bonds retain their original
undirected states. B(k) is the new crossing probability divided by the old.
For M horizontal bonds the signed mean is exactly M (B(1) - 1).
Under submultiplicativity, B(k) ≥ exp(c) implies mean ≥ M c/k.
The two assumptions below concern the shape and the scale of this response.
Neither has been established in general.
-/

namespace OMA.R_mo_109537_R2

/-- Proportional gains are submultiplicative at each sufficiently large size. -/
def H1 : Prop :=
  let volume := fun (w h : ℕ) =>
    ((univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
        (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)).card
  let boost := fun (w h k : ℕ) =>
    let states := (grid w h).edgeFinset.powerset
    let east := (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
      (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
    let hit := fun (ω : Configuration w h) (S : Finset (Vertex w h × Vertex w h)) =>
      ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun u v =>
          ((openGraph ω).Adj u v ∧ (v,u) ∉ S) ∨ (u,v) ∈ S) l r
    (∑ S ∈ east.powersetCard k, ((states.filter fun ω => hit ω S).card : ℝ)) /
      (((east.powersetCard k).card : ℝ) * (states.filter Crosses).card)
  ∀ a : ℝ, 1 ≤ a → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n : ℝ)⌋₊
      ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ volume w n →
        boost w n (i+j) ≤ boost w n i * boost w n j

/-- A fixed proportional gain is achievable at arbitrarily low positive density. -/
def H2 : Prop :=
  let volume := fun (w h : ℕ) =>
    ((univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
        (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)).card
  let boost := fun (w h k : ℕ) =>
    let states := (grid w h).edgeFinset.powerset
    let east := (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
      (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
    let hit := fun (ω : Configuration w h) (S : Finset (Vertex w h × Vertex w h)) =>
      ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun u v =>
          ((openGraph ω).Adj u v ∧ (v,u) ∉ S) ∨ (u,v) ∈ S) l r
    (∑ S ∈ east.powersetCard k, ((states.filter fun ω => hit ω S).card : ℝ)) /
      (((east.powersetCard k).card : ℝ) * (states.filter Crosses).card)
  ∀ a : ℝ, 1 ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let w := ⌊a * (n : ℝ)⌋₊
      ∃ k : ℕ, 0 < k ∧ k ≤ volume w n ∧ (k : ℝ) ≤ ε * volume w n ∧
        Real.exp c ≤ boost w n k

section SingleBond

set_option maxHeartbeats 1800000 in
private theorem all_total (w h : ℕ) :
    let states := (grid w h).edgeFinset.powerset
    let win := states.filter Crosses
    let east := (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
      (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
    (∑ e ∈ east, ((states.filter fun ω => ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
      Relation.ReflTransGen (fun a b =>
        ((openGraph ω).Adj a b ∧ (b,a) ∉ ({(e.1,e.2)} : Finset _)) ∨
        (a,b) ∈ ({(e.1,e.2)} : Finset _)) l r).card : ℤ)) =
    (east.card : ℤ) * win.card + ∑ ω ∈ win, ∑ u : Vertex w h, ∑ v : Vertex w h,
      if OrientedPivotal ω u v then
        if u.1.val < v.1.val then 1 else if v.1.val < u.1.val then -1 else 0
      else 0 := by
  intro states win east
  let Touch (ω : Configuration w h) (u v : Vertex w h) : Prop :=
    (grid w h).Adj u v ∧ ¬ Crosses ω ∧
    (∃ l : Vertex w h, l.1.val = 0 ∧ (openGraph ω).Reachable l u) ∧
    (∃ r : Vertex w h, r.1.val = w ∧ (openGraph ω).Reachable v r)

  have closed_of_touch {ω : Configuration w h} {u v : Vertex w h}
      (ht : Touch ω u v) : s(u,v) ∉ ω := by
    obtain ⟨adj, nc, ⟨l, hl, lu⟩, r, hr, vr⟩ := ht
    intro e
    have uv : (openGraph ω).Adj u v :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨e, adj.ne⟩
    exact nc ⟨l, r, hl, hr, (lu.trans uv.reachable).trans vr⟩

  have cross_of_touch {ω : Configuration w h} {u v : Vertex w h}
      (ht : Touch ω u v) : Crosses (insert s(u,v) ω) := by
    obtain ⟨adj, _, ⟨l, hl, lu⟩, r, hr, vr⟩ := ht
    have uv : (openGraph (insert s(u,v) ω)).Adj u v :=
      (SimpleGraph.fromEdgeSet_adj _).mpr ⟨show s(u,v) ∈ insert s(u,v) ω from mem_insert_self _ _, adj.ne⟩
    have sub : openGraph ω ≤ openGraph (insert s(u,v) ω) :=
      SimpleGraph.fromEdgeSet_mono (by intro a ha; exact Finset.mem_insert_of_mem ha)
    exact ⟨l, r, hl, hr, ((lu.mono sub).trans uv.reachable).trans (vr.mono sub)⟩

  have oriented_sum (u v : Vertex w h) (b : ℤ) :
      (∑ ω ∈ (grid w h).edgeFinset.powerset.filter Crosses,
         if OrientedPivotal ω u v then b else 0) =
      ∑ ω ∈ (grid w h).edgeFinset.powerset, if Touch ω u v then b else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun ω _ => ω.erase s(u,v)) (fun ω _ => insert s(u,v) ω)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ω hω
      obtain ⟨h0, hp⟩ := mem_filter.mp hω
      have hs := mem_powerset.mp (mem_filter.mp h0).1
      have adj : (grid w h).Adj u v := SimpleGraph.mem_edgeFinset.mp (hs hp.1)
      exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), adj, hp.2⟩
    · intro ω hω
      obtain ⟨h0, ht⟩ := mem_filter.mp hω
      have he : s(u,v) ∈ (grid w h).edgeFinset := SimpleGraph.mem_edgeFinset.mpr ht.1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset he (mem_powerset.mp h0)), cross_of_touch ht⟩, ?_⟩
      unfold OrientedPivotal
      rw [erase_insert (closed_of_touch ht)]
      exact ⟨mem_insert_self _ _, ht.2⟩
    · intro ω hω
      exact insert_erase (mem_filter.mp hω).2.1
    · intro ω hω
      exact erase_insert (closed_of_touch (mem_filter.mp hω).2)

  have pin_one (ω : Configuration w h) (u v : Vertex w h)
      (adj : (grid w h).Adj u v) :
      (∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun a b =>
          ((openGraph ω).Adj a b ∧ (b,a) ∉ ({(u,v)} : Finset _)) ∨
          (a,b) ∈ ({(u,v)} : Finset _)) l r) ↔
      Crosses (ω.erase s(u,v)) ∨ Touch (ω.erase s(u,v)) u v := by
    let σ := ω.erase s(u,v)
    let R := fun a b => (openGraph σ).Adj a b ∨ (a,b) = (u,v)
    have he (a b : Vertex w h) :
        (((openGraph ω).Adj a b ∧ (b,a) ∉ ({(u,v)} : Finset _)) ∨
          (a,b) ∈ ({(u,v)} : Finset _)) ↔ R a b := by
      simp only [R, σ, openGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
        mem_singleton, mem_erase, ne_eq, Sym2.eq_iff, Prod.mk.injEq]
      grind
    simp_rw [he]
    have sub : (openGraph σ).Adj ≤ R := fun _ _ e => Or.inl e
    constructor
    · rintro ⟨l,r,hl,hr,p⟩
      by_cases ok : Crosses σ
      · exact Or.inl ok
      have paths (x : Vertex w h) (q : Relation.ReflTransGen R l x) :
          (openGraph σ).Reachable l x ∨
            ((openGraph σ).Reachable l u ∧ (openGraph σ).Reachable v x) := by
        induction q with
        | refl => exact Or.inl .rfl
        | @tail x y _ step ih =>
          rcases step with a | b
          · rcases ih with lx | ⟨lu, vx⟩
            · exact Or.inl (lx.trans a.reachable)
            · exact Or.inr ⟨lu, vx.trans a.reachable⟩
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
            exact Or.inr ⟨ih.elim id And.left, .rfl⟩
      obtain ⟨lu,vr⟩ := (paths r p).resolve_left (fun lr => ok ⟨l,r,hl,hr,lr⟩)
      exact Or.inr ⟨adj,ok,⟨l,hl,lu⟩,r,hr,vr⟩
    · rintro (⟨l,r,hl,hr,p⟩ | ⟨_,_,⟨l,hl,lu⟩,r,hr,vr⟩)
      · rw [SimpleGraph.reachable_iff_reflTransGen] at p
        exact ⟨l,r,hl,hr,Relation.ReflTransGen.mono sub _ _ p⟩
      · have step : Relation.ReflTransGen R u v := .single (Or.inr rfl)
        rw [SimpleGraph.reachable_iff_reflTransGen] at lu vr
        exact ⟨l,r,hl,hr,((Relation.ReflTransGen.mono sub _ _ lu).trans step).trans
          (Relation.ReflTransGen.mono sub _ _ vr)⟩

  have pin_change (ω : Configuration w h) (u v : Vertex w h)
      (adj : (grid w h).Adj u v) :
      (if (∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun a b =>
          ((openGraph ω).Adj a b ∧ (b,a) ∉ ({(u,v)} : Finset _)) ∨
          (a,b) ∈ ({(u,v)} : Finset _)) l r) then (1:ℤ) else 0) =
      (if Crosses ω then 1 else 0) + (if Touch ω u v then 1 else 0) -
        (if OrientedPivotal ω v u then 1 else 0) := by
    simp only [pin_one _ _ _ adj]
    by_cases e : s(u,v) ∈ ω
    · have nt : ¬Touch ω u v := fun h => closed_of_touch h e
      have force : Crosses ω ↔ Crosses (ω.erase s(u,v)) ∨
          Touch (ω.erase s(u,v)) u v ∨ Touch (ω.erase s(u,v)) v u := by
        let σ := ω.erase s(u,v)
        have sub : openGraph σ ≤ openGraph ω :=
          SimpleGraph.fromEdgeSet_mono (erase_subset _ _)
        constructor
        · rintro ⟨l,r,hl,hr,p⟩
          by_cases ok : Crosses σ
          · exact Or.inl ok
          rw [SimpleGraph.reachable_iff_reflTransGen] at p
          have paths (x : Vertex w h) (q : Relation.ReflTransGen (openGraph ω).Adj l x) :
              (openGraph σ).Reachable l x ∨
              ((openGraph σ).Reachable l u ∧ (openGraph σ).Reachable v x) ∨
              ((openGraph σ).Reachable l v ∧ (openGraph σ).Reachable u x) := by
            induction q with
            | refl => exact Or.inl .rfl
            | @tail x y _ step ih =>
              obtain ⟨a,b⟩ := SimpleGraph.fromEdgeSet_adj _ |>.mp step
              by_cases same : s(x,y) = s(u,v)
              · rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                · rcases ih with lx | ⟨lu,_⟩ | ⟨lv,_⟩
                  · exact Or.inr (Or.inl ⟨lx,.rfl⟩)
                  · exact Or.inr (Or.inl ⟨lu,.rfl⟩)
                  · exact Or.inl lv
                · rcases ih with lx | ⟨lu,_⟩ | ⟨lv,_⟩
                  · exact Or.inr (Or.inr ⟨lx,.rfl⟩)
                  · exact Or.inl lu
                  · exact Or.inr (Or.inr ⟨lv,.rfl⟩)
              · have xy : (openGraph σ).Adj x y :=
                  (SimpleGraph.fromEdgeSet_adj _).mpr ⟨mem_erase.mpr ⟨same,a⟩,b⟩
                rcases ih with lx | ⟨lu,vx⟩ | ⟨lv,ux⟩
                · exact Or.inl (lx.trans xy.reachable)
                · exact Or.inr (Or.inl ⟨lu,vx.trans xy.reachable⟩)
                · exact Or.inr (Or.inr ⟨lv,ux.trans xy.reachable⟩)
          rcases paths r p with lr | ⟨lu,vr⟩ | ⟨lv,ur⟩
          · exact Or.inl ⟨l,r,hl,hr,lr⟩
          · exact Or.inr (Or.inl ⟨adj,ok,⟨l,hl,lu⟩,r,hr,vr⟩)
          · exact Or.inr (Or.inr ⟨adj.symm,ok,⟨l,hl,lv⟩,r,hr,ur⟩)
        · rintro (⟨l,r,hl,hr,p⟩ | hit | hit)
          · exact ⟨l,r,hl,hr,p.mono sub⟩
          · simpa only [insert_erase e] using cross_of_touch hit
          · simpa only [Sym2.eq_swap (a := v) (b := u), insert_erase e] using cross_of_touch hit
      have ex : Touch (ω.erase s(u,v)) u v → ¬ Touch (ω.erase s(u,v)) v u := by
        rintro ⟨_,nc,⟨l,hl,lu⟩,_⟩ ⟨_,_,_,r,hr,ur⟩
        exact nc ⟨l,r,hl,hr,lu.trans ur⟩
      have piv : OrientedPivotal ω v u ↔ Touch (ω.erase s(u,v)) v u := by
        unfold OrientedPivotal Touch
        rw [Sym2.eq_swap (a := v) (b := u)]
        simp only [e,adj.symm,true_and]
      have nex : Touch (ω.erase s(u,v)) v u → ¬ Crosses (ω.erase s(u,v)) := fun h => h.2.1
      simp only [piv, force, if_neg nt]
      split_ifs <;> first | decide | grind
    · have np : ¬ OrientedPivotal ω v u := fun h => e (by rw [Sym2.eq_swap]; exact h.1)
      have nc : Touch ω u v → ¬ Crosses ω := fun h => h.2.1
      simp only [erase_eq_of_notMem e, if_neg np]
      split_ifs <;> first | decide | grind

  have single_total (u v : Vertex w h) (adj : (grid w h).Adj u v) :
      let states := (grid w h).edgeFinset.powerset
      let win := states.filter Crosses
      ((states.filter fun ω => ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun a b =>
          ((openGraph ω).Adj a b ∧ (b,a) ∉ ({(u,v)} : Finset _)) ∨
          (a,b) ∈ ({(u,v)} : Finset _)) l r).card : ℤ) =
      (win.card : ℤ) + (∑ ω ∈ win, if OrientedPivotal ω u v then 1 else 0) -
        (∑ ω ∈ win, if OrientedPivotal ω v u then 1 else 0) := by
    intro states win
    have hp (ω : Configuration w h) (p : OrientedPivotal ω v u) : Crosses ω := by
      have h : Touch (ω.erase s(v,u)) v u := ⟨adj.symm,p.2⟩
      simpa only [insert_erase p.1] using cross_of_touch h
    have total : (∑ ω ∈ win, if OrientedPivotal ω v u then (1:ℤ) else 0) =
        ∑ ω ∈ states, if OrientedPivotal ω v u then (1:ℤ) else 0 := by
      unfold win
      rw [sum_filter]
      refine sum_congr rfl fun ω _ => ?_
      by_cases h : OrientedPivotal ω v u
      · simp [h,hp _ h]
      · simp [h]
    have sums := sum_congr (s₂ := states) rfl (fun ω _ => pin_change ω u v adj)
    rw [sum_sub_distrib,sum_add_distrib, sum_boole, sum_boole] at sums
    rw [total]
    exact sums.trans (by rw [oriented_sum u v 1])
  let f (ω : Configuration w h) (a b : Vertex w h) : ℤ :=
    if OrientedPivotal ω a b then 1 else 0
  have step (e : Vertex w h × Vertex w h) (he : e ∈ east) :=
    single_total e.1 e.2 (mem_filter.mp he).2.1
  refine (sum_congr rfl step).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,add_sub_assoc]
  congr 1
  have applyEast (g : Vertex w h → Vertex w h → ℤ) :
      ∑ e ∈ east, g e.1 e.2 =
        ∑ u, ∑ v, if (grid w h).Adj u v ∧ u.1.val < v.1.val then g u v else 0 := by
    unfold east
    rw [sum_filter,sum_product]
  change (∑ e ∈ east, ∑ ω ∈ win, f ω e.1 e.2) -
    (∑ e ∈ east, ∑ ω ∈ win, f ω e.2 e.1) = _
  rw [sum_comm, sum_comm (s := east), ← sum_sub_distrib]
  refine sum_congr rfl fun ω hω => ?_
  rw [applyEast (f ω), applyEast (fun u v => f ω v u)]
  rw [sum_comm (f := fun u v => if (grid w h).Adj u v ∧ u.1.val < v.1.val
      then f ω v u else (0 : ℤ)), ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases p : OrientedPivotal ω u v
  · have a : (grid w h).Adj u v :=
      SimpleGraph.mem_edgeFinset.mp (mem_powerset.mp (mem_filter.mp hω).1 p.1)
    simp only [f,p,a,a.symm,true_and,if_true]
    split_ifs <;> first | decide | omega
  · simp [f,p]

-- The horizontal reflection argument is from mo-109537.R1.
set_option maxHeartbeats 800000 in
private theorem horizontal_mean_eq (w h : ℕ) :
    expectedSignedCount w h = (by
      classical
      let crossings := (grid w h).edgeFinset.powerset.filter (fun ω => Crosses ω)
      exact (∑ ω ∈ crossings, ((∑ u : Vertex w h, ∑ v : Vertex w h,
        if OrientedPivotal ω u v then
          if u.1.val < v.1.val then (1 : ℤ)
          else if v.1.val < u.1.val then -1 else 0
        else 0 : ℤ) : ℝ)) / (crossings.card : ℝ)) := by
  classical
  let ρ : Vertex w h ≃ Vertex w h := (Equiv.refl _).prodCongr Fin.revPerm
  let edge : Sym2 (Vertex w h) ↪ Sym2 (Vertex w h) := ρ.toEmbedding.sym2Map
  let reflect (ω : Configuration w h) := ω.map edge
  let crossings := (grid w h).edgeFinset.powerset.filter (fun ω => Crosses ω)
  have hfst (u : Vertex w h) : (ρ u).1.val = u.1.val := rfl
  have hinv (u : Vertex w h) : ρ (ρ u) = u :=
    Prod.ext rfl (Fin.rev_rev _)
  have hmap (u v : Vertex w h) : edge s(u, v) = s(ρ u, ρ v) := rfl
  have hedgeInv (e : Sym2 (Vertex w h)) : edge (edge e) = e := by
    induction e using Sym2.inductionOn with
    | hf u v => simp only [hmap, hinv]
  have hreflectInv (ω : Configuration w h) : reflect (reflect ω) = ω := by
    ext e
    have he : edge (edge e) ∈ reflect (reflect ω) ↔ e ∈ ω :=
      (Finset.mem_map' edge).trans (Finset.mem_map' edge)
    simpa only [hedgeInv] using he
  have hmem (ω : Configuration w h) (u v : Vertex w h) :
      s(ρ u, ρ v) ∈ reflect ω ↔ s(u, v) ∈ ω :=
    show edge s(u, v) ∈ ω.map edge ↔ s(u, v) ∈ ω from Finset.mem_map' edge
  have herase (ω : Configuration w h) (u v : Vertex w h) :
      reflect (ω.erase s(u, v)) = (reflect ω).erase s(ρ u, ρ v) :=
    Finset.map_erase edge ω s(u, v)
  have hreach (ω : Configuration w h) (u v : Vertex w h) :
      (openGraph (reflect ω)).Reachable (ρ u) (ρ v) ↔ (openGraph ω).Reachable u v := by
    let iso : (openGraph ω) ≃g (openGraph (reflect ω)) :=
      { ρ with
        map_rel_iff' := by
          intro a b
          simp only [openGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
            hmem, ne_eq, ρ.injective.eq_iff] }
    exact SimpleGraph.Iso.reachable_iff (φ := iso)
  have hcross (ω : Configuration w h) : Crosses (reflect ω) ↔ Crosses ω := by
    unfold Crosses
    refine ρ.surjective.exists₂.trans ?_
    simp only [hfst, hreach]
  have hleft (ω : Configuration w h) (u : Vertex w h) :
      (∃ l : Vertex w h, l.1.val = 0 ∧ (openGraph (reflect ω)).Reachable l (ρ u)) ↔
        ∃ l : Vertex w h, l.1.val = 0 ∧ (openGraph ω).Reachable l u := by
    refine ρ.surjective.exists.trans ?_
    simp only [hfst, hreach]
  have hright (ω : Configuration w h) (v : Vertex w h) :
      (∃ r : Vertex w h, r.1.val = w ∧ (openGraph (reflect ω)).Reachable (ρ v) r) ↔
        ∃ r : Vertex w h, r.1.val = w ∧ (openGraph ω).Reachable v r := by
    refine ρ.surjective.exists.trans ?_
    simp only [hfst, hreach]
  have hpiv (ω : Configuration w h) (u v : Vertex w h) :
      OrientedPivotal (reflect ω) (ρ u) (ρ v) ↔ OrientedPivotal ω u v := by
    unfold OrientedPivotal
    simp only [← herase, hmem, hcross, hleft, hright]

  have hsumRev (i : Fin (h + 1)) : i.rev.val + i.val = h := by
    have hi := i.isLt
    rw [Fin.val_rev]
    omega
  have hadj (u v : Vertex w h) : (grid w h).Adj (ρ u) (ρ v) ↔ (grid w h).Adj u v := by
    have hd : Nat.dist u.2.rev.val v.2.rev.val = Nat.dist u.2.val v.2.val := by
      rw [Nat.dist_comm u.2.val v.2.val]
      exact Nat.dist_eq_intro ((hsumRev u.2).trans (hsumRev v.2).symm)
    change Nat.dist u.1.val v.1.val + Nat.dist u.2.rev.val v.2.rev.val = 1 ↔
      Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
    rw [hd]
  have hedgeGrid (e : Sym2 (Vertex w h)) :
      edge e ∈ (grid w h).edgeFinset ↔ e ∈ (grid w h).edgeFinset := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      simpa only [hmap, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj u v
  have hclosed (ω : Configuration w h) (hω : ω ∈ crossings) : reflect ω ∈ crossings := by
    have hω' : ω ∈ (grid w h).edgeFinset.powerset ∧ Crosses ω := Finset.mem_filter.mp hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (hcross ω).mpr hω'.2⟩
    intro e he
    change e ∈ ω.map edge at he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    exact (hedgeGrid f).mpr ((Finset.mem_powerset.mp hω'.1) hf)

  let radial (ω : Configuration w h) (u v : Vertex w h) : ℤ :=
    if OrientedPivotal ω u v then
      if squaredRadius u < squaredRadius v then 1 else -1
    else 0
  let horizontal (ω : Configuration w h) (u v : Vertex w h) : ℤ :=
    if OrientedPivotal ω u v then
      if u.1.val < v.1.val then 1 else if v.1.val < u.1.val then -1 else 0
    else 0
  have hpair (ω : Configuration w h) (hω : ω ∈ crossings) (u v : Vertex w h) :
      radial ω u v + radial (reflect ω) (ρ u) (ρ v) = 2 * horizontal ω u v := by
    by_cases hp : OrientedPivotal ω u v
    · have hp' := (hpiv ω u v).mpr hp
      have hω' : ω ∈ (grid w h).edgeFinset.powerset ∧ Crosses ω := Finset.mem_filter.mp hω
      have he : s(u, v) ∈ (grid w h).edgeFinset :=
        (Finset.mem_powerset.mp hω'.1) hp.1
      have ha : (grid w h).Adj u v := by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      change Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1 at ha
      simp only [radial, horizontal, if_pos hp, if_pos hp']
      by_cases hx : u.1.val = v.1.val
      · have hy : u.2.val ≠ v.2.val := by
          intro heq
          simp [hx, heq] at ha
        have hr : squaredRadius u < squaredRadius v ↔ u.2.val < v.2.val := by
          simp only [squaredRadius, hx, add_lt_add_iff_left,
            Nat.pow_lt_pow_iff_left two_ne_zero]
        have hr' : squaredRadius (ρ u) < squaredRadius (ρ v) ↔ v.2.val < u.2.val := by
          simp only [squaredRadius, hfst, hx, add_lt_add_iff_left,
            Nat.pow_lt_pow_iff_left two_ne_zero]
          exact Fin.rev_lt_rev
        rcases lt_or_gt_of_ne hy with hylt | hygt
        · norm_num [hr, hr', hx, hylt, not_lt_of_gt hylt]
        · norm_num [hr, hr', hx, hygt, not_lt_of_gt hygt]
      · have hdx : 0 < Nat.dist u.1.val v.1.val :=
          Nat.pos_of_ne_zero (fun hz => hx (Nat.eq_of_dist_eq_zero hz))
        have hdy : Nat.dist u.2.val v.2.val = 0 := by omega
        have hy : u.2 = v.2 := Fin.ext (Nat.eq_of_dist_eq_zero hdy)
        have hr : squaredRadius u < squaredRadius v ↔ u.1.val < v.1.val := by
          simp only [squaredRadius, hy, add_lt_add_iff_right,
            Nat.pow_lt_pow_iff_left two_ne_zero]
        have hr' : squaredRadius (ρ u) < squaredRadius (ρ v) ↔ u.1.val < v.1.val := by
          change u.1.val ^ 2 + u.2.rev.val ^ 2 < v.1.val ^ 2 + v.2.rev.val ^ 2 ↔ _
          simp only [hy, add_lt_add_iff_right, Nat.pow_lt_pow_iff_left two_ne_zero]
        rcases lt_or_gt_of_ne hx with hxlt | hxgt
        · norm_num [hr, hr', hxlt]
        · norm_num [hr, hr', hxgt, not_lt_of_gt hxgt]
    · have hp' : ¬OrientedPivotal (reflect ω) (ρ u) (ρ v) := fun h => hp ((hpiv ω u v).mp h)
      simp [radial, horizontal, hp, hp']

  have hpairSum (ω : Configuration w h) (hω : ω ∈ crossings) :
      signedCount ω + signedCount (reflect ω) =
        2 * ∑ u : Vertex w h, ∑ v : Vertex w h, horizontal ω u v := by
    have hperm :
        (∑ u : Vertex w h, ∑ v : Vertex w h, radial (reflect ω) (ρ u) (ρ v)) =
          signedCount (reflect ω) := by
      change _ = ∑ u : Vertex w h, ∑ v : Vertex w h, radial (reflect ω) u v
      calc
        _ = ∑ u : Vertex w h, ∑ v : Vertex w h, radial (reflect ω) (ρ u) v :=
          Finset.sum_congr rfl fun u _ => ρ.sum_comp (fun v => radial (reflect ω) (ρ u) v)
        _ = _ := ρ.sum_comp (fun u => ∑ v : Vertex w h, radial (reflect ω) u v)
    calc
      _ = ∑ u : Vertex w h, ∑ v : Vertex w h,
          (radial ω u v + radial (reflect ω) (ρ u) (ρ v)) := by
        change (∑ u : Vertex w h, ∑ v : Vertex w h, radial ω u v) +
          signedCount (reflect ω) = _
        simp only [Finset.sum_add_distrib, hperm]
      _ = _ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpair ω hω u v
  have hperm :
      (∑ ω ∈ crossings, signedCount (reflect ω)) = ∑ ω ∈ crossings, signedCount ω :=
    Finset.sum_nbij' reflect reflect hclosed hclosed
      (fun ω _ => hreflectInv ω) (fun ω _ => hreflectInv ω) (fun _ _ => rfl)
  have hi :
      (∑ ω ∈ crossings, signedCount ω) =
        ∑ ω ∈ crossings, ∑ u : Vertex w h, ∑ v : Vertex w h, horizontal ω u v := by
    have hmain := Finset.sum_congr (s₂ := crossings) rfl hpairSum
    rw [Finset.sum_add_distrib, hperm, ← Finset.mul_sum] at hmain
    omega
  change (∑ ω ∈ crossings, (signedCount ω : ℝ)) / (crossings.card : ℝ) =
    (∑ ω ∈ crossings, ((∑ u : Vertex w h, ∑ v : Vertex w h, horizontal ω u v : ℤ) : ℝ)) /
      (crossings.card : ℝ)
  apply congrArg (fun x : ℝ => x / (crossings.card : ℝ))
  exact_mod_cast hi

set_option maxHeartbeats 1500000 in
private theorem finite_bound {w h k : ℕ} {c : ℝ} :
  let volume := fun (w h : ℕ) =>
    ((univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
        (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)).card
  let boost := fun (w h k : ℕ) =>
    let states := (grid w h).edgeFinset.powerset
    let east := (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
      (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
    let hit := fun (ω : Configuration w h) (S : Finset (Vertex w h × Vertex w h)) =>
      ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun u v =>
          ((openGraph ω).Adj u v ∧ (v,u) ∉ S) ∨ (u,v) ∈ S) l r
    (∑ S ∈ east.powersetCard k, ((states.filter fun ω => hit ω S).card : ℝ)) /
      (((east.powersetCard k).card : ℝ) * (states.filter Crosses).card)
  0 < k → k ≤ volume w h →
  ( ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ k →
      boost w h (i+j) ≤ boost w h i * boost w h j) →
    Real.exp c ≤ boost w h k →
    (volume w h : ℝ) * c ≤ k * expectedSignedCount w h := by
  intro volume boost hk hm shape rise
  have single_pin (hm : 0 < volume w h)
      (hc : 0 < (((grid w h).edgeFinset.powerset.filter Crosses).card)) :
      (volume w h : ℝ) * (boost w h 1 - 1) = expectedSignedCount w h := by
    let states := (grid w h).edgeFinset.powerset
    let win := states.filter Crosses
    let east := (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
        (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
    let hit := fun (ω : Configuration w h) (e : Vertex w h × Vertex w h) =>
      ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun u v =>
          ((openGraph ω).Adj u v ∧ (v,u) ∉ ({(e.1,e.2)} : Finset _)) ∨
          (u,v) ∈ ({(e.1,e.2)} : Finset _)) l r
    let f (ω : Configuration w h) : ℤ := ∑ u : Vertex w h, ∑ v : Vertex w h,
      if OrientedPivotal ω u v then
        if u.1.val < v.1.val then 1 else if v.1.val < u.1.val then -1 else 0
      else 0
    have count : (∑ e ∈ east, ((states.filter fun ω => hit ω e).card : ℝ)) =
        (east.card : ℝ) * win.card + ∑ ω ∈ win, (f ω : ℝ) := by
      have q : (∑ e ∈ east, ((states.filter fun ω => hit ω e).card : ℤ)) =
          (east.card : ℤ) * win.card + ∑ ω ∈ win, f ω := all_total w h
      have q' := congrArg (Int.cast : ℤ → ℝ) q
      simpa only [Int.cast_sum, Int.cast_natCast, Int.cast_add, Int.cast_mul] using q'
    have m : (east.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have c : (win.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    rw [horizontal_mean_eq]
    unfold boost
    simp only [powersetCard_one,card_map,sum_map,Function.Embedding.coeFn_mk]
    change (east.card : ℝ) * ((∑ e ∈ east, ((states.filter fun ω => hit ω e).card : ℝ)) /
      ((east.card : ℝ) * win.card) - 1) = (∑ ω ∈ win, (f ω : ℝ)) / win.card
    rw [count]
    field_simp
    ring
  have hc : 0 < ((grid w h).edgeFinset.powerset.filter Crosses).card := by
    by_contra! h0
    have z := Nat.eq_zero_of_le_zero h0
    have zz : boost w h k = 0 := by simp [boost, z]
    exact (Real.exp_pos c).not_ge (rise.trans_eq zz)
  have nn : 0 ≤ boost w h 1 := by
    unfold boost
    exact div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (mul_nonneg
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have iter (j : ℕ) (hj : 0 < j) (hj' : j ≤ k) :
      boost w h j ≤ (boost w h 1) ^ j := by
    induction j with
    | zero => omega
    | succ i ih =>
      by_cases hi : i = 0
      · simp [hi]
      · rw [pow_succ]
        exact (shape i 1 (by omega) (by decide) hj').trans
          (mul_le_mul_of_nonneg_right (ih (by omega) (by omega)) nn)
  have bound : c ≤ (k : ℝ) * (boost w h 1 - 1) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_nat_mul]
    exact rise.trans ((iter k hk le_rfl).trans (pow_le_pow_left₀ nn
      (by simpa only [sub_add_cancel] using Real.add_one_le_exp (boost w h 1 - 1)) k))
  rw [← single_pin (hk.trans_le hm) hc, mul_left_comm (k:ℝ)]
  exact mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)

end SingleBond

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_109537.main := by
  intro shape gain a ha
  let volume := fun (w h : ℕ) =>
    ((univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
        (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)).card
  let boost := fun (w h k : ℕ) =>
    let states := (grid w h).edgeFinset.powerset
    let east := (univ ×ˢ univ : Finset (Vertex w h × Vertex w h)).filter
      (fun e => (grid w h).Adj e.1 e.2 ∧ e.1.1.val < e.2.1.val)
    let hit := fun (ω : Configuration w h) (S : Finset (Vertex w h × Vertex w h)) =>
      ∃ l r : Vertex w h, l.1.val = 0 ∧ r.1.val = w ∧
        Relation.ReflTransGen (fun u v =>
          ((openGraph ω).Adj u v ∧ (v,u) ∉ S) ∨ (u,v) ∈ S) l r
    (∑ S ∈ east.powersetCard k, ((states.filter fun ω => hit ω S).card : ℝ)) /
      (((east.powersetCard k).card : ℝ) * (states.filter Crosses).card)
  obtain ⟨c,hc,g⟩ := gain a ha
  have ht : Tendsto (fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    let d := max b 1
    have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [shape a ha, g (c/d) (div_pos hc hd)] with n sub hit
    let w := ⌊a * (n : ℝ)⌋₊
    obtain ⟨k,hk,hkm,small,rise⟩ := hit
    have bound := finite_bound (w := w) (h := n) hk hkm
      (fun i j hi hj lt => sub i j hi hj (lt.trans hkm)) rise
    refine (le_max_left b 1).trans ?_
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
    calc
      (k : ℝ) * d ≤ (c / d * volume w n) * d := mul_le_mul_of_nonneg_right small hd.le
      _ = (volume w n : ℝ) * c := by field_simp
      _ ≤ _ := bound
  exact ⟨ht, (tendsto_atTop.1 ht (1 : ℝ)).mono (fun _ hn => zero_lt_one.trans_le hn)⟩

end OMA.R_mo_109537_R2
