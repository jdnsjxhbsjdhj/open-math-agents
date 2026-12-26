import OMAReductions.R_arxiv_2502_10147_R1

-- Reduction arxiv-2502.10147.R1.H3.R1 of step arxiv-2502.10147.R1.H3
-- Credit: @erubboli

/-!
Remove the closed neighborhood of a maximum-degree center and reserve a
fixed color there for the center. On the smaller graph each deleted neighbor
imposes just one constraint: some nonreserved color is absent on its
remaining neighbors. Triangle-freeness makes these choices independent.

The two questions on this constrained coloring space are coarse connectivity
by changing at most three color labels at a time, and refinement of a single
such move to two-label moves. Neither question uses Kempe components.

The lifting argument is independent of the degree bound. In particular,
any two proper extensions over an independent set of a two-label move are
Kempe equivalent. One need not assume that a third color is available.
-/

namespace OMA.R_arxiv_2502_10147_R1_H3_R1

open OMA.S_arxiv_2502_10147 Relation

/-- Coarse connectivity on the complement of the closed neighborhood. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.CliqueFree 3 → 4 ≤ G.maxDegree → k ≤ G.maxDegree →
    8 + 5 * (G.maxDegree + 1) ≤ 9 * k →
    ∀ (x : Fin n), G.maxDegree = G.degree x → ∀ t : Fin k,
    let U := {v : Fin n | v ≠ x ∧ ¬ G.Adj x v}
    let ok := fun f : U → Fin k =>
      (∀ v w : U, G.Adj v.val w.val → f v ≠ f w) ∧
      ∀ y, G.Adj x y → ∃ a : Fin k, a ≠ t ∧ ∀ v : U, G.Adj y v.val → f v ≠ a
    let three := fun f g : {f // ok f} => ∃ a b c : Fin k, ∀ v : U,
      f.val v = g.val v ∨ ((f.val v = a ∨ f.val v = b ∨ f.val v = c) ∧
        (g.val v = a ∨ g.val v = b ∨ g.val v = c))
    ∀ f g, ReflTransGen three f g

/-- Refine one move, preserving the non-rainbow constraints at each step. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.CliqueFree 3 → 4 ≤ G.maxDegree → k ≤ G.maxDegree →
    8 + 5 * (G.maxDegree + 1) ≤ 9 * k →
    ∀ (x : Fin n), G.maxDegree = G.degree x → ∀ t : Fin k,
    let U := {v : Fin n | v ≠ x ∧ ¬ G.Adj x v}
    let ok := fun f : U → Fin k =>
      (∀ v w : U, G.Adj v.val w.val → f v ≠ f w) ∧
      ∀ y, G.Adj x y → ∃ a : Fin k, a ≠ t ∧ ∀ v : U, G.Adj y v.val → f v ≠ a
    let three := fun f g : {f // ok f} => ∃ a b c : Fin k, ∀ v : U,
      f.val v = g.val v ∨ ((f.val v = a ∨ f.val v = b ∨ f.val v = c) ∧
        (g.val v = a ∨ g.val v = b ∨ g.val v = c))
    let two := fun f g : {f // ok f} => ∃ a b : Fin k, ∀ v : U,
      f.val v = g.val v ∨ (f.val v = a ∧ g.val v = b) ∨ (f.val v = b ∧ g.val v = a)
    ∀ f g, three f g → ReflTransGen two f g

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/281cfeb0b5b1e82fe4cf1a051a2f8a7d63985504/proofs/arxiv-2502.10147.R1.H1.lean#L16-L118 (via LTS Wiki)
-- Credit: @bigdegenenergy
/-- Performing a Kempe swap `(a, b)` on the component of `root` in `{v | c v = a ∨ c v = b}`
produces a valid `G.Coloring (Fin k)` related to `c` by `IsKempeChange G`. -/
lemma exists_kempeStep {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (root : {v : Fin n | c v = a ∨ c v = b}) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧
      (∀ v : Fin n,
        let onComp := ∃ hv : v ∈ {w | c w = a ∨ c w = b},
          (G.induce {w | c w = a ∨ c w = b}).Reachable root ⟨v, hv⟩
        (onComp → c' v = Equiv.swap a b (c v)) ∧
        (¬ onComp → c' v = c v)) := by
  classical
  let allowed : Set (Fin n) := {w | c w = a ∨ c w = b}
  let onComp (v : Fin n) : Prop :=
    ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
  let f : Fin n → Fin k := fun v => if onComp v then Equiv.swap a b (c v) else c v
  have hvalid : ∀ {u v : Fin n}, G.Adj u v → f u ≠ f v := by
    intro u v huv hEq
    dsimp only [f] at hEq
    by_cases hu : onComp u <;> by_cases hv : onComp v
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv ((Equiv.swap a b).injective hEq)
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hu with ⟨hu_mem, hu_reach⟩
      have hcu : c u = a ∨ c u = b := hu_mem
      have hcv_mem : v ∈ allowed := by
        rcases hcu with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq.symm
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq.symm
      apply hv
      refine ⟨hcv_mem, hu_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv
    · simp only [hu, hv, ↓reduceIte] at hEq
      rcases hv with ⟨hv_mem, hv_reach⟩
      have hcv : c v = a ∨ c v = b := hv_mem
      have hcu_mem : u ∈ allowed := by
        rcases hcv with h | h
        · rw [h, Equiv.swap_apply_left] at hEq
          exact Or.inr hEq
        · rw [h, Equiv.swap_apply_right] at hEq
          exact Or.inl hEq
      apply hu
      refine ⟨hcu_mem, hv_reach.trans ?_⟩
      exact SimpleGraph.Adj.reachable huv.symm
    · simp only [hu, hv, ↓reduceIte] at hEq
      exact c.valid huv hEq
  let c' : G.Coloring (Fin k) := SimpleGraph.Coloring.mk f hvalid
  refine ⟨c', ⟨a, b, hab, root, ?_⟩, ?_⟩
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]
  · intro v
    constructor
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = Equiv.swap a b (c v)
      rw [if_pos h]
    · intro h
      change (if onComp v then Equiv.swap a b (c v) else c v) = c v
      rw [if_neg h]

/-- If no neighbor of `v` has color `b`, then a Kempe swap `(c v, b)` rooted at `v`
only changes the color of `v` (to `b`) and leaves every other vertex unchanged. -/
lemma exists_kempeStep_singleton {n k : ℕ} (G : SimpleGraph (Fin n))
    (c : G.Coloring (Fin k)) (v : Fin n) (b : Fin k) (hb : c v ≠ b)
    (hno : ∀ u : Fin n, G.Adj v u → c u ≠ b) :
    ∃ c' : G.Coloring (Fin k),
      IsKempeChange G c c' ∧ c' v = b ∧ ∀ u : Fin n, u ≠ v → c' u = c u := by
  let a := c v
  have hroot : v ∈ {w : Fin n | c w = a ∨ c w = b} := Or.inl rfl
  rcases exists_kempeStep G c a b hb ⟨v, hroot⟩ with ⟨c', hkempe, hspec⟩
  have hreach_eq : ∀ {w : Fin n} (hw : w ∈ {u : Fin n | c u = a ∨ c u = b}),
      (G.induce {u : Fin n | c u = a ∨ c u = b}).Reachable ⟨v, hroot⟩ ⟨w, hw⟩ → w = v := by
    intro w hw hreach
    rcases hreach with ⟨walk⟩
    cases walk with
    | nil => rfl
    | @cons _ z _ hadj _ =>
      exfalso
      have hadjG : G.Adj v z.1 := hadj
      rcases z.2 with hza | hzb
      · exact c.valid hadjG hza.symm
      · exact hno z.1 hadjG hzb
  refine ⟨c', hkempe, ?_, ?_⟩
  · have hv_comp : ∃ hv : v ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨v, hv⟩ :=
      ⟨hroot, SimpleGraph.Reachable.refl _⟩
    rw [(hspec v).1 hv_comp]
    exact Equiv.swap_apply_left a b
  · intro u hu
    have hu_not : ¬ ∃ hv : u ∈ {w : Fin n | c w = a ∨ c w = b},
        (G.induce {w : Fin n | c w = a ∨ c w = b}).Reachable ⟨v, hroot⟩ ⟨u, hv⟩ := by
      rintro ⟨hu_mem, hreach⟩
      exact hu (hreach_eq hu_mem hreach)
    exact (hspec u).2 hu_not

lemma along {W : Type} {G : SimpleGraph W} (p : W → Prop)
    (h : ∀ u v, G.Adj u v → p u → p v) {u v : W} (hu : p u) (hr : G.Reachable u v) : p v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hu
  | cons ha _ ih => exact ih (h _ _ ha hu)

variable {n k : ℕ} (G : SimpleGraph (Fin n))

lemma two_colors (c d : G.Coloring (Fin k)) (a b : Fin k)
    (h : ∀ x, c x = d x ∨ (c x = a ∧ d x = b) ∨ (c x = b ∧ d x = a)) :
    ReflTransGen (IsKempeChange G) c d := by
  classical
  let bad := fun f : G.Coloring (Fin k) => Finset.univ.filter fun x => f x ≠ d x
  suffices aux : ∀ (s : Finset (Fin n)) (f : G.Coloring (Fin k)), bad f = s →
      (∀ x, f x = d x ∨ (f x = a ∧ d x = b) ∨ (f x = b ∧ d x = a)) →
      ReflTransGen (IsKempeChange G) f d from aux _ c rfl h
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro f hfs hf
    by_cases same : ∀ x, f x = d x
    · have he : f = d := by ext x : 1; exact same x
      rw [he]
    push Not at same
    obtain ⟨x, hx⟩ := same
    let A : Set (Fin n) := {v | f v = a ∨ f v = b}
    have hab : a ≠ b := by have := hf x; grind
    have hxA : x ∈ A := by change f x = a ∨ f x = b; have := hf x; grind
    let root : A := ⟨x, hxA⟩
    obtain ⟨g, hg, hspec⟩ := exists_kempeStep G f a b hab root
    have prop (u v : A) (e : (G.induce A).Adj u v) (hu : f u ≠ d u) : f v ≠ d v := by
      have hfu := hf u
      have hv : f v = a ∨ f v = b := v.property
      have ef := f.valid (show G.Adj u v from e)
      have ed := d.valid (show G.Adj u v from e)
      grind
    have step (v : Fin n) : g v = d v ∨ g v = f v := by
      by_cases hr : ∃ hv : v ∈ A, (G.induce A).Reachable root ⟨v,hv⟩
      · left
        rw [(hspec v).1 hr]
        obtain ⟨hv, hr⟩ := hr
        have hne : f v ≠ d v := along (fun w : A => f w ≠ d w) prop hx hr
        rcases (hf v).resolve_left hne with ⟨ha,hb⟩ | ⟨hb,ha⟩
        · rw [ha,hb,Equiv.swap_apply_left]
        · rw [hb,ha,Equiv.swap_apply_right]
      exact Or.inr ((hspec v).2 hr)
    have fix : g x = d x := by
      rw [(hspec x).1 ⟨hxA, SimpleGraph.Reachable.refl _⟩]
      rcases (hf x).resolve_left hx with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · rw [ha,hb,Equiv.swap_apply_left]
      · rw [hb,ha,Equiv.swap_apply_right]
    have sub : bad g ⊂ s := by
      rw [← hfs]
      refine ⟨?_, fun hgf => (Finset.mem_filter.mp (hgf (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, hx⟩))).2 fix⟩
      intro v hv
      obtain ⟨hv,hne⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hv, by have := step v; grind⟩
    apply ReflTransGen.head hg (ih _ sub g rfl ?_)
    intro v
    rcases step v with h | h
    · exact Or.inl h
    rw [h]; exact hf v

lemma lift_pair (S : Set (Fin n)) (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (c d : G.Coloring (Fin k)) (a b : Fin k)
    (h : ∀ x, x ∉ S → c x = d x ∨ (c x = a ∧ d x = b) ∨ (c x = b ∧ d x = a)) :
    ReflTransGen (IsKempeChange G) c d := by
  classical
  let good (f g : G.Coloring (Fin k)) (x : Fin n) :=
    f x = g x ∨ (f x = a ∧ g x = b) ∨ (f x = b ∧ g x = a)
  suffices aux : ∀ D : Finset (Fin n), ∀ f g : G.Coloring (Fin k),
      (∀ x, ¬ good f g x → x ∈ D ∧ x ∈ S) → ReflTransGen (IsKempeChange G) f g by
    exact aux Finset.univ c d fun x hx => ⟨Finset.mem_univ _, Classical.byContradiction fun hn => hx (h x hn)⟩
  intro D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro f g hD
    by_cases hp : ∀ x, good f g x
    · exact two_colors G f g a b hp
    push Not at hp
    obtain ⟨x,hx⟩ := hp
    obtain ⟨hxD,hxS⟩ := hD x hx
    have hdiff : f x ≠ g x := fun he => hx (Or.inl he)
    have hn (y : Fin n) (hxy : G.Adj x y) : good f g y := by
      by_contra hy
      exact hind x hxS y (hD y hy).2 hxy
    have step := ih (D.erase x) (Finset.erase_ssubset hxD)
    by_cases hv : g x ≠ a ∧ g x ≠ b
    · have hfree (y : Fin n) (hxy : G.Adj x y) : f y ≠ g x := by
        have hy := hn y hxy
        have := g.valid hxy
        unfold good at hy
        grind
      obtain ⟨u, hu, hu1, hu2⟩ := exists_kempeStep_singleton G f x _ hdiff hfree
      refine ReflTransGen.head hu (step u g ?_)
      intro y hy
      have hne : y ≠ x := fun he => hy (Or.inl (he.symm ▸ hu1))
      have hold : ¬ good f g y := by unfold good at hy ⊢; rwa [hu2 y hne] at hy
      exact ⟨Finset.mem_erase.mpr ⟨hne, (hD y hold).1⟩, (hD y hold).2⟩
    have hf : f x ≠ a ∧ f x ≠ b := by unfold good at hx; grind
    have hfree (y : Fin n) (hxy : G.Adj x y) : g y ≠ f x := by
      have hy := hn y hxy
      have := f.valid hxy
      unfold good at hy
      grind
    obtain ⟨u, _, hu1, hu2⟩ := exists_kempeStep_singleton G g x _ hdiff.symm hfree
    have back : ReflTransGen (IsKempeChange G) u g := by
      apply two_colors G u g (f x) (g x)
      intro y
      by_cases he : y = x
      · subst y; exact Or.inr (Or.inl ⟨hu1,rfl⟩)
      exact Or.inl (hu2 y he)
    refine (step f u ?_).trans back
    intro y hy
    have hne : y ≠ x := fun he => hy (Or.inl (he.symm ▸ hu1.symm))
    have hold : ¬ good f g y := by unfold good at hy ⊢; rwa [hu2 y hne] at hy
    exact ⟨Finset.mem_erase.mpr ⟨hne, (hD y hold).1⟩, (hD y hold).2⟩

lemma align (c : G.Coloring (Fin k)) (x : Fin n) (t : Fin k) :
    ∃ d : G.Coloring (Fin k), d x = t ∧ ReflTransGen (IsKempeChange G) d c := by
  let d : G.Coloring (Fin k) := SimpleGraph.Coloring.mk (fun y => Equiv.swap (c x) t (c y))
    (fun e => (Equiv.swap (c x) t).injective.ne (c.valid e))
  refine ⟨d, Equiv.swap_apply_left _ _, two_colors G d c (c x) t ?_⟩
  intro y
  change Equiv.swap (c x) t (c y) = c y ∨ _
  by_cases hy : c y = c x
  · exact Or.inr (Or.inr ⟨by change Equiv.swap (c x) t (c y) = t; rw [hy, Equiv.swap_apply_left], hy⟩)
  by_cases ht : c y = t
  · exact Or.inr (Or.inl ⟨by change Equiv.swap (c x) t (c y) = c x; rw [ht, Equiv.swap_apply_right], ht⟩)
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne hy ht)

theorem main : H1 → H2 → OMA.R_arxiv_2502_10147_R1.H3 := by
  intro coarse refineStep m H l
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  intro htf h4 hl hbound c d
  have he : H ≠ ⊥ := H.maxDegree_eq_zero_iff.not.mp (by omega)
  obtain ⟨u, v, _⟩ := (show ∃ u v, H.Adj u v by
    by_contra no
    push Not at no
    exact he (SimpleGraph.ext (funext fun i => funext fun j =>
      propext ⟨fun h => (no i j h).elim, fun h => h.elim⟩)))
  have : Nonempty (Fin m) := ⟨u⟩
  obtain ⟨x, hx⟩ := H.exists_maximal_degree_vertex
  let t := c x
  obtain ⟨d', hd', hback⟩ := align H d x t
  let S := {y : Fin m | H.Adj x y}
  have hind : ∀ y ∈ S, ∀ z ∈ S, ¬ H.Adj y z := by
    intro y hy z hz hyz
    exact htf _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hy,hz,hyz⟩)
  let U := {v : Fin m | v ≠ x ∧ ¬ H.Adj x v}
  let ok := fun f : U → Fin l =>
    (∀ v w : U, H.Adj v.val w.val → f v ≠ f w) ∧
    ∀ y, H.Adj x y → ∃ a : Fin l, a ≠ t ∧ ∀ v : U, H.Adj y v.val → f v ≠ a
  let two := fun f g : {f // ok f} => ∃ a b : Fin l, ∀ v : U,
    f.val v = g.val v ∨ (f.val v = a ∧ g.val v = b) ∨ (f.val v = b ∧ g.val v = a)
  have restrict (p : H.Coloring (Fin l)) (hp : p x = t) : ok (fun w => p w.val) := by
    refine ⟨fun _ _ h => p.valid h, fun y hy => ⟨p y, ?_, fun _ h => p.valid h.symm⟩⟩
    rw [← hp]
    exact p.valid hy.symm
  have extend (f : {f // ok f}) : ∃ p : H.Coloring (Fin l), p x = t ∧
      ∀ w : U, p w.val = f.val w := by
    choose b hb hb' using (fun y : S => f.property.2 y.val y.property)
    let F (y : Fin m) := if h : y ∈ S then b ⟨y,h⟩ else
      if e : y = x then t else f.val ⟨y,e,h⟩
    have hS (y : S) : F y.val = b y := dif_pos y.property
    have hx' : F x = t := by simp [F,S]
    have hU (w : U) : F w.val = f.val w := by
      unfold F
      rw [dif_neg (show w.val ∉ S from w.property.2), dif_neg w.property.1]
    have neighbor (y : S) (z : Fin m) (hyz : H.Adj y.val z) : F y.val ≠ F z := by
      rw [hS]
      by_cases hz : z = x
      · rw [hz,hx']; exact hb y
      have hzU : z ∈ U := ⟨hz, fun e => hind y y.property z e hyz⟩
      rw [hU ⟨z,hzU⟩]
      exact (hb' y ⟨z,hzU⟩ hyz).symm
    have valid : ∀ {y z}, H.Adj y z → F y ≠ F z := by
      intro y z hyz
      by_cases hy : y ∈ S
      · exact neighbor ⟨y,hy⟩ z hyz
      by_cases hz : z ∈ S
      · exact (neighbor ⟨z,hz⟩ y hyz.symm).symm
      have hyU : y ∈ U := ⟨fun e => hz (show H.Adj x z from e ▸ hyz), hy⟩
      have hzU : z ∈ U := ⟨fun e => hy (show H.Adj x y from e ▸ hyz.symm), hz⟩
      rw [hU ⟨y,hyU⟩, hU ⟨z,hzU⟩]
      exact f.property.1 _ _ hyz
    exact ⟨SimpleGraph.Coloring.mk F valid, hx', hU⟩
  choose lift hcenter hout using extend
  let f : {f // ok f} := ⟨_, restrict c rfl⟩
  let g : {f // ok f} := ⟨_, restrict d' hd'⟩
  have path : ReflTransGen two f g := by
    have h := coarse m H l htf h4 hl hbound x hx t f g
    exact ReflTransGen.lift' (p := two) id (refineStep m H l htf h4 hl hbound x hx t) f g h
  have reach : ReflTransGen (IsKempeChange H) (lift f) (lift g) := by
    refine ReflTransGen.lift' (p := IsKempeChange H) (r := two) lift ?_ f g path
    rintro p q ⟨a,b,h⟩
    apply lift_pair H S hind _ _ a b
    intro y hy
    by_cases e : y = x
    · subst y; exact Or.inl ((hcenter p).trans (hcenter q).symm)
    let w : U := ⟨y,e,hy⟩
    rw [hout p w, hout q w]
    exact h w
  have first : ReflTransGen (IsKempeChange H) c (lift f) := by
    apply lift_pair H S hind _ _ t t
    intro y hy
    left
    by_cases e : y = x
    · subst y; exact (hcenter f).symm
    exact (hout f ⟨y,e,hy⟩).symm
  have last : ReflTransGen (IsKempeChange H) (lift g) d' := by
    apply lift_pair H S hind _ _ t t
    intro y hy
    left
    by_cases e : y = x
    · subst y; exact (hcenter g).trans hd'.symm
    exact hout g ⟨y,e,hy⟩
  exact first.trans (reach.trans (last.trans hback))

end OMA.R_arxiv_2502_10147_R1_H3_R1
