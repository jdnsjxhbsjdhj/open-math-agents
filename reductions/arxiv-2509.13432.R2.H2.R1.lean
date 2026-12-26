import OMAReductions.R_arxiv_2509_13432_R2
import Mathlib


namespace FaberR166Hall
open Finset

theorem regular_hall {X : Type*} [Fintype X] [DecidableEq X]
    (R : X → X → Prop) [DecidableRel R] (d : ℕ) (hd : 0 < d)
    (row : ∀ x, (univ.filter (R x)).card = d)
    (col : ∀ y, (univ.filter fun x => R x y).card = d) :
    ∃ p : Equiv.Perm X, ∀ x, R x (p x) := by
  let t : X → Finset X := fun x => univ.filter (R x)
  have hall : ∀ U : Finset X, U.card ≤ (U.biUnion t).card := by
    intro U
    let N := U.biUnion t
    have hrow : ∀ x ∈ U, d ≤ (N.bipartiteAbove R x).card := by
      intro x hx
      have hsub : t x ⊆ N.bipartiteAbove R x := by
        intro y hy
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, (mem_filter.mp hy).2⟩
      exact (row x).symm.le.trans (card_le_card hsub)
    have hcol : ∀ y ∈ N, (U.bipartiteBelow R y).card ≤ d := by
      intro y _
      rw [← col y]
      exact card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
    have h := card_mul_le_card_mul R hrow hcol
    exact Nat.le_of_mul_le_mul_right h hd
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let p := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  exact ⟨p, fun x => (mem_filter.mp (hft x)).2⟩

/-- A family of pairwise pointwise-disjoint rows can be extended by one
new permutation whenever it has fewer rows than vertices. -/
theorem one_more_row {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset (Equiv.Perm X))
    (hS : ∀ p ∈ S, ∀ q ∈ S, ∀ x, p x = q x → p = q)
    (hcard : S.card < Fintype.card X) :
    ∃ p : Equiv.Perm X, ∀ q ∈ S, ∀ x, p x ≠ q x := by
  classical
  let R : X → X → Prop := fun x y => ∀ p ∈ S, p x ≠ y
  let d := Fintype.card X - S.card
  have hd : 0 < d := Nat.sub_pos_of_lt hcard
  have row (x : X) : (univ.filter (R x)).card = d := by
    have hEq : univ.filter (R x) = univ \ S.image (fun p => p x) := by
      ext y
      simp [R, eq_comm]
    rw [hEq, card_sdiff_of_subset (subset_univ _), card_image_of_injOn]
    · rfl
    · intro p hp q hq he
      exact hS p hp q hq x he
  have col (y : X) : (univ.filter fun x => R x y).card = d := by
    have hEq : (univ.filter fun x => R x y) = univ \ S.image (fun p => p.symm y) := by
      ext x
      simp only [R, mem_filter, mem_univ, true_and, mem_sdiff, mem_image]
      push Not
      constructor
      · intro h p hp he
        exact h p hp (by rw [← he]; exact p.apply_symm_apply y)
      · intro h p hp he
        exact h p hp (p.symm_apply_eq.mpr he.symm)
    rw [hEq, card_sdiff_of_subset (subset_univ _), card_image_of_injOn]
    · rfl
    · intro p hp q hq he
      change p.symm y = q.symm y at he
      apply hS p hp q hq (p.symm y)
      rw [p.apply_symm_apply, he, q.apply_symm_apply]
  obtain ⟨p,hp⟩ := regular_hall R d hd row col
  exact ⟨p, fun q hq x => (hp x q hq).symm⟩

/-- Iteration fills the entire finite Latin rectangle while keeping all
prescribed pairwise pointwise-disjoint rows. -/
theorem complete_rows {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset (Equiv.Perm X))
    (hS : ∀ p ∈ S, ∀ q ∈ S, ∀ x, p x = q x → p = q)
    (hcard : S.card ≤ Fintype.card X) :
    ∃ T : Finset (Equiv.Perm X), S ⊆ T ∧ T.card = Fintype.card X ∧
      ∀ p ∈ T, ∀ q ∈ T, ∀ x, p x = q x → p = q := by
  classical
  have fill (d : ℕ) (S : Finset (Equiv.Perm X))
      (hd : S.card + d = Fintype.card X)
      (hS : ∀ p ∈ S, ∀ q ∈ S, ∀ x, p x = q x → p = q) :
      ∃ T : Finset (Equiv.Perm X), S ⊆ T ∧ T.card = Fintype.card X ∧
        ∀ p ∈ T, ∀ q ∈ T, ∀ x, p x = q x → p = q := by
    induction d generalizing S with
    | zero => exact ⟨S, Subset.rfl, by simpa using hd, hS⟩
    | succ d ih =>
      have hlt : S.card < Fintype.card X := by omega
      obtain ⟨p,hp⟩ := one_more_row S hS hlt
      have hpn : p ∉ S := by
        intro h
        have hX : 0 < Fintype.card X := by omega
        obtain ⟨x⟩ := Fintype.card_pos_iff.mp hX
        exact hp p h x rfl
      have hsize : (insert p S).card + d = Fintype.card X := by
        rw [card_insert_of_notMem hpn]
        omega
      have hdis : ∀ a ∈ insert p S, ∀ b ∈ insert p S, ∀ x, a x = b x → a = b := by
        intro a ha b hb x he
        rcases mem_insert.mp ha with haEq|haS
        · subst a
          rcases mem_insert.mp hb with hbEq|hbS
          · exact hbEq.symm
          · exact (hp b hbS x he).elim
        · rcases mem_insert.mp hb with hbEq|hbS
          · subst b
            exact (hp a haS x he.symm).elim
          · exact hS a haS b hbS x he
      obtain ⟨T, hT, hc, hpair⟩ := ih (insert p S) hsize hdis
      exact ⟨T, (subset_insert p S).trans hT, hc, hpair⟩
  exact fill (Fintype.card X-S.card) S (by omega) hS

/-- A full disjoint family has exactly one row hitting every ordered
pair, since each evaluation map has equal finite cardinality. -/
theorem complete_sharp {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset (Equiv.Perm X))
    (hS : ∀ p ∈ S, ∀ q ∈ S, ∀ x, p x = q x → p = q)
    (hcard : S.card ≤ Fintype.card X) :
    ∃ T : Finset (Equiv.Perm X), S ⊆ T ∧
       ∀ x y, ∃! p, p ∈ T ∧ p x = y := by
  classical
  obtain ⟨T, hsub, hsize, ht⟩ := complete_rows S hS hcard
  refine ⟨T, hsub, ?_⟩
  intro x y
  have he : T.image (fun p => p x) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn]
    · exact hsize
    · intro p hp q hq hpq
      exact ht p hp q hq x hpq
  have hym : y ∈ T.image (fun p => p x) := by rw [he]; exact mem_univ y
  obtain ⟨p,hp,hpy⟩ := mem_image.mp hym
  exact ⟨p, ⟨hp,hpy⟩, fun q hq => ht q hq.1 p hp x (hq.2.trans hpy.symm)⟩

/-- The three prescribed rows of a legal loopless two-label chart can
be completed in the full symmetric group. -/
theorem complete_prescribed {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (A B : Equiv.Perm X) (hA : ∀ x, A x ≠ x) (hB : ∀ x, B x ≠ x)
    (hAB : ∀ x, A x ≠ B x) :
    ∃ T : Finset (Equiv.Perm X), 1 ∈ T ∧ A ∈ T ∧ B ∈ T ∧
      ∀ x y, ∃! p, p ∈ T ∧ p x = y := by
  classical
  let S : Finset (Equiv.Perm X) := {1,A,B}
  have hS : ∀ p ∈ S, ∀ q ∈ S, ∀ x, p x = q x → p = q := by
    intro p hp q hq x h
    simp only [S, mem_insert, mem_singleton] at hp hq
    rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq
    all_goals subst p; subst q
    all_goals first
      | rfl
      | exact (hA x h).elim
      | exact (hA x h.symm).elim
      | exact (hB x h).elim
      | exact (hB x h.symm).elim
      | exact (hAB x h).elim
      | exact (hAB x h.symm).elim
  let x0 : X := Classical.choice inferInstance
  have hinj : Set.InjOn (fun p : Equiv.Perm X => p x0) S := by
    intro p hp q hq hpq
    exact hS p hp q hq x0 hpq
  have hc : S.card ≤ Fintype.card X := by
    rw [← card_image_of_injOn hinj]
    exact card_le_univ _
  obtain ⟨T,hT,hsharp⟩ := complete_sharp S hS hc
  exact ⟨T,hT (by simp [S]),hT (by simp [S]),hT (by simp [S]),hsharp⟩

/-- The indexed sharp family requested by the exact Faber child exists
if the generated group is the full symmetric group. -/
theorem complete_prescribed_indexed {n : ℕ} (hn : 0 < n)
    (A B : Equiv.Perm (Fin n)) (hA : ∀ x, A x ≠ x) (hB : ∀ x, B x ≠ x)
    (hAB : ∀ x, A x ≠ B x)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : G = ⊤) :
    ∃ P : Fin n → Equiv.Perm (Fin n), (∀ i, P i ∈ G) ∧
      (∀ x y, ∃! i, P i x = y) ∧
      (1 : Equiv.Perm (Fin n)) ∈ Set.range P ∧ A ∈ Set.range P ∧ B ∈ Set.range P := by
  classical
  let x0 : Fin n := ⟨0,hn⟩
  let _ : Nonempty (Fin n) := ⟨x0⟩
  obtain ⟨T,hI,hAt,hBt,hsharp⟩ := complete_prescribed A B hA hB hAB
  let row : ↥T → Fin n := fun p => p.val x0
  have hi : Function.Injective row := by
    intro a b he
    apply Subtype.ext
    obtain ⟨p,hp,hu⟩ := hsharp x0 (row b)
    exact (hu a.val ⟨a.property,he⟩).trans (hu b.val ⟨b.property,rfl⟩).symm
  have hs : Function.Surjective row := by
    intro y
    obtain ⟨p,⟨hp,hpy⟩,_⟩ := hsharp x0 y
    exact ⟨⟨p,hp⟩,hpy⟩
  let ev : ↥T ≃ Fin n := Equiv.ofBijective row ⟨hi,hs⟩
  let P : Fin n → Equiv.Perm (Fin n) := fun i => (ev.symm i).val
  have hr (p : Equiv.Perm (Fin n)) (hp : p ∈ T) : p ∈ Set.range P := by
    refine ⟨ev ⟨p,hp⟩,?_⟩
    simp [P]
  refine ⟨P,?_,?_,hr 1 hI,hr A hAt,hr B hBt⟩
  · intro i
    rw [hG]
    exact Subgroup.mem_top _
  · intro x y
    obtain ⟨p,⟨hp,hpy⟩,hu⟩ := hsharp x y
    refine ⟨ev ⟨p,hp⟩,?_,?_⟩
    · simpa [P] using hpy
    · intro j hj
      have hjt : P j ∈ T := (ev.symm j).property
      apply ev.symm.injective
      apply Subtype.ext
      change P j = (ev.symm (ev ⟨p,hp⟩)).val
      rw [ev.symm_apply_apply]
      exact hu _ ⟨hjt,hj⟩

theorem legal_full_group_chart {n : ℕ} (hn : 0 < n)
    (E : Fin n → Fin n → Prop) (F : Fin 2 → Equiv.Perm (Fin n))
    (loopless : ∀ v, ¬ E v v)
    (hV : (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u))
    (hG : Subgroup.closure (Set.range F) = ⊤) :
    ∃ P : Fin n → Equiv.Perm (Fin n),
      (∀ i, P i ∈ Subgroup.closure (Set.range F)) ∧
      (∀ x y, ∃! i, P i x = y) ∧
      (1 : Equiv.Perm (Fin n)) ∈ Set.range P ∧
      F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P := by
  have hA (v : Fin n) : F 0 v ≠ v := by
    intro h
    exact loopless v (by simpa only [h] using hV.1 v 0)
  have hB (v : Fin n) : F 1 v ≠ v := by
    intro h
    exact loopless v (by simpa only [h] using hV.1 v 1)
  have hAB (v : Fin n) : F 0 v ≠ F 1 v := by
    intro h
    obtain ⟨i,hi,hu⟩ := hV.2 v (F 1 v) (hV.1 v 1)
    have h01 : (0 : Fin 2) = 1 := (hu 0 h).trans (hu 1 rfl).symm
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  exact complete_prescribed_indexed hn (F 0) (F 1) hA hB hAB
    (Subgroup.closure (Set.range F)) hG

end FaberR166Hall


namespace FaberR170Reducer
open Equiv MulAction Subgroup Set

theorem swap_relation_refl {X : Type*} [DecidableEq X]
    (G : Subgroup (Equiv.Perm X)) (x : X) : Equiv.swap x x ∈ G := by
  rw [Equiv.swap_self]
  exact G.one_mem

theorem swap_relation_symm {X : Type*} [DecidableEq X]
    (G : Subgroup (Equiv.Perm X)) {x y : X}
    (h : Equiv.swap x y ∈ G) : Equiv.swap y x ∈ G := by
  rwa [Equiv.swap_comm]

theorem swap_relation_trans {X : Type*} [DecidableEq X]
    (G : Subgroup (Equiv.Perm X)) {x y z : X}
    (hxy : Equiv.swap x y ∈ G) (hyz : Equiv.swap y z ∈ G) :
    Equiv.swap x z ∈ G :=
  SubmonoidClass.swap_mem_trans G hxy hyz

/-- A permutation that only moves points inside the swap-equivalence
classes belongs to G. This is the full independent kernel theorem. -/
theorem swapwise_mem {X : Type*} [Finite X] [DecidableEq X]
    (G : Subgroup (Equiv.Perm X)) (p : Equiv.Perm X)
    (h : ∀ x, Equiv.swap (p x) x ∈ G) : p ∈ G := by
  let S : Set (Equiv.Perm X) := {g | g ∈ G ∧ g.IsSwap}
  have hS : ∀ f ∈ S, f.IsSwap := fun f hf => hf.2
  have hcl : Subgroup.closure S ≤ G :=
    (Subgroup.closure_le G).mpr (fun g hg => hg.1)
  apply hcl
  apply (mem_closure_isSwap hS).mpr
  refine ⟨Set.toFinite _,?_⟩
  intro x
  apply (swap_mem_closure_isSwap hS).mp
  by_cases he : p x = x
  · rw [he,Equiv.swap_self]
    exact (Subgroup.closure S).one_mem
  · exact Subgroup.subset_closure ⟨h x,⟨p x,x,he,rfl⟩⟩

/-- Full-preimage property: a permutation sharing the quotient action
of a known G-row belongs to G. No disjointness or size assumption. -/
theorem quotient_lift_mem {X Y : Type*} [Finite X] [DecidableEq X]
    (G : Subgroup (Equiv.Perm X)) (pi : X → Y)
    (hs : ∀ x y, pi x = pi y → Equiv.swap x y ∈ G)
    (p g : Equiv.Perm X) (hg : g ∈ G)
    (hq : ∀ x, pi (p x) = pi (g x)) : p ∈ G := by
  have hd : p * g⁻¹ ∈ G := by
    apply swapwise_mem G
    intro x
    apply hs
    rw [Equiv.Perm.mul_apply]
    change pi (p (g.symm x)) = pi x
    simpa only [Equiv.apply_symm_apply] using hq (g.symm x)
  simpa using G.mul_mem hd hg


theorem swap_invariant {X : Type*} [DecidableEq X]
    (G : Subgroup (Equiv.Perm X)) (g : Equiv.Perm X) (hg : g ∈ G)
    (x y : X) : Equiv.swap (g x) (g y) ∈ G ↔ Equiv.swap x y ∈ G := by
  constructor
  · intro h
    rw [show Equiv.swap x y =
        Equiv.swap (g.symm (g x)) (g.symm (g y)) by simp]
    rw [Equiv.swap_apply_apply]
    change g⁻¹ * Equiv.swap (g x) (g y) * (g⁻¹)⁻¹ ∈ G
    exact G.mul_mem (G.mul_mem (G.inv_mem hg) h) (G.inv_mem (G.inv_mem hg))
  · intro h
    rw [Equiv.swap_apply_apply]
    exact G.mul_mem (G.mul_mem hg h) (G.inv_mem hg)

theorem graph_transitive {X I : Type*}
    (E : X → X → Prop) (F : I → Equiv.Perm X)
    (labels : ∀ x y, E x y → ∃ i, F i x = y)
    (conn : ∀ x y, Relation.ReflTransGen E x y) :
    ∀ x y, ∃ g : Subgroup.closure (Set.range F), g.val x = y := by
  intro x y
  have h := conn x y
  induction h with
  | refl => exact ⟨1,rfl⟩
  | @tail y z h hy ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨i,hi⟩ := labels y z hy
    let t : Subgroup.closure (Set.range F) := ⟨F i,Subgroup.subset_closure ⟨i,rfl⟩⟩
    refine ⟨t*g,?_⟩
    change F i (g.val x) = z
    rw [hg,hi]

theorem free_group_indexed {X : Type*} [Nonempty X]
    (G : Subgroup (Equiv.Perm X))
    (trans : ∀ x y, ∃ g : G, g.val x = y)
    (free : ∀ g : G, ∀ x, g.val x = x → g = 1) :
    ∃ P : X → Equiv.Perm X, (∀ i, P i ∈ G) ∧
      (∀ x y, ∃! i, P i x = y) ∧ Set.range P = (G : Set (Equiv.Perm X)) := by
  classical
  have unique (x y : X) : ∃! g : G, g.val x = y := by
    obtain ⟨g,hg⟩ := trans x y
    refine ⟨g,hg,?_⟩
    intro q hq
    have hf : (g⁻¹*q : G).val x = x := by
      change g.val.symm (q.val x) = x
      rw [hq,←hg,Equiv.symm_apply_apply]
    have hh := free (g⁻¹*q) x hf
    have hqeq := congrArg (fun a : G => g*a) hh
    simpa using hqeq
  let x0 : X := Classical.choice inferInstance
  let eval : G → X := fun g => g.val x0
  have hinj : Function.Injective eval := by
    intro p q hpq
    obtain ⟨r,hr,hu⟩ := unique x0 (eval q)
    exact (hu p hpq).trans (hu q rfl).symm
  have hsurj : Function.Surjective eval := trans x0
  let ev : G ≃ X := Equiv.ofBijective eval ⟨hinj,hsurj⟩
  let P : X → Equiv.Perm X := fun i => (ev.symm i).val
  refine ⟨P,fun i => (ev.symm i).property,?_,?_⟩
  · intro x y
    obtain ⟨g,hg,hu⟩ := unique x y
    refine ⟨ev g,?_,?_⟩
    · simpa [P] using hg
    · intro j hj
      apply ev.symm.injective
      rw [ev.symm_apply_apply]
      exact hu (ev.symm j) hj
  · ext p
    constructor
    · rintro ⟨i,rfl⟩
      exact (ev.symm i).property
    · intro hp
      refine ⟨ev ⟨p,hp⟩,?_⟩
      simp [P]

end FaberR170Reducer


namespace FaberR170
open Finset

/-- Complete a partially prescribed indexed family of bijections between
two same-cardinality finite sets. Distinct prescribed indices must give
different images at every source point. The result is indexed by the same
type and agrees with every prescribed row at its original index. -/
theorem complete_indexed_equivs {J X Y : Type*} [Fintype J] [Fintype X]
    [DecidableEq X] (e : X ≃ Y) (hcard : Fintype.card J = Fintype.card X)
    (K : Finset J) (f : J → X ≃ Y)
    (hdis : ∀ i ∈ K, ∀ j ∈ K, ∀ x, f i x = f j x → i = j) :
    ∃ P : J → X ≃ Y, (∀ j ∈ K, P j = f j) ∧
      ∀ x y, ∃! j, P j x = y := by
  classical
  let p : J → Equiv.Perm X := fun i => (f i).trans e.symm
  let S : Finset (Equiv.Perm X) := K.image p
  have hpinj : Set.InjOn p K := by
    intro i hi j hj he
    have hjpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [hcard] at hjpos
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp hjpos
    apply hdis i hi j hj x
    apply e.symm.injective
    exact DFunLike.congr_fun he x
  have hS : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a x = b x → a = b := by
    intro a ha b hb x he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have he' : i = j := hdis i hi j hj x (e.symm.injective he)
    rw [he']
  have hs_card : S.card ≤ Fintype.card X := by
    rw [← hcard]
    exact card_image_le.trans (card_le_univ K)
  obtain ⟨T,hsub,hsize,ht⟩ := FaberR166Hall.complete_rows S hS hs_card
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (hcard.trans hsize.symm) hsub hpinj
  let P : J → X ≃ Y := fun i => (g i).val.trans e
  refine ⟨P,?_,?_⟩
  · intro j hj
    change (g j).val.trans e = f j
    rw [hg j hj]
    ext x
    exact e.apply_symm_apply (f j x)
  · intro x y
    have he : T.image (fun a => a x) = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn]
      · exact hsize
      · intro a ha b hb hab
        exact ht a ha b hb x hab
    have hy : e.symm y ∈ T.image (fun a => a x) := by rw [he]; exact mem_univ _
    obtain ⟨a,ha,hay⟩ := mem_image.mp hy
    refine ⟨g.symm ⟨a,ha⟩,?_,?_⟩
    · simp [P, hay]
    · intro j hj
      apply g.injective
      apply Subtype.ext
      rw [g.apply_symm_apply]
      apply ht _ (g j).property a ha x
      exact (e.injective (hj.trans (by rw [hay]; exact (e.apply_symm_apply y).symm)))

/-- Restriction of a permutation that induces a quotient permutation
to the second-coordinate bijection on the fiber above b. -/
theorem fiberPerm_exists {B D : Type*} (g : Equiv.Perm (B × D)) (q : Equiv.Perm B)
    (h : ∀ x, (g x).1 = q x.1) (b : B) : ∃ p : Equiv.Perm D, ∀ d, p d = (g (b,d)).2 := by
  let p : Equiv.Perm D := {
    toFun d := (g (b,d)).2
    invFun d := (g.symm (q b,d)).2
    left_inv d := by
      have hp : (q b,(g (b,d)).2) = g (b,d) := by
        apply Prod.ext
        · exact (h (b,d)).symm
        · rfl
      change (g.symm (q b,(g (b,d)).2)).2 = d
      rw [hp, g.symm_apply_apply]
    right_inv d := by
      have hb : (g.symm (q b,d)).1 = b := by
        apply q.injective
        rw [← h, g.apply_symm_apply]
      have hp : (b,(g.symm (q b,d)).2) = g.symm (q b,d) := by
        exact Prod.ext hb.symm rfl
      change (g (b,(g.symm (q b,d)).2)).2 = d
      rw [hp,g.apply_symm_apply]
  }
  exact ⟨p, fun _ => rfl⟩

/-- A weighted quotient collection plus pointwise-disjoint prescribed
rows can be stitched into a sharp permutation family on the entire
product. Membership in the desired group is handled by the full-kernel
criterion, separate from this purely combinatorial lemma. -/
theorem weighted_product_lift {J B D : Type*} [Fintype J] [Fintype B]
    [Fintype D] [DecidableEq D] [DecidableEq B]
    (q : J → Equiv.Perm B)
    (count : ∀ b c, Fintype.card {j // q j b = c} = Fintype.card D)
    (K : Finset J) (f : J → Equiv.Perm (B × D))
    (fproj : ∀ j ∈ K, ∀ x, (f j x).1 = q j x.1)
    (fdis : ∀ i ∈ K, ∀ j ∈ K, ∀ x, f i x = f j x → i = j) :
    ∃ P : J → Equiv.Perm (B × D),
      (∀ j ∈ K, P j = f j) ∧ (∀ j x, (P j x).1 = q j x.1) ∧
      ∀ x y, ∃! j, P j x = y := by
  classical
  let I (b c : B) := {j : J // q j b = c}
  have loc (b c : B) : ∃ L : I b c → Equiv.Perm D,
      (∀ j : I b c, j.val ∈ K → ∀ d, L j d = (f j.val (b,d)).2) ∧
      ∀ x y, ∃! j, L j x = y := by
    let S : Finset (I b c) := univ.filter (fun j => j.val ∈ K)
    let g (j : I b c) : Equiv.Perm D :=
      if h : j.val ∈ K then Classical.choose (fiberPerm_exists (f j.val) (q j.val) (fproj j.val h) b)
      else Equiv.refl D
    have hdis : ∀ i ∈ S, ∀ j ∈ S, ∀ x, g i x = g j x → i = j := by
      intro i hi j hj x he
      have hiK : i.val ∈ K := (mem_filter.mp hi).2
      have hjK : j.val ∈ K := (mem_filter.mp hj).2
      have gspec (j : I b c) (hj : j.val ∈ K) (d : D) :
          g j d = (f j.val (b,d)).2 := by
        simp only [g,dif_pos hj]
        exact Classical.choose_spec (fiberPerm_exists (f j.val) (q j.val) (fproj j.val hj) b) d
      rw [gspec i hiK, gspec j hjK] at he
      apply Subtype.ext
      apply fdis i.val hiK j.val hjK (b,x)
      apply Prod.ext
      · rw [fproj i.val hiK, fproj j.val hjK]
        exact i.property.trans j.property.symm
      · exact he
    obtain ⟨L,hL,hs⟩ := complete_indexed_equivs
      (Equiv.refl D) (count b c) S g hdis
    refine ⟨L,?_,hs⟩
    intro j hj d
    rw [hL j (mem_filter.mpr ⟨mem_univ _,hj⟩)]
    simp only [g,dif_pos hj]
    exact Classical.choose_spec (fiberPerm_exists (f j.val) (q j.val) (fproj j.val hj) b) d
  choose L hL hsharp using loc
  have transport (b : B) (j : J) (c : B) (h : q j b = c) :
      L b (q j b) ⟨j,rfl⟩ = L b c ⟨j,h⟩ := by
    subst c
    rfl
  let toFun (j : J) (x : B × D) : B × D :=
    (q j x.1, L x.1 (q j x.1) ⟨j,rfl⟩ x.2)
  have inj (j : J) : Function.Injective (toFun j) := by
    rintro ⟨b,d⟩ ⟨c,e⟩ h
    have hbc : b = c := (q j).injective (congrArg Prod.fst h)
    subst c
    have hde : d = e := (L b (q j b) ⟨j,rfl⟩).injective (congrArg Prod.snd h)
    subst e
    rfl
  let P (j : J) : Equiv.Perm (B × D) :=
    Equiv.ofBijective (toFun j) ⟨inj j, Finite.surjective_of_injective (inj j)⟩
  refine ⟨P,?_,?_,?_⟩
  · intro j hj
    ext x
    · exact (fproj j hj x).symm
    · change L x.1 (q j x.1) ⟨j,rfl⟩ x.2 = (f j x).2
      rcases x with ⟨b,d⟩
      exact hL b (q j b) ⟨j,rfl⟩ hj d
  · intro j x
    rfl
  · rintro ⟨b,d⟩ ⟨c,e⟩
    obtain ⟨j,hj,huniq⟩ := hsharp b c d e
    refine ⟨j.val,?_,?_⟩
    · apply Prod.ext
      · exact j.property
      · change L b (q j.val b) ⟨j.val,rfl⟩ d = e
        rw [transport b j.val c j.property]
        exact hj
    · intro i hi
      have hic : q i b = c := congrArg Prod.fst hi
      have hsecond : L b c ⟨i,hic⟩ d = e := by
        have hs := congrArg Prod.snd hi
        change L b (q i b) ⟨i,rfl⟩ d = e at hs
        rw [transport b i c hic] at hs
        exact hs
      exact congrArg Subtype.val (huniq ⟨i,hic⟩ hsecond)

/-- Exact group membership follows if every fiber-preserving permutation
is in G and each desired quotient row has a lift in G. -/
theorem weighted_product_group_lift {J B D : Type*} [Fintype J] [Fintype B]
    [Fintype D] [DecidableEq D] [DecidableEq B]
    (G : Subgroup (Equiv.Perm (B × D)))
    (kernel : ∀ g : Equiv.Perm (B × D), (∀ x, (g x).1 = x.1) → g ∈ G)
    (q : J → Equiv.Perm B)
    (lifts : ∀ j, ∃ g : Equiv.Perm (B × D), g ∈ G ∧
      ∀ x, (g x).1 = q j x.1)
    (count : ∀ b c, Fintype.card {j // q j b = c} = Fintype.card D)
    (K : Finset J) (f : J → Equiv.Perm (B × D))
    (fproj : ∀ j ∈ K, ∀ x, (f j x).1 = q j x.1)
    (fdis : ∀ i ∈ K, ∀ j ∈ K, ∀ x, f i x = f j x → i = j) :
    ∃ P : J → Equiv.Perm (B × D),
      (∀ j, P j ∈ G) ∧
      (∀ j ∈ K, P j = f j) ∧ (∀ j x, (P j x).1 = q j x.1) ∧
      ∀ x y, ∃! j, P j x = y := by
  obtain ⟨P,hpin,hproj,hsharp⟩ := weighted_product_lift q count K f fproj fdis
  refine ⟨P,?_,hpin,hproj,hsharp⟩
  intro j
  obtain ⟨g,hg,hgproj⟩ := lifts j
  have hk : P j * g⁻¹ ∈ G := by
    apply kernel
    intro x
    rw [Equiv.Perm.mul_apply, hproj, ← hgproj]
    simp
  have h := G.mul_mem hk hg
  simpa [mul_assoc] using h

/-- A sharp family on the product projects to a weighted quotient
collection. Nonempty fibers allow one fixed source point per quotient
block. -/
theorem sharp_product_count {J B D : Type*} [Fintype J] [Fintype D]
    [Nonempty D] [DecidableEq B]
    (q : J → Equiv.Perm B) (P : J → Equiv.Perm (B × D))
    (proj : ∀ j x, (P j x).1 = q j x.1)
    (sharp : ∀ x y, ∃! j, P j x = y) :
    ∀ b c, Fintype.card {j // q j b = c} = Fintype.card D := by
  intro b c
  let d0 : D := Classical.choice inferInstance
  let ev (j : {j // q j b = c}) : D := (P j.val (b,d0)).2
  have hi : Function.Injective ev := by
    intro i j h
    apply Subtype.ext
    obtain ⟨k,hk,hu⟩ := sharp (b,d0) (c,ev j)
    have hi' : P i.val (b,d0) = (c,ev j) := by
      exact Prod.ext ((proj i.val (b,d0)).trans i.property) h
    have hj' : P j.val (b,d0) = (c,ev j) := by
      exact Prod.ext ((proj j.val (b,d0)).trans j.property) rfl
    exact (hu i.val hi').trans (hu j.val hj').symm
  have hs : Function.Surjective ev := by
    intro d
    obtain ⟨j,hj,_⟩ := sharp (b,d0) (c,d)
    have hc : q j b = c := (proj j (b,d0)).symm.trans (congrArg Prod.fst hj)
    exact ⟨⟨j,hc⟩, congrArg Prod.snd hj⟩
  exact Fintype.card_congr (Equiv.ofBijective ev ⟨hi,hs⟩)


theorem endPermR_apply {X L : Type*} (F : L → Equiv.Perm X) (w : List L) (x : X) :
    (w.foldr (fun i g => F i * g) 1) x = w.foldr (fun i u => F i u) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.foldr_cons, Equiv.Perm.mul_apply]
    exact congrArg (F i) ih

theorem endPermR_append {X L : Type*} (F : L → Equiv.Perm X)
    (u v : List L) :
    (u ++ v).foldr (fun i g => F i * g) 1 =
      u.foldr (fun i g => F i * g) 1 * v.foldr (fun i g => F i * g) 1 := by
  induction u with
  | nil => simp
  | cons i u ih => simp [ih,mul_assoc]

/-- Every element of a finite permutation group generated by a family
has a positive word representative. Finite order is what removes the
need for explicit inverse letters. -/
theorem positive_word {X L : Type*} [Fintype X] [DecidableEq X]
    (F : L → Equiv.Perm X) {g : Equiv.Perm X}
    (hg : g ∈ Subgroup.closure (Set.range F)) :
    ∃ w : List L, w.foldr (fun i p => F i * p) 1 = g := by
  let wordMonoid : Submonoid (Equiv.Perm X) :=
    { carrier := Set.range (fun w : List L => w.foldr (fun i g => F i * g) 1)
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro a b ⟨u,rfl⟩ ⟨v,rfl⟩
        exact ⟨u ++ v, endPermR_append F u v⟩ }
  have hle : Submonoid.closure (Set.range F) ≤ wordMonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨[i], by simp⟩
  have hg' : g ∈ Submonoid.closure (Set.range F) := by
    change g ∈ (Subgroup.closure (Set.range F)).toSubmonoid at hg
    rwa [Subgroup.closure_toSubmonoid_of_finite] at hg
  exact hle hg'

/-- Convert any indexed sharp permutation family in the generated group
to a finite positive-word family, keeping the three specified literal
words as prescribed representatives. -/
theorem indexed_sharp_words {X J : Type*} [Fintype X] [DecidableEq X]
    [Fintype J] (F : Fin 2 → Equiv.Perm X) (P : J → Equiv.Perm X)
    (hmem : ∀ j, P j ∈ Subgroup.closure (Set.range F))
    (hsharp : ∀ x y, ∃! j, P j x = y)
    (iI iA iB : J) (hIA : iI ≠ iA) (hIB : iI ≠ iB) (hAB : iA ≠ iB)
    (hI : P iI = 1) (hA : P iA = F 0) (hB : P iB = F 1) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ x y, ∃! w, w ∈ W ∧ w.foldr (fun i u => F i u) x = y := by
  classical
  let s (j : J) : List (Fin 2) :=
    if j = iI then [] else if j = iA then [0] else if j = iB then [1]
    else Classical.choose (positive_word F (hmem j))
  have hs (j : J) : (s j).foldr (fun i g => F i * g) 1 = P j := by
    by_cases h : j = iI
    · subst j
      simp [s,hI]
    · by_cases ha : j = iA
      · subst j
        simp [s,h, hA]
      · by_cases hb : j = iB
        · subst j
          simp [s,h,ha,hB]
        · simp only [s,if_neg h,if_neg ha,if_neg hb]
          exact Classical.choose_spec (positive_word F (hmem j))
  let W : Finset (List (Fin 2)) := univ.image s
  have hsiI : s iI = [] := by simp [s]
  have hsiA : s iA = [0] := by simp [s, hIA.symm]
  have hsiB : s iB = [1] := by simp [s, hIB.symm, hAB.symm]
  refine ⟨W,mem_image.mpr ⟨iI, mem_univ _, hsiI⟩,?_,?_⟩
  · intro i
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hcases i with rfl|rfl
    · exact mem_image.mpr ⟨iA,mem_univ _,hsiA⟩
    · exact mem_image.mpr ⟨iB,mem_univ _,hsiB⟩
  · intro x y
    obtain ⟨j,hj,hu⟩ := hsharp x y
    have eval (i : J) : (s i).foldr (fun i u => F i u) x = P i x :=
      (endPermR_apply F (s i) x).symm.trans (congrArg (fun a : Equiv.Perm X => a x) (hs i))
    refine ⟨s j,⟨mem_image.mpr ⟨j,mem_univ _,rfl⟩,(eval j).trans hj⟩,?_⟩
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw.1
    have hi := hu i ((eval i).symm.trans hw.2)
    rw [hi]

/-- Chart wrapper that consumes the canonical swap-fiber assumption,
weighted quotient rows with actual lifts, and three separately indexed
prescriptions, yielding the exact upstream foldr word conclusion. -/
theorem weighted_chart_words {X B D J : Type*} [Fintype X] [DecidableEq X]
    [Fintype J] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    (F : Fin 2 → Equiv.Perm X) (e : X ≃ B × D)
    (hswap : ∀ x y, (e x).1 = (e y).1 →
      Equiv.swap x y ∈ Subgroup.closure (Set.range F))
    (q : J → Equiv.Perm B)
    (lifts : ∀ j, ∃ g ∈ Subgroup.closure (Set.range F), ∀ x,
      (e (g x)).1 = q j (e x).1)
    (count : ∀ b c, Fintype.card {j // q j b = c} = Fintype.card D)
    (iI iA iB : J) (hIA : iI ≠ iA) (hIB : iI ≠ iB) (hAB : iA ≠ iB)
    (projI : ∀ x, (e x).1 = q iI (e x).1)
    (projA : ∀ x, (e (F 0 x)).1 = q iA (e x).1)
    (projB : ∀ x, (e (F 1 x)).1 = q iB (e x).1)
    (derA : ∀ x, F 0 x ≠ x) (derB : ∀ x, F 1 x ≠ x)
    (disAB : ∀ x, F 0 x ≠ F 1 x) :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ x y, ∃! w, w ∈ W ∧ w.foldr (fun i u => F i u) x = y := by
  classical
  let K : Finset J := {iI,iA,iB}
  let f0 (i : J) : Equiv.Perm X :=
    if i = iA then F 0 else if i = iB then F 1 else 1
  have fI : f0 iI = 1 := by simp [f0,hIA,hIB]
  have fA : f0 iA = F 0 := by simp [f0]
  have fB : f0 iB = F 1 := by simp [f0,hAB.symm]
  let f (i : J) : Equiv.Perm (B × D) := e.permCongr (f0 i)
  have fproj : ∀ j ∈ K, ∀ x, (f j x).1 = q j x.1 := by
    intro j hj x
    rcases (show j = iI ∨ j = iA ∨ j = iB from by simpa [K] using hj) with hjI|hjA|hjB
    · subst j
      simpa [f,fI] using projI (e.symm x)
    · subst j
      simpa [f,fA] using projA (e.symm x)
    · subst j
      simpa [f,fB] using projB (e.symm x)
  have fdis : ∀ i ∈ K, ∀ j ∈ K, ∀ x, f i x = f j x → i = j := by
    intro i hi j hj x hh
    have he : f0 i (e.symm x) = f0 j (e.symm x) := e.injective hh
    have hi' : i = iI ∨ i = iA ∨ i = iB := by simpa [K] using hi
    have hj' : j = iI ∨ j = iA ∨ j = iB := by simpa [K] using hj
    rcases hi' with hi'|hi'|hi' <;> rcases hj' with hj'|hj'|hj'
    all_goals subst i; subst j
    all_goals simp only [fI,fA,fB,Equiv.Perm.one_apply] at he
    all_goals first
      | rfl
      | exact (derA _ he).elim
      | exact (derA _ he.symm).elim
      | exact (derB _ he).elim
      | exact (derB _ he.symm).elim
      | exact (disAB _ he).elim
      | exact (disAB _ he.symm).elim
  obtain ⟨Q,hpin,hproj,hsharp⟩ := weighted_product_lift q count K f fproj fdis
  let P : J → Equiv.Perm X := fun i => e.permCongr.symm (Q i)
  have projP (j : J) (x : X) : (e (P j x)).1 = q j (e x).1 := by
    simpa [P,Equiv.permCongr_symm_apply] using hproj j (e x)
  have hmem (j : J) : P j ∈ Subgroup.closure (Set.range F) := by
    obtain ⟨g,hg,hgp⟩ := lifts j
    exact FaberR170Reducer.quotient_lift_mem (Subgroup.closure (Set.range F))
      (fun x => (e x).1) hswap (P j) g hg (fun x => (projP j x).trans (hgp x).symm)
  have sharpP (x y : X) : ∃! j, P j x = y := by
    obtain ⟨j,hj,hu⟩ := hsharp (e x) (e y)
    refine ⟨j,?_,?_⟩
    · simp [P,hj]
    · intro i hi
      apply hu
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact hi
  have pinP (i : J) (hi : i ∈ K) : P i = f0 i := by
    change e.permCongr.symm (Q i) = f0 i
    rw [hpin i hi]
    exact e.permCongr.symm_apply_apply _
  exact indexed_sharp_words F P hmem sharpP iI iA iB hIA hIB hAB
    ((pinP iI (by simp [K])).trans fI)
    ((pinP iA (by simp [K])).trans fA)
    ((pinP iB (by simp [K])).trans fB)

end FaberR170


-- Reduction arxiv-2509.13432.R2.H2.R1 of step arxiv-2509.13432.R2.H2
-- Weighted quotient completion for a fixed legal factorization; the free group case is discharged.
-- Credit: @TheBeems
namespace OMA.R_arxiv_2509_13432_R2_H2_R1
open OMA.S_arxiv_2509_13432

def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
    (∀ x y, Relation.ReflTransGen edge x y) →
    vertexTransitive edge →
    (∀ v, {u | edge v u}.ncard = 2) →
    ∀ F : Fin 2 → Equiv.Perm (Fin n),
    (∀ v i, edge v (F i v)) →
    (∀ v u, edge v u → ∃! i, F i v = u) →
    let G := Subgroup.closure (Set.range F)
    (∃ x y, x ≠ y ∧ Equiv.swap x y ∈ G) →
    ∃ k m : ℕ, 0 < k ∧ k < n ∧ 1 < m ∧
      ∃ e : Fin n ≃ Fin k × Fin m,
      (∀ x y, (e x).1 = (e y).1 ↔ Equiv.swap x y ∈ G) ∧
      ∃ Q : Fin n → Equiv.Perm (Fin k),
      (∀ i, ∃ g ∈ G, ∀ x, (e (g x)).1 = Q i ((e x).1)) ∧
      (∀ b c, Fintype.card {i : Fin n // Q i b = c} = m) ∧
      ∃ i₀ i₁ i₂ : Fin n, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      (∀ x, (e x).1 = Q i₀ ((e x).1)) ∧
      (∀ x, (e (F 0 x)).1 = Q i₁ ((e x).1)) ∧
      (∀ x, (e (F 1 x)).1 = Q i₂ ((e x).1))

def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ edge : Fin n → Fin n → Prop,
    (∀ v, ¬ edge v v) →
    (∀ x y, Relation.ReflTransGen edge x y) →
    vertexTransitive edge →
    (∀ v, {u | edge v u}.ncard = 2) →
    ∀ F : Fin 2 → Equiv.Perm (Fin n),
    (∀ v i, edge v (F i v)) →
    (∀ v u, edge v u → ∃! i, F i v = u) →
    let G := Subgroup.closure (Set.range F)
    (∀ x y, Equiv.swap x y ∈ G → x = y) →
    (¬ ∀ (g : G) x, g.val x = x → g = 1) →
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R2.H2 := by
  classical
  intro h1 h2 n hn edge hloop hconn hvt hdeg F hF hlabels
  let G := Subgroup.closure (Set.range F)
  have derA (x : Fin n) : F 0 x ≠ x := by
    intro h
    exact hloop x (by simpa only [h] using hF x 0)
  have derB (x : Fin n) : F 1 x ≠ x := by
    intro h
    exact hloop x (by simpa only [h] using hF x 1)
  have disAB (x : Fin n) : F 0 x ≠ F 1 x := by
    intro h
    obtain ⟨i,hi,hu⟩ := hlabels x (F 1 x) (hF x 1)
    have h01 : (0 : Fin 2) = 1 := (hu 0 h).trans (hu 1 rfl).symm
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  by_cases hs : ∃ x y, x ≠ y ∧ Equiv.swap x y ∈ G
  · obtain ⟨k,m,hk,hkn,hm,e,he,Q,hQ,hcount,i₀,i₁,i₂,h01,h02,h12,hI,hA,hB⟩ :=
      h1 n hn edge hloop hconn hvt hdeg F hF hlabels hs
    have count : ∀ b c, Fintype.card {i // Q i b = c} = Fintype.card (Fin m) := by
      intro b c
      simpa only [Fintype.card_fin] using hcount b c
    exact FaberR170.weighted_chart_words F e (fun x y => (he x y).mp)
      Q hQ count i₀ i₁ i₂ h01 h02 h12 hI hA hB derA derB disAB
  · have hnoswap : ∀ x y, Equiv.swap x y ∈ G → x = y := by
      intro x y hxy
      by_contra hne
      exact hs ⟨x,y,hne,hxy⟩
    by_cases hfree : ∀ (g : G) x, g.val x = x → g = 1
    · let x0 : Fin n := ⟨0,hn⟩
      let _ : Nonempty (Fin n) := ⟨x0⟩
      have labels : ∀ x y, edge x y → ∃ i, F i x = y :=
        fun x y h => (hlabels x y h).exists
      have trans : ∀ x y, ∃ g : G, g.val x = y :=
        FaberR170Reducer.graph_transitive edge F labels hconn
      obtain ⟨P,hm,sharp,hr⟩ := FaberR170Reducer.free_group_indexed G trans hfree
      have hI_mem : (1 : Equiv.Perm (Fin n)) ∈ Set.range P := by
        rw [hr]
        exact G.one_mem
      have hA_mem : F 0 ∈ Set.range P := by
        rw [hr]
        exact Subgroup.subset_closure ⟨0,rfl⟩
      have hB_mem : F 1 ∈ Set.range P := by
        rw [hr]
        exact Subgroup.subset_closure ⟨1,rfl⟩
      obtain ⟨iI,hI⟩ := hI_mem
      obtain ⟨iA,hA⟩ := hA_mem
      obtain ⟨iB,hB⟩ := hB_mem
      have hIA : iI ≠ iA := by
        intro h
        have hh : F 0 = 1 := hA.symm.trans ((congrArg P h).symm.trans hI)
        exact derA x0 (congrArg (fun p : Equiv.Perm (Fin n) => p x0) hh)
      have hIB : iI ≠ iB := by
        intro h
        have hh : F 1 = 1 := hB.symm.trans ((congrArg P h).symm.trans hI)
        exact derB x0 (congrArg (fun p : Equiv.Perm (Fin n) => p x0) hh)
      have hAB : iA ≠ iB := by
        intro h
        have hh : F 0 = F 1 := hA.symm.trans ((congrArg P h).trans hB)
        exact disAB x0 (congrArg (fun p : Equiv.Perm (Fin n) => p x0) hh)
      exact FaberR170.indexed_sharp_words F P hm sharp iI iA iB
        hIA hIB hAB hI hA hB
    · exact h2 n hn edge hloop hconn hvt hdeg F hF hlabels hnoswap hfree

end OMA.R_arxiv_2509_13432_R2_H2_R1
