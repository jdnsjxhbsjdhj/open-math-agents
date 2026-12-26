import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @TheBeems

/-! Discharge the full symmetric group case via finite Hall matching; separate the remaining proper groups by uniform cyclic block projections. -/
namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.S_arxiv_2509_13432

open Finset

private theorem regular_hall {X : Type*} [Fintype X] [DecidableEq X]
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
private theorem one_more_row {X : Type*} [Fintype X] [DecidableEq X]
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
private theorem complete_rows {X : Type*} [Fintype X] [DecidableEq X]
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
private theorem complete_sharp {X : Type*} [Fintype X] [DecidableEq X]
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
private theorem complete_prescribed {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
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
private theorem complete_prescribed_indexed {n : ℕ} (hn : 0 < n)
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

private theorem legal_full_group_chart {n : ℕ} (hn : 0 < n)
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


def H1 : Prop :=
  ∀ n:ℕ,0 < n → ∀ E:Fin n → Fin n → Prop,let V (F:Fin 2 → Equiv.Perm (Fin n)):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u → ∃! i,F i v = u); let G (F:Fin 2 → Equiv.Perm (Fin n)):= Subgroup.closure (Set.range F); (∀ v,¬ E v v) → (∀ x y,Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v,{u | E v u}.ncard = 2) → (¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k → ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∃ v u,E v u ∧ ¬ E u v) → (¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y) → (¬ Nat.Prime n) → let C (t:Bool):Prop:=∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:Equiv.Perm (Fin n),X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:Equiv.Perm (Fin n),g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) ∧ (t=true → ∃ K:Subgroup (Equiv.Perm (Fin n)), K≤G F ∧ Y*X⁻¹∈K ∧ (∀ g:K,∀ x,(e (g.val x)).1=(e x).1) ∧ (∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y)); let U:Prop := ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n → Fin k,Function.Surjective π ∧ ∃ q:Equiv.Perm (Fin k),∀ i, (∀ x,π (F i x)=π x) ∨ (∀ x,π (F i x)=q (π x)); C false → (¬ C true) → (∀ F,V F → G F ≠ ⊤) → U → ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ P:Fin n → Equiv.Perm (Fin n),(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:Equiv.Perm (Fin n)) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

def H2 : Prop :=
  ∀ n:ℕ,0 < n → ∀ E:Fin n → Fin n → Prop,let V (F:Fin 2 → Equiv.Perm (Fin n)):= (∀ v i,E v (F i v)) ∧ (∀ v u,E v u → ∃! i,F i v = u); let G (F:Fin 2 → Equiv.Perm (Fin n)):= Subgroup.closure (Set.range F); (∀ v,¬ E v v) → (∀ x y,Relation.ReflTransGen E x y) → vertexTransitive E → (∀ v,{u | E v u}.ncard = 2) → (¬ ∃ m k:ℕ,2 ≤ m ∧ 0 < k ∧ ∃ e:Fin n ≃ ZMod m × (ZMod k → ZMod 2),∀ v u,E v u ↔ (e u).1 = (e v).1+1 ∧ ∀ i:ZMod k,i ≠ 0 → (e u).2 i = (e v).2 (i+1)) → (∃ v u,E v u ∧ ¬ E u v) → (¬ ∀ x y,Relation.EqvGen (fun a b => ∃ z,E a z ∧ E b z) x y ↔ Relation.EqvGen (fun a b => ∃ z,E z a ∧ E z b) x y) → (¬ Nat.Prime n) → (∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n → Fin k,Function.Surjective π ∧ ∃ σ:Fin 2 → Equiv.Perm (Fin k),∀ i x,π (F i x)=σ i (π x)) → let C (t:Bool):Prop:=∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k m:ℕ,1<k ∧ k<n ∧ 1 < m ∧ ∃ e:Fin n≃Fin k×Fin m,∃ q:Equiv.Perm (Fin k),∃ X Y Z:Equiv.Perm (Fin n),X∈G F ∧ Y∈G F ∧ Z∈G F ∧ (∀ g:Equiv.Perm (Fin n),g=1 ∨ g=F 0 ∨ g=F 1 → g=X ∨ g=Y ∨ g=Z) ∧ (∀ i x,(e (F i x)).1=(e x).1 ∨ (e (F i x)).1=q (e x).1) ∧ (((∀ x,(e (X x)).1=(e x).1) ∧ (∀ x,(e (Z x)).1=q (e x).1)) ∨ ((∀ x,(e (X x)).1=q (e x).1) ∧ (∀ x,(e (Z x)).1=(e x).1))) ∧ (t=true → ∃ K:Subgroup (Equiv.Perm (Fin n)), K≤G F ∧ Y*X⁻¹∈K ∧ (∀ g:K,∀ x,(e (g.val x)).1=(e x).1) ∧ (∀ x y,(e x).1=(e y).1 → ∃! g:K,g.val x=y)); let U:Prop := ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n → Fin k,Function.Surjective π ∧ ∃ q:Equiv.Perm (Fin k),∀ i, (∀ x,π (F i x)=π x) ∨ (∀ x,π (F i x)=q (π x)); C false → (¬ C true) → (∀ F,V F → G F ≠ ⊤) → (¬ U) → ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ P:Fin n → Equiv.Perm (Fin n),(∀ i,P i ∈ G F) ∧ (∀ v u,∃! i,P i v = u) ∧ (1:Equiv.Perm (Fin n)) ∈ Set.range P ∧ F 0 ∈ Set.range P ∧ F 1 ∈ Set.range P

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 n hn E V G hloop hconn hvt hdeg hshift hasym hneq hnprime hblock C hc hnc
  by_cases hfull : ∃ F : Fin 2 → Equiv.Perm (Fin n), V F ∧ G F = ⊤
  · obtain ⟨F,hV,hG⟩ := hfull
    exact ⟨F,hV,legal_full_group_chart hn E F hloop hV hG⟩
  · have hproper : ∀ F,V F → G F ≠ ⊤ := by
      intro F hV hG
      exact hfull ⟨F,hV,hG⟩
    let U : Prop := ∃ F:Fin 2 → Equiv.Perm (Fin n),V F ∧ ∃ k:ℕ,1<k ∧ k<n ∧ ∃ π:Fin n → Fin k,Function.Surjective π ∧ ∃ q:Equiv.Perm (Fin k),∀ i, (∀ x,π (F i x)=π x) ∨ (∀ x,π (F i x)=q (π x))
    by_cases hu : U
    · exact h1 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hc hnc hproper hu
    · exact h2 n hn E hloop hconn hvt hdeg hshift hasym hneq hnprime hblock hc hnc hproper hu

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
