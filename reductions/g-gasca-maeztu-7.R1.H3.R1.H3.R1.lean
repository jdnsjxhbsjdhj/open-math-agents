import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1
import Mathlib

/-!
# Five lines covering thirty nodes without a triple of seven-node lines

A line is identified by the set of nodes on it. Call a family full if
five distinct line traces together contain thirty nodes. First isolate
the four-line obstruction and separation of distinct full families.
The remaining steps distinguish one to four full families from five
families of disjoint six-node lines.

Here is the reason for the cutoff at five. Fix a trace in one family.
At most five of its nodes can belong to any other full family, since
two distinct traces meet at most once. The sets of missed nodes for
four other families are disjoint. If the trace has k nodes, this gives
4(k - 5) ≤ k, hence k ≤ 6. Equality is then forced on all five traces
by the thirty nodes in the union.

The degree-seven statement was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Rule out 26 or more nodes on at most four lines in the absence of a triple. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    (¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    ∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25

/-- Two distinct full families share no line and miss disjoint sets of nodes. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    (¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let full := fun R : Finset (Finset (ℝ × ℝ)) =>
      (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30
    ∀ R Q, full R → full Q → R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id)

/-- Exclude one to four full families, with at least five private nodes per line. -/
def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    (¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let full := fun R : Finset (Finset (ℝ × ℝ)) =>
      (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), (∀ R, R ∈ G ↔ full R) →
    1 ≤ G.card → G.card ≤ 4 →
    (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
    (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id)) → False

/-- Exclude five families, each partitioning thirty nodes into five sets of six. -/
def H4 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    (¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
    let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let full := fun R : Finset (Finset (ℝ × ℝ)) =>
      (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 5 →
    (∀ R ∈ G, full R ∧ (∀ l ∈ R, l.card = 6) ∧
      ∀ l ∈ R, ∀ m ∈ R, l ≠ m → Disjoint l m) →
    (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id)) → False

/-- Two distinct points determine a unique trace. -/
theorem transfer {u v : ℝ × ℝ × ℝ} {x y z : ℝ × ℝ}
    (proper : u.1 ≠ 0 ∨ u.2.1 ≠ 0) (ne : x ≠ y)
    (hx : u.1*x.1 + u.2.1*x.2 + u.2.2 = 0) (hy : u.1*y.1 + u.2.1*y.2 + u.2.2 = 0)
    (gx : v.1*x.1 + v.2.1*x.2 + v.2.2 = 0) (gy : v.1*y.1 + v.2.1*y.2 + v.2.2 = 0)
    (hz : u.1*z.1 + u.2.1*z.2 + u.2.2 = 0) : v.1*z.1 + v.2.1*z.2 + v.2.2 = 0 := by
  have d : u.1*v.2.1 - u.2.1*v.1 = 0 := by
    by_contra nd
    apply ne
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
        linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
        linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
  rcases proper with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b

/-- The private part of a line is what remains after removing the other four. -/
theorem privatePart {R : Finset (Finset (ℝ × ℝ))} {l : Finset (ℝ × ℝ)}
    (hl : l ∈ R) (size : (R.biUnion id).card = 30)
    (small : ((R.erase l).biUnion id).card ≤ 25) :
    5 ≤ (l \ (R.erase l).biUnion id).card := by
  have e : R.biUnion id = (l \ (R.erase l).biUnion id) ∪ (R.erase l).biUnion id := by
    conv_lhs => rw [← insert_erase hl, biUnion_insert]
    simp
  rw [e] at size
  have := card_union_le (l \ (R.erase l).biUnion id) ((R.erase l).biUnion id)
  omega

/-- Four disjoint sets of missed nodes each account for at least k - 5 of
the k nodes of a given trace in the fifth family. -/
theorem sixBound {X : Finset (ℝ × ℝ)} {G : Finset (Finset (Finset (ℝ × ℝ)))}
    (five : G.card = 5) (width : ∀ R ∈ G, R.card = 5)
    (separate : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    {R : Finset (Finset (ℝ × ℝ))} (hR : R ∈ G) {l : Finset (ℝ × ℝ)} (hl : l ∈ R)
    (sub : l ⊆ X) (meet : ∀ Q ∈ G, ∀ t ∈ Q, l ≠ t → (l ∩ t).card ≤ 1) :
    l.card ≤ 6 := by
  have part : ∀ Q ∈ G.erase R, l.card ≤ (l ∩ (X \ Q.biUnion id)).card + 5 := by
    intro Q hQ
    obtain ⟨ne,q⟩ := mem_erase.mp hQ
    have dis := (separate R hR Q q (Ne.symm ne)).1
    have cover : l \ (X \ Q.biUnion id) ⊆ Q.biUnion fun t => l ∩ t := by
      intro x hx
      obtain ⟨xl,n⟩ := mem_sdiff.mp hx
      have xQ : x ∈ Q.biUnion id := by
        by_contra bad
        exact n (mem_sdiff.mpr ⟨sub xl,bad⟩)
      obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xQ
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨xl,xt⟩⟩
    have bound : (l \ (X \ Q.biUnion id)).card ≤ 5 := by
      calc
        _ ≤ (Q.biUnion fun t => l ∩ t).card := card_le_card cover
        _ ≤ ∑ t ∈ Q, (l ∩ t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ Q, 1 := sum_le_sum fun t ht =>
            meet Q q t ht fun e => disjoint_left.mp dis hl (e.symm ▸ ht)
        _ = 5 := by simp [width Q q]
    have := card_sdiff_add_card_inter l (X \ Q.biUnion id)
    omega
  have inside : ((G.erase R).biUnion fun Q => l ∩ (X \ Q.biUnion id)) ⊆ l :=
    biUnion_subset.mpr fun Q _ => inter_subset_left
  have eq := card_biUnion (s := G.erase R) (t := fun Q => l ∩ (X \ Q.biUnion id))
    fun Q hQ Q' hQ' ne => by
      have d := (separate Q (mem_of_mem_erase hQ) Q' (mem_of_mem_erase hQ') ne).2
      exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right d)
  have s1 := sum_le_sum part
  rw [sum_add_distrib, sum_const, sum_const, card_erase_of_mem hR, five] at s1
  simp only [smul_eq_mul] at s1
  have s2 := card_le_card inside
  rw [eq] at s2
  omega

/-- Thirty nodes saturate the sum of the five upper bounds. -/
theorem partition {R : Finset (Finset (ℝ × ℝ))} (size : R.card = 5)
    (full : (R.biUnion id).card = 30) (bound : ∀ l ∈ R, l.card ≤ 6) :
    (∀ l ∈ R, l.card = 6) ∧ ∀ l ∈ R, ∀ m ∈ R, l ≠ m → Disjoint l m := by
  have total : ∑ l ∈ R, l.card ≤ 30 := by
    calc
      _ ≤ ∑ _l ∈ R, 6 := sum_le_sum bound
      _ = 30 := by simp [size]
  constructor
  · intro l hl
    have a := card_biUnion_le (s := R) (t := id)
    have b := add_sum_erase R (fun t => t.card) hl
    have c : ∑ t ∈ R.erase l, t.card ≤ 4 * 6 := by
      calc
        _ ≤ ∑ _t ∈ R.erase l, 6 := sum_le_sum fun t ht => bound t (mem_of_mem_erase ht)
        _ = 4 * 6 := by rw [sum_const, card_erase_of_mem hl, size, smul_eq_mul]
    have := bound l hl
    simp only [id_eq] at a
    omega
  · intro l hl m hm ne
    have a := card_biUnion_le (s := R.erase l) (t := id)
    have b := add_sum_erase R (fun t => t.card) hl
    have e : R.biUnion id = l ∪ (R.erase l).biUnion id := by
      conv_lhs => rw [← insert_erase hl]
      rw [biUnion_insert]
      rfl
    rw [e] at full
    have c := card_union_add_card_inter l ((R.erase l).biUnion id)
    simp only [id_eq] at a b
    have z : (l ∩ (R.erase l).biUnion id).card = 0 := by omega
    refine disjoint_left.mpr fun x xl xm => notMem_empty x (card_eq_zero.mp z ▸ mem_inter.mpr
      ⟨xl,mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨ne.symm,hm⟩,xm⟩⟩)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1.H3 := by
  intro four separate small large X gc cap flat L good cover
  let line := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
    (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
  let full := fun R : Finset (Finset (ℝ × ℝ)) =>
    (∀ l ∈ R, line l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30
  have atMost : ∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line l) →
      D.card ≤ 4 → (D.biUnion id).card ≤ 25 := four X gc cap flat
  have sub : ∀ l, line l → l ⊆ X := by
    rintro l ⟨u,_,rfl⟩
    exact filter_subset _ _
  have meet : ∀ l t, line l → line t → l ≠ t → (l ∩ t).card ≤ 1 := by
    rintro l t ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ne
    apply card_le_one.mpr
    intro x hx y hy
    by_contra dif
    simp only [mem_inter, mem_filter] at hx hy
    apply ne
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      ⟨transfer (u := u) (v := v) (z := z) hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
       transfer (u := v) (v := u) (z := z) hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  let B := fun i : Fin 5 =>
    X.filter fun p => (L i).1*p.1 + (L i).2.1*p.2 + (L i).2.2 = 0
  let W := univ.image B
  have lines : ∀ l ∈ W, line l := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  have U : W.biUnion id = X.filter (fun p => ∃ i,
      (L i).1*p.1 + (L i).2.1*p.2 + (L i).2.2 = 0) := by
    ext p
    rw [show W = univ.image B from rfl, image_biUnion]
    simp only [mem_biUnion,B,id_eq,mem_univ,
      true_and,mem_filter]
    exact exists_and_left
  have many : (W.biUnion id).card = 30 := by rw [U,cover]
  have size : W.card = 5 := by
    have upper : W.card ≤ 5 := by
      simpa only [card_univ,Fintype.card_fin] using (card_image_le (s := univ) (f := B))
    by_contra ne
    have := atMost W lines (by omega)
    omega
  let F := X.powerset.powerset.filter full
  have all : ∀ R, R ∈ F ↔ full R := by
    intro R
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr
      fun l hl => mem_powerset.mpr (sub l (h.1 l hl)), h⟩⟩
  have sep : ∀ R ∈ F, ∀ Q ∈ F, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id) :=
    fun R hR Q hQ => separate X gc cap flat atMost R Q ((all R).mp hR) ((all Q).mp hQ)
  by_cases few : F.card ≤ 4
  · have nonempty : F.Nonempty := ⟨W,(all W).mpr ⟨lines,size,many⟩⟩
    refine small X gc cap flat atMost F all (card_pos.mpr nonempty) few ?_ sep
    intro R hR l hl
    obtain ⟨ll,sz,eq⟩ := (all R).mp hR
    exact privatePart hl eq (atMost (R.erase l) (fun t ht => ll t (mem_of_mem_erase ht))
      (by rw [card_erase_of_mem hl,sz]))
  obtain ⟨G,sG,five⟩ := exists_subset_card_eq (show 5 ≤ F.card by omega)
  have each : ∀ R ∈ G, full R := fun R hR => (all R).mp (sG hR)
  have pairs : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id) :=
    fun R hR Q hQ => sep R (sG hR) Q (sG hQ)
  refine large X gc cap flat atMost G five ?_ pairs
  intro R hR
  have f := each R hR
  refine ⟨f, partition f.2.1 f.2.2 ?_⟩
  intro l hl
  have ll := f.1 l hl
  exact sixBound five (fun Q hQ => (each Q hQ).2.1) pairs hR hl (sub l ll)
    (fun Q hQ t ht => meet l t ll ((each Q hQ).1 t ht))

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1
