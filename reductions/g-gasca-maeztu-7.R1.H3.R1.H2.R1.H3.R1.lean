import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1
import Mathlib

/-!
# Three maximal lines in the complement of three carriers

We reduce the case of exactly three maximal lines in the degree-four
complement to two finite incidence problems. Nodes are just labels. All
geometry enters through the tests for membership in a line. On the
three carriers, the tests use one parameter per node.

* H1 uses the three sides of a triangle. On the carriers the coordinates
  are (0,1,-s), (-s,0,1), (1,-s,0). The determinant for a transversal
  through nodes with parameters u,v,w vanishes exactly when u*v*w = 1.
* H2 uses three lines through one point, including the case of parallel
  carriers. The coordinates are (0,1,s), (1,0,-s), (1,-1,s). The
  corresponding determinant vanishes exactly when u+v+w = 0.

The other fifteen nodes have coordinates (1,s,t). Both problems use
only the traces of the homogeneous linear forms. The all-node trace is
excluded. Allowing an empty trace in a cover accommodates the line at
infinity and does not affect the family of maximal lines.

The statement of the degree-seven problem was adapted by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H3_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- The product equation on a triangle of carriers. -/
def H1 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Finset ι) (D : Fin 3 → Finset ι) (s t : ι → ℝ),
    X.card = 36 → (∀ k, D k ⊆ X ∧ (D k).card = 7) →
    (∀ k l, k ≠ l → Disjoint (D k) (D l)) →
    (∀ i ∈ X, s i ≠ 0) → (∀ i ∈ X, (∀ k, i ∉ D k) → t i ≠ 0) →
    let line := fun G : Finset ι => G ≠ X ∧ ∃ a b c : ℝ, G = X.filter fun i =>
      (if i ∈ D 0 then b-c*s i else if i ∈ D 1 then c-a*s i
       else if i ∈ D 2 then a-b*s i else a+b*s i+c*t i) = 0
    (∀ G, line G → G.card ≤ 7) →
    (∀ i ∈ X, ∃ T : Fin 7 → Finset ι, (∀ j, line (T j)) ∧
      ∀ k ∈ X, (∃ j, k ∈ T j) ↔ k ≠ i) →
    ∀ F : Finset (Finset ι), (∀ G, G ∈ F ↔ line G ∧ (G.filter fun i => ∀ k, i ∉ D k).card = 5) →
      F.card ≠ 3

/-- The sum equation on three concurrent carriers. -/
def H2 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Finset ι) (D : Fin 3 → Finset ι) (s t : ι → ℝ),
    X.card = 36 → (∀ k, D k ⊆ X ∧ (D k).card = 7) →
    (∀ k l, k ≠ l → Disjoint (D k) (D l)) →
    (∀ i ∈ X, (∀ k, i ∉ D k) → s i ≠ 0 ∧ s i ≠ -1) →
    let line := fun G : Finset ι => G ≠ X ∧ ∃ a b c : ℝ, G = X.filter fun i =>
      (if i ∈ D 0 then b+c*s i else if i ∈ D 1 then a-c*s i
       else if i ∈ D 2 then a-b+c*s i else a+b*s i+c*t i) = 0
    (∀ G, line G → G.card ≤ 7) →
    (∀ i ∈ X, ∃ T : Fin 7 → Finset ι, (∀ j, line (T j)) ∧
      ∀ k ∈ X, (∃ j, k ∈ T j) ↔ k ≠ i) →
    ∀ F : Finset (Finset ι), (∀ G, G ∈ F ↔ line G ∧ (G.filter fun i => ∀ k, i ∉ D k).card = 5) →
      F.card ≠ 3

set_option maxHeartbeats 1600000 in
/-- In homogeneous coordinates a third independent form is available
even when the three original forms are dependent. Choose a point on
each of the first two carriers and take their joining line. -/
theorem frame (u v w : ℝ × ℝ × ℝ) (r s : ℝ × ℝ) :
    let E := fun (l : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => l.1*p.1+l.2.1*p.2+l.2.2
    let spans := fun U V W : ℝ × ℝ → ℝ => ∀ X G : Finset (ℝ × ℝ),
      (∃ a b c : ℝ, G = X.filter fun p => a*p.1+b*p.2+c = 0) ↔
        ∃ a b c : ℝ, G = X.filter fun p => a*U p+b*V p+c*W p = 0
    E u r ≠ 0 → E v r = 0 → E w r ≠ 0 →
    E u s = 0 → E v s ≠ 0 → E w s ≠ 0 →
    spans (E u) (E v) (E w) ∨
      ∃ U V W : ℝ × ℝ → ℝ, spans U V W ∧ (∀ p, U p = 0 ↔ E u p = 0) ∧
        (∀ p, V p = 0 ↔ E v p = 0) ∧ ∀ p, U p + V p = E w p := by
  intro E spans ur vr wr us vs ws
  let det := fun (x y z : ℝ × ℝ × ℝ) =>
    x.1*(y.2.1*z.2.2-y.2.2*z.2.1) + x.2.1*(y.2.2*z.1-y.1*z.2.2) + x.2.2*(y.1*z.2.1-y.2.1*z.1)
  have coords (z l : ℝ × ℝ × ℝ) (h : det u v z ≠ 0) (p : ℝ × ℝ) :
      E l p = det l v z / det u v z * E u p + det u l z / det u v z * E v p +
        det u v l / det u v z * E z p := by
    field_simp [h]
    dsimp only [det,E]
    ring
  have full (z : ℝ × ℝ × ℝ) (h : det u v z ≠ 0) : spans (E u) (E v) (E z) := by
    intro X G
    constructor
    · rintro ⟨a,b,c,rfl⟩
      let l : ℝ × ℝ × ℝ := (a,b,c)
      refine ⟨det l v z / det u v z,det u l z / det u v z,det u v l / det u v z,?_⟩
      exact filter_congr fun p _ => iff_of_eq (congrArg (· = 0) (coords z l h p))
    · rintro ⟨a,b,c,rfl⟩
      refine ⟨a*u.1+b*v.1+c*z.1,a*u.2.1+b*v.2.1+c*z.2.1,a*u.2.2+b*v.2.2+c*z.2.2,?_⟩
      refine filter_congr fun p _ => iff_of_eq (congrArg (· = (0:ℝ)) ?_)
      dsimp only [E]
      ring
  by_cases h : det u v w = 0
  swap
  · exact Or.inl (full w h)
  let z : ℝ × ℝ × ℝ := (r.2-s.2,s.1-r.1,r.1*s.2-r.2*s.1)
  have d : det u v z ≠ 0 := by
    have e : det u v z = E u r * E v s - E u s * E v r := by
      dsimp only [z,det,E]
      ring
    rw [e,us,zero_mul,sub_zero]
    exact mul_ne_zero ur vs
  let x := det w v z / det u v z
  let y := det u w z / det u v z
  have row (p) : x*E u p + y*E v p = E w p := by
    have a := coords z w d p
    rw [h,zero_div,zero_mul,add_zero] at a
    exact a.symm
  have nx : x ≠ 0 := by
    intro hx
    exact wr (by rw [← row r,hx,vr]; ring)
  have ny : y ≠ 0 := by
    intro hy
    exact ws (by rw [← row s,hy,us]; ring)
  refine Or.inr ⟨fun p => x*E u p,fun p => y*E v p,E z,?_,fun p => ?_,fun p => ?_,row⟩
  · intro X G
    rw [full z d X G]
    constructor
    · rintro ⟨a,b,c,rfl⟩
      refine ⟨a/x,b/y,c,filter_congr fun p _ => ?_⟩
      rw [← mul_assoc,div_mul_cancel₀ a nx,← mul_assoc,div_mul_cancel₀ b ny]
    · rintro ⟨a,b,c,rfl⟩
      exact ⟨a*x,b*y,c,filter_congr fun p _ => by simp only [mul_assoc]⟩
  · exact (mul_eq_zero.trans (or_iff_right nx))
  · exact (mul_eq_zero.trans (or_iff_right ny))

theorem unscale {x y t : ℝ} (h : t ≠ 0) (e : x = y*t) : x = 0 ↔ y = 0 := by
  rw [e,mul_eq_zero,or_iff_left h]

/-- Pull back the cover condition, the cap and the maximal-line family
using equality of line traces. -/
theorem transport {X : Finset (ℝ × ℝ)} (gc : IsGC 7 X)
    (cap : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1+b*p.2+c = 0).card ≤ 7)
    (F : Finset (Finset (ℝ × ℝ))) (off : ℝ × ℝ → Prop) [DecidablePred off] (line : Finset (ℝ × ℝ) → Prop)
    (hF : ∀ G, G ∈ F ↔ (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      G = X.filter fun p => a*p.1+b*p.2+c = 0) ∧ (G.filter off).card = 5)
    (eq : ∀ G, line G ↔ G ≠ X ∧ ∃ a b c : ℝ, G = X.filter fun p => a*p.1+b*p.2+c = 0) :
    (∀ G, line G → G.card ≤ 7) ∧
    (∀ i ∈ X, ∃ T : Fin 7 → Finset (ℝ × ℝ), (∀ j, line (T j)) ∧
      ∀ k ∈ X, (∃ j, k ∈ T j) ↔ k ≠ i) ∧
    ∀ G, G ∈ F ↔ line G ∧ (G.filter off).card = 5 := by
  have proper {G} (h : line G) (ne : G.Nonempty) : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      G = X.filter fun p => a*p.1+b*p.2+c = 0 := by
    obtain ⟨small,a,b,c,rfl⟩ := (eq G).mp h
    refine ⟨a,b,c,?_,rfl⟩
    by_contra! z
    obtain ⟨p,hp⟩ := ne
    have hc := (mem_filter.mp hp).2
    simp only [z.1,z.2,zero_mul,zero_add] at hc
    apply small
    simp [z.1,z.2,hc]
  have trace (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
      line (X.filter fun p => a*p.1+b*p.2+c = 0) := by
    refine (eq _).mpr ⟨?_,a,b,c,rfl⟩
    intro e
    have k := cap a b c h
    rw [e,gc.1] at k
    norm_num at k
  refine ⟨fun G h => ?_,fun i hi => ?_,fun G => ?_⟩
  · rcases G.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨a,b,c,l,rfl⟩ := proper h ne
    exact cap a b c l
  · obtain ⟨L,h,k⟩ := gc.2 i hi
    refine ⟨fun j => X.filter fun p => (L j).1*p.1+(L j).2.1*p.2+(L j).2.2 = 0,
      fun j => trace _ _ _ (h j),fun p hp => ?_⟩
    simpa only [mem_filter,hp,true_and] using k p hp
  · rw [hF,and_congr_left_iff]
    intro five
    constructor
    · rintro ⟨a,b,c,l,rfl⟩
      exact trace a b c l
    · intro h
      exact proper h (card_pos.mp ((show 0 < (G.filter off).card by omega).trans_le (card_filter_le _ _)))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1.H3 := by
  intro triangle pencil X gc cap K _ seven apart F hF
  let E := fun (l : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => l.1*p.1+l.2.1*p.2+l.2.2
  let D := fun j => X.filter fun p => E (K j) p = 0
  have size : ∀ j, D j ⊆ X ∧ (D j).card = 7 := fun j => ⟨filter_subset _ _,seven j⟩
  have split : ∀ k l, k ≠ l → Disjoint (D k) (D l) := by
    intro k l kl
    exact disjoint_left.mpr fun p h g =>
      apart k l kl p (mem_filter.mp h).1 (mem_filter.mp h).2 (mem_filter.mp g).2
  have mem {p} (hp : p ∈ X) (j) : p ∈ D j ↔ E (K j) p = 0 := by simp only [D,mem_filter,hp,true_and]
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (D 1).card by rw [(size 1).2]; decide)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (D 0).card by rw [(size 0).2]; decide)
  have avoid {p} {j} (hp : p ∈ D j) (i) (ne : j ≠ i) : E (K i) p ≠ 0 :=
    apart j i ne p ((size j).1 hp) (mem_filter.mp hp).2
  have finish (U V W : ℝ × ℝ → ℝ)
      (span : ∀ X G : Finset (ℝ × ℝ), (∃ a b c : ℝ, G = X.filter fun p => a*p.1+b*p.2+c = 0) ↔
        ∃ a b c : ℝ, G = X.filter fun p => a*U p+b*V p+c*W p = 0)
      (eval : ℝ → ℝ → ℝ → ℝ × ℝ → ℝ)
      (inc : ∀ a b c p, p ∈ X → (a*U p + b*V p + c*W p = 0 ↔ eval a b c p = 0)) :
      let line := fun G : Finset (ℝ × ℝ) => G ≠ X ∧ ∃ a b c : ℝ, G = X.filter fun p => eval a b c p = 0
      (∀ G, line G → G.card ≤ 7) ∧
      (∀ i ∈ X, ∃ T : Fin 7 → Finset (ℝ × ℝ), (∀ j, line (T j)) ∧
        ∀ k ∈ X, (∃ j, k ∈ T j) ↔ k ≠ i) ∧
      ∀ G, G ∈ F ↔ line G ∧ (G.filter fun p => ∀ j, p ∉ D j).card = 5 := by
    intro line
    refine transport gc cap F (fun p => ∀ j, p ∉ D j) line ?_ ?_
    · intro G
      rw [hF,and_congr_right_iff]
      rintro ⟨a,b,c,ab,rfl⟩
      have eq : ((X.filter fun p => a*p.1+b*p.2+c = 0).filter fun p => ∀ j, p ∉ D j) =
          ((X.filter fun p => a*p.1+b*p.2+c = 0).filter fun p => ∀ j, E (K j) p ≠ 0) :=
        filter_congr fun p hp => forall_congr' fun j => not_congr (mem (mem_filter.mp hp).1 j)
      rw [eq]
    · intro G
      dsimp only [line]
      rw [span X G]
      refine and_congr_right fun _ => exists_congr fun a => exists_congr fun b => exists_congr fun c => ?_
      rw [filter_congr (s := X) (fun p hp => inc a b c p hp)]
  rcases frame (K 0) (K 1) (K 2) r q (avoid hr 0 (by decide)) (mem_filter.mp hr).2 (avoid hr 2 (by decide))
      (mem_filter.mp hq).2 (avoid hq 1 (by decide)) (avoid hq 2 (by decide)) with span | ⟨U,V,W,span,u,v,w⟩
  · let U := E (K 0)
    let V := E (K 1)
    let W := E (K 2)
    let s := fun p => if p ∈ D 0 then -W p / V p else if p ∈ D 1 then -U p / W p
      else if p ∈ D 2 then -V p / U p else V p / U p
    let t := fun p => W p / U p
    have nz (p) (hp : p ∈ X) : s p ≠ 0 := by
      dsimp only [s]
      split
      next h => exact div_ne_zero (neg_ne_zero.mpr (avoid h 2 (by decide))) (avoid h 1 (by decide))
      next h =>
        have u0 := mt (mem hp 0).mpr h
        split
        next k => exact div_ne_zero (neg_ne_zero.mpr u0) (avoid k 2 (by decide))
        next k =>
          have v0 := mt (mem hp 1).mpr k
          split
          · exact div_ne_zero (neg_ne_zero.mpr v0) u0
          · exact div_ne_zero v0 u0
    have out : ∀ p ∈ X, (∀ j, p ∉ D j) → t p ≠ 0 := fun p hp h =>
      div_ne_zero (mt (mem hp 2).mpr (h 2)) (mt (mem hp 0).mpr (h 0))
    let L := fun (a b c : ℝ) p => if p ∈ D 0 then b-c*s p else if p ∈ D 1 then c-a*s p
      else if p ∈ D 2 then a-b*s p else a+b*s p+c*t p
    have inc (a b c) p (hp : p ∈ X) : a*U p+b*V p+c*W p = 0 ↔ L a b c p = 0 := by
      dsimp only [L,s,t]
      by_cases h : p ∈ D 0
      · have u0 : U p = 0 := (mem hp 0).mp h
        have v0 : V p ≠ 0 := avoid h 1 (by decide)
        simp only [if_pos h,u0]
        apply unscale v0
        field_simp
        ring
      have u0 : U p ≠ 0 := mt (mem hp 0).mpr h
      simp only [if_neg h]
      by_cases k : p ∈ D 1
      · have v0 : V p = 0 := (mem hp 1).mp k
        have w0 : W p ≠ 0 := avoid k 2 (by decide)
        simp only [if_pos k,v0]
        apply unscale w0
        field_simp
        ring
      simp only [if_neg k]
      by_cases l : p ∈ D 2
      · have w0 : W p = 0 := (mem hp 2).mp l
        simp only [if_pos l,w0]
        apply unscale u0
        field_simp
        ring
      · simp only [if_neg l]
        apply unscale u0
        field_simp
    obtain ⟨b,c,f⟩ := finish U V W span L inc
    exact triangle _ X D s t gc.1 size split nz out b c F f
  · let t := fun p => W p / U p
    let s := fun p => if p ∈ D 0 then W p / V p else if p ∈ D 1 then -W p / U p
      else if p ∈ D 2 then t p else V p / U p
    have out (p) (hp : p ∈ X) (h : ∀ j, p ∉ D j) : s p ≠ 0 ∧ s p ≠ -1 := by
      have u0 := mt (u p).mp (mt (mem hp 0).mpr (h 0))
      have v0 := mt (v p).mp (mt (mem hp 1).mpr (h 1))
      have w0 : U p + V p ≠ 0 := by rw [w]; exact mt (mem hp 2).mpr (h 2)
      simp only [s,if_neg (h 0),if_neg (h 1),if_neg (h 2)]
      refine ⟨div_ne_zero v0 u0,fun e => w0 ?_⟩
      rw [div_eq_iff u0] at e
      linarith
    let L := fun (a b c : ℝ) p => if p ∈ D 0 then b+c*s p else if p ∈ D 1 then a-c*s p
      else if p ∈ D 2 then a-b+c*s p else a+b*s p+c*t p
    have inc (a b c) p (hp : p ∈ X) : a*U p+b*V p+c*W p = 0 ↔ L a b c p = 0 := by
      dsimp only [L,s,t]
      by_cases h : p ∈ D 0
      · have u0 : U p = 0 := (u p).mpr ((mem hp 0).mp h)
        have v0 : V p ≠ 0 := mt (v p).mp (avoid h 1 (by decide))
        simp only [if_pos h,u0]
        apply unscale v0
        field_simp
        ring
      have u0 : U p ≠ 0 := mt (u p).mp (mt (mem hp 0).mpr h)
      simp only [if_neg h]
      by_cases k : p ∈ D 1
      · have v0 : V p = 0 := (v p).mpr ((mem hp 1).mp k)
        simp only [if_pos k,v0]
        apply unscale u0
        field_simp
        ring
      simp only [if_neg k]
      by_cases l : p ∈ D 2
      · have col : V p = -U p := by
          have e : U p + V p = 0 := by rw [w]; exact (mem hp 2).mp l
          linarith
        simp only [if_pos l,col]
        apply unscale u0
        field_simp
        ring
      · simp only [if_neg l]
        apply unscale u0
        field_simp
    obtain ⟨b,c,f⟩ := finish U V W span L inc
    exact pencil _ X D s t gc.1 size split out b c F f

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H3_R1
