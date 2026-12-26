import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2
import Mathlib
/- Rectangle count of @bennybuoy, PR #81438. The incidence transposition
reuses our #80749.H1. Cauchy–Schwarz is Finset.sum_mul_sq_le_sq_mul_sq. -/
open EuclideanGeometry Finset
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2.H1 := by
  intro T U sub dis F lines R rel
  let A := U 0
  let B := U 1
  let E := (A ×ˢ B).filter fun p => R p.1 p.2
  have fc : F.card ≤ E.card := by
    refine le_trans (card_le_card (t := E.image fun p => line[ℝ,p.1,p.2]) ?_) card_image_le
    intro L h
    obtain ⟨hl,hp⟩ := lines L h
    obtain ⟨x,hx,hxL⟩ := hp 0
    obtain ⟨y,hy,hyL⟩ := hp 1
    refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
      (rel _ hx _ hy).mpr ⟨L,h,hxL,hyL⟩⟩,?_⟩
    obtain ⟨⟨a,_,b,_,_,he⟩,_⟩ := hl
    rw [← he] at hxL hyL ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL
      (fun e : x = y => disjoint_left.mp dis hx (e ▸ hy))
  let D (s : ℝ²) := (A.filter fun x => R x s).card
  let C (p : ℝ² × ℝ²) := (B.filter fun y => R p.1 y ∧ R p.2 y).card
  have ed : E.card = ∑ s ∈ B, D s := by
    simp only [E,D,card_filter,sum_product]
    exact sum_comm
  have inc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A ×ˢ A) (t := B)
    (fun p y => R p.1 y ∧ R p.2 y)
  have rect (y : ℝ²) : ((A ×ˢ A).filter (fun p => R p.1 y ∧ R p.2 y)) =
      (A.filter (fun x => R x y)) ×ˢ (A.filter (fun x => R x y)) := by ext; simp; tauto
  simp only [bipartiteAbove,bipartiteBelow,rect,card_product] at inc
  have cs {α : Type} (S : Finset α) (g : α → ℕ) :=
    sum_mul_sq_le_sq_mul_sq (R := ℕ) S (fun _ => 1) g
  have h1 := cs B D
  have h2 := cs (A ×ˢ A) C
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_product] at h1 h2
  have eqm : ∑ s ∈ B, D s^2 = ∑ p ∈ A ×ˢ A, C p := by simpa only [sq] using inc.symm
  rw [← ed,eqm] at h1
  have ab : A.card ≤ T.card := card_le_card (sub 0)
  have bb : B.card ≤ T.card := card_le_card (sub 1)
  change F.card^4 ≤ T.card^4 * ∑ p ∈ A ×ˢ A, C p^2
  calc
    _ ≤ (E.card^2)^2 := by simpa [← pow_mul] using Nat.pow_le_pow_left fc 4
    _ ≤ (B.card * ∑ p ∈ A ×ˢ A, C p)^2 := Nat.pow_le_pow_left h1 2
    _ = B.card^2 * (∑ p ∈ A ×ˢ A, C p)^2 := mul_pow ..
    _ ≤ B.card^2 * ((A.card*A.card) * ∑ p ∈ A ×ˢ A, C p^2) := Nat.mul_le_mul_left _ h2
    _ ≤ T.card^2 * ((T.card*T.card) * ∑ p ∈ A ×ˢ A, C p^2) := by gcongr
    _ = _ := by ring
