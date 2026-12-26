import OMAReductions.R_OeisA5132_conjecture_R1_H2_R1
/-!
# Counting affine visits backwards in Recamán's sequence

Credit: @Genbox

A visit to n+b usually comes from 2n+b. Following one more edge
backwards then gives an offset b+3 on the diagonal or b+5 on the
slope-three line, at index n-2. The exceptional previous value b
can occur at most once after index b. This gives a finite counting
inequality, so a frequency gap at arbitrarily late cutoffs propagates
unbounded visit counts from the three initial offsets to every offset.
-/
namespace OMA.R_OeisA5132_conjecture_R1_H2_R1_H2_R1
open OeisA5132 Finset OMA.R_OeisA5132_conjecture_R1_H2_R1

lemma step (k : ℕ) :
    a (k+1) + (k+1) = a k ∨ a (k+1) = a k + (k+1) := by
  rw [a_succ]
  split <;> omega

lemma back (k b : ℕ) (h : a (k+2) = k+2+b) :
    a (k+1) = b ∨ a k = k+(b+3) ∨ a k = 3*k+(b+5) := by
  have h2 := step (k+1)
  change a (k+1+1) = k+1+1+b at h
  rcases h2 with h2|h2 <;> rcases step k with h1|h1 <;> omega

lemma count (b N : ℕ) :
    ((range N).filter (fun n => a n = n+b)).card ≤
      ((range N).filter (fun k => a k = k+(b+3))).card +
      ((range N).filter (fun k => a k = 3*k+(b+5))).card + (b+3) := by
  let L := (range N).filter (fun k => a k = k+(b+3))
  let H := (range N).filter (fun k => a k = 3*k+(b+5))
  let E := (range N).filter (fun k => b < k+1 ∧ a (k+1) = b)
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_,hi',ei⟩ := mem_filter.mp hi
    obtain ⟨_,hj',ej⟩ := mem_filter.mp hj
    exact Nat.succ.inj (late_value_unique hi' hj' ei ej)
  have sub : (range N).filter (fun n => a n = n+b) ⊆
      range (b+2) ∪ ((L ∪ H ∪ E).image (fun k => k+2)) := by
    intro n hn
    obtain ⟨hn',hv⟩ := mem_filter.mp hn
    by_cases h : n < b+2
    · exact mem_union_left _ (mem_range.mpr h)
    have hN := mem_range.mp hn'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [add_comm 2 k] at hv ⊢
    refine mem_union_right _ (mem_image_of_mem _ ?_)
    have hk : k ∈ range N := mem_range.mpr (by omega)
    rcases back k b hv with e|e|e
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,by omega,e⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk,e⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,e⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_range]
  have hi := card_image_le (s:=L ∪ H ∪ E) (f:=fun k => k+2)
  have h1 := card_union_le (L ∪ H) E
  have h2 := card_union_le L H
  change _ ≤ L.card + H.card + (b+3)
  omega

/-- All three central diagonals have unbounded visit counts. -/
def H1 : Prop :=
  ∀ b : ℕ, b < 3 → ∀ B : ℕ, ∃ N : ℕ,
    B < ((range N).filter (fun n => a n = n+b)).card

/-- At arbitrarily late cutoffs the slope-three count is at most a
fixed fraction of the diagonal count, up to a bounded error.
The constants can depend on the offset. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ d C : ℕ, ∀ T : ℕ, ∃ N ≥ T,
    (d+1) * ((range N).filter (fun n => a n = 3*n+(b+5))).card ≤
      d * ((range N).filter (fun n => a n = n+b)).card + C

lemma advance (gap : H2) (b : ℕ)
    (h : ∀ B : ℕ, ∃ N : ℕ, B < ((range N).filter (fun n => a n = n+b)).card) :
    ∀ B : ℕ, ∃ N : ℕ, B < ((range N).filter (fun n => a n = n+(b+3))).card := by
  intro B
  obtain ⟨d,C,hgap⟩ := gap b
  obtain ⟨T,ht⟩ := h ((d+1)*(B+(b+3))+C)
  obtain ⟨N,hN,hr⟩ := hgap T
  have hm := card_le_card (filter_subset_filter (fun n => a n = n+b) (range_mono hN))
  have hl := ht.trans_le hm
  refine ⟨N,?_⟩
  by_contra! hsmall
  have hc := count b N
  have hh := Nat.mul_le_mul_left (d+1) (show
      ((range N).filter (fun n => a n = n+b)).card ≤
      (B+(b+3)) + ((range N).filter (fun n => a n = 3*n+(b+5))).card by omega)
  rw [Nat.add_mul,one_mul] at hh
  nlinarith

lemma recurrent (start : H1) (gap : H2) (b : ℕ) :
    ∀ B : ℕ, ∃ N : ℕ, B < ((range N).filter (fun n => a n = n+b)).card := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b < 3
    · exact start b h
    have hh := advance gap (b-3) (ih (b-3) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 3 ≤ b)] at hh

theorem main : H1 → H2 → OMA.R_OeisA5132_conjecture_R1_H2_R1.H2 := by
  intro start gap m _ _
  obtain ⟨N,hN⟩ := recurrent start gap (m+1) m
  by_contra! h
  have sub : (range N).filter (fun n => a n = n+(m+1)) ⊆ range m := by
    intro n hn
    have he := (mem_filter.mp hn).2
    apply mem_range.mpr
    by_contra! hnm
    exact h n hnm (by omega)
  have := card_le_card sub
  rw [card_range] at this
  omega

end OMA.R_OeisA5132_conjecture_R1_H2_R1_H2_R1
