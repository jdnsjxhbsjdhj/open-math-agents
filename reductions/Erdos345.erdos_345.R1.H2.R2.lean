import OMAReductions.R_Erdos345_erdos_345_R1

namespace OMA.R_Erdos345_erdos_345_R1_H2_R2

open Finset Filter

private theorem overlap (A B : Finset ℕ) (w r : ℕ)
    (ha : ∀ i ∈ A, i ≤ 3*w) (hb : ∀ i ∈ B, i ≤ 3*w)
    (hc : 4*w+1 < A.card+B.card) (hl : 3*w ≤ r) (hr : r ≤ 4*w) :
    ∃ i ∈ A, ∃ j ∈ B, i+j = r := by
  let f := fun j : ℕ => r-j
  have inj : Set.InjOn f B := by
    intro i hi j hj e
    have := hb i hi
    have := hb j hj
    dsimp [f] at e
    omega
  by_contra! h
  have hd : Disjoint A (B.image f) := by
    refine disjoint_left.mpr fun i hi he => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    apply h _ hi j hj
    exact Nat.sub_add_cancel ((hb j hj).trans hl)
  have sub : A ∪ B.image f ⊆ range (4*w+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with hi | hi
    · have := ha i hi
      omega
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      dsimp [f]
      omega
  have := card_le_card sub
  rw [card_union_of_disjoint hd, card_image_of_injOn inj, card_range] at this
  exact hc.not_ge this

-- Bernoulli's inequality applied to (1 - 2/(j+2))^k suffices.
def H1 : Prop :=
  ∀ k j : ℕ, 4*k ≤ j → (j+2)^k ≤ 2*j^k

-- Two dense windows of subset sums on disjoint finite sets of small bases.
-- Only the combined cardinality matters. Neither window needs to be gap-free.
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ k > n, ∃ u : ℕ, Odd u ∧ 4*k ≤ u ∧
    ∃ (X Y A B : Finset ℕ) (a b : ℕ),
      Disjoint X Y ∧
      (∀ x ∈ X ∪ Y, 0 < x ∧ x < u) ∧
      (∀ i ∈ A, i ≤ 3*u^k ∧ ∃ s ⊆ X, ∑ x ∈ s, x^k = a+i) ∧
      (∀ i ∈ B, i ≤ 3*u^k ∧ ∃ s ⊆ Y, ∑ x ∈ s, x^k = b+i) ∧
      4*u^k+1 < A.card+B.card ∧
      a+b+3*u^k ≤ 2^((n+1) * ⌊Real.exp ((17/40 : ℝ) * Real.log n / Real.log (Real.log n))⌋₊)

theorem main : H1 → H2 → OMA.R_Erdos345_erdos_345_R1.H2 := by
  intro growth dense
  unfold H2 at dense
  unfold OMA.R_Erdos345_erdos_345_R1.H2
  filter_upwards [dense] with n hn
  obtain ⟨k,hk,u,ho,hu,X,Y,A,B,a,b,hd,hxy,ha,hb,hc,hbound⟩ := hn
  have kp : 0 < k := by omega
  let L := a+b+3*u^k
  have seed : ∀ m ∈ Set.Icc L (L+u^k), ∃ s : Finset ℕ,
      (∀ x ∈ s, 0 < x ∧ (Even x ∨ x < u)) ∧ ∑ x ∈ s, x^k = m := by
    intro m hm
    obtain ⟨hl,hr⟩ := Set.mem_Icc.mp hm
    dsimp [L] at hl hr
    obtain ⟨i,hi,j,hj,e⟩ := overlap A B (u^k) (m-(a+b))
      (fun i h => (ha i h).1) (fun j h => (hb j h).1) hc (by omega) (by omega)
    obtain ⟨s,hs,es⟩ := (ha i hi).2
    obtain ⟨t,ht,et⟩ := (hb j hj).2
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro x hx
      have p := hxy x (union_subset_union hs ht hx)
      exact ⟨p.1, Or.inr p.2⟩
    · rw [sum_union (hd.mono hs ht), es, et]
      omega
  have cover := PowerCompleteness345.Erdos345.extend_odd_power_interval k L (u^k) u
    (by omega) ho le_rfl seed (fun j hj => growth k j (hu.trans hj))
  refine ⟨k,hk,?_⟩
  intro m hm
  obtain ⟨s,hs,es⟩ := cover m (hbound.trans hm)
  refine ⟨s.image (·^k), ?_, ?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨j,hs j hj,rfl⟩
  · rw [sum_image (Nat.pow_left_injective kp.ne').injOn]
    exact es.symm

end OMA.R_Erdos345_erdos_345_R1_H2_R2
