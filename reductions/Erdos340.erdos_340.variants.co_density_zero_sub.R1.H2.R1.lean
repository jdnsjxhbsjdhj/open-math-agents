import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1

namespace OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1

open Finset
open scoped Classical

/-- The finite Sidon invariant passes to the union of the prefixes. -/
def H1 : Prop := IsSidon (Set.range greedySidon)

/-- A local lower bound on the pair count, without testing individual
differences for representability. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ b : ℕ, ∀ m ≥ b, ∃ t : ℕ,
    k * m ≤ k * ((((range t) ×ˢ (range t)).filter (fun p : ℕ × ℕ =>
    p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 ∈ Ico m (2*m))).image
      (fun p => (greedySidon p.1, greedySidon p.2))).card + m

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H2 := by
  intro hs hp K hK
  let pairs (m t : ℕ) :=
    (((range t) ×ˢ (range t)).filter (fun p : ℕ × ℕ =>
        p.1 < p.2 ∧ greedySidon p.2 - greedySidon p.1 ∈ Ico m (2*m))).image
          (fun p => (greedySidon p.1, greedySidon p.2))
  let missing (n : ℕ) : Prop :=
    ∀ i d : ℕ, 1 ≤ d → greedySidon (i+d) ≠ greedySidon i + n
  unfold H1 at hs
  obtain ⟨b, hb⟩ := hp (4*K) (by omega)
  let C := 4*K*(2*b+2)
  have bound (N : ℕ) : 4*K*((Ico 1 N).filter missing).card ≤ 2*N+C := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases small : N ≤ 2*b+2
      · have hc := card_filter_le (Ico 1 N) missing
        rw [Nat.card_Ico] at hc
        exact (Nat.mul_le_mul_left (4*K) (show ((Ico 1 N).filter missing).card ≤ 2*b+2 by omega)).trans
          (Nat.le_add_left _ _)
      let m := (N+1)/2
      have hm : 0 < m := by dsimp [m]; omega
      have prev := ih m (by dsimp [m]; omega)
      obtain ⟨t, ht⟩ := hb m (by dsimp [m]; omega)
      change 4*K*m ≤ 4*K*(pairs m t).card + m at ht
      let f := fun p : ℕ × ℕ => p.2 - p.1
      have spec (p : ℕ × ℕ) (h : p ∈ pairs m t) :
          p.1 ∈ Set.range greedySidon ∧ p.2 ∈ Set.range greedySidon ∧
          f p ∈ Ico m (2*m) ∧ ¬missing (f p) := by
        obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp h
        obtain ⟨_, hlt, hd⟩ := mem_filter.mp hij
        refine ⟨⟨i,rfl⟩, ⟨j,rfl⟩, hd, ?_⟩
        simp only [mem_Ico] at hd
        intro hn
        have he := hn i (j-i) (by simp at hlt; omega)
        simp only [f] at he
        simp only at hlt hd
        rw [show i+(j-i) = j by omega] at he
        omega
      have inj : Set.InjOn f ↑(pairs m t) := by
        intro p h q g e
        obtain ⟨a,b',u,_⟩ := spec p h
        obtain ⟨c,d,v,_⟩ := spec q g
        simp only [mem_Ico, f] at u v e
        rcases hs _ b' _ d _ c _ a (by omega) with h' | h'
        · exact Prod.ext h'.2.symm h'.1
        · omega
      let S := (Ico m (2*m)).filter missing
      let T := (pairs m t).image f
      have dis : Disjoint S T := by
        apply disjoint_left.mpr
        intro n hn hn'
        obtain ⟨p,h,rfl⟩ := mem_image.mp hn'
        exact (spec p h).2.2.2 (mem_filter.mp hn).2
      have sub : S ∪ T ⊆ Ico m (2*m) := by
        intro n hn
        rcases mem_union.mp hn with h | h
        · exact (mem_filter.mp h).1
        · obtain ⟨p,g,rfl⟩ := mem_image.mp h
          exact (spec p g).2.2.1
      have hc := card_le_card sub
      rw [card_union_of_disjoint dis, Nat.card_Ico, show T.card = (pairs m t).card from card_image_of_injOn inj] at hc
      have mul := Nat.mul_le_mul_left (4*K) (show S.card + (pairs m t).card ≤ m by omega)
      rw [Nat.mul_add] at mul
      have split : (Ico 1 N).filter missing ⊆ ((Ico 1 m).filter missing) ∪ S := by
        intro n hn
        simp only [S, mem_union, mem_filter, mem_Ico] at hn ⊢
        by_cases h : n < m
        · exact Or.inl ⟨⟨hn.1.1,h⟩,hn.2⟩
        · exact Or.inr ⟨⟨by omega,by dsimp [m] at *; omega⟩,hn.2⟩
      have tot := Nat.mul_le_mul_left (4*K) ((card_le_card split).trans (card_union_le _ _))
      rw [Nat.mul_add] at tot
      have : 3*m ≤ 2*N := by dsimp [m]; omega
      omega
  refine ⟨C, ?_⟩
  intro N hN
  change K * ((Ico 1 N).filter missing).card ≤ N
  have h := bound N
  rw [Nat.mul_assoc] at h
  omega

end OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1_H2_R1
