import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1

/-!
# Popular marked points on four-point lines

Through a fixed marked point, each line is determined by one more point of the
configuration. Summing the resulting fiber bound over the exterior points
of large and small multiplicity gives the quantitative alternative.
-/

-- Credit: @dotneet

open Finset EuclideanGeometry
open scoped Affine

private theorem marked_fiber_bound (V : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (lines : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (m : AffineSubspace ℝ ℝ² → ℝ²) (mark : ∀ L ∈ B, m L ∈ V ∧ m L ∈ L) (p : ℝ²) :
    (B.filter (fun L => m L=p)).card ≤ V.card := by
  classical
  apply (Finset.card_le_card (t:=V.image (fun q => line[ℝ,p,q])) ?_).trans Finset.card_image_le
  intro L hL
  obtain ⟨mem,hm⟩ := Finset.mem_filter.mp hL
  have hp : p∈L := hm ▸ (mark L mem).2
  obtain ⟨⟨u,hu,v,hv,ne,eq⟩,_⟩ := lines L mem
  rw [← eq] at hp ⊢
  by_cases h : p=u
  · exact Finset.mem_image.mpr ⟨v,hv,by rw [h]⟩
  · exact Finset.mem_image.mpr ⟨u,hu,affineSpan_pair_eq_of_mem_of_mem_of_ne hp (left_mem_affineSpan_pair _ _ _) h⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1.H1 := by
  intro δ hδ
  classical
  let a := δ/3
  refine ⟨a, by unfold a; positivity, ?_⟩
  intro V S B dense lines m marked
  let N : ℝ := V.card
  let d (p : ℝ²) := (B.filter (fun L => m L=p)).card
  let T := V.filter (fun p => p∉S ∧ a*N≤(d p:ℝ))
  have sub : T⊆V := filter_subset _ _
  by_cases hi : a*N^2 ≤ (B.filter (fun L => m L∈S)).card
  · exact Or.inl hi
  right
  refine ⟨T, sub, disjoint_left.mpr (fun p h => (mem_filter.mp h).2.1), ?_,
    fun p h => (mem_filter.mp h).2.2⟩
  change a*N≤(T.card:ℝ)
  by_contra! ht
  have hN : 0<N := by
    by_contra! hn
    have hz : N=0 := le_antisymm hn (by unfold N; positivity)
    simp [hz] at hi
  have mass : (B.card:ℝ) = ∑ p∈V, (d p:ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=B) (t:=V) (f:=m)
      (fun L h => (marked L h).1))
  have small : (∑ p∈V, if p∈S then (d p:ℝ) else 0)=
      (B.filter (fun L => m L∈S)).card := by
    rw [← sum_filter]
    have eq : B.filter (fun L => m L ∈ V.filter (fun p => p∈S))=B.filter (fun L => m L∈S) := by
      ext L
      simp only [mem_filter]
      exact ⟨fun ⟨h,_,hs⟩ => ⟨h,hs⟩, fun ⟨h,hs⟩ => ⟨h,(marked L h).1,hs⟩⟩
    rw [← eq]
    exact_mod_cast sum_card_fiberwise_eq_card_filter B (V.filter (fun p => p∈S)) m
  have big : (∑ p∈V, if p∈T then N else 0)=(T.card:ℝ)*N := by
    rw [← sum_filter]
    have h : V.filter (fun p => p∈T)=T := by
      ext p
      simp [and_iff_right_of_imp (fun h => sub h)]
    rw [h]
    simp
  have each (p) (hp : p∈V) :
      (d p:ℝ) ≤ (if p∈S then (d p:ℝ) else 0)+a*N+(if p∈T then N else 0) := by
    have ha : 0≤a*N := by unfold a; positivity
    have lim : (d p:ℝ)≤N := by
      unfold d N
      exact_mod_cast marked_fiber_bound V B lines m marked p
    split_ifs with ps pt pt
    · linarith
    · linarith
    · linarith
    · have hn : ¬a*N≤(d p:ℝ) := fun h => pt (mem_filter.mpr ⟨hp,ps,h⟩)
      linarith
  have count := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, small, big, ← mass, sum_const, nsmul_eq_mul] at count
  change (B.card:ℝ) ≤ ((B.filter (fun L => m L∈S)).card:ℝ)+N*(a*N)+(T.card:ℝ)*N at count
  change δ*N^2≤(B.card:ℝ) at dense
  have less := mul_lt_mul_of_pos_right ht hN
  unfold a at hi count less
  nlinarith
