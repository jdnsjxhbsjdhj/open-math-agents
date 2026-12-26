import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H2_R1.H3 := by
  intro n T J K _ _ _ size paths _ _ _ leaves
  refine ⟨?_, ?_, ?_⟩
  · -- Use disjoint rows of an injection, leaving any rounding surplus unused.
    obtain ⟨e⟩ : Nonempty (Fin 3 × Fin (n/3000) ↪ J) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, size]
      omega
    let row (i : Fin 3) (j : Fin (n/3000)) : ℕ := e (i,j)
    refine ⟨fun i => univ.image (row i), ?_, ?_⟩
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,he⟩ := mem_image.mp hy
      exact hij (congrArg Prod.fst (e.injective (Subtype.ext he.symm)))
    · intro i
      have inj : Function.Injective (row i) := fun a b h =>
        congrArg Prod.snd (e.injective (Subtype.ext h))
      refine ⟨?_, by rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]⟩
      exact image_subset_iff.mpr fun j _ => (e (i,j)).property
  · intro k hk
    obtain ⟨f,inj,adj,deg⟩ := paths k hk
    refine ⟨f,inj,fun t j => ?_⟩
    have ne : f (t,j.castSucc.castSucc) ≠ f (t,j.succ.succ) := by
      intro h
      have eq := congrArg (fun z => z.2.val) (inj h)
      simp at eq
      omega
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [mem_neighborFinset]; exact (adj t j.castSucc).symm
      · rw [mem_neighborFinset]; exact adj t j.succ
    · rw [card_neighborFinset_eq_degree, deg, card_pair ne]
  · intro k hk
    obtain ⟨x,y,ne,hx,hy,na⟩ := leaves k hk
    rw [← card_neighborFinset_eq_degree] at hx hy
    obtain ⟨px,ex⟩ := card_eq_one.mp hx
    obtain ⟨py,ey⟩ := card_eq_one.mp hy
    refine ⟨x,y,px,py,ne,?_,ex,ey⟩
    rintro rfl
    apply na
    rw [← mem_neighborFinset, ex]; simp
