import OMAReductions.R_Erdos340_erdos_340_R1_H2_R1_H2_R1

open Finset

private lemma inPrefix (i n : ℕ) (h : i ≤ n) :
    greedySidon i ∈ (greedySidon.aux n).1.1 := by
  induction h with
  | refl =>
    cases i with
    | zero => exact mem_singleton_self _
    | succ k => exact mem_union_right _ (mem_singleton_self (greedySidon (k+1)))
  | step _ ih => exact mem_union_left _ ih

private lemma rangeSidon : IsSidon (Set.range greedySidon) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
  let n := a+b+c+d
  exact (greedySidon.aux n).1.2 _ (inPrefix a n (by unfold n; omega))
    _ (inPrefix b n (by unfold n; omega)) _ (inPrefix c n (by unfold n; omega))
    _ (inPrefix d n (by unfold n; omega))

theorem OMA.solution : OMA.R_Erdos340_erdos_340_R1_H2_R1_H2_R1.H1 := by
  intro N x A v
  have hr : ∀ a ∈ A, a ∈ Set.range greedySidon := by
    intro a ha
    simp only [A, Set.Finite.mem_toFinset, Set.mem_inter_iff] at ha
    exact ha.1
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  · rintro ⟨a,b,c⟩ ht ⟨d,e,f⟩ hu he
    simp only [mem_coe, mem_filter, mem_product] at ht hu
    obtain ⟨⟨⟨_, hb, hc⟩, hab, hbc⟩, hx⟩ := ht
    obtain ⟨⟨⟨_, he', hf⟩, hde, hef⟩, hy⟩ := hu
    change a = d at he
    have hs := rangeSidon b (hr b hb) e (hr e he') c (hr c hc) f (hr f hf) (by omega)
    simp only [Prod.mk.injEq]
    omega
