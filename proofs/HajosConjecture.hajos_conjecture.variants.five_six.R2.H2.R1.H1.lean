import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R2_H2_R1

/-!
# Proof of HajosConjecture.hajos_conjecture.variants.five_six.R2.H2.R1.H1

Glues two `r`-colorings of the induced subgraphs on `A` and `B` across a clique
separator `A ∩ B` by constructing a permutation of `Fin r` aligning their
injective restrictions on `A ∩ B`.
-/

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution :
    OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R2_H2_R1.H1 := by
  classical
  intro V _ G r A B hUnion hClique hNoCross hcA hcB
  obtain ⟨cA⟩ := hcA
  obtain ⟨cB⟩ := hcB
  let K : Finset V := A ∩ B
  let fA : K → Fin r := fun x => cA ⟨x.1, (mem_inter.mp x.2).1⟩
  let fB : K → Fin r := fun x => cB ⟨x.1, (mem_inter.mp x.2).2⟩
  have hfA : Function.Injective fA := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : G.Adj x.1 y.1 := hClique x.2 y.2 hne'
    exact cA.valid (show (G.induce (A : Set V)).Adj
      ⟨x.1, (mem_inter.mp x.2).1⟩ ⟨y.1, (mem_inter.mp y.2).1⟩ from hadj) hxy
  have hfB : Function.Injective fB := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : G.Adj x.1 y.1 := hClique x.2 y.2 hne'
    exact cB.valid (show (G.induce (B : Set V)).Adj
      ⟨x.1, (mem_inter.mp x.2).2⟩ ⟨y.1, (mem_inter.mp y.2).2⟩ from hadj) hxy
  let SA : Finset (Fin r) := Finset.univ.image fA
  let SB : Finset (Fin r) := Finset.univ.image fB
  have hcardA : SA.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ hfA, Finset.card_univ]
  have hcardB : SB.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ hfB, Finset.card_univ]
  let eA : K ≃ {c : Fin r // c ∈ SA} :=
    Equiv.ofBijective (fun x => ⟨fA x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun x y h => hfA (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨x, rfl⟩⟩
  let eB : K ≃ {c : Fin r // c ∈ SB} :=
    Equiv.ofBijective (fun x => ⟨fB x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun x y h => hfB (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨x, rfl⟩⟩
  have hcompl : Fintype.card {c : Fin r // c ∉ SB} = Fintype.card {c : Fin r // c ∉ SA} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hcardA, hcardB]
  let eRest : {c : Fin r // c ∉ SB} ≃ {c : Fin r // c ∉ SA} :=
    Fintype.equivOfCardEq hcompl
  let σ : Fin r ≃ Fin r :=
    (Equiv.sumCompl (· ∈ SB)).symm.trans
      ((Equiv.sumCongr (eB.symm.trans eA) eRest).trans (Equiv.sumCompl (· ∈ SA)))
  have hσK : ∀ x : K, σ (fB x) = fA x := by
    intro x
    have hxSB : fB x ∈ SB := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    change (Equiv.sumCompl (· ∈ SA))
      ((Equiv.sumCongr (eB.symm.trans eA) eRest)
        ((Equiv.sumCompl (· ∈ SB)).symm (fB x))) = fA x
    have h1 : (Equiv.sumCompl (· ∈ SB)).symm (fB x) = Sum.inl ⟨fB x, hxSB⟩ := by
      apply (Equiv.sumCompl (· ∈ SB)).injective
      simp
    rw [h1]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, Equiv.sumCompl_apply_inl]
    have h2 : eB.symm ⟨fB x, hxSB⟩ = x := by
      apply eB.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h2]
    rfl
  have hmemB : ∀ {v : V}, v ∉ A → v ∈ B := by
    intro v hv
    have hu : v ∈ A ∪ B := hUnion.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hu with hA | hB
    · exact absurd hA hv
    · exact hB
  let col : V → Fin r := fun v =>
    if hv : v ∈ A then cA ⟨v, hv⟩ else σ (cB ⟨v, hmemB hv⟩)
  have hcolB : ∀ {v : V} (hvB : v ∈ B), col v = σ (cB ⟨v, hvB⟩) := by
    intro v hvB
    by_cases hvA : v ∈ A
    · simp only [col, dif_pos hvA]
      have hvK : v ∈ K := Finset.mem_inter.mpr ⟨hvA, hvB⟩
      exact (hσK ⟨v, hvK⟩).symm
    · simp only [col, dif_neg hvA]
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hxy
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · simp only [col, dif_pos hxA, dif_pos hyA]
    exact cA.valid hxy
  · have hyB : y ∈ B := hmemB hyA
    have hxB : x ∈ B := by
      by_contra hxNB
      exact hNoCross x (Finset.mem_sdiff.mpr ⟨hxA, hxNB⟩)
        y (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩) hxy
    rw [hcolB hxB, hcolB hyB]
    exact fun h => cB.valid
      (show (G.induce (B : Set V)).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ from hxy) (σ.injective h)
  · have hxB : x ∈ B := hmemB hxA
    have hyB : y ∈ B := by
      by_contra hyNB
      exact hNoCross y (Finset.mem_sdiff.mpr ⟨hyA, hyNB⟩)
        x (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩) hxy.symm
    rw [hcolB hxB, hcolB hyB]
    exact fun h => cB.valid
      (show (G.induce (B : Set V)).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ from hxy) (σ.injective h)
  · have hxB : x ∈ B := hmemB hxA
    have hyB : y ∈ B := hmemB hyA
    rw [hcolB hxB, hcolB hyB]
    exact fun h => cB.valid
      (show (G.induce (B : Set V)).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ from hxy) (σ.injective h)
