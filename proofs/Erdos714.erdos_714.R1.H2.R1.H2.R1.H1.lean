import OMAReductions.R_Erdos714_erdos_714_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R1_H2_R1_H2_R1.H1 := by
  classical
  intro r m n hr hmn B hB
  let G : SimpleGraph (Fin n) := {
    Adj u v :=
      (∃ (hu : u.val < m) (hv : m ≤ v.val ∧ v.val < 2 * m),
        ⟨v.val - m, by omega⟩ ∈ B ⟨u.val, hu⟩) ∨
      (∃ (hv : v.val < m) (hu : m ≤ u.val ∧ u.val < 2 * m),
        ⟨u.val - m, by omega⟩ ∈ B ⟨v.val, hv⟩)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => by rcases h with ⟨hu, ⟨hmu, _⟩, _⟩ | ⟨hu, ⟨hmu, _⟩, _⟩ <;> omega⟩
  }
  have hfree : (completeBipartiteGraph (Fin r) (Fin r)).Free G := by
    intro ⟨f⟩
    let a₀ : Fin r := ⟨0, by omega⟩
    let b₀ : Fin r := ⟨0, by omega⟩
    have h0 : G.Adj (f (Sum.inl a₀)) (f (Sum.inr b₀)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
    rcases h0 with ⟨ha₀, hb₀, _⟩ | ⟨hb₀, ha₀, _⟩
    · have hright : ∀ b : Fin r, m ≤ (f (Sum.inr b)).val ∧ (f (Sum.inr b)).val < 2 * m := by
        intro b
        have hb : G.Adj (f (Sum.inl a₀)) (f (Sum.inr b)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
        rcases hb with ⟨_, hbr, _⟩ | ⟨hbl, ⟨hm, _⟩, _⟩
        · exact hbr
        · omega
      have hleft : ∀ a : Fin r, (f (Sum.inl a)).val < m := by
        intro a
        have ha : G.Adj (f (Sum.inl a)) (f (Sum.inr b₀)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
        rcases ha with ⟨hal, _, _⟩ | ⟨hbl, _, _⟩
        · exact hal
        · omega
      let gI : Fin r → Fin m := fun a => ⟨(f (Sum.inl a)).val, hleft a⟩
      let gJ : Fin r → Fin m := fun b => ⟨(f (Sum.inr b)).val - m, by have := hright b; omega⟩
      have hgI : Function.Injective gI := by
        intro a₁ a₂ h
        have hval := congrArg (fun x : Fin m => x.val) h
        dsimp [gI] at hval
        exact Sum.inl_injective (f.injective (Fin.ext hval))
      have hgJ : Function.Injective gJ := by
        intro b₁ b₂ h
        have hval := congrArg (fun x : Fin m => x.val) h
        dsimp [gJ] at hval
        have h1 := hright b₁
        have h2 := hright b₂
        exact Sum.inr_injective (f.injective (Fin.ext (by change (f (Sum.inr b₁)).val = (f (Sum.inr b₂)).val; omega)))
      let I : Finset (Fin m) := Finset.univ.image gI
      let J : Finset (Fin m) := Finset.univ.image gJ
      have hIcard : I.card = r := by
        rw [Finset.card_image_of_injective _ hgI, Finset.card_fin]
      have hJcard : J.card = r := by
        rw [Finset.card_image_of_injective _ hgJ, Finset.card_fin]
      obtain ⟨i, hi, j, hj, hnotmem⟩ := hB I J hIcard hJcard
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      have hab : G.Adj (f (Sum.inl a)) (f (Sum.inr b)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      rcases hab with ⟨_, _, hmem⟩ | ⟨hbl, _, _⟩
      · exact hnotmem hmem
      · have := hright b; omega
    · have hright : ∀ b : Fin r, (f (Sum.inr b)).val < m := by
        intro b
        have hb : G.Adj (f (Sum.inl a₀)) (f (Sum.inr b)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
        rcases hb with ⟨hal, _, _⟩ | ⟨hbl, _, _⟩
        · omega
        · exact hbl
      have hleft : ∀ a : Fin r, m ≤ (f (Sum.inl a)).val ∧ (f (Sum.inl a)).val < 2 * m := by
        intro a
        have ha : G.Adj (f (Sum.inl a)) (f (Sum.inr b₀)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
        rcases ha with ⟨hal, _, _⟩ | ⟨_, har, _⟩
        · omega
        · exact har
      let gI : Fin r → Fin m := fun b => ⟨(f (Sum.inr b)).val, hright b⟩
      let gJ : Fin r → Fin m := fun a => ⟨(f (Sum.inl a)).val - m, by have := hleft a; omega⟩
      have hgI : Function.Injective gI := by
        intro b₁ b₂ h
        have hval := congrArg (fun x : Fin m => x.val) h
        dsimp [gI] at hval
        exact Sum.inr_injective (f.injective (Fin.ext hval))
      have hgJ : Function.Injective gJ := by
        intro a₁ a₂ h
        have hval := congrArg (fun x : Fin m => x.val) h
        dsimp [gJ] at hval
        have h1 := hleft a₁
        have h2 := hleft a₂
        exact Sum.inl_injective (f.injective (Fin.ext (by change (f (Sum.inl a₁)).val = (f (Sum.inl a₂)).val; omega)))
      let I : Finset (Fin m) := Finset.univ.image gI
      let J : Finset (Fin m) := Finset.univ.image gJ
      have hIcard : I.card = r := by
        rw [Finset.card_image_of_injective _ hgI, Finset.card_fin]
      have hJcard : J.card = r := by
        rw [Finset.card_image_of_injective _ hgJ, Finset.card_fin]
      obtain ⟨i, hi, j, hj, hnotmem⟩ := hB I J hIcard hJcard
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
      have hab : G.Adj (f (Sum.inl a)) (f (Sum.inr b)) := f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
      rcases hab with ⟨hal, _, _⟩ | ⟨_, _, hmem⟩
      · have := hleft a; omega
      · exact hnotmem hmem
  have hcard : ∑ i : Fin m, (B i).card = G.edgeFinset.card := by
    let S : Finset (Fin m × Fin m) := Finset.univ.biUnion fun i => (B i).image (Prod.mk i)
    have hScard : S.card = ∑ i : Fin m, (B i).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [← hScard]
    refine Finset.card_bij
      (fun (p : Fin m × Fin m) _ => s(⟨p.1.val, by omega⟩, ⟨m + p.2.val, by omega⟩))
      ?_ ?_ ?_
    · intro p hp
      rw [mem_edgeFinset]
      obtain ⟨i, _, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
      exact Or.inl ⟨i.isLt, ⟨by dsimp; omega, by dsimp; omega⟩, by simpa using hj⟩
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hv1 := congrArg (fun x : Fin n => x.val) h1
        have hv2 := congrArg (fun x : Fin n => x.val) h2
        dsimp at hv1 hv2
        exact Prod.ext (Fin.ext hv1) (Fin.ext (by omega))
      · have hv1 := congrArg (fun x : Fin n => x.val) h1
        dsimp at hv1
        omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinset] at he
        rcases he with ⟨hu, ⟨hvm, hv2⟩, hmem⟩ | ⟨hv, ⟨hum, hu2⟩, hmem⟩
        · dsimp only at hu hvm hv2 hmem
          refine ⟨(⟨u.val, hu⟩, ⟨v.val - m, by omega⟩), ?_, ?_⟩
          · exact Finset.mem_biUnion.mpr ⟨⟨u.val, hu⟩, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨v.val - m, by omega⟩, hmem, rfl⟩⟩
          · apply Sym2.eq_iff.mpr
            left
            refine ⟨Fin.ext rfl, Fin.ext ?_⟩
            show m + (v.val - m) = v.val
            omega
        · dsimp only at hv hum hu2 hmem
          refine ⟨(⟨v.val, hv⟩, ⟨u.val - m, by omega⟩), ?_, ?_⟩
          · exact Finset.mem_biUnion.mpr ⟨⟨v.val, hv⟩, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨u.val - m, by omega⟩, hmem, rfl⟩⟩
          · apply Sym2.eq_iff.mpr
            right
            refine ⟨Fin.ext rfl, Fin.ext ?_⟩
            show m + (u.val - m) = u.val
            omega
  calc
    (∑ i : Fin m, (B i).card) = G.edgeFinset.card := hcard
    _ ≤ extremalNumber (Fintype.card (Fin n)) (completeBipartiteGraph (Fin r) (Fin r)) :=
      card_edgeFinset_le_extremalNumber hfree
    _ = extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) := by rw [Fintype.card_fin]
