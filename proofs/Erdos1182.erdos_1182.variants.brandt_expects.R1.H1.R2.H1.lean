import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R2

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R2.H1 := by
  intro n m hm
  let C : SimpleGraph (Fin m) :=
    { Adj := fun x y => x.val % 2 ≠ y.val % 2
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  refine ⟨C, ?_, ?_⟩
  · rintro ⟨f⟩
    have diff (i j : Fin 3) (h : i ≠ j) :
        (f.toHom i).val % 2 ≠ (f.toHom j).val % 2 :=
      f.toHom.map_adj ((top_adj i j).mpr h)
    have h01 := diff 0 1 (by decide)
    have h02 := diff 0 2 (by decide)
    have h12 := diff 1 2 (by decide)
    omega
  · rintro G hc ⟨f⟩
    have same {i j : Fin n} (p : G.Walk i j) :
        (f.toHom i).val % 2 = (f.toHom j).val % 2 := by
      induction p with
      | nil => rfl
      | cons h _ ih =>
        exact Eq.trans (not_ne_iff.mp ((compl_adj C _ _).mp (f.toHom.map_adj h)).2) ih
    let rank : Fin n → Fin (n - 1) := fun i => ⟨(f.toHom i).val / 2, by
      have := (f.toHom i).isLt
      omega⟩
    have hinj : Function.Injective rank := by
      intro i j hij
      obtain ⟨p⟩ := hc.preconnected i j
      have hp := same p
      have hq : (f.toHom i).val / 2 = (f.toHom j).val / 2 := congrArg Fin.val hij
      apply f.injective'
      apply Fin.ext
      omega
    have h := Fintype.card_le_of_injective rank hinj
    simp only [Fintype.card_fin] at h
    omega
