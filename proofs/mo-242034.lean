import OMAStatements.S_mo_242034

/-!
Source: https://mathoverflow.net/questions/242034
Credit: @Kay0k1

Group-theoretic constraint behind the question (Jordan): a finite group acting transitively on a finite set with at least 2 elements contains an element with no fixed point. Consequence for A(u) acting on the irreducible components of a Springer fiber: if every element of A(u) stabilizes some component, then A(u) cannot permute the components transitively unless the fiber is irreducible. Proved via the Burnside orbit-counting formula. Scope: pure finite group action statement; Springer fibers, the group A(u) and the answer to the question itself are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242034.main := by
  intro G X _ _ _ _ hT hX
  classical
  by_contra hno
  have hcon : ∀ g : G, ∃ x : X, g • x = x := by
    intro g
    by_contra hg
    exact hno ⟨g, fun x hx => hg ⟨x, hx⟩⟩
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hq : Fintype.card (Quotient (MulAction.orbitRel G X)) = 1 := by
    obtain ⟨x0⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    refine Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ x0, fun q => ?_⟩
    refine Quotient.inductionOn q (fun b => ?_)
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x0 b
    exact Quotient.sound (by show (MulAction.orbitRel G X).r b x0; exact ⟨g, hg⟩)
  have h1 : ∀ g : G, 1 ≤ Fintype.card (MulAction.fixedBy X g) := by
    intro g
    obtain ⟨x, hx⟩ := hcon g
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have h2 : Fintype.card (MulAction.fixedBy X (1 : G)) = Fintype.card X :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => one_smul G x))
  have h3 : Fintype.card G < ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
    calc Fintype.card G = ∑ _g : G, 1 := by simp
      _ < _ := Finset.sum_lt_sum (fun g _ => h1 g) ⟨1, Finset.mem_univ _, by rw [h2]; omega⟩
  rw [hB, hq] at h3
  omega
