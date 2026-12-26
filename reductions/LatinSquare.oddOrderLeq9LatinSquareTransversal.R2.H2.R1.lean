import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2

-- Reduction LatinSquare.oddOrderLeq9LatinSquareTransversal.R2.H2.R1
-- Credit: @aasper03
--
-- Eliminates orders n = 1, 3, and 5 unconditionally:
--   * n = 1: identity transversal.
--   * n = 3: every reduced Latin square of order 3 is unique and has the diagonal transversal.
--   * n = 5: every reduced Latin square of order 5 is conjugated by a permutation of {2, 3, 4}
--            (fixing 0 and 1) so row 1 is one of (1,0,3,4,2), (1,2,0,4,3), or (1,2,3,4,0),
--            and every completion has an explicit transversal.
-- Remaining open hypotheses:
--   * H1: non-cyclic Latin squares of order 7 have a transversal.
--   * H2: non-cyclic Latin squares of order 9 have a transversal.

namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2_H2_R1

/-- Build an isotopic Latin square by applying row, column, and symbol permutations. -/
private def isotope {n : ℕ} (L : LatinSquare n) (r c s : Equiv.Perm (Fin n)) : LatinSquare n where
  mat i j := s (L.mat (r i) (c j))
  row_injective i := s.injective.comp ((L.row_injective (r i)).comp c.injective)
  col_injective j := s.injective.comp ((L.col_injective (c j)).comp r.injective)

/-- Transversals transfer back across any isotopy. -/
private theorem hasTransversal_of_isotope {n : ℕ} (L : LatinSquare n)
    (r c s : Equiv.Perm (Fin n)) (h : ∃ σ, IsTransversal (isotope L r c s) σ) :
    ∃ σ, IsTransversal L σ := by
  obtain ⟨σ, hσ1, hσ2⟩ := h
  refine ⟨fun i => c (σ (r.symm i)), c.injective.comp (hσ1.comp r.symm.injective), ?_⟩
  intro i j hij
  apply r.symm.injective
  apply hσ2
  change s (L.mat (r (r.symm i)) (c (σ (r.symm i)))) =
    s (L.mat (r (r.symm j)) (c (σ (r.symm j))))
  simpa only [Equiv.apply_symm_apply] using congrArg s hij

/-- Normalize any Latin square of positive order so that row 0 and column 0 are the identity. -/
private theorem exists_reduced {n : ℕ} (hn : 0 < n) (L : LatinSquare n) :
    ∃ (r c s : Equiv.Perm (Fin n)),
      let L' := isotope L r c s
      (∀ j, L'.mat ⟨0, hn⟩ j = j) ∧ (∀ i, L'.mat i ⟨0, hn⟩ = i) := by
  let z : Fin n := ⟨0, hn⟩
  let s : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (L.mat z) (Finite.injective_iff_bijective.mp (L.row_injective z))
  let r : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i => s.symm (L.mat i z))
      (Finite.injective_iff_bijective.mp (s.symm.injective.comp (L.col_injective z)))
  refine ⟨r.symm, Equiv.refl _, s.symm, ?_, ?_⟩
  · intro j
    change s.symm (L.mat (r.symm z) j) = j
    have hz : r z = z := by
      change s.symm (L.mat z z) = z
      exact s.symm_apply_apply z
    have hrz : r.symm z = z :=
      r.symm_apply_eq.mpr hz.symm
    rw [hrz]
    exact s.symm_apply_apply j
  · intro i
    change s.symm (L.mat (r.symm i) z) = i
    change r (r.symm i) = i
    exact r.apply_symm_apply i

private theorem order1_transversal (L : LatinSquare 1) : ∃ σ, IsTransversal L σ :=
  ⟨id, Function.injective_id, fun a b _ => Subsingleton.elim a b⟩

private theorem order3_transversal (L : LatinSquare 3) : ∃ σ, IsTransversal L σ := by
  obtain ⟨r, c, s, hrow0, hcol0⟩ := exists_reduced (by decide : 0 < 3) L
  apply hasTransversal_of_isotope L r c s
  set L' := isotope L r c s
  have h10 : L'.mat 1 0 = 1 := hcol0 1
  have h20 : L'.mat 2 0 = 2 := hcol0 2
  have h01 : L'.mat 0 1 = 1 := hrow0 1
  have h02 : L'.mat 0 2 = 2 := hrow0 2
  have h11_ne1 : L'.mat 1 1 ≠ 1 := fun h =>
    (by decide : (1 : Fin 3) ≠ 0) (L'.row_injective 1 (h.trans h10.symm))
  have h11_ne0 : L'.mat 1 1 ≠ 0 := by
    intro h
    have h12_ne0 : L'.mat 1 2 ≠ 0 := fun e =>
      (by decide : (2 : Fin 3) ≠ 1) (L'.row_injective 1 (e.trans h.symm))
    have h12_ne1 : L'.mat 1 2 ≠ 1 := fun e =>
      (by decide : (2 : Fin 3) ≠ 0) (L'.row_injective 1 (e.trans h10.symm))
    have h12 : L'.mat 1 2 = 2 := by generalize he' : L'.mat 1 2 = x; fin_cases x <;> simp_all
    exact (by decide : (1 : Fin 3) ≠ 0) (L'.col_injective 2 (h12.trans h02.symm))
  have h11 : L'.mat 1 1 = 2 := by generalize h_eq : L'.mat 1 1 = h; fin_cases h <;> simp_all
  have h12_ne1 : L'.mat 1 2 ≠ 1 := fun e =>
    (by decide : (2 : Fin 3) ≠ 0) (L'.row_injective 1 (e.trans h10.symm))
  have h12_ne2 : L'.mat 1 2 ≠ 2 := fun e =>
    (by decide : (2 : Fin 3) ≠ 1) (L'.row_injective 1 (e.trans h11.symm))
  have h12 : L'.mat 1 2 = 0 := by generalize h_eq : L'.mat 1 2 = h; fin_cases h <;> simp_all
  have h22_ne0 : L'.mat 2 2 ≠ 0 := fun e =>
    (by decide : (2 : Fin 3) ≠ 1) (L'.col_injective 2 (e.trans h12.symm))
  have h22_ne2 : L'.mat 2 2 ≠ 2 := fun e =>
    (by decide : (2 : Fin 3) ≠ 0) (L'.col_injective 2 (e.trans h02.symm))
  have h22 : L'.mat 2 2 = 1 := by generalize h_eq : L'.mat 2 2 = h; fin_cases h <;> simp_all
  refine ⟨id, Function.injective_id, ?_⟩
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [hrow0, h11, h22]

/-- Normalize a reduced order-5 Latin square by conjugating rows, columns, and symbols by a
permutation of `{2, 3, 4}` (fixing `0` and `1`). -/
private lemma fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

private lemma conj_swap_row1 (M : LatinSquare 5) (a b : Fin 5)
    (h : a = 2 ∨ a = 3 ∨ a = 4) (h' : b = 2 ∨ b = 3 ∨ b = 4) :
    let s : Equiv.Perm (Fin 5) := Equiv.swap a b
    let M' := isotope M s s s.symm
    s 0 = 0 ∧ s 1 = 1 ∧ (∀ j, M'.mat 1 j = s (M.mat 1 (s j))) := by
  dsimp only
  have s0 : (Equiv.swap a b) 0 = 0 := by rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> decide
  have s1 : (Equiv.swap a b) 1 = 1 := by rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> decide
  refine ⟨s0, s1, fun j => ?_⟩
  change (Equiv.swap a b).symm (M.mat ((Equiv.swap a b) 1) ((Equiv.swap a b) j)) = _
  rw [s1, Equiv.symm_swap]

private theorem order5_canon_row1 (L : LatinSquare 5)
    (hrow0 : ∀ j, L.mat 0 j = j) (hcol0 : ∀ i, L.mat i 0 = i) :
    ∃ π : Equiv.Perm (Fin 5),
      let L' := isotope L π π π.symm
      (∀ j, L'.mat 0 j = j) ∧ (∀ i, L'.mat i 0 = i) ∧
      ((L'.mat 1 1 = 0 ∧ L'.mat 1 2 = 3 ∧ L'.mat 1 3 = 4 ∧ L'.mat 1 4 = 2) ∨
       (L'.mat 1 1 = 2 ∧ L'.mat 1 2 = 0 ∧ L'.mat 1 3 = 4 ∧ L'.mat 1 4 = 3) ∨
       (L'.mat 1 1 = 2 ∧ L'.mat 1 2 = 3 ∧ L'.mat 1 3 = 4 ∧ L'.mat 1 4 = 0)) := by
  have h_all (π : Equiv.Perm (Fin 5)) (h0 : π 0 = 0) :
      (∀ j, (isotope L π π π.symm).mat 0 j = j) ∧
      (∀ i, (isotope L π π π.symm).mat i 0 = i) := by
    refine ⟨fun j => ?_, fun i => ?_⟩
    · change π.symm (L.mat (π 0) (π j)) = j; rw [h0, hrow0]; exact π.symm_apply_apply j
    · change π.symm (L.mat (π i) (π 0)) = i; rw [h0, hcol0]; exact π.symm_apply_apply i
  have hf_class (f : Fin 5 → Fin 5) (hinj : Function.Injective f) (h0 : f 0 = 1)
      (hfix : ∀ j, f j ≠ j) :
      (f 1 = 0 ∧ f 2 = 3 ∧ f 3 = 4 ∧ f 4 = 2) ∨
      (f 1 = 0 ∧ f 2 = 4 ∧ f 3 = 2 ∧ f 4 = 3) ∨
      (f 1 = 2 ∧ f 2 = 0 ∧ f 3 = 4 ∧ f 4 = 3) ∨
      (f 1 = 2 ∧ f 2 = 3 ∧ f 3 = 4 ∧ f 4 = 0) ∨
      (f 1 = 2 ∧ f 2 = 4 ∧ f 3 = 0 ∧ f 4 = 3) ∨
      (f 1 = 3 ∧ f 2 = 0 ∧ f 3 = 4 ∧ f 4 = 2) ∨
      (f 1 = 3 ∧ f 2 = 4 ∧ f 3 = 0 ∧ f 4 = 2) ∨
      (f 1 = 3 ∧ f 2 = 4 ∧ f 3 = 2 ∧ f 4 = 0) ∨
      (f 1 = 4 ∧ f 2 = 0 ∧ f 3 = 2 ∧ f 4 = 3) ∨
      (f 1 = 4 ∧ f 2 = 3 ∧ f 3 = 0 ∧ f 4 = 2) ∨
      (f 1 = 4 ∧ f 2 = 3 ∧ f 3 = 2 ∧ f 4 = 0) := by
    rcases fin5_cases (f 1) with h1 | h1 | h1 | h1 | h1 <;>
      rcases fin5_cases (f 2) with h2 | h2 | h2 | h2 | h2 <;>
      rcases fin5_cases (f 3) with h3 | h3 | h3 | h3 | h3 <;>
      rcases fin5_cases (f 4) with h4 | h4 | h4 | h4 | h4
    all_goals first
      | (exfalso; first
          | exact absurd h1 (hfix 1) | exact absurd h2 (hfix 2)
          | exact absurd h3 (hfix 3) | exact absurd h4 (hfix 4)
          | exact (by decide : (1:Fin 5) ≠ 0) (hinj (h1.trans h0.symm))
          | exact (by decide : (2:Fin 5) ≠ 0) (hinj (h2.trans h0.symm))
          | exact (by decide : (3:Fin 5) ≠ 0) (hinj (h3.trans h0.symm))
          | exact (by decide : (4:Fin 5) ≠ 0) (hinj (h4.trans h0.symm))
          | exact (by decide : (1:Fin 5) ≠ 2) (hinj (h1.trans h2.symm))
          | exact (by decide : (1:Fin 5) ≠ 3) (hinj (h1.trans h3.symm))
          | exact (by decide : (1:Fin 5) ≠ 4) (hinj (h1.trans h4.symm))
          | exact (by decide : (2:Fin 5) ≠ 3) (hinj (h2.trans h3.symm))
          | exact (by decide : (2:Fin 5) ≠ 4) (hinj (h2.trans h4.symm))
          | exact (by decide : (3:Fin 5) ≠ 4) (hinj (h3.trans h4.symm)))
      | simp [h1, h2, h3, h4]
  have hfix : ∀ j, L.mat 1 j ≠ j := fun j e =>
    (by decide : (1 : Fin 5) ≠ 0) (L.col_injective j (e.trans (hrow0 j).symm))
  have hstep (π : Equiv.Perm (Fin 5)) (h0 : π 0 = 0) (h1 : π 1 = 1)
      (h : (π.symm (L.mat 1 (π 1)) = 0 ∧ π.symm (L.mat 1 (π 2)) = 3 ∧
            π.symm (L.mat 1 (π 3)) = 4 ∧ π.symm (L.mat 1 (π 4)) = 2) ∨
           (π.symm (L.mat 1 (π 1)) = 2 ∧ π.symm (L.mat 1 (π 2)) = 0 ∧
            π.symm (L.mat 1 (π 3)) = 4 ∧ π.symm (L.mat 1 (π 4)) = 3) ∨
           (π.symm (L.mat 1 (π 1)) = 2 ∧ π.symm (L.mat 1 (π 2)) = 3 ∧
            π.symm (L.mat 1 (π 3)) = 4 ∧ π.symm (L.mat 1 (π 4)) = 0)) :
      ∃ π : Equiv.Perm (Fin 5),
        let L' := isotope L π π π.symm
        (∀ j, L'.mat 0 j = j) ∧ (∀ i, L'.mat i 0 = i) ∧
        ((L'.mat 1 1 = 0 ∧ L'.mat 1 2 = 3 ∧ L'.mat 1 3 = 4 ∧ L'.mat 1 4 = 2) ∨
         (L'.mat 1 1 = 2 ∧ L'.mat 1 2 = 0 ∧ L'.mat 1 3 = 4 ∧ L'.mat 1 4 = 3) ∨
         (L'.mat 1 1 = 2 ∧ L'.mat 1 2 = 3 ∧ L'.mat 1 3 = 4 ∧ L'.mat 1 4 = 0)) := by
    refine ⟨π, (h_all π h0).1, (h_all π h0).2, ?_⟩
    simpa only [isotope, h1] using h
  rcases hf_class (L.mat 1) (L.row_injective 1) (hcol0 1) hfix with
    ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩ |
    ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩ |
    ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩ | ⟨e1,e2,e3,e4⟩
  · -- (1,0,3,4,2) -> id, target A
    exact hstep (Equiv.refl _) rfl rfl (Or.inl ⟨e1,e2,e3,e4⟩)
  · -- (1,0,4,2,3) -> swap 3 4, target A
    let π : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    apply hstep π (by decide) (by decide) (Or.inl ?_)
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 2 := by decide
    have h3 : π 3 = 4 := by decide
    have h4 : π 4 = 3 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide
  · -- (1,2,0,4,3) -> id, target B
    exact hstep (Equiv.refl _) rfl rfl (Or.inr (Or.inl ⟨e1,e2,e3,e4⟩))
  · -- (1,2,3,4,0) -> id, target C
    exact hstep (Equiv.refl _) rfl rfl (Or.inr (Or.inr ⟨e1,e2,e3,e4⟩))
  · -- (1,2,4,0,3) -> swap 3 4, target C
    let π : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    apply hstep π (by decide) (by decide) (Or.inr (Or.inr ?_))
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 2 := by decide
    have h3 : π 3 = 4 := by decide
    have h4 : π 4 = 3 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide
  · -- (1,3,0,4,2) -> (swap 3 4).trans (swap 2 3): π(1,2,3,4)=(1,3,4,2) -> target C
    let π : Equiv.Perm (Fin 5) := (Equiv.swap 3 4).trans (Equiv.swap 2 3)
    apply hstep π (by decide) (by decide) (Or.inr (Or.inr ?_))
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 3 := by decide
    have h3 : π 3 = 4 := by decide
    have h4 : π 4 = 2 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide
  · -- (1,3,4,0,2) -> swap 2 3: π(1,2,3,4)=(1,3,2,4) -> target B
    let π : Equiv.Perm (Fin 5) := Equiv.swap 2 3
    apply hstep π (by decide) (by decide) (Or.inr (Or.inl ?_))
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 3 := by decide
    have h3 : π 3 = 2 := by decide
    have h4 : π 4 = 4 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide
  · -- (1,3,4,2,0) -> swap 2 3: π(1,2,3,4)=(1,3,2,4), f(1,3,2,4)=(3,2,4,0), π⁻¹=(2,3,4,0) -> target C
    let π : Equiv.Perm (Fin 5) := Equiv.swap 2 3
    apply hstep π (by decide) (by decide) (Or.inr (Or.inr ?_))
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 3 := by decide
    have h3 : π 3 = 2 := by decide
    have h4 : π 4 = 4 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide
  · -- (1,4,0,2,3) -> (2,4,3) = (swap 2 4).trans (swap 3 4): π(1,2,3,4)=(1,4,2,3) -> f=(4,3,0,2) -> wait:
    -- f=(1,4,0,2,3): 0->1->4->3->2->0, so π(2)=4, π(3)=3, π(4)=2 -> swap 2 4!
    let π : Equiv.Perm (Fin 5) := Equiv.swap 2 4
    apply hstep π (by decide) (by decide) (Or.inr (Or.inr ?_))
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 4 := by decide
    have h3 : π 3 = 3 := by decide
    have h4 : π 4 = 2 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide
  · -- (1,4,3,0,2): (swap 3 4).trans (swap 2 4) gives π(1,2,3,4)=(1,4,2,3) -> target C
    let π : Equiv.Perm (Fin 5) := (Equiv.swap 3 4).trans (Equiv.swap 2 4)
    apply hstep π (by decide) (by decide) (Or.inr (Or.inr ?_))
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 4 := by decide
    have h3 : π 3 = 2 := by decide
    have h4 : π 4 = 3 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide
  · -- (1,4,3,2,0): (0,1,4)(2,3) => swap 2 4 gives (0,1,2)(4,3) = (1,2,0,4,3) -> target B!
    let π : Equiv.Perm (Fin 5) := Equiv.swap 2 4
    apply hstep π (by decide) (by decide) (Or.inr (Or.inl ?_))
    have h1 : π 1 = 1 := by decide
    have h2 : π 2 = 4 := by decide
    have h3 : π 3 = 3 := by decide
    have h4 : π 4 = 2 := by decide
    rw [h1, h2, h3, h4, e1, e2, e3, e4]; decide

private theorem order5_case_a (M : Fin 5 → Fin 5 → Fin 5)
    (hrow : ∀ i, Function.Injective (M i)) (hcol : ∀ j, Function.Injective (fun i => M i j))
    (hr0 : ∀ j, M 0 j = j) (hc0 : ∀ i, M i 0 = i)
    (e11 : M 1 1 = 0) (e12 : M 1 2 = 3) (e13 : M 1 3 = 4) (e14 : M 1 4 = 2) :
    ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ Function.Injective (fun i => M i (σ i)) := by
  have vr (i a b : Fin 5) (h : a ≠ b) : M i a ≠ M i b := fun e => h (hrow i e)
  have vc (a b j : Fin 5) (h : a ≠ b) : M a j ≠ M b j := fun e => h (hcol j e)
  have h21_c : M 2 1 = 3 ∨ M 2 1 = 4 := by
    have n0 : M 2 1 ≠ 0 := fun e => vc 1 2 1 (by decide) (e11.trans e.symm)
    have n1 : M 2 1 ≠ 1 := fun e => vc 0 2 1 (by decide) ((hr0 1).trans e.symm)
    have n2 : M 2 1 ≠ 2 := fun e => vr 2 0 1 (by decide) ((hc0 2).trans e.symm)
    rcases fin5_cases (M 2 1) with h | h | h | h | h
    · exact absurd h (n0)
    · exact absurd h (n1)
    · exact absurd h (n2)
    · exact Or.inl h
    · exact Or.inr (h)
  rcases h21_c with h21 | h21
  ·
    have h22_c : M 2 2 = 0 ∨ M 2 2 = 1 ∨ M 2 2 = 4 := by
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 2 ≠ 3 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact Or.inr (Or.inr (h))
    rcases h22_c with h22 | h22 | h22
    ·
      have h23 : M 2 3 = 1 := by
        have n0 : M 2 3 ≠ 0 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vc 1 2 3 (by decide) (e13.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vc 0 2 4 (by decide) ((hr0 4).trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23 : M 2 3 = 0 := by
        have n1 : M 2 3 ≠ 1 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vc 1 2 3 (by decide) (e13.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vc 0 2 4 (by decide) ((hr0 4).trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23_c : M 2 3 = 0 ∨ M 2 3 = 1 := by
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (h)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      rcases h23_c with h23 | h23
      ·
        have h24 : M 2 4 = 1 := by
          have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
          have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
          have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
          have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
          rcases fin5_cases (M 2 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h31_c : M 3 1 = 2 ∨ M 3 1 = 4 := by
          have n0 : M 3 1 ≠ 0 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
          have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
          have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
          rcases fin5_cases (M 3 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact Or.inl h
          · exact absurd h (n3)
          · exact Or.inr (h)
        rcases h31_c with h31 | h31
        ·
          exfalso
          have n0 : M 4 1 ≠ 0 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        ·
          have h32_c : M 3 2 = 0 ∨ M 3 2 = 1 := by
            have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
            have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 2 ≠ 4 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 2) with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (h)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          rcases h32_c with h32 | h32
          ·
            exfalso
            have n0 : M 3 4 ≠ 0 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            have n1 : M 3 4 ≠ 1 := fun e => vc 2 3 4 (by decide) (h24.trans e.symm)
            have n2 : M 3 4 ≠ 2 := fun e => vc 1 3 4 (by decide) (e14.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          ·
            have h33 : M 3 3 = 2 := by
              have n0 : M 3 3 ≠ 0 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
              have n1 : M 3 3 ≠ 1 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
              have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 3) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h34 : M 3 4 = 0 := by
              have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
              have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
              have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 4) with h | h | h | h | h
              · exact h
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h41 : M 4 1 = 2 := by
              have n0 : M 4 1 ≠ 0 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
              have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
              have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
              have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 1) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h42 : M 4 2 = 0 := by
              have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
              have n2 : M 4 2 ≠ 2 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
              have n3 : M 4 2 ≠ 3 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
              have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 2) with h | h | h | h | h
              · exact h
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h43 : M 4 3 = 1 := by
              have n0 : M 4 3 ≠ 0 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
              have n2 : M 4 3 ≠ 2 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
              have n3 : M 4 3 ≠ 3 := fun e => vc 0 4 3 (by decide) ((hr0 3).trans e.symm)
              have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 3) with h | h | h | h | h
              · exact absurd h (n0)
              · exact h
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h44 : M 4 4 = 3 := by
              have n0 : M 4 4 ≠ 0 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
              have n1 : M 4 4 ≠ 1 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
              have n2 : M 4 4 ≠ 2 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
              have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 4) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact h
              · exact absurd h (n4)
            refine ⟨![2, 0, 3, 1, 4], by decide, ?_⟩
            intro i j hij
            have hv (k : Fin 5) : M k (![2, 0, 3, 1, 4] k) = ![2, 1, 0, 4, 3] k := by
              fin_cases k <;> simp [(hr0 2), (hc0 1), h23, h31, h44]
            dsimp only at hij; rw [hv i, hv j] at hij
            exact (by decide : Function.Injective (![2, 1, 0, 4, 3] : Fin 5 → Fin 5)) hij
      ·
        have h24 : M 2 4 = 0 := by
          have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
          have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
          have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
          have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
          rcases fin5_cases (M 2 4) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h31_c : M 3 1 = 2 ∨ M 3 1 = 4 := by
          have n0 : M 3 1 ≠ 0 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
          have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
          have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
          rcases fin5_cases (M 3 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact Or.inl h
          · exact absurd h (n3)
          · exact Or.inr (h)
        rcases h31_c with h31 | h31
        ·
          exfalso
          have n0 : M 4 1 ≠ 0 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        ·
          have h32_c : M 3 2 = 0 ∨ M 3 2 = 1 := by
            have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
            have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 2 ≠ 4 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 2) with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (h)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          rcases h32_c with h32 | h32
          ·
            have h33 : M 3 3 = 2 := by
              have n0 : M 3 3 ≠ 0 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
              have n1 : M 3 3 ≠ 1 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
              have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 3) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h34 : M 3 4 = 1 := by
              have n0 : M 3 4 ≠ 0 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
              have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
              have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 4) with h | h | h | h | h
              · exact absurd h (n0)
              · exact h
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h41 : M 4 1 = 2 := by
              have n0 : M 4 1 ≠ 0 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
              have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
              have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
              have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 1) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h42 : M 4 2 = 1 := by
              have n0 : M 4 2 ≠ 0 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
              have n2 : M 4 2 ≠ 2 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
              have n3 : M 4 2 ≠ 3 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
              have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 2) with h | h | h | h | h
              · exact absurd h (n0)
              · exact h
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h43 : M 4 3 = 0 := by
              have n1 : M 4 3 ≠ 1 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
              have n2 : M 4 3 ≠ 2 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
              have n3 : M 4 3 ≠ 3 := fun e => vc 0 4 3 (by decide) ((hr0 3).trans e.symm)
              have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 3) with h | h | h | h | h
              · exact h
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h44 : M 4 4 = 3 := by
              have n0 : M 4 4 ≠ 0 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
              have n1 : M 4 4 ≠ 1 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
              have n2 : M 4 4 ≠ 2 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
              have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 4) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact h
              · exact absurd h (n4)
            refine ⟨![1, 2, 4, 3, 0], by decide, ?_⟩
            intro i j hij
            have hv (k : Fin 5) : M k (![1, 2, 4, 3, 0] k) = ![1, 3, 0, 2, 4] k := by
              fin_cases k <;> simp [(hr0 1), e12, h24, h33, (hc0 4)]
            dsimp only at hij; rw [hv i, hv j] at hij
            exact (by decide : Function.Injective (![1, 3, 0, 2, 4] : Fin 5 → Fin 5)) hij
          ·
            exfalso
            have n0 : M 3 4 ≠ 0 := fun e => vc 2 3 4 (by decide) (h24.trans e.symm)
            have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            have n2 : M 3 4 ≠ 2 := fun e => vc 1 3 4 (by decide) (e14.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
  ·
    have h22_c : M 2 2 = 0 ∨ M 2 2 = 1 := by
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 2 ≠ 3 := fun e => vc 1 2 2 (by decide) (e12.trans e.symm)
      have n4 : M 2 2 ≠ 4 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (h)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    rcases h22_c with h22 | h22
    ·
      have h23 : M 2 3 = 1 := by
        have n0 : M 2 3 ≠ 0 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h24 : M 2 4 = 3 := by
        have n0 : M 2 4 ≠ 0 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
        have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
        have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
        have n4 : M 2 4 ≠ 4 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 4) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact h
        · exact absurd h (n4)
      have h31 : M 3 1 = 2 := by
        have n0 : M 3 1 ≠ 0 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
        have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
        have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
        have n4 : M 3 1 ≠ 4 := fun e => vc 2 3 1 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 3 1) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact h
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h32_c : M 3 2 = 1 ∨ M 3 2 = 4 := by
        have n0 : M 3 2 ≠ 0 := fun e => vc 2 3 2 (by decide) (h22.trans e.symm)
        have n2 : M 3 2 ≠ 2 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
        have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
        rcases fin5_cases (M 3 2) with h | h | h | h | h
        · exact absurd h (n0)
        · exact Or.inl h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact Or.inr (h)
      rcases h32_c with h32 | h32
      ·
        exfalso
        have n0 : M 4 2 ≠ 0 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
        have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
        have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
        have n3 : M 4 2 ≠ 3 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
        have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
        rcases fin5_cases (M 4 2) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      ·
        have h33 : M 3 3 = 0 := by
          have n1 : M 3 3 ≠ 1 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
          have n2 : M 3 3 ≠ 2 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
          have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 3 ≠ 4 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 3) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h34 : M 3 4 = 1 := by
          have n0 : M 3 4 ≠ 0 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
          have n2 : M 3 4 ≠ 2 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
          have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h41 : M 4 1 = 3 := by
          have n0 : M 4 1 ≠ 0 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact h
          · exact absurd h (n4)
        have h42 : M 4 2 = 1 := by
          have n0 : M 4 2 ≠ 0 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h43 : M 4 3 = 2 := by
          have n0 : M 4 3 ≠ 0 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
          have n1 : M 4 3 ≠ 1 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
          have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
          have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 3) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h44 : M 4 4 = 0 := by
          have n1 : M 4 4 ≠ 1 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
          have n2 : M 4 4 ≠ 2 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
          have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
          have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 4) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        refine ⟨![0, 2, 1, 4, 3], by decide, ?_⟩
        intro i j hij
        have hv (k : Fin 5) : M k (![0, 2, 1, 4, 3] k) = ![0, 3, 4, 1, 2] k := by
          fin_cases k <;> simp [(hr0 0), e12, h21, h34, h43]
        dsimp only at hij; rw [hv i, hv j] at hij
        exact (by decide : Function.Injective (![0, 3, 4, 1, 2] : Fin 5 → Fin 5)) hij
    ·
      have h23 : M 2 3 = 0 := by
        have n1 : M 2 3 ≠ 1 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h24 : M 2 4 = 3 := by
        have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
        have n1 : M 2 4 ≠ 1 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
        have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
        have n4 : M 2 4 ≠ 4 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 4) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact h
        · exact absurd h (n4)
      have h31 : M 3 1 = 2 := by
        have n0 : M 3 1 ≠ 0 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
        have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
        have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
        have n4 : M 3 1 ≠ 4 := fun e => vc 2 3 1 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 3 1) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact h
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h32_c : M 3 2 = 0 ∨ M 3 2 = 4 := by
        have n1 : M 3 2 ≠ 1 := fun e => vc 2 3 2 (by decide) (h22.trans e.symm)
        have n2 : M 3 2 ≠ 2 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
        have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
        rcases fin5_cases (M 3 2) with h | h | h | h | h
        · exact Or.inl h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact Or.inr (h)
      rcases h32_c with h32 | h32
      ·
        exfalso
        have n0 : M 4 2 ≠ 0 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
        have n1 : M 4 2 ≠ 1 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
        have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
        have n3 : M 4 2 ≠ 3 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
        have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
        rcases fin5_cases (M 4 2) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      ·
        have h33 : M 3 3 = 1 := by
          have n0 : M 3 3 ≠ 0 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
          have n2 : M 3 3 ≠ 2 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
          have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 3 ≠ 4 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 3) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h34 : M 3 4 = 0 := by
          have n1 : M 3 4 ≠ 1 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
          have n2 : M 3 4 ≠ 2 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
          have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 4) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h41 : M 4 1 = 3 := by
          have n0 : M 4 1 ≠ 0 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact h
          · exact absurd h (n4)
        have h42 : M 4 2 = 0 := by
          have n1 : M 4 2 ≠ 1 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h43 : M 4 3 = 2 := by
          have n0 : M 4 3 ≠ 0 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
          have n1 : M 4 3 ≠ 1 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
          have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
          have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 3) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h44 : M 4 4 = 1 := by
          have n0 : M 4 4 ≠ 0 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
          have n2 : M 4 4 ≠ 2 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
          have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
          have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        refine ⟨![2, 1, 4, 3, 0], by decide, ?_⟩
        intro i j hij
        have hv (k : Fin 5) : M k (![2, 1, 4, 3, 0] k) = ![2, 0, 3, 1, 4] k := by
          fin_cases k <;> simp [(hr0 2), e11, h24, h33, (hc0 4)]
        dsimp only at hij; rw [hv i, hv j] at hij
        exact (by decide : Function.Injective (![2, 0, 3, 1, 4] : Fin 5 → Fin 5)) hij

private theorem order5_case_b (M : Fin 5 → Fin 5 → Fin 5)
    (hrow : ∀ i, Function.Injective (M i)) (hcol : ∀ j, Function.Injective (fun i => M i j))
    (hr0 : ∀ j, M 0 j = j) (hc0 : ∀ i, M i 0 = i)
    (e11 : M 1 1 = 2) (e12 : M 1 2 = 0) (e13 : M 1 3 = 4) (e14 : M 1 4 = 3) :
    ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ Function.Injective (fun i => M i (σ i)) := by
  have vr (i a b : Fin 5) (h : a ≠ b) : M i a ≠ M i b := fun e => h (hrow i e)
  have vc (a b j : Fin 5) (h : a ≠ b) : M a j ≠ M b j := fun e => h (hcol j e)
  have h21_c : M 2 1 = 0 ∨ M 2 1 = 3 ∨ M 2 1 = 4 := by
    have n1 : M 2 1 ≠ 1 := fun e => vc 0 2 1 (by decide) ((hr0 1).trans e.symm)
    have n2 : M 2 1 ≠ 2 := fun e => vr 2 0 1 (by decide) ((hc0 2).trans e.symm)
    rcases fin5_cases (M 2 1) with h | h | h | h | h
    · exact Or.inl h
    · exact absurd h (n1)
    · exact absurd h (n2)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h))
  rcases h21_c with h21 | h21 | h21
  ·
    have h22_c : M 2 2 = 1 ∨ M 2 2 = 3 ∨ M 2 2 = 4 := by
      have n0 : M 2 2 ≠ 0 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact absurd h (n0)
      · exact Or.inl h
      · exact absurd h (n2)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h))
    rcases h22_c with h22 | h22 | h22
    ·
      exfalso
      have n0 : M 2 3 ≠ 0 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
      have n1 : M 2 3 ≠ 1 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
      have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
      have n4 : M 2 3 ≠ 4 := fun e => vc 1 2 3 (by decide) (e13.trans e.symm)
      rcases fin5_cases (M 2 3) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23 : M 2 3 = 1 := by
        have n0 : M 2 3 ≠ 0 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vc 1 2 3 (by decide) (e13.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vc 0 2 4 (by decide) ((hr0 4).trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23 : M 2 3 = 1 := by
        have n0 : M 2 3 ≠ 0 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vc 1 2 4 (by decide) (e14.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
  ·
    have h22_c : M 2 2 = 1 ∨ M 2 2 = 4 := by
      have n0 : M 2 2 ≠ 0 := fun e => vc 1 2 2 (by decide) (e12.trans e.symm)
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 2 ≠ 3 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact absurd h (n0)
      · exact Or.inl h
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact Or.inr (h)
    rcases h22_c with h22 | h22
    ·
      have h23 : M 2 3 = 0 := by
        have n1 : M 2 3 ≠ 1 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vc 1 2 3 (by decide) (e13.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vc 0 2 4 (by decide) ((hr0 4).trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23_c : M 2 3 = 0 ∨ M 2 3 = 1 := by
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (h)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      rcases h23_c with h23 | h23
      ·
        have h24 : M 2 4 = 1 := by
          have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
          have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
          have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
          have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
          rcases fin5_cases (M 2 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h31_c : M 3 1 = 0 ∨ M 3 1 = 4 := by
          have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
          have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
          rcases fin5_cases (M 3 1) with h | h | h | h | h
          · exact Or.inl h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact Or.inr (h)
        rcases h31_c with h31 | h31
        ·
          exfalso
          have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        ·
          have h32 : M 3 2 = 1 := by
            have n0 : M 3 2 ≠ 0 := fun e => vc 1 3 2 (by decide) (e12.trans e.symm)
            have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
            have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 2 ≠ 4 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 2) with h | h | h | h | h
            · exact absurd h (n0)
            · exact h
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h33 : M 3 3 = 2 := by
            have n0 : M 3 3 ≠ 0 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
            have n1 : M 3 3 ≠ 1 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
            have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 3) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact h
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h34 : M 3 4 = 0 := by
            have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact h
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h41 : M 4 1 = 0 := by
            have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
            have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
            have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
            have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 1) with h | h | h | h | h
            · exact h
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h42 : M 4 2 = 3 := by
            have n0 : M 4 2 ≠ 0 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
            have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
            have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
            have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 2) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact h
            · exact absurd h (n4)
          have h43 : M 4 3 = 1 := by
            have n0 : M 4 3 ≠ 0 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
            have n2 : M 4 3 ≠ 2 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
            have n3 : M 4 3 ≠ 3 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
            have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 3) with h | h | h | h | h
            · exact absurd h (n0)
            · exact h
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h44 : M 4 4 = 2 := by
            have n0 : M 4 4 ≠ 0 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
            have n1 : M 4 4 ≠ 1 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
            have n3 : M 4 4 ≠ 3 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
            have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact h
            · exact absurd h (n3)
            · exact absurd h (n4)
          refine ⟨![0, 3, 1, 2, 4], by decide, ?_⟩
          intro i j hij
          have hv (k : Fin 5) : M k (![0, 3, 1, 2, 4] k) = ![0, 4, 3, 1, 2] k := by
            fin_cases k <;> simp [(hr0 0), e13, h21, h32, h44]
          dsimp only at hij; rw [hv i, hv j] at hij
          exact (by decide : Function.Injective (![0, 4, 3, 1, 2] : Fin 5 → Fin 5)) hij
      ·
        have h24 : M 2 4 = 0 := by
          have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
          have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
          have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
          have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
          rcases fin5_cases (M 2 4) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h31_c : M 3 1 = 0 ∨ M 3 1 = 4 := by
          have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
          have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
          rcases fin5_cases (M 3 1) with h | h | h | h | h
          · exact Or.inl h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact Or.inr (h)
        rcases h31_c with h31 | h31
        ·
          exfalso
          have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        ·
          have h32 : M 3 2 = 1 := by
            have n0 : M 3 2 ≠ 0 := fun e => vc 1 3 2 (by decide) (e12.trans e.symm)
            have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
            have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 2 ≠ 4 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 2) with h | h | h | h | h
            · exact absurd h (n0)
            · exact h
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h33_c : M 3 3 = 0 ∨ M 3 3 = 2 := by
            have n1 : M 3 3 ≠ 1 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
            have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 3) with h | h | h | h | h
            · exact Or.inl h
            · exact absurd h (n1)
            · exact Or.inr (h)
            · exact absurd h (n3)
            · exact absurd h (n4)
          rcases h33_c with h33 | h33
          ·
            have h34 : M 3 4 = 2 := by
              have n0 : M 3 4 ≠ 0 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
              have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
              have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 4) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h41 : M 4 1 = 0 := by
              have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
              have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
              have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
              have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 1) with h | h | h | h | h
              · exact h
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h42 : M 4 2 = 3 := by
              have n0 : M 4 2 ≠ 0 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
              have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
              have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
              have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 2) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact h
              · exact absurd h (n4)
            have h43 : M 4 3 = 2 := by
              have n0 : M 4 3 ≠ 0 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
              have n1 : M 4 3 ≠ 1 := fun e => vc 2 4 3 (by decide) (h23.trans e.symm)
              have n3 : M 4 3 ≠ 3 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
              have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 3) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h44 : M 4 4 = 1 := by
              have n0 : M 4 4 ≠ 0 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
              have n2 : M 4 4 ≠ 2 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
              have n3 : M 4 4 ≠ 3 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
              have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 4) with h | h | h | h | h
              · exact absurd h (n0)
              · exact h
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            refine ⟨![3, 0, 2, 4, 1], by decide, ?_⟩
            intro i j hij
            have hv (k : Fin 5) : M k (![3, 0, 2, 4, 1] k) = ![3, 1, 4, 2, 0] k := by
              fin_cases k <;> simp [(hr0 3), (hc0 1), h22, h34, h41]
            dsimp only at hij; rw [hv i, hv j] at hij
            exact (by decide : Function.Injective (![3, 1, 4, 2, 0] : Fin 5 → Fin 5)) hij
          ·
            exfalso
            have n0 : M 3 4 ≠ 0 := fun e => vc 2 3 4 (by decide) (h24.trans e.symm)
            have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
  ·
    have h22_c : M 2 2 = 1 ∨ M 2 2 = 3 := by
      have n0 : M 2 2 ≠ 0 := fun e => vc 1 2 2 (by decide) (e12.trans e.symm)
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      have n4 : M 2 2 ≠ 4 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact absurd h (n0)
      · exact Or.inl h
      · exact absurd h (n2)
      · exact Or.inr (h)
      · exact absurd h (n4)
    rcases h22_c with h22 | h22
    ·
      have h23 : M 2 3 = 0 := by
        have n1 : M 2 3 ≠ 1 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vc 1 2 4 (by decide) (e14.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23_c : M 2 3 = 0 ∨ M 2 3 = 1 := by
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (h)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      rcases h23_c with h23 | h23
      ·
        have h24 : M 2 4 = 1 := by
          have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
          have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
          have n3 : M 2 4 ≠ 3 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
          have n4 : M 2 4 ≠ 4 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
          rcases fin5_cases (M 2 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h31 : M 3 1 = 0 := by
          have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
          have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 1 ≠ 4 := fun e => vc 2 3 1 (by decide) (h21.trans e.symm)
          rcases fin5_cases (M 3 1) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h32_c : M 3 2 = 1 ∨ M 3 2 = 4 := by
          have n0 : M 3 2 ≠ 0 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
          have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
          rcases fin5_cases (M 3 2) with h | h | h | h | h
          · exact absurd h (n0)
          · exact Or.inl h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact Or.inr (h)
        rcases h32_c with h32 | h32
        ·
          exfalso
          have n0 : M 4 2 ≠ 0 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
          have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        ·
          have h33_c : M 3 3 = 1 ∨ M 3 3 = 2 := by
            have n0 : M 3 3 ≠ 0 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
            have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 3 ≠ 4 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
            rcases fin5_cases (M 3 3) with h | h | h | h | h
            · exact absurd h (n0)
            · exact Or.inl h
            · exact Or.inr (h)
            · exact absurd h (n3)
            · exact absurd h (n4)
          rcases h33_c with h33 | h33
          ·
            have h34 : M 3 4 = 2 := by
              have n0 : M 3 4 ≠ 0 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
              have n1 : M 3 4 ≠ 1 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
              have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
              rcases fin5_cases (M 3 4) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h41 : M 4 1 = 3 := by
              have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
              have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
              have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
              have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 1) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact h
              · exact absurd h (n4)
            have h42 : M 4 2 = 1 := by
              have n0 : M 4 2 ≠ 0 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
              have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
              have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
              have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 2) with h | h | h | h | h
              · exact absurd h (n0)
              · exact h
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h43 : M 4 3 = 2 := by
              have n0 : M 4 3 ≠ 0 := fun e => vc 2 4 3 (by decide) (h23.trans e.symm)
              have n1 : M 4 3 ≠ 1 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
              have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
              have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 3) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            have h44 : M 4 4 = 0 := by
              have n1 : M 4 4 ≠ 1 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
              have n2 : M 4 4 ≠ 2 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
              have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
              have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
              rcases fin5_cases (M 4 4) with h | h | h | h | h
              · exact h
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
            refine ⟨![4, 0, 2, 1, 3], by decide, ?_⟩
            intro i j hij
            have hv (k : Fin 5) : M k (![4, 0, 2, 1, 3] k) = ![4, 1, 3, 0, 2] k := by
              fin_cases k <;> simp [(hr0 4), (hc0 1), h22, h31, h43]
            dsimp only at hij; rw [hv i, hv j] at hij
            exact (by decide : Function.Injective (![4, 1, 3, 0, 2] : Fin 5 → Fin 5)) hij
          ·
            exfalso
            have n0 : M 3 4 ≠ 0 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            have n1 : M 3 4 ≠ 1 := fun e => vc 2 3 4 (by decide) (h24.trans e.symm)
            have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
      ·
        have h24 : M 2 4 = 0 := by
          have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
          have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
          have n3 : M 2 4 ≠ 3 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
          have n4 : M 2 4 ≠ 4 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
          rcases fin5_cases (M 2 4) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h31 : M 3 1 = 0 := by
          have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
          have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 1 ≠ 4 := fun e => vc 2 3 1 (by decide) (h21.trans e.symm)
          rcases fin5_cases (M 3 1) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h32_c : M 3 2 = 1 ∨ M 3 2 = 4 := by
          have n0 : M 3 2 ≠ 0 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
          have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
          rcases fin5_cases (M 3 2) with h | h | h | h | h
          · exact absurd h (n0)
          · exact Or.inl h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact Or.inr (h)
        rcases h32_c with h32 | h32
        ·
          exfalso
          have n0 : M 4 2 ≠ 0 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
          have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        ·
          have h33 : M 3 3 = 2 := by
            have n0 : M 3 3 ≠ 0 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
            have n1 : M 3 3 ≠ 1 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
            have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 3 ≠ 4 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
            rcases fin5_cases (M 3 3) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact h
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h34 : M 3 4 = 1 := by
            have n0 : M 3 4 ≠ 0 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact h
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h41 : M 4 1 = 3 := by
            have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
            have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
            have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
            have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 1) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact h
            · exact absurd h (n4)
          have h42 : M 4 2 = 1 := by
            have n0 : M 4 2 ≠ 0 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
            have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
            have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
            have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 2) with h | h | h | h | h
            · exact absurd h (n0)
            · exact h
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h43 : M 4 3 = 0 := by
            have n1 : M 4 3 ≠ 1 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
            have n2 : M 4 3 ≠ 2 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
            have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
            have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 3) with h | h | h | h | h
            · exact h
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h44 : M 4 4 = 2 := by
            have n0 : M 4 4 ≠ 0 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
            have n1 : M 4 4 ≠ 1 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
            have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
            have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact h
            · exact absurd h (n3)
            · exact absurd h (n4)
          refine ⟨![0, 4, 1, 3, 2], by decide, ?_⟩
          intro i j hij
          have hv (k : Fin 5) : M k (![0, 4, 1, 3, 2] k) = ![0, 3, 4, 2, 1] k := by
            fin_cases k <;> simp [(hr0 0), e14, h21, h33, h42]
          dsimp only at hij; rw [hv i, hv j] at hij
          exact (by decide : Function.Injective (![0, 3, 4, 2, 1] : Fin 5 → Fin 5)) hij

private theorem order5_case_c (M : Fin 5 → Fin 5 → Fin 5)
    (hrow : ∀ i, Function.Injective (M i)) (hcol : ∀ j, Function.Injective (fun i => M i j))
    (hr0 : ∀ j, M 0 j = j) (hc0 : ∀ i, M i 0 = i)
    (e11 : M 1 1 = 2) (e12 : M 1 2 = 3) (e13 : M 1 3 = 4) (e14 : M 1 4 = 0) :
    ∃ σ : Fin 5 → Fin 5, Function.Injective σ ∧ Function.Injective (fun i => M i (σ i)) := by
  have vr (i a b : Fin 5) (h : a ≠ b) : M i a ≠ M i b := fun e => h (hrow i e)
  have vc (a b j : Fin 5) (h : a ≠ b) : M a j ≠ M b j := fun e => h (hcol j e)
  have h21_c : M 2 1 = 0 ∨ M 2 1 = 3 ∨ M 2 1 = 4 := by
    have n1 : M 2 1 ≠ 1 := fun e => vc 0 2 1 (by decide) ((hr0 1).trans e.symm)
    have n2 : M 2 1 ≠ 2 := fun e => vr 2 0 1 (by decide) ((hc0 2).trans e.symm)
    rcases fin5_cases (M 2 1) with h | h | h | h | h
    · exact Or.inl h
    · exact absurd h (n1)
    · exact absurd h (n2)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h))
  rcases h21_c with h21 | h21 | h21
  ·
    have h22_c : M 2 2 = 1 ∨ M 2 2 = 4 := by
      have n0 : M 2 2 ≠ 0 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 2 ≠ 3 := fun e => vc 1 2 2 (by decide) (e12.trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact absurd h (n0)
      · exact Or.inl h
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact Or.inr (h)
    rcases h22_c with h22 | h22
    ·
      exfalso
      have n0 : M 2 3 ≠ 0 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
      have n1 : M 2 3 ≠ 1 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
      have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
      have n4 : M 2 3 ≠ 4 := fun e => vc 1 2 3 (by decide) (e13.trans e.symm)
      rcases fin5_cases (M 2 3) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23 : M 2 3 = 1 := by
        have n0 : M 2 3 ≠ 0 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h24 : M 2 4 = 3 := by
        have n0 : M 2 4 ≠ 0 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
        have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
        have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
        have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
        rcases fin5_cases (M 2 4) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact h
        · exact absurd h (n4)
      have h31 : M 3 1 = 4 := by
        have n0 : M 3 1 ≠ 0 := fun e => vc 2 3 1 (by decide) (h21.trans e.symm)
        have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
        have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
        have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
        rcases fin5_cases (M 3 1) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact h
      have h32_c : M 3 2 = 0 ∨ M 3 2 = 1 := by
        have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
        have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
        have n4 : M 3 2 ≠ 4 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
        rcases fin5_cases (M 3 2) with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (h)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      rcases h32_c with h32 | h32
      ·
        have h33 : M 3 3 = 2 := by
          have n0 : M 3 3 ≠ 0 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
          have n1 : M 3 3 ≠ 1 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
          have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
          rcases fin5_cases (M 3 3) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h34 : M 3 4 = 1 := by
          have n0 : M 3 4 ≠ 0 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
          have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
          have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
          rcases fin5_cases (M 3 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h41 : M 4 1 = 3 := by
          have n0 : M 4 1 ≠ 0 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact h
          · exact absurd h (n4)
        have h42 : M 4 2 = 1 := by
          have n0 : M 4 2 ≠ 0 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h43 : M 4 3 = 0 := by
          have n1 : M 4 3 ≠ 1 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
          have n2 : M 4 3 ≠ 2 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
          have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
          have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 3) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h44 : M 4 4 = 2 := by
          have n0 : M 4 4 ≠ 0 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
          have n1 : M 4 4 ≠ 1 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
          have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
          have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        refine ⟨![0, 2, 3, 1, 4], by decide, ?_⟩
        intro i j hij
        have hv (k : Fin 5) : M k (![0, 2, 3, 1, 4] k) = ![0, 3, 1, 4, 2] k := by
          fin_cases k <;> simp [(hr0 0), e12, h23, h31, h44]
        dsimp only at hij; rw [hv i, hv j] at hij
        exact (by decide : Function.Injective (![0, 3, 1, 4, 2] : Fin 5 → Fin 5)) hij
      ·
        have h33_c : M 3 3 = 0 ∨ M 3 3 = 2 := by
          have n1 : M 3 3 ≠ 1 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
          have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
          rcases fin5_cases (M 3 3) with h | h | h | h | h
          · exact Or.inl h
          · exact absurd h (n1)
          · exact Or.inr (h)
          · exact absurd h (n3)
          · exact absurd h (n4)
        rcases h33_c with h33 | h33
        ·
          have h34 : M 3 4 = 2 := by
            have n0 : M 3 4 ≠ 0 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
            have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact h
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h41 : M 4 1 = 3 := by
            have n0 : M 4 1 ≠ 0 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
            have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
            have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
            have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 1) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact h
            · exact absurd h (n4)
          have h42 : M 4 2 = 0 := by
            have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
            have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
            have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
            have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 2) with h | h | h | h | h
            · exact h
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h43 : M 4 3 = 2 := by
            have n0 : M 4 3 ≠ 0 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
            have n1 : M 4 3 ≠ 1 := fun e => vc 2 4 3 (by decide) (h23.trans e.symm)
            have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
            have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 3) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact h
            · exact absurd h (n3)
            · exact absurd h (n4)
          have h44 : M 4 4 = 1 := by
            have n0 : M 4 4 ≠ 0 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
            have n2 : M 4 4 ≠ 2 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
            have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
            have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
            rcases fin5_cases (M 4 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact h
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          refine ⟨![1, 4, 2, 0, 3], by decide, ?_⟩
          intro i j hij
          have hv (k : Fin 5) : M k (![1, 4, 2, 0, 3] k) = ![1, 0, 4, 3, 2] k := by
            fin_cases k <;> simp [(hr0 1), e14, h22, (hc0 3), h43]
          dsimp only at hij; rw [hv i, hv j] at hij
          exact (by decide : Function.Injective (![1, 0, 4, 3, 2] : Fin 5 → Fin 5)) hij
        ·
          exfalso
          have n0 : M 3 4 ≠ 0 := fun e => vc 1 3 4 (by decide) (e14.trans e.symm)
          have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
          have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
          have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
          rcases fin5_cases (M 3 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
  ·
    have h22_c : M 2 2 = 0 ∨ M 2 2 = 1 ∨ M 2 2 = 4 := by
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 2 ≠ 3 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact Or.inr (Or.inr (h))
    rcases h22_c with h22 | h22 | h22
    ·
      have h23 : M 2 3 = 1 := by
        have n0 : M 2 3 ≠ 0 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vc 1 2 3 (by decide) (e13.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vc 0 2 4 (by decide) ((hr0 4).trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      exfalso
      have n0 : M 2 4 ≠ 0 := fun e => vc 1 2 4 (by decide) (e14.trans e.symm)
      have n1 : M 2 4 ≠ 1 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
      have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
      have n4 : M 2 4 ≠ 4 := fun e => vc 0 2 4 (by decide) ((hr0 4).trans e.symm)
      rcases fin5_cases (M 2 4) with h | h | h | h | h
      · exact absurd h (n0)
      · exact absurd h (n1)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    ·
      have h23_c : M 2 3 = 0 ∨ M 2 3 = 1 := by
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (h)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      rcases h23_c with h23 | h23
      ·
        have h24 : M 2 4 = 1 := by
          have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
          have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
          have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
          have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
          rcases fin5_cases (M 2 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h31_c : M 3 1 = 0 ∨ M 3 1 = 4 := by
          have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
          have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
          rcases fin5_cases (M 3 1) with h | h | h | h | h
          · exact Or.inl h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact Or.inr (h)
        rcases h31_c with h31 | h31
        ·
          exfalso
          have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        ·
          have h32_c : M 3 2 = 0 ∨ M 3 2 = 1 := by
            have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
            have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 2 ≠ 4 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 2) with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (h)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
          rcases h32_c with h32 | h32
          ·
            have h33_c : M 3 3 = 1 ∨ M 3 3 = 2 := by
              have n0 : M 3 3 ≠ 0 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
              have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 3) with h | h | h | h | h
              · exact absurd h (n0)
              · exact Or.inl h
              · exact Or.inr (h)
              · exact absurd h (n3)
              · exact absurd h (n4)
            rcases h33_c with h33 | h33
            ·
              have h34 : M 3 4 = 2 := by
                have n0 : M 3 4 ≠ 0 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
                have n1 : M 3 4 ≠ 1 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
                have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
                have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
                rcases fin5_cases (M 3 4) with h | h | h | h | h
                · exact absurd h (n0)
                · exact absurd h (n1)
                · exact h
                · exact absurd h (n3)
                · exact absurd h (n4)
              have h41 : M 4 1 = 0 := by
                have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
                have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
                have n3 : M 4 1 ≠ 3 := fun e => vc 2 4 1 (by decide) (h21.trans e.symm)
                have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
                rcases fin5_cases (M 4 1) with h | h | h | h | h
                · exact h
                · exact absurd h (n1)
                · exact absurd h (n2)
                · exact absurd h (n3)
                · exact absurd h (n4)
              have h42 : M 4 2 = 1 := by
                have n0 : M 4 2 ≠ 0 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
                have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
                have n3 : M 4 2 ≠ 3 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
                have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
                rcases fin5_cases (M 4 2) with h | h | h | h | h
                · exact absurd h (n0)
                · exact h
                · exact absurd h (n2)
                · exact absurd h (n3)
                · exact absurd h (n4)
              have h43 : M 4 3 = 2 := by
                have n0 : M 4 3 ≠ 0 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
                have n1 : M 4 3 ≠ 1 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
                have n3 : M 4 3 ≠ 3 := fun e => vc 0 4 3 (by decide) ((hr0 3).trans e.symm)
                have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
                rcases fin5_cases (M 4 3) with h | h | h | h | h
                · exact absurd h (n0)
                · exact absurd h (n1)
                · exact h
                · exact absurd h (n3)
                · exact absurd h (n4)
              have h44 : M 4 4 = 3 := by
                have n0 : M 4 4 ≠ 0 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
                have n1 : M 4 4 ≠ 1 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
                have n2 : M 4 4 ≠ 2 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
                have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
                rcases fin5_cases (M 4 4) with h | h | h | h | h
                · exact absurd h (n0)
                · exact absurd h (n1)
                · exact absurd h (n2)
                · exact h
                · exact absurd h (n4)
              refine ⟨![0, 1, 2, 3, 4], by decide, ?_⟩
              intro i j hij
              have hv (k : Fin 5) : M k (![0, 1, 2, 3, 4] k) = ![0, 2, 4, 1, 3] k := by
                fin_cases k <;> simp [(hr0 0), e11, h22, h33, h44]
              dsimp only at hij; rw [hv i, hv j] at hij
              exact (by decide : Function.Injective (![0, 2, 4, 1, 3] : Fin 5 → Fin 5)) hij
            ·
              exfalso
              have n0 : M 3 4 ≠ 0 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
              have n1 : M 3 4 ≠ 1 := fun e => vc 2 3 4 (by decide) (h24.trans e.symm)
              have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
              have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 4) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact absurd h (n2)
              · exact absurd h (n3)
              · exact absurd h (n4)
          ·
            have h33 : M 3 3 = 2 := by
              have n0 : M 3 3 ≠ 0 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
              have n1 : M 3 3 ≠ 1 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
              have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
              have n4 : M 3 3 ≠ 4 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
              rcases fin5_cases (M 3 3) with h | h | h | h | h
              · exact absurd h (n0)
              · exact absurd h (n1)
              · exact h
              · exact absurd h (n3)
              · exact absurd h (n4)
            exfalso
            have n0 : M 3 4 ≠ 0 := fun e => vc 1 3 4 (by decide) (e14.trans e.symm)
            have n1 : M 3 4 ≠ 1 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
            have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
            have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
            have n4 : M 3 4 ≠ 4 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
            rcases fin5_cases (M 3 4) with h | h | h | h | h
            · exact absurd h (n0)
            · exact absurd h (n1)
            · exact absurd h (n2)
            · exact absurd h (n3)
            · exact absurd h (n4)
      ·
        exfalso
        have n0 : M 2 4 ≠ 0 := fun e => vc 1 2 4 (by decide) (e14.trans e.symm)
        have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
        have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 4 ≠ 3 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
        have n4 : M 2 4 ≠ 4 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
        rcases fin5_cases (M 2 4) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
  ·
    have h22_c : M 2 2 = 0 ∨ M 2 2 = 1 := by
      have n2 : M 2 2 ≠ 2 := fun e => vr 2 0 2 (by decide) ((hc0 2).trans e.symm)
      have n3 : M 2 2 ≠ 3 := fun e => vc 1 2 2 (by decide) (e12.trans e.symm)
      have n4 : M 2 2 ≠ 4 := fun e => vr 2 1 2 (by decide) (h21.trans e.symm)
      rcases fin5_cases (M 2 2) with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (h)
      · exact absurd h (n2)
      · exact absurd h (n3)
      · exact absurd h (n4)
    rcases h22_c with h22 | h22
    ·
      have h23 : M 2 3 = 1 := by
        have n0 : M 2 3 ≠ 0 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h24 : M 2 4 = 3 := by
        have n0 : M 2 4 ≠ 0 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
        have n1 : M 2 4 ≠ 1 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
        have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
        have n4 : M 2 4 ≠ 4 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 4) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact h
        · exact absurd h (n4)
      have h31 : M 3 1 = 0 := by
        have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
        have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
        have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
        have n4 : M 3 1 ≠ 4 := fun e => vc 2 3 1 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 3 1) with h | h | h | h | h
        · exact h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h32_c : M 3 2 = 1 ∨ M 3 2 = 4 := by
        have n0 : M 3 2 ≠ 0 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
        have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
        have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
        rcases fin5_cases (M 3 2) with h | h | h | h | h
        · exact absurd h (n0)
        · exact Or.inl h
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact Or.inr (h)
      rcases h32_c with h32 | h32
      ·
        exfalso
        have n0 : M 4 2 ≠ 0 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
        have n1 : M 4 2 ≠ 1 := fun e => vc 3 4 2 (by decide) (h32.trans e.symm)
        have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
        have n3 : M 4 2 ≠ 3 := fun e => vc 1 4 2 (by decide) (e12.trans e.symm)
        have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
        rcases fin5_cases (M 4 2) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      ·
        have h33 : M 3 3 = 2 := by
          have n0 : M 3 3 ≠ 0 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
          have n1 : M 3 3 ≠ 1 := fun e => vc 2 3 3 (by decide) (h23.trans e.symm)
          have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 3 ≠ 4 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 3) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h34 : M 3 4 = 1 := by
          have n0 : M 3 4 ≠ 0 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
          have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
          have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h41 : M 4 1 = 3 := by
          have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact h
          · exact absurd h (n4)
        have h42 : M 4 2 = 1 := by
          have n0 : M 4 2 ≠ 0 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h43 : M 4 3 = 0 := by
          have n1 : M 4 3 ≠ 1 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
          have n2 : M 4 3 ≠ 2 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
          have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
          have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 3) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h44 : M 4 4 = 2 := by
          have n0 : M 4 4 ≠ 0 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
          have n1 : M 4 4 ≠ 1 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
          have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
          have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        refine ⟨![1, 3, 2, 0, 4], by decide, ?_⟩
        intro i j hij
        have hv (k : Fin 5) : M k (![1, 3, 2, 0, 4] k) = ![1, 4, 0, 3, 2] k := by
          fin_cases k <;> simp [(hr0 1), e13, h22, (hc0 3), h44]
        dsimp only at hij; rw [hv i, hv j] at hij
        exact (by decide : Function.Injective (![1, 4, 0, 3, 2] : Fin 5 → Fin 5)) hij
    ·
      have h23 : M 2 3 = 0 := by
        have n1 : M 2 3 ≠ 1 := fun e => vr 2 2 3 (by decide) (h22.trans e.symm)
        have n2 : M 2 3 ≠ 2 := fun e => vr 2 0 3 (by decide) ((hc0 2).trans e.symm)
        have n3 : M 2 3 ≠ 3 := fun e => vc 0 2 3 (by decide) ((hr0 3).trans e.symm)
        have n4 : M 2 3 ≠ 4 := fun e => vr 2 1 3 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 3) with h | h | h | h | h
        · exact h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h24 : M 2 4 = 3 := by
        have n0 : M 2 4 ≠ 0 := fun e => vr 2 3 4 (by decide) (h23.trans e.symm)
        have n1 : M 2 4 ≠ 1 := fun e => vr 2 2 4 (by decide) (h22.trans e.symm)
        have n2 : M 2 4 ≠ 2 := fun e => vr 2 0 4 (by decide) ((hc0 2).trans e.symm)
        have n4 : M 2 4 ≠ 4 := fun e => vr 2 1 4 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 2 4) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact h
        · exact absurd h (n4)
      have h31 : M 3 1 = 0 := by
        have n1 : M 3 1 ≠ 1 := fun e => vc 0 3 1 (by decide) ((hr0 1).trans e.symm)
        have n2 : M 3 1 ≠ 2 := fun e => vc 1 3 1 (by decide) (e11.trans e.symm)
        have n3 : M 3 1 ≠ 3 := fun e => vr 3 0 1 (by decide) ((hc0 3).trans e.symm)
        have n4 : M 3 1 ≠ 4 := fun e => vc 2 3 1 (by decide) (h21.trans e.symm)
        rcases fin5_cases (M 3 1) with h | h | h | h | h
        · exact h
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact absurd h (n4)
      have h32 : M 3 2 = 4 := by
        have n0 : M 3 2 ≠ 0 := fun e => vr 3 1 2 (by decide) (h31.trans e.symm)
        have n1 : M 3 2 ≠ 1 := fun e => vc 2 3 2 (by decide) (h22.trans e.symm)
        have n2 : M 3 2 ≠ 2 := fun e => vc 0 3 2 (by decide) ((hr0 2).trans e.symm)
        have n3 : M 3 2 ≠ 3 := fun e => vr 3 0 2 (by decide) ((hc0 3).trans e.symm)
        rcases fin5_cases (M 3 2) with h | h | h | h | h
        · exact absurd h (n0)
        · exact absurd h (n1)
        · exact absurd h (n2)
        · exact absurd h (n3)
        · exact h
      have h33_c : M 3 3 = 1 ∨ M 3 3 = 2 := by
        have n0 : M 3 3 ≠ 0 := fun e => vr 3 1 3 (by decide) (h31.trans e.symm)
        have n3 : M 3 3 ≠ 3 := fun e => vr 3 0 3 (by decide) ((hc0 3).trans e.symm)
        have n4 : M 3 3 ≠ 4 := fun e => vr 3 2 3 (by decide) (h32.trans e.symm)
        rcases fin5_cases (M 3 3) with h | h | h | h | h
        · exact absurd h (n0)
        · exact Or.inl h
        · exact Or.inr (h)
        · exact absurd h (n3)
        · exact absurd h (n4)
      rcases h33_c with h33 | h33
      ·
        have h34 : M 3 4 = 2 := by
          have n0 : M 3 4 ≠ 0 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
          have n1 : M 3 4 ≠ 1 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
          have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h41 : M 4 1 = 3 := by
          have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact h
          · exact absurd h (n4)
        have h42 : M 4 2 = 0 := by
          have n1 : M 4 2 ≠ 1 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h43 : M 4 3 = 2 := by
          have n0 : M 4 3 ≠ 0 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
          have n1 : M 4 3 ≠ 1 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
          have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
          have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 3) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h44 : M 4 4 = 1 := by
          have n0 : M 4 4 ≠ 0 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
          have n2 : M 4 4 ≠ 2 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
          have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
          have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        refine ⟨![0, 3, 2, 4, 1], by decide, ?_⟩
        intro i j hij
        have hv (k : Fin 5) : M k (![0, 3, 2, 4, 1] k) = ![0, 4, 1, 2, 3] k := by
          fin_cases k <;> simp [(hr0 0), e13, h22, h34, h41]
        dsimp only at hij; rw [hv i, hv j] at hij
        exact (by decide : Function.Injective (![0, 4, 1, 2, 3] : Fin 5 → Fin 5)) hij
      ·
        have h34 : M 3 4 = 1 := by
          have n0 : M 3 4 ≠ 0 := fun e => vr 3 1 4 (by decide) (h31.trans e.symm)
          have n2 : M 3 4 ≠ 2 := fun e => vr 3 3 4 (by decide) (h33.trans e.symm)
          have n3 : M 3 4 ≠ 3 := fun e => vr 3 0 4 (by decide) ((hc0 3).trans e.symm)
          have n4 : M 3 4 ≠ 4 := fun e => vr 3 2 4 (by decide) (h32.trans e.symm)
          rcases fin5_cases (M 3 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h41 : M 4 1 = 3 := by
          have n0 : M 4 1 ≠ 0 := fun e => vc 3 4 1 (by decide) (h31.trans e.symm)
          have n1 : M 4 1 ≠ 1 := fun e => vc 0 4 1 (by decide) ((hr0 1).trans e.symm)
          have n2 : M 4 1 ≠ 2 := fun e => vc 1 4 1 (by decide) (e11.trans e.symm)
          have n4 : M 4 1 ≠ 4 := fun e => vr 4 0 1 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 1) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact h
          · exact absurd h (n4)
        have h42 : M 4 2 = 0 := by
          have n1 : M 4 2 ≠ 1 := fun e => vc 2 4 2 (by decide) (h22.trans e.symm)
          have n2 : M 4 2 ≠ 2 := fun e => vc 0 4 2 (by decide) ((hr0 2).trans e.symm)
          have n3 : M 4 2 ≠ 3 := fun e => vr 4 1 2 (by decide) (h41.trans e.symm)
          have n4 : M 4 2 ≠ 4 := fun e => vr 4 0 2 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 2) with h | h | h | h | h
          · exact h
          · exact absurd h (n1)
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h43 : M 4 3 = 1 := by
          have n0 : M 4 3 ≠ 0 := fun e => vr 4 2 3 (by decide) (h42.trans e.symm)
          have n2 : M 4 3 ≠ 2 := fun e => vc 3 4 3 (by decide) (h33.trans e.symm)
          have n3 : M 4 3 ≠ 3 := fun e => vr 4 1 3 (by decide) (h41.trans e.symm)
          have n4 : M 4 3 ≠ 4 := fun e => vr 4 0 3 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 3) with h | h | h | h | h
          · exact absurd h (n0)
          · exact h
          · exact absurd h (n2)
          · exact absurd h (n3)
          · exact absurd h (n4)
        have h44 : M 4 4 = 2 := by
          have n0 : M 4 4 ≠ 0 := fun e => vr 4 2 4 (by decide) (h42.trans e.symm)
          have n1 : M 4 4 ≠ 1 := fun e => vr 4 3 4 (by decide) (h43.trans e.symm)
          have n3 : M 4 4 ≠ 3 := fun e => vr 4 1 4 (by decide) (h41.trans e.symm)
          have n4 : M 4 4 ≠ 4 := fun e => vr 4 0 4 (by decide) ((hc0 4).trans e.symm)
          rcases fin5_cases (M 4 4) with h | h | h | h | h
          · exact absurd h (n0)
          · exact absurd h (n1)
          · exact h
          · exact absurd h (n3)
          · exact absurd h (n4)
        refine ⟨![0, 1, 4, 2, 3], by decide, ?_⟩
        intro i j hij
        have hv (k : Fin 5) : M k (![0, 1, 4, 2, 3] k) = ![0, 2, 3, 4, 1] k := by
          fin_cases k <;> simp [(hr0 0), e11, h24, h32, h43]
        dsimp only at hij; rw [hv i, hv j] at hij
        exact (by decide : Function.Injective (![0, 2, 3, 4, 1] : Fin 5 → Fin 5)) hij

private theorem order5_transversal (L : LatinSquare 5) : ∃ σ, IsTransversal L σ := by
  obtain ⟨r, c, s, hr0, hc0⟩ := exists_reduced (by decide : 0 < 5) L
  apply hasTransversal_of_isotope L r c s
  set L1 := isotope L r c s
  obtain ⟨π, hr1, hc1, hrow1⟩ := order5_canon_row1 L1 hr0 hc0
  apply hasTransversal_of_isotope L1 π π π.symm
  set L2 := isotope L1 π π π.symm
  rcases hrow1 with ⟨a, b, c', d⟩ | ⟨a, b, c', d⟩ | ⟨a, b, c', d⟩
  · exact order5_case_a L2.mat L2.row_injective L2.col_injective hr1 hc1 a b c' d
  · exact order5_case_b L2.mat L2.row_injective L2.col_injective hr1 hc1 a b c' d
  · exact order5_case_c L2.mat L2.row_injective L2.col_injective hr1 hc1 a b c' d

/-- Non-cyclic Latin squares of order 7 have a transversal. -/
def H1 : Prop :=
  ∀ (L : LatinSquare 7),
    (¬ ∃ r c s : Fin 7 ≃ Fin 7, ∀ i j, s (L.mat i j) = r i + c j) →
    ∃ σ, IsTransversal L σ

/-- Non-cyclic Latin squares of order 9 have a transversal. -/
def H2 : Prop :=
  ∀ (L : LatinSquare 9),
    (¬ ∃ r c s : Fin 9 ≃ Fin 9, ∀ i j, s (L.mat i j) = r i + c j) →
    ∃ σ, IsTransversal L σ

theorem main : H1 → H2 → OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2.H2 := by
  intro h7 h9 n hle hn L hncyc
  have hcases : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 := by
    obtain ⟨k, hk⟩ := hn; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact order1_transversal L
  · exact order3_transversal L
  · exact order5_transversal L
  · exact h7 L hncyc
  · exact h9 L hncyc

end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2_H2_R1
