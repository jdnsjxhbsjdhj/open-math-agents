import OMAStatements.S_mo_139013

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_139013

variable {T : Type} [TopologicalSpace T]

theorem union_step (F : AbSheaf T) (U V : Opens T) (n : ℕ)
    (h0 : Subsingleton (F.H' n (U ⊓ V))) (h1 : Subsingleton (F.H' (n + 1) U))
    (h2 : Subsingleton (F.H' (n + 1) V)) : Subsingleton (F.H' (n + 1) (U ⊔ V)) := by
  let S := Opens.mayerVietorisSquare U V
  have ex := (S.sequence_exact F n (n + 1) rfl).exact 2
  have z1 : Limits.IsZero (F.H' n S.X₁) := AddCommGrpCat.isZero_iff_subsingleton.2 h0
  have z2 : Limits.IsZero (F.H' (n + 1) S.X₂ ⊞ F.H' (n + 1) S.X₃) := by
    rw [Limits.biprod_isZero_iff]
    exact ⟨AddCommGrpCat.isZero_iff_subsingleton.2 h1, AddCommGrpCat.isZero_iff_subsingleton.2 h2⟩
  have z := ex.isZero_X₂ (z1.eq_zero_of_src _) (z2.eq_zero_of_tgt _)
  exact AddCommGrpCat.isZero_iff_subsingleton.1 z

theorem union_vanish (A : Set (Opens T)) (F : AbSheaf T) (d : ℕ)
    (hA : ∀ U ∈ A, ∀ V ∈ A, U ⊓ V ∈ A) (hF : ∀ U ∈ A, VanishAbove F U d) :
    ∀ (a : ℕ) (V : Fin (a + 1) → Opens T), (∀ i, V i ∈ A) → VanishAbove F (⨆ i, V i) (d + a) := by
  intro a
  induction a with
  | zero =>
    intro V hV
    have : ⨆ i, V i = V 0 := by
      apply le_antisymm
      · exact iSup_le fun i => (congrArg V (Fin.fin_one_eq_zero i)).le
      · exact le_iSup V 0
    rw [this]
    exact hF _ (hV 0)
  | succ a ih =>
    intro V hV n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e : ⨆ i, V i = (⨆ i : Fin (a + 1), V i.castSucc) ⊔ V (Fin.last _) := by
      apply le_antisymm
      · refine iSup_le fun i => ?_
        refine Fin.lastCases ?_ (fun i => ?_) i
        · exact le_sup_right
        · exact le_sup_of_le_left (le_iSup (fun i : Fin (a + 1) => V i.castSucc) i)
      · exact sup_le (iSup_le fun i => le_iSup V _) (le_iSup V _)
    rw [e]
    refine union_step F _ _ n ?_ ?_ ?_
    · rw [iSup_inf_eq]
      exact ih (fun i => V i.castSucc ⊓ V (Fin.last _)) (fun i => hA _ (hV _) _ (hV _)) n (by omega)
    · exact ih (fun i => V i.castSucc) (fun i => hV _) _ (by omega)
    · exact hF _ (hV _) _ (by omega)

end OMA.S_mo_139013

open OMA.S_mo_139013 in
theorem OMA.solution : type_of% @OMA.S_mo_139013.main := by
  refine ⟨fun T _ A F d => union_vanish A F d, ?_, ?_⟩
  · intro T _ A L Omega d hA hL hO a V hV
    have b1 : ∀ n ∈ degrees L (⨆ i, V i), n ≤ d + a := by
      intro n hn
      by_contra h
      have h1 := union_vanish A L d hA hL a V hV n (by omega)
      exact not_subsingleton_iff_nontrivial.2 hn h1
    have b2 : ∀ c ∈ hodgeDegrees Omega (⨆ i, V i), c ≤ a := by
      intro c hc
      by_contra h
      have h1 := union_vanish A (Omega c) 0 hA (fun U hU => hO U hU c) a V hV c (by omega)
      exact not_subsingleton_iff_nontrivial.2 hc h1
    refine ⟨b1, b2, fun h1 h2 v t hv ht => ?_⟩
    have e1 := hv.2 h1
    have e2 := b1 v hv.1
    have e3 := ht.2 h2
    have e4 := b2 t ht.1
    omega
  · intro g n s
    cases s <;> simp only [vcd, topDegree] <;> ring
