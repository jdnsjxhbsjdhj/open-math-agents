import OMAStatements.S_mo_310387

open OMA.S_mo_310387
open Matrix

theorem gen {G H : Type} [AddCommGroup G] [AddCommGroup H] (S : AddSubgroup G) (f : G →+ H)
    (hs : Function.Surjective f) (hk : ∀ v, f v = 0 ↔ v ∈ S) : Nonempty (G ⧸ S ≃+ H) := by
  have e : f.ker = S := by ext v; exact hk v
  subst e
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hs⟩

theorem OMA.solution : type_of% @OMA.S_mo_310387.main := by
  refine ⟨?_, ?_, ?_, ⟨fun e => ?_⟩, ?_, ?_⟩
  · intro n k A Y
    let f : (Fin n ⊕ Fin k → ℤ) →+ Cok Aᵀ × Cok A :=
      AddMonoidHom.mk' (fun v => (QuotientAddGroup.mk (v ∘ Sum.inl),
          QuotientAddGroup.mk (v ∘ Sum.inr - Yᵀ *ᵥ (v ∘ Sum.inl)))) (by
        intro a b
        refine Prod.ext rfl ?_
        show QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add]
        congr 1
        have h1 : (a + b) ∘ Sum.inl = a ∘ Sum.inl + b ∘ (Sum.inl : Fin n → Fin n ⊕ Fin k) := rfl
        have h2 : (a + b) ∘ Sum.inr = a ∘ Sum.inr + b ∘ (Sum.inr : Fin k → Fin n ⊕ Fin k) := rfl
        rw [h1, h2, mulVec_add]; abel)
    refine gen _ f ?_ ?_
    · rintro ⟨a, b⟩
      induction a using QuotientAddGroup.induction_on with
      | H a =>
        induction b using QuotientAddGroup.induction_on with
        | H b =>
          refine ⟨Sum.elim a (b + Yᵀ *ᵥ a), ?_⟩
          simp [f]
    · intro v
      simp only [f, AddMonoidHom.mk'_apply, Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff,
        Submodule.mem_toAddSubgroup, LinearMap.mem_range, mulVecLin_apply]
      constructor
      · rintro ⟨⟨x, hx⟩, z, hz⟩
        refine ⟨Sum.elim (z - Y *ᵥ x) x, ?_⟩
        rw [fromBlocks_mulVec]
        have e : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (Sum.elim_comp_inl_inr v).symm
        conv_rhs => rw [e]
        congr 1
        · simp [hx]
        · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
          have hz' : v ∘ Sum.inr = A *ᵥ z + Yᵀ *ᵥ (v ∘ Sum.inl) := by rw [hz]; abel
          rw [hz', ← hx, mulVec_sub, add_mulVec, mulVec_mulVec, mulVec_mulVec]
          abel
      · rintro ⟨x, rfl⟩
        rw [fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add]
        refine ⟨⟨_, rfl⟩, x ∘ Sum.inl + Y *ᵥ (x ∘ Sum.inr), ?_⟩
        rw [mulVec_add, add_mulVec, mulVec_mulVec, mulVec_mulVec]
        abel
  · refine gen _ (AddMonoidHom.mk' (fun v : Fin 2 → ℤ => ((3 * v 0 + 2 * v 1 : ℤ) : ZMod 10))
      (fun a b => by simp; ring)) ?_ ?_
    · intro y
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨![t, -t], by simp; ring⟩
    · intro v
      rw [AddMonoidHom.mk'_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨s, hs⟩ : (2:ℤ) ∣ v 0 := by omega
        refine ⟨![m, m - s], ?_⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> omega
      · rintro ⟨x, rfl⟩
        refine ⟨x 0, ?_⟩
        simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  · refine gen _ (AddMonoidHom.mk' (fun v : Fin 2 → ℤ => ((v 0 + 6 * v 1 : ℤ) : ZMod 10))
      (fun a b => by simp; ring)) ?_ ?_
    · intro y
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨![t, 0], by simp⟩
    · intro v
      rw [AddMonoidHom.mk'_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨![3 * m - 2 * v 1, 2 * m - v 1], ?_⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> omega
      · rintro ⟨x, rfl⟩
        refine ⟨2 * x 1 - x 0 + 0 * x 0 + (x 0 - 0) * 0, ?_⟩
        simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  · have h : ∀ x : ZMod 2 × ZMod 2 × ZMod 5, x ≠ 0 → True := fun _ _ => trivial
    have := Fintype.card_congr e.toEquiv
    simp at this
  · refine gen _ (AddMonoidHom.mk' (fun v : Fin 1 ⊕ Fin 1 → ℤ =>
        (((v (Sum.inl 0) : ℤ) : ZMod 2), ((v (Sum.inr 0) : ℤ) : ZMod 2)))
      (fun a b => by simp)) ?_ ?_
    · rintro ⟨a, b⟩
      obtain ⟨s, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective b
      exact ⟨Sum.elim ![s] ![t], by simp⟩
    · intro v
      rw [AddMonoidHom.mk'_apply, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨⟨s, hs⟩, t, ht⟩
        refine ⟨Sum.elim ![t] ![s], ?_⟩
        ext i; rcases i with i | i <;> fin_cases i <;>
          simp [mulVec, dotProduct, Fintype.sum_sum_type] <;> omega
      · rintro ⟨x, rfl⟩
        refine ⟨⟨x (Sum.inr 0), ?_⟩, x (Sum.inl 0), ?_⟩ <;>
          simp [mulVec, dotProduct, Fintype.sum_sum_type]
  · refine gen _ (AddMonoidHom.mk' (fun v : Fin 1 ⊕ Fin 1 → ℤ =>
        ((v (Sum.inl 0) + 2 * v (Sum.inr 0) : ℤ) : ZMod 4))
      (fun a b => by simp; ring)) ?_ ?_
    · intro y
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective y
      exact ⟨Sum.elim ![t] ![0], by simp⟩
    · intro v
      rw [AddMonoidHom.mk'_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨m, hm⟩
        obtain ⟨s, hs⟩ : (2:ℤ) ∣ v (Sum.inl 0) := by omega
        refine ⟨Sum.elim ![v (Sum.inr 0) - m] ![s], ?_⟩
        ext i; rcases i with i | i <;> fin_cases i <;>
          simp [mulVec, dotProduct, Fintype.sum_sum_type] <;> omega
      · rintro ⟨x, rfl⟩
        refine ⟨x (Sum.inl 0) + x (Sum.inr 0), ?_⟩
        simp [mulVec, dotProduct, Fintype.sum_sum_type]; ring
