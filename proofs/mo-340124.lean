import OMAStatements.S_mo_340124

section

open OMA.S_mo_340124

private lemma inj {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hσ : IsDirHamCycle m σ) :
    Function.Injective fun k : Fin (m + 1) => (σ ^ k.val) 0 :=
  Finite.injective_iff_surjective.2 hσ

private lemma per {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} (hσ : IsDirHamCycle m σ) :
    (σ ^ (m + 1)) 0 = 0 := by
  obtain ⟨⟨_ | j, hj⟩, h⟩ := hσ ((σ ^ (m + 1)) 0)
  · exact h.symm
  · have := @inj _ _ hσ ⟨j, by omega⟩ ⟨m, by omega⟩ (by simpa [pow_succ'] using h)
    simp at this
    omega

theorem OMA.solution : type_of% @OMA.S_mo_340124.main := by
  intro m
  have key (g : Equiv.Perm (Fin (m + 1))) (hg : g ∈ permsOfFinset {0}ᶜ) (k : Fin (m + 1)) :
      ((g * Equiv.addRight (1 : Fin (m + 1)) * g⁻¹) ^ k.val) 0 = g k := by
    induction k using Fin.induction <;> simp_all [pow_succ', mem_perms_of_finset_iff, not_imp_not]
  refine ⟨(Nat.card_eq_of_bijective (fun g : permsOfFinset ({0}ᶜ : Finset (Fin (m + 1))) =>
    (⟨g.1 * Equiv.addRight 1 * g.1⁻¹, fun x => ⟨g.1⁻¹ x, (key _ g.2 _).trans (g.1.apply_symm_apply x)⟩⟩ :
      {σ // IsDirHamCycle m σ}))
    ⟨fun g₁ g₂ h => Subtype.ext (Equiv.ext fun k => by rw [← key _ g₁.2, ← key _ g₂.2, Subtype.mk.inj h]),
      fun ⟨σ, hσ⟩ => ⟨⟨.ofBijective _ (inj hσ).bijective_of_finite, by simp [mem_perms_of_finset_iff, not_imp_not]⟩,
        Subtype.ext (mul_inv_eq_iff_eq_mul.2 (Equiv.ext fun k => by
          cases k using Fin.lastCases <;> simp [pow_succ']; simpa [pow_succ'] using (per hσ).symm))⟩⟩).symm.trans
    (by simp [card_perms_of_finset, Finset.card_compl]), fun hm σ hσ => ⟨fun x => ?_, fun h => ?_⟩⟩
  · obtain ⟨k, hk⟩ := hσ (σ⁻¹ x)
    refine ⟨⟨m - k, by omega⟩, ?_⟩
    rw [← per hσ, ← pow_sub_mul_pow σ (show k.1 + 1 ≤ m + 1 by omega)]
    simp [pow_succ', hk]
  · have := @inj _ _ hσ ⟨2, by omega⟩ 0 (by simp [sq, mul_eq_one_iff_eq_inv.2 h.symm])
    simp [Fin.ext_iff] at this

end
