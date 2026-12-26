import OMAStatements.S_mo_125194
import Mathlib

open OMA.S_mo_125194

theorem OMA.solution : type_of% @OMA.S_mo_125194.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ M _ _ m π ⟨horth, hsum⟩
    let e : M ≃ₗ[R] (∀ i : Fin m, LinearMap.range (π i)) :=
      { toFun := fun v i => ⟨π i v, ⟨v, rfl⟩⟩
        invFun := fun f => ∑ i : Fin m, (f i).1
        map_add' := fun u v => by funext i; apply Subtype.ext; exact map_add (π i) u v
        map_smul' := fun c v => by funext i; apply Subtype.ext; exact map_smul (π i) c v
        left_inv := fun v => by
          have := LinearMap.congr_fun hsum v
          simpa [LinearMap.sum_apply] using this
        right_inv := fun f => by
          funext j; apply Subtype.ext
          change π j (∑ i : Fin m, (f i).1) = (f j).1
          rw [map_sum, Finset.sum_eq_single j]
          · obtain ⟨u, hu⟩ := (f j).2
            rw [← hu]
            have hjj := LinearMap.congr_fun (horth j j) u
            simpa [Module.End.mul_apply] using hjj
          · intro i _ hij
            obtain ⟨u, hu⟩ := (f i).2
            rw [← hu]
            have hji := LinearMap.congr_fun (horth j i) u
            have hne : j ≠ i := hij.symm
            simpa [Module.End.mul_apply, hne] using hji
          · intro hnot; exact absurd (Finset.mem_univ j) hnot }
    refine ⟨⟨e⟩, ?_⟩
    rintro i f hcomm _ ⟨v, rfl⟩
    refine ⟨f v, ?_⟩
    have := LinearMap.congr_fun hcomm v
    simpa [Module.End.mul_apply] using this.symm
  · intro k _ M _ _ _ m π ⟨horth, hsum⟩
    let e : M ≃ₗ[k] (∀ i : Fin m, LinearMap.range (π i)) :=
      { toFun := fun v i => ⟨π i v, ⟨v, rfl⟩⟩
        invFun := fun f => ∑ i : Fin m, (f i).1
        map_add' := fun u v => by funext i; apply Subtype.ext; exact map_add (π i) u v
        map_smul' := fun c v => by funext i; apply Subtype.ext; exact map_smul (π i) c v
        left_inv := fun v => by
          have := LinearMap.congr_fun hsum v
          simpa [LinearMap.sum_apply] using this
        right_inv := fun f => by
          funext j; apply Subtype.ext
          change π j (∑ i : Fin m, (f i).1) = (f j).1
          rw [map_sum, Finset.sum_eq_single j]
          · obtain ⟨u, hu⟩ := (f j).2
            rw [← hu]
            have hjj := LinearMap.congr_fun (horth j j) u
            simpa [Module.End.mul_apply] using hjj
          · intro i _ hij
            obtain ⟨u, hu⟩ := (f i).2
            rw [← hu]
            have hji := LinearMap.congr_fun (horth j i) u
            have hne : j ≠ i := hij.symm
            simpa [Module.End.mul_apply, hne] using hji
          · intro hnot; exact absurd (Finset.mem_univ j) hnot }
    exact e.finrank_eq.trans (Module.finrank_pi_fintype k)
  · intro n
    have hck : IsCKSystem (pnProj n) := by
      refine ⟨?_, ?_⟩
      · intro i j
        apply LinearMap.ext; intro f; funext l
        by_cases hij : i = j
        · subst hij
          simp [Module.End.mul_apply, pnProj]
        · simp only [if_neg hij, Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply, pnProj]
          change (if l = i then (if i = j then f j else 0) else 0) = 0
          simp [hij]
      · apply LinearMap.ext; intro f; funext l
        simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.one_apply]
        rw [Finset.sum_eq_single l]
        · simp [pnProj]
        · intro i _ hil; simp [pnProj, hil.symm]
        · intro hnot; exact absurd (Finset.mem_univ l) hnot
    have hdim : ∀ i : Fin (n + 1), Module.finrank ℚ (LinearMap.range (pnProj n i)) = 1 := by
      intro i
      let e : LinearMap.range (pnProj n i) ≃ₗ[ℚ] ℚ :=
        { toFun := fun x => x.1 i
          invFun := fun c => ⟨pnProj n i (fun _ => c), ⟨fun _ => c, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun x => by
            apply Subtype.ext; funext j
            obtain ⟨f, hf⟩ := x.2
            simp only [← hf, pnProj, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
          right_inv := fun c => by simp [pnProj] }
      exact e.finrank_eq.trans (Module.finrank_self ℚ)
    exact ⟨hck, hdim, by simp [hdim]⟩
  · intro k _ P M _ _ _ _ ι ρ hcomp
    have hιρ_id : ∀ x : P, ρ (ι x) = x := fun x => LinearMap.congr_fun hcomp x
    have hidem : (ι.comp ρ) * (ι.comp ρ) = ι.comp ρ := by
      apply LinearMap.ext; intro v
      change ι (ρ (ι (ρ v))) = ι (ρ v)
      rw [hιρ_id]
    let eP : LinearMap.range (ι.comp ρ) ≃ₗ[k] P :=
      { toFun := fun x => ρ x.1
        invFun := fun p => ⟨ι p, ⟨ι p, by change ι (ρ (ι p)) = ι p; rw [hιρ_id]⟩⟩
        map_add' := fun _ _ => map_add ρ _ _
        map_smul' := fun c _ => map_smul ρ c _
        left_inv := fun x => by
          apply Subtype.ext
          obtain ⟨v, hv⟩ := x.2
          dsimp only
          rw [← hv]
          exact LinearMap.congr_fun hidem v
        right_inv := fun p => hιρ_id p }
    let eM : M ≃ₗ[k] (LinearMap.range (ι.comp ρ) × LinearMap.ker ρ) :=
      { toFun := fun v => (⟨ι (ρ v), ⟨v, rfl⟩⟩,
          ⟨v - ι (ρ v), by rw [LinearMap.mem_ker, map_sub, hιρ_id, sub_self]⟩)
        invFun := fun q => q.1.1 + q.2.1
        map_add' := fun u v => by ext <;> simp [map_add] <;> abel
        map_smul' := fun c v => by ext <;> simp [map_smul, smul_sub]
        left_inv := fun v => by simp
        right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
          rw [LinearMap.mem_ker] at hb
          obtain ⟨v, hv⟩ := ha
          have ha_fix : ι (ρ a) = a := by
            rw [← hv]; change ι (ρ (ι (ρ v))) = ι (ρ v); rw [hιρ_id]
          ext
          · simp [map_add, ha_fix, hb]
          · simp [map_add, ha_fix, hb] }
    exact ⟨hidem, ⟨eP⟩, ⟨eM⟩⟩
