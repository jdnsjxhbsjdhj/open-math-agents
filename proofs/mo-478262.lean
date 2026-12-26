import OMAStatements.S_mo_478262
import Mathlib
-- ID: mo-478262
-- UTC: 2026-12-25T14:15:18Z
-- SHA: 1dbe3f9436330f4d4f116c63dbe09a52384cd792
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_478262.main := by
  classical
  have fac :
    (∀ (K : Type) [Field K] (n : ℕ)
      (G : Fin n → Type) (V : Fin n → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      (ρ : ∀ i, G i → V i →ₗ[K] V i)
      (φ : ∀ i, V i →ₗ[K] K),
      (∀ i, φ i ≠ 0) →
      (∀ i, ∀ ψ : V i →ₗ[K] K, (∀ g v, ψ (ρ i g v) = ψ v) → ∃ c : K, ψ = c • φ i) →
      (∀ Φ : MultilinearMap K V K,
        (∀ i (g : G i) (v : ∀ j, V j), Φ (Function.update v i (ρ i g (v i))) = Φ v) →
        ∃! c : K, ∀ v : ∀ i, V i, Φ v = c * ∏ i : Fin n, φ i (v i))) := by
    intro K _ n G V _ _ ρ φ hn hm Φ hi
    have unit : ∀ i, ∃ x, φ i x = 1 := by
      intro i
      obtain ⟨x, hx⟩ : ∃ x, φ i x ≠ 0 := by
        by_contra! h
        exact hn i (LinearMap.ext h)
      exact ⟨(φ i x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
    choose u hu using unit
    refine ⟨Φ u, ?_, ?_⟩
    · have step (s : Finset (Fin n)) (v : ∀ i, V i) (hv : ∀ j, j ∉ s → v j = u j) :
          Φ v = Φ u * ∏ j ∈ s, φ j (v j) := by
        induction s using Finset.induction_on generalizing v with
        | empty =>
          have e : v = u := funext fun j => hv j (by simp)
          simp [e]
        | @insert i s h ih =>
          obtain ⟨c, hc⟩ := hm i (Φ.toLinearMap v i) (by
            intro g x
            simpa [MultilinearMap.toLinearMap_apply] using hi i g (Function.update v i x))
          have a := LinearMap.congr_fun hc (v i)
          have b := LinearMap.congr_fun hc (u i)
          simp [MultilinearMap.toLinearMap_apply, hu] at a b
          have e := ih (Function.update v i (u i)) (by
            intro j hj
            by_cases t : j = i
            · subst j; simp
            · rw [Function.update_of_ne t, hv j (by simp [t, hj])])
          rw [b] at e
          rw [a, e, Finset.prod_insert h]
          rw [Finset.prod_congr (s₁ := s) (s₂ := s) (f := fun j => φ j (Function.update v i (u i) j))
            (g := fun j => φ j (v j)) rfl (fun j hj => by
              rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)])]
          ring
      exact fun v => step Finset.univ v (by simp)
    · intro c hc
      simpa [hu] using (hc u).symm
  refine ⟨fac, ?_⟩
  intro K _ n G V _ _ ρ φ hn hm I P hi hp hP
  obtain ⟨a, ha, _⟩ := fac K n G V ρ φ hn hm I hi
  obtain ⟨b, hb, _⟩ := fac K n G V ρ φ hn hm P hp
  obtain ⟨w, hw⟩ : ∃ w, P w ≠ 0 := by
    by_contra! h
    exact hP (MultilinearMap.ext h)
  have bn : b ≠ 0 := by
    intro e
    exact hw (by rw [hb, e, zero_mul])
  have eq (v) : I v = a / b * P v := by
    rw [ha, hb, ← mul_assoc, div_mul_cancel₀ _ bn]
  exact ⟨a / b, eq, fun c hc => mul_right_cancel₀ hw ((hc w).symm.trans (eq w))⟩
