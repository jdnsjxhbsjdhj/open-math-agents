import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3
-- Credit: @qwe75983

/-!
Lift scalars through a ring homomorphism. Taking the preimage of its range supplies
lifts of arbitrary coefficients. Only the generators of the ideal need lifts in J.
-/
private theorem liftAlongRange {B S A : Type} [CommRing B] [CommRing S] [Ring A]
    (ρ : B →+* A) (φ : S →+* A) (J : Ideal B) (X Y : Set S)
    (hgen : Subring.closure X = ⊤)
    (hx : ∀ a ∈ X, ∃ b, ρ b = φ a) (hy : ∀ a ∈ Y, ∃ b ∈ J, ρ b = φ a)
    (a : S) : ∃ b, ρ b = φ a ∧ (a ∈ Ideal.span Y → b ∈ J) := by
  have all : ∀ r : S, ∃ b, ρ b = φ r := by
    have h : Subring.closure X ≤ ρ.range.comap φ := Subring.closure_le.mpr hx
    rw [hgen] at h
    exact fun r => h (Subring.mem_top r)
  by_cases ha : a ∈ Ideal.span Y
  · have strong : ∃ b ∈ J, ρ b = φ a := by
      change a ∈ Submodule.span S Y at ha
      induction ha using Submodule.span_induction with
      | mem x h => exact hy x h
      | zero => exact ⟨0, J.zero_mem, by rw [map_zero, map_zero]⟩
      | add x y _ _ ix iy =>
        obtain ⟨u, hu, eu⟩ := ix
        obtain ⟨v, hv, ev⟩ := iy
        exact ⟨u + v, J.add_mem hu hv, by rw [map_add, eu, ev, map_add]⟩
      | smul r x _ ix =>
        obtain ⟨u, eu⟩ := all r
        obtain ⟨v, hv, ev⟩ := ix
        exact ⟨u * v, J.mul_mem_left u hv, by rw [smul_eq_mul, map_mul, eu, ev, map_mul]⟩
    obtain ⟨b, hb, e⟩ := strong
    exact ⟨b, e, fun _ => hb⟩
  · obtain ⟨b, e⟩ := all a
    exact ⟨b, e, fun h => (ha h).elim⟩

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro B S M _ _ _ _ J X Y ρ hgen hx hy
  simpa only [Algebra.algebraMap_eq_smul_one] using
    liftAlongRange ρ (algebraMap S (Module.End S M)) J X Y hgen
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hx)
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hy)
