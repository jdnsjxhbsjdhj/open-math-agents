import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4
-- Credit: @drdedge

/-!
# The coordinate reduction intertwines the Frobenius lift with Frobenius

The lift σ preserves the integral closure, and modulo Q it acts as the p-th
power. So it maps residues to their p-th powers, and it preserves the inertia
condition and nonsingular reduction. Frobenius of the residue field is the p-th power.
-/

open scoped Classical
open IsDedekindDomain NumberField Rat.HeightOneSpectrum WeierstrassCurve

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro v inst Q σ ψ hψ hfrob W D hW k cres c1 c2 c3 c4 c6 res X Y U red hch P
  obtain ⟨mem, chr⟩ := hch
  let p := (primesEquiv v).val
  let fact : Fact p.Prime := ⟨(primesEquiv v).property⟩
  have hp0 : p ≠ 0 := (primesEquiv v).property.ne_zero
  let K := AlgebraicClosure k
  have hQ (b : integralClosure ℤ (AlgebraicClosure ℚ)) : b ∈ Q ↔ ψ b = 0 := by
    rw [← hψ, RingHom.mem_ker]
  let sB (b : integralClosure ℤ (AlgebraicClosure ℚ)) : integralClosure ℤ (AlgebraicClosure ℚ) :=
    ⟨σ b.val, IsIntegral.map σ.toRingEquiv.toRingHom.toIntAlgHom b.property⟩
  let tB (b : integralClosure ℤ (AlgebraicClosure ℚ)) : integralClosure ℤ (AlgebraicClosure ℚ) :=
    ⟨σ.symm b.val, IsIntegral.map σ.symm.toRingEquiv.toRingHom.toIntAlgHom b.property⟩
  have hs (b : integralClosure ℤ (AlgebraicClosure ℚ)) : ψ (sB b) = ψ b ^ p := hfrob b (sB b) rfl
  have hts (b : integralClosure ℤ (AlgebraicClosure ℚ)) : sB (tB b) = b :=
    Subtype.ext (σ.apply_symm_apply b.val)
  let e := IsLocalRing.ResidueField.mapAlgEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv
  let e' := e.toRingEquiv.trans (PadicInt.residueField (p := p))
  have hcard : Fintype.card k = p := by
    rw [Fintype.card_congr e'.toEquiv, ZMod.card]
  have frob (z : K) : FiniteField.frobeniusAlgHom k K z = z ^ p := by
    rw [FiniteField.frobeniusAlgHom_apply, hcard]
  have resF (x : AlgebraicClosure ℚ) (u : K) (h : res x u) : res (σ x) (u ^ p) := by
    obtain ⟨a, b, hb, e1, f1⟩ := h
    refine ⟨sB a, sB b, ?_, ?_, ?_⟩
    · rw [hQ, hs]
      exact pow_ne_zero _ (fun h0 => hb ((hQ b).mpr h0))
    · change σ b.val * σ x = σ a.val
      rw [← map_mul, e1]
    · rw [hs, hs, f1, mul_pow]
  have resB (x : AlgebraicClosure ℚ) (u' : K) (h : res (σ x) u') :
      ∃ u, res x u ∧ u' = u ^ p := by
    obtain ⟨a, b, hb, e1, f1⟩ := h
    have hb0 : ψ (tB b) ≠ 0 := fun h0 => hb ((hQ b).mpr (by
      rw [← hts b, hs, h0, zero_pow hp0]))
    refine ⟨ψ (tB a) / ψ (tB b), ⟨tB a, tB b, fun h => hb0 ((hQ _).mp h), ?_, ?_⟩, ?_⟩
    · change σ.symm b.val * x = σ.symm a.val
      rw [← e1, map_mul, σ.symm_apply_apply]
    · field_simp
    · have h2 := f1
      rw [← hts a, ← hts b, hs, hs] at h2
      rw [div_pow, eq_div_iff (pow_ne_zero _ hb0), h2]
      ring
  -- σ preserves the identity component
  have memσ : Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val ∈ U := by
    obtain ⟨hfix, hns⟩ := (mem P.val).mp P.property
    rw [mem]
    refine ⟨fun τ hτ => ?_, fun x' y' h' u' w' hP' hu' hw' => ?_⟩
    · let τ' : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ.trans (τ.trans σ.symm)
      have hτ' : ∀ x y : integralClosure ℤ (AlgebraicClosure ℚ), τ' x.val = y.val → y - x ∈ Q := by
        intro x y hxy
        have h1 : τ (sB x).val = (sB y).val := by
          change τ (σ x.val) = σ y.val
          rw [← hxy]
          change τ (σ x.val) = σ (σ.symm (τ (σ x.val)))
          rw [σ.apply_symm_apply]
        have h2 := (hQ _).mp (hτ (sB x) (sB y) h1)
        have h3 : sB y - sB x = sB (y - x) := Subtype.ext (by
          change σ y.val - σ x.val = σ (y.val - x.val)
          rw [map_sub])
        rw [h3, hs] at h2
        exact (hQ _).mpr (pow_eq_zero_iff hp0 |>.mp h2)
      have comm : τ.toAlgHom.comp σ.toAlgHom = σ.toAlgHom.comp τ'.toAlgHom := by
        ext z
        change τ (σ z) = σ (σ.symm (τ (σ z)))
        rw [σ.apply_symm_apply]
      rw [Affine.Point.map_map, comm, ← Affine.Point.map_map, hfix τ' hτ']
    · cases hq : P.val with
      | zero =>
        rw [hq] at hP'
        exact absurd hP'.symm (Affine.Point.some_ne_zero _)
      | some x y h =>
        rw [hq] at hP'
        have hx : x' = σ x ∧ y' = σ y := by
          rw [Affine.Point.map_some, Affine.Point.some.injEq] at hP'
          exact ⟨hP'.1.symm, hP'.2.symm⟩
        obtain ⟨u, hu, rfl⟩ := resB x u' (hx.1 ▸ hu')
        obtain ⟨w, hw, rfl⟩ := resB y w' (hx.2 ▸ hw')
        have hn := hns x y h u w hq hu hw
        rw [← frob, ← frob]
        exact (D.toAffine.baseChange_nonsingular (FiniteField.frobeniusAlgHom k K).injective u w).mpr hn
  refine ⟨⟨_, memσ⟩, rfl, ?_⟩
  have cs : P.val = 0 ∨ ∃ x y h, P.val = Affine.Point.some x y h := by
    cases P.val with
    | zero => exact Or.inl rfl
    | some x y h => exact Or.inr ⟨x, y, h, rfl⟩
  rcases cs with hq | ⟨x, y, h, hq⟩
  · have hP : P = 0 := Subtype.ext hq
    have hP' : (⟨_, memσ⟩ : U) = 0 := Subtype.ext (by
      change Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = 0
      rw [hq]; rfl)
    rw [hP', map_zero, hP, map_zero]
    rfl
  · have hv : (⟨_, memσ⟩ : U).val = Affine.Point.some (σ x) (σ y)
        ((W.toAffine.baseChange_nonsingular σ.toAlgHom.injective x y).mpr h) := by
      change Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val = _
      rw [hq]; rfl
    by_cases integ : ∃ u w, res x u ∧ res y w
    · obtain ⟨u, w, hu, hw⟩ := integ
      obtain ⟨hn, hr⟩ := (chr P x y h hq).1 u w hu hw
      obtain ⟨hn', hr'⟩ := (chr _ _ _ _ hv).1 (u ^ p) (w ^ p) (resF x u hu) (resF y w hw)
      rw [hr', hr, Affine.Point.map_some, Affine.Point.some.injEq, frob, frob]
      exact ⟨rfl, rfl⟩
    · have h0 : red P = 0 := (chr P x y h hq).2 (fun u w huw => integ ⟨u, w, huw⟩)
      have h0' : red ⟨_, memσ⟩ = 0 := (chr _ _ _ _ hv).2 (fun u' w' ⟨hu', hw'⟩ => by
        obtain ⟨u, hu, _⟩ := resB x u' hu'
        obtain ⟨w, hw, _⟩ := resB y w' hw'
        exact integ ⟨u, w, hu, hw⟩)
      rw [h0, h0']
      rfl
