import OMAStatements.S_mo_143501
import Mathlib

open OMA.S_mo_143501

theorem OMA.solution : type_of% @OMA.S_mo_143501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ M _ _ s t hs0 hs1 ht0 ht1
    obtain ⟨e, he⟩ := s.jordan_holder t (hs0.trans ht0.symm) (hs1.trans ht1.symm)
    have hlen : s.length = t.length := by
      have := Fintype.card_congr e
      simpa using this
    refine ⟨hlen, e, fun i => ?_⟩
    exact ⟨(he i).linearEquiv⟩
  · intro R _ M _ _
    refine ⟨?_, ?_, ?_⟩
    · intro s
      exact ⟨Equiv.refl _, fun _ => ⟨LinearEquiv.refl R _⟩⟩
    · intro N _ _ s t ⟨e, he⟩
      refine ⟨e.symm, fun j => ?_⟩
      have hj := he (e.symm j)
      rw [e.apply_symm_apply j] at hj
      obtain ⟨f⟩ := hj
      exact ⟨f.symm⟩
    · intro N K _ _ _ _ s t u ⟨e1, he1⟩ ⟨e2, he2⟩
      refine ⟨e1.trans e2, fun i => ?_⟩
      obtain ⟨f1⟩ := he1 i
      obtain ⟨f2⟩ := he2 (e1 i)
      exact ⟨f1.trans f2⟩
  · intro P X _ _ jh hEquiv hPres
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro a
      exact ⟨1, by simpa using hEquiv.refl a⟩
    · intro a b ⟨L, hL⟩
      refine ⟨L⁻¹, ?_⟩
      have h1 := hPres L⁻¹ a (L • b) hL
      rw [inv_smul_smul] at h1
      exact hEquiv.symm h1
    · intro a b c ⟨L1, h1⟩ ⟨L2, h2⟩
      refine ⟨L1 * L2, ?_⟩
      have h2' := hPres L1 b (L2 • c) h2
      rw [← mul_smul] at h2'
      exact hEquiv.trans h1 h2'
    · intro a b hab
      exact ⟨1, by simpa using hab⟩
    · intro L a
      exact ⟨L, hEquiv.refl (L • a)⟩
    · intro L1 L2 a b
      constructor
      · rintro ⟨L, hL⟩
        refine ⟨L1⁻¹ * L * L2, ?_⟩
        have h1 := hPres L1⁻¹ (L1 • a) (L • (L2 • b)) hL
        rw [inv_smul_smul, ← mul_smul, ← mul_smul] at h1
        exact h1
      · rintro ⟨L, hL⟩
        refine ⟨L1 * L * L2⁻¹, ?_⟩
        have h1 := hPres L1 a (L • b) hL
        rw [← mul_smul] at h1
        have heq : (L1 * L * L2⁻¹) • (L2 • b) = (L1 * L) • b := by
          rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
        rwa [heq]
