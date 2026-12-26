import OMAStatements.S_mo_389978
import Mathlib

-- ID: mo-389978
-- UTC: 2026-12-25T20:20:36Z
-- SHA: 6cc4316747819c16d2f6c97e5d211913c361c30c
-- Model: GPT-6

open scoped MatrixGroups CongruenceSubgroup UpperHalfPlane
open OMA.S_mo_389978

theorem OMA.solution : type_of% @OMA.S_mo_389978.main := by
  classical
  intro G inst N μ Frob
  let Γ := (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  let values (t : ℕ → ℂ) : Set ℝ :=
    {x | ∃ f : CuspForm Γ 2, IsHeckeNormalized N f ∧
      (∀ p : ℕ, p.Prime → t p = coeff N f p) ∧ x = normalizedSupNorm μ f}
  refine ⟨fun ρ => sSup (values (fun p => Matrix.trace (ρ (Frob p)).val)), ?_, ?_⟩
  · rintro ρ σ ⟨M, h⟩
    apply congrArg (fun t => sSup (values t))
    funext p
    rw [h]
    exact (Matrix.trace_units_conj M (ρ (Frob p)).val).symm
  intro f ρ hf ht
  have hs : values (fun p => Matrix.trace (ρ (Frob p)).val) = {normalizedSupNorm μ f} := by
    ext x
    constructor
    · rintro ⟨g, hg, hu, rfl⟩
      have hp (p : ℕ) (h : p.Prime) : coeff N f p = coeff N g p :=
        (ht p h).symm.trans (hu p h)
      obtain ⟨f0, f1, fm, fr, fd⟩ := hf
      obtain ⟨g0, g1, gm, gr, gd⟩ := hg
      have hc : ∀ n, coeff N f n = coeff N g n := by
        refine Nat.recOnPrimeCoprime (f0.trans g0.symm) ?_ ?_
        · intro p n h
          by_cases d : p ∣ N
          · rw [fd p n h d, gd p n h d, hp p h]
          induction n using Nat.strong_induction_on with
          | h n ih =>
            match n with
            | 0 => rw [pow_zero, f1, g1]
            | 1 => rw [pow_one, hp p h]
            | k + 2 =>
              rw [fr p (k+1) h d (by omega), gr p (k+1) h d (by omega),
                hp p h, ih (k+1) (by omega), ih (k+1-1) (by omega)]
        · intro a b _ _ hab ha hb
          rw [fm a b hab, gm a b hab, ha, hb]
      have per : (1 : ℝ) ∈ Γ.strictPeriods := by
        unfold Γ
        rw [CongruenceSubgroup.strictPeriods_Gamma0]
        exact AddSubgroup.mem_zmultiples _
      let : Fact (IsCusp OnePoint.infty Γ) :=
        ⟨Subgroup.isCusp_of_mem_strictPeriods zero_lt_one per⟩
      have eq : (f : ℍ → ℂ) = (g : ℍ → ℂ) := by
        funext z
        have a := ModularForm.hasSum_qExpansion f zero_lt_one per z
        have b := ModularForm.hasSum_qExpansion g zero_lt_one per z
        unfold coeff at hc
        simp_rw [hc] at a
        exact a.unique b
      exact Set.mem_singleton_iff.mpr (congrArg (normalizedSupNorm μ) eq.symm)
    · rintro (rfl : x = _)
      exact ⟨f, hf, ht, rfl⟩
  exact (congrArg sSup hs).trans (csSup_singleton _)
