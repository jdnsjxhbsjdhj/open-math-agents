import OMAStatements.S_mo_272966
import Mathlib

namespace OMA_Helpers

theorem zpow_ne {K : Type} [Field K] {t : K} (ht : t ≠ 0)
    (h : ∀ m : ℕ, 1 ≤ m → t ^ m ≠ 1) {p q : ℤ} (hpq : p < q) : t ^ p ≠ t ^ q := by
  intro he
  apply h (q - p).toNat (by omega)
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ ht, ← he]
  exact div_self (zpow_ne_zero _ ht)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_272966.main := by
  intro K _ E _ _ _ g θ t ht hroot hg
  have shift : ∀ (p : ℤ) (v : E), g v = t ^ p • v → g (θ v) = t ^ (p + 1) • θ v := by
    intro p v hv
    rw [hg, hv, map_smul, smul_smul, zpow_add₀ ht, zpow_one, mul_comm]
  refine ⟨?_, shift, ?_⟩
  · intro lam v hv hlam
    by_contra hne
    have key : ∀ n : ℕ, ∃ w : E, w ≠ 0 ∧ θ w = (lam * t ^ (-(n : ℤ))) • w := by
      intro n
      induction n with
      | zero => exact ⟨v, hv, by simpa using hlam⟩
      | succ n ih =>
        obtain ⟨w, hw, hw'⟩ := ih
        refine ⟨g w, by simpa using hw, ?_⟩
        have h1 := hg w
        rw [hw', map_smul] at h1
        have h2 : θ (g w) = t⁻¹ • (t • θ (g w)) := by
          rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        rw [h2, ← h1, smul_smul]
        congr 1
        have : (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) + (-1) := by push_cast; ring
        rw [this, zpow_add₀ ht, zpow_neg_one]
        ring
    have hinj : Function.Injective (fun n : ℕ => lam * t ^ (-(n : ℤ))) := by
      intro m n hmn
      have h1 := mul_left_cancel₀ hne hmn
      rcases lt_trichotomy m n with h | h | h
      · exact absurd h1.symm (OMA_Helpers.zpow_ne ht hroot (by omega))
      · exact h
      · exact absurd h1 (OMA_Helpers.zpow_ne ht hroot (by omega))
    have hfin : Set.Finite {μ : K | Module.End.HasEigenvalue θ μ} :=
      Module.End.finite_hasEigenvalue θ
    refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) hfin
    obtain ⟨w, hw, hw'⟩ := key n
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hw', hw⟩
  · intro a b hab hspan
    have pow_shift : ∀ (n : ℕ) (p : ℤ) (v : E), g v = t ^ p • v →
        g ((θ ^ n) v) = t ^ (p + n) • (θ ^ n) v := by
      intro n p v hv
      induction n with
      | zero => simpa using hv
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, shift _ _ ih]
        push_cast
        rw [add_assoc]
    have vanish : ∀ (q : ℤ) (w : E), b < q → g w = t ^ q • w → w = 0 := by
      intro q w hq hw
      have hd := Module.End.eigenspaces_iSupIndep (g.toLinearMap : Module.End K E) (t ^ q)
      refine Submodule.disjoint_def.mp hd w (Module.End.mem_eigenspace_iff.mpr hw) ?_
      refine (iSup₂_le ?_ : (⨆ p ∈ Finset.Icc a b,
        LinearMap.ker (g.toLinearMap - t ^ p • LinearMap.id)) ≤ _) (hspan w)
      intro p hp x hx
      have hpb := (Finset.mem_Icc.mp hp).2
      have hne : t ^ p ≠ t ^ q := OMA_Helpers.zpow_ne ht hroot (by omega)
      have hx' : g x = t ^ p • x := by simpa [sub_eq_zero] using hx
      have hm : x ∈ Module.End.eigenspace (g.toLinearMap : Module.End K E) (t ^ p) :=
        Module.End.mem_eigenspace_iff.mpr hx'
      exact Submodule.mem_iSup_of_mem (t ^ p) (Submodule.mem_iSup_of_mem hne hm)
    ext v
    have hle : (⨆ p ∈ Finset.Icc a b,
        LinearMap.ker (g.toLinearMap - t ^ p • LinearMap.id)) ≤
        LinearMap.ker (θ ^ (b - a + 1).toNat) := by
      refine iSup₂_le ?_
      intro p hp x hx
      have hpa := (Finset.mem_Icc.mp hp).1
      have hx' : g x = t ^ p • x := by simpa [sub_eq_zero] using hx
      exact vanish _ _ (by omega) (pow_shift (b - a + 1).toNat p x hx')
    exact hle (hspan v)
