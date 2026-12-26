import OMAStatements.S_mo_431909
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_431909

theorem vir_zero {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (L : ℤ → Module.End K V) (c : Module.End K V)
    (h : IsVirasoro L c) : (∀ n, L n = 0) ∧ c = 0 := by
  let f : Module.End K (Module.End K V) :=
    LinearMap.mulLeft K (L 0) - LinearMap.mulRight K (L 0)
  have hf : ∀ n, f (L n) = (-(n : K)) • L n := by
    intro n
    have h1 := h 0 n
    simp only [f, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [h1]
    simp
  have hfin : {n : ℤ | L n ≠ 0}.Finite := by
    have h2 : {μ : K | f.HasEigenvalue μ}.Finite := Module.End.finite_hasEigenvalue f
    have h3 : Function.Injective (fun n : ℤ => -(n : K)) := by
      intro a b hab
      simpa using hab
    refine (h2.preimage h3.injOn).subset ?_
    intro n hn
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hf n), hn⟩)
  have hne : ∀ m : ℤ, m ≠ 0 → L m = 0 := by
    intro m hm
    obtain ⟨a, ha⟩ := (hfin.union (Set.finite_singleton (m / 2))).exists_notMem
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or, not_not] at ha
    have h1 := h a (m - a)
    rw [ha.1, show a + (m - a) = m by ring, if_neg hm] at h1
    simp only [zero_mul, mul_zero, sub_zero, add_zero] at h1
    refine (smul_eq_zero.mp h1.symm).resolve_left ?_
    have : a - (m - a) ≠ 0 := by omega
    exact_mod_cast this
  have h0 : L 0 = 0 := by
    have h1 := h 1 (-1)
    rw [hne 1 (by norm_num)] at h1
    norm_num at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (by norm_num)
  refine ⟨fun n => ?_, ?_⟩
  · by_cases hn : n = 0
    · rw [hn, h0]
    · exact hne n hn
  · have h1 := h 2 (-2)
    rw [hne 2 (by norm_num)] at h1
    norm_num [h0] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (by norm_num)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_431909.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ _ _ L L' c c' h h'
    obtain ⟨h1, h2⟩ := OMA_Helpers.vir_zero L c h
    obtain ⟨h3, h4⟩ := OMA_Helpers.vir_zero L' c' h'
    exact ⟨h1, h3, h2, h4, by simp [h1, h3], by simp [h1, h3]⟩
  · intro K V _ _ _ L c hL h n v hv
    have h1 := congrArg (fun T : Module.End K V => T v) (hL 0 (-n))
    simp [hv] at h1
    rw [add_smul, ← h1]
    abel
  · intro K _ _
    refine ⟨fun n => Finsupp.linearCombination K (fun j : ℤ => Finsupp.single (j + n) (-(j : K))),
      ?_, ?_, ?_⟩
    · intro m n
      refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
        Module.End.mul_apply, Finsupp.linearCombination_single, one_smul, smul_zero, ite_self,
        add_zero, LinearMap.smul_apply, Finsupp.smul_single, smul_eq_mul]
      rw [show j + n + m = j + (m + n) by ring, show j + m + n = j + (m + n) by ring,
        ← Finsupp.single_sub]
      congr 1
      push_cast
      ring
    · intro n hn
      have h1 := congrArg (fun T : Module.End K (ℤ →₀ K) => T (Finsupp.single 1 1)) hn
      simp at h1
    · intro j
      simp
