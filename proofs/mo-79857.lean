import OMAStatements.S_mo_79857
import Mathlib

namespace OMA.P_mo_79857

open OMA.S_mo_79857

private lemma unique_res_idx (n : ℕ) (m : Fin n → ℤ) :
    ((∀ i : Fin n, m i < 0) ∧ -((n : ℤ)) ≤ ∑ i : Fin n, m i) ↔ m = fun _ => (-1 : ℤ) := by
  constructor
  · rintro ⟨hlt, hsum⟩
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), m i ≤ -1 := fun i _ => by
      have := hlt i; omega
    have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin n)), m i =
        ∑ _i ∈ (Finset.univ : Finset (Fin n)), (-1 : ℤ) := by
      have hle_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), m i ≤
          ∑ _i ∈ (Finset.univ : Finset (Fin n)), (-1 : ℤ) := Finset.sum_le_sum hle
      have hr : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (-1 : ℤ) = -(n : ℤ) := by
        simp
      omega
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    funext i
    exact hall i (Finset.mem_univ i)
  · rintro rfl
    refine ⟨fun _ => by change (-1 : ℤ) < 0; omega, ?_⟩
    simp

private lemma ker_eq_cech (n : ℕ) (K : Type u) [CommRing K] :
    LinearMap.ker (resMap n K) = cechBdry n K := by
  apply le_antisymm
  · intro f hf
    have hres0 : f (fun _ => (-1 : ℤ)) = 0 := hf
    have hfsum : f = ∑ m ∈ f.support, Finsupp.single m (f m) :=
      (Finsupp.sum_single f).symm
    rw [hfsum]
    apply Submodule.sum_mem
    intro m hm
    have hne : m ≠ fun _ => (-1 : ℤ) := by
      intro heq
      subst heq
      exact (Finsupp.mem_support_iff.mp hm) hres0
    have hnot : ¬ ((∀ i : Fin n, m i < 0) ∧ -((n : ℤ)) ≤ ∑ i : Fin n, m i) := by
      rwa [unique_res_idx]
    by_cases hall : ∀ i : Fin n, m i < 0
    · have hinf : (∑ j : Fin n, m j) ≤ -((n : ℤ) + 1) := by
        have hlt : (∑ j : Fin n, m j) < -(n : ℤ) := by
          by_contra hge
          push Not at hge
          exact hnot ⟨hall, hge⟩
        omega
      apply Submodule.mem_sup_left
      intro m' hm'
      have : m' = m := Finset.mem_singleton.mp (Finsupp.support_single_subset hm')
      subst this; exact hinf
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      apply Submodule.mem_sup_right
      apply Submodule.mem_iSup_of_mem i
      intro m' hm'
      have : m' = m := Finset.mem_singleton.mp (Finsupp.support_single_subset hm')
      subst this; exact hi
  · refine sup_le ?_ (iSup_le fun i => ?_)
    · intro f hf
      change f (fun _ => (-1 : ℤ)) = 0
      by_contra hne
      have hle := hf (fun _ => (-1 : ℤ)) (Finsupp.mem_support_iff.mpr hne)
      simp at hle
    · intro f hf
      change f (fun _ => (-1 : ℤ)) = 0
      by_contra hne
      have hge := hf (fun _ => (-1 : ℤ)) (Finsupp.mem_support_iff.mpr hne)
      omega

private lemma partialD_res_zero (n : ℕ) (K : Type u) [CommRing K] (i : Fin n)
    (g : (Fin n → ℤ) →₀ K) : resMap n K (partialD n K i g) = 0 := by
  refine Finsupp.induction_linear g ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    rw [map_add, map_add, h₁, h₂, add_zero]
  · intro m c
    simp only [partialD, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      resMap, Finsupp.lapply_apply]
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with h
    · have hi : m i - 1 = (-1 : ℤ) := by
        have := congrFun h i
        simpa using this
      have hm0 : m i = 0 := by omega
      simp [hm0]
    · simp

private lemma invChart1_res (K : Type u) [CommRing K] (ω : ℤ →₀ K) :
    ω (-1) + invChart1 K ω (-1) = 0 := by
  refine Finsupp.induction_linear ω ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [map_add, Finsupp.add_apply]
    calc (f₁ (-1) + f₂ (-1)) + (invChart1 K f₁ (-1) + invChart1 K f₂ (-1))
        = (f₁ (-1) + invChart1 K f₁ (-1)) + (f₂ (-1) + invChart1 K f₂ (-1)) := by ring
      _ = 0 := by rw [h₁, h₂, add_zero]
  · intro m c
    simp only [invChart1, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : m = -1
    · subst h
      simp
    · have h2 : -m - 2 ≠ (-1 : ℤ) := by omega
      simp [h, h2]

end OMA.P_mo_79857

theorem OMA.solution : type_of% @OMA.S_mo_79857.main := by
  intro K _
  refine ⟨fun n => ?_, OMA.P_mo_79857.invChart1_res K⟩
  have hker := OMA.P_mo_79857.ker_eq_cech n K
  have hsurj : Function.Surjective (OMA.S_mo_79857.resMap n K) := fun c =>
    ⟨Finsupp.single (fun _ => (-1 : ℤ)) c, by simp [OMA.S_mo_79857.resMap]⟩
  let e : (((Fin n → ℤ) →₀ K) ⧸ OMA.S_mo_79857.cechBdry n K) ≃ₗ[K] K :=
    (Submodule.quotEquivOfEq (OMA.S_mo_79857.cechBdry n K)
      (LinearMap.ker (OMA.S_mo_79857.resMap n K)) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective (OMA.S_mo_79857.resMap n K) hsurj)
  refine ⟨OMA.P_mo_79857.unique_res_idx n, hker, ⟨e, fun f => by
    change OMA.S_mo_79857.resMap n K f = f (fun _ => (-1 : ℤ))
    rfl⟩, fun i g => ?_⟩
  have hz := OMA.P_mo_79857.partialD_res_zero n K i g
  exact ⟨hz, hker ▸ hz⟩
