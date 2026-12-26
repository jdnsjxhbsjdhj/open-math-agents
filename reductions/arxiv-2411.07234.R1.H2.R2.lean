import OMAReductions.R_arxiv_2411_07234_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Filter
open scoped Topology BigOperators

namespace OMA.R_arxiv_2411_07234_R1_H2_R2

def H1 : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℕ)
    (A : Fin k → Set X), (∀ i, MeasurableSet (A i)) →
    ∃ F : X → (ℤ → Fin k → Bool), Measurable F ∧
      (∀ x n, F (T x) n = F x (n + 1)) ∧
      ∀ i, F ⁻¹' {z | z 0 i = true} = A i

def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (ν : Measure (ℤ → Fin k → Bool)) [IsProbabilityMeasure ν],
    ∀ S : (ℤ → Fin k → Bool) ≃ᵐ (ℤ → Fin k → Bool),
    (∀ x n, S x n = x (n + 1)) → MeasurePreserving S ν ν →
    (∀ s t : Set (ℤ → Fin k → Bool), MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => ν (s ∩ (S^[n]) ⁻¹' t))
        atTop (𝓝 (ν s * ν t))) →
    ∀ d : ℕ → Fin k → ℕ, (∀ r i j, i < j → d r i + r < d r j) →
    (∀ J : Finset (Fin k), J ≠ Finset.univ → ∀ s : J → Set (ℤ → Fin k → Bool),
      (∀ j, MeasurableSet (s j)) →
      Tendsto (fun r => ν (⋂ j : J, (S^[d r j]) ⁻¹' s j))
        atTop (𝓝 (∏ j : J, ν (s j)))) →
    Tendsto (fun r => ν (⋂ i, (S^[d r i]) ⁻¹' {z | z 0 i = true}))
      atTop (𝓝 (∏ i, ν {z | z 0 i = true}))

theorem main : H1 → H2 → OMA.R_arxiv_2411_07234_R1.H2 := by
  intro hcode hshift X _ μ _ T hT hm k hk d hd hproper A hA
  obtain ⟨F, hF, hstep, hFA⟩ := hcode X T k A hA
  let S : (ℤ → Fin k → Bool) ≃ᵐ (ℤ → Fin k → Bool) :=
    { toFun := fun x n => x (n + 1)
      invFun := fun x n => x (n - 1)
      left_inv := by intro x; funext n; simp
      right_inv := by intro x; funext n; simp
      measurable_toFun := measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
      measurable_invFun := measurable_pi_iff.mpr fun n => measurable_pi_apply (n - 1) }
  have hS (x : ℤ → Fin k → Bool) (n : ℤ) : S x n = x (n + 1) := rfl
  have hcomm : Function.Semiconj F T S := fun x => funext (hstep x)
  let cylinder (i : Fin k) : Set (ℤ → Fin k → Bool) := {z | z 0 i = true}
  have measurable_cylinder (i : Fin k) : MeasurableSet (cylinder i) := by
    have h₀ : Measurable (fun z : ℤ → Fin k → Bool => z 0) := measurable_pi_apply 0
    have hi : Measurable (fun y : Fin k → Bool => y i) := measurable_pi_apply i
    exact (hi.comp h₀) (measurableSet_singleton true)
  let ν := μ.map F
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hν (s : Set (ℤ → Fin k → Bool)) (hs : MeasurableSet s) :
      ν s = μ (F ⁻¹' s) := Measure.map_apply hF hs
  have hpre (n : ℕ) (s : Set (ℤ → Fin k → Bool)) :
      F ⁻¹' ((S^[n]) ⁻¹' s) = (T^[n]) ⁻¹' (F ⁻¹' s) := by
    ext x
    change ((S^[n]) (F x) ∈ s) ↔ F ((T^[n]) x) ∈ s
    rw [hcomm.iterate_right n x]
  have hp : MeasurePreserving S ν ν := by
    refine ⟨S.measurable, ?_⟩
    change (μ.map F).map S = μ.map F
    rw [Measure.map_map S.measurable hF]
    have he : S ∘ F = F ∘ T := funext fun x => (hcomm x).symm
    rw [he, ← Measure.map_map hF T.measurable, hT.map_eq]
  have hmix s t (hs : MeasurableSet s) (ht : MeasurableSet t) :
      Tendsto (fun n : ℕ => ν (s ∩ (S^[n]) ⁻¹' t)) atTop (𝓝 (ν s * ν t)) := by
    have he (n : ℕ) : ν (s ∩ (S^[n]) ⁻¹' t) =
        μ (F ⁻¹' s ∩ (T^[n]) ⁻¹' (F ⁻¹' t)) := by
      rw [hν _ (hs.inter (ht.preimage (S.measurable.iterate n))), Set.preimage_inter, hpre]
    simpa only [he, hν s hs, hν t ht] using
      hm (F ⁻¹' s) (F ⁻¹' t) (hs.preimage hF) (ht.preimage hF)
  have hrect {I : Type} [Countable I] (s : I → Set (ℤ → Fin k → Bool))
      (hs : ∀ i, MeasurableSet (s i)) (n : I → ℕ) :
      ν (⋂ i, (S^[n i]) ⁻¹' s i) = μ (⋂ i, (T^[n i]) ⁻¹' (F ⁻¹' s i)) := by
    rw [hν _ (MeasurableSet.iInter fun i => (hs i).preimage (S.measurable.iterate _)),
      Set.preimage_iInter]
    simp only [hpre]
  have hproper' (J : Finset (Fin k)) (hJ : J ≠ Finset.univ)
      (s : J → Set (ℤ → Fin k → Bool)) (hs : ∀ j, MeasurableSet (s j)) :
      Tendsto (fun r => ν (⋂ j : J, (S^[d r j]) ⁻¹' s j))
        atTop (𝓝 (∏ j : J, ν (s j))) := by
    simp only [hrect s hs, hν _ (hs _)]
    exact hproper J hJ (fun j => F ⁻¹' s j) (fun j => (hs j).preimage hF)
  have ht := hshift k hk ν S hS hp hmix d hd hproper'
  change Tendsto (fun r => ν (⋂ i, (S^[d r i]) ⁻¹' cylinder i))
    atTop (𝓝 (∏ i, ν (cylinder i))) at ht
  change (∀ i, F ⁻¹' cylinder i = A i) at hFA
  simpa only [hrect cylinder measurable_cylinder, hν _ (measurable_cylinder _), hFA] using ht

end OMA.R_arxiv_2411_07234_R1_H2_R2
