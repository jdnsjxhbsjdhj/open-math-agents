import OMAStatements.S_mo_147019
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace

-- Problem: Changing the Hilbert scheme of curves by adding the hyperplane section
-- Upstream: formal-conjectures statements/mo-147019.lean:0 (declaration OMA.S_mo_147019.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/147019 (Naga Venkata, CC BY-SA)
-- Crux: augment the test columns by (f X_i^t)_i. Skew differences kill
-- this extra block. If no equation exists, saturation makes the enlarged
-- map injective, which the high-degree Hilbert function forbids.

open MvPolynomial Module OMA.S_mo_147019

namespace OMA.MO147019

variable {K : Type*} [Field K] {P : ℕ → ℕ} {d t L : ℕ}

private theorem forceEquation (Y : Hilb K P) (hh : high K P (d + t))
    (A : Fin 4 → (Fin L → K) →ₗ[K] R K) (hA : ∀ i z, A i z ∈ Forms K (d+t))
    (hY : Y ∈ chart (skew t A)) (hsize : 4 * P (d+t) < L + finrank K (Forms K d)) :
    Y ∈ flagImage K P d := by
  let I := Y.val
  let V := (Fin L → K) × (Forms K d)
  let B (i : Fin 4) : V →ₗ[K] R K :=
    (A i).comp (LinearMap.fst K _ _) +
      ((LinearMap.mulRight K (X i ^ t)).comp (Forms K d).subtype).comp
        (LinearMap.snd K _ _)
  have hB (i : Fin 4) (v : V) : B i v ∈ Forms K (d+t) := by
    refine (Forms K (d+t)).add_mem (hA i v.1) ?_
    exact IsHomogeneous.mul (show v.2.val.IsHomogeneous d from v.2.property)
      (isHomogeneous_X_pow i t)
  let M : V →ₗ[K] (Fin 4 → piece K I (d+t)) :=
    LinearMap.pi fun i => (((I.restrictScalars K).mkQ).comp (B i)).codRestrict
      (piece K I (d+t)) (fun v => ⟨B i v, hB i v, rfl⟩)
  by_contra hn
  have inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z,f⟩ h
    have hI (i : Fin 4) : A i z + f.val * X i ^ t ∈ I := by
      have hh' := congrArg Subtype.val (congrFun h i)
      change (Submodule.Quotient.mk (p := I.restrictScalars K)
        (A i z + f.val * X i ^ t)) = 0 at hh'
      exact (Submodule.Quotient.mk_eq_zero _).mp hh'
    have hz : z = 0 := by
      apply hY z
      intro i j
      have hm := I.sub_mem (I.mul_mem_right (X j ^ t) (hI i))
        (I.mul_mem_right (X i ^ t) (hI j))
      rw [add_mul, add_mul, mul_assoc f.val, mul_assoc f.val,
        mul_comm (X i ^ t) (X j ^ t), add_sub_add_right_eq_sub] at hm
      exact hm
    have hf : f.val ∈ I := by
      apply Y.property.2.1
      intro i
      exact ⟨t, by simpa [hz] using hI i⟩
    have he : f.val = 0 := by
      by_contra hne
      exact hn ⟨f.val, hne, f.property, hf⟩
    exact Prod.ext hz (Subtype.ext he)
  letI : Module.Finite K (Forms K d) := Module.Finite.iff_fg.mpr
    (homogeneousSubmodule_fg (Fin 4) K d)
  letI : Module.Finite K (piece K I (d+t)) := Module.Finite.iff_fg.mpr
    ((homogeneousSubmodule_fg (Fin 4) K (d+t)).map _)
  have hdim := LinearMap.finrank_le_finrank_of_injective inj
  change finrank K ((Fin L → K) × (Forms K d)) ≤ finrank K (Fin 4 → piece K I (d+t)) at hdim
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_pi_fintype] at hdim
  apply (not_le_of_gt hsize)
  simpa [I, hh Y _ le_rfl] using hdim

end OMA.MO147019

theorem OMA.solution : type_of% @OMA.S_mo_147019.main := by
  intro K _ P D d t L
  letI := hilbTopology K P
  intro _ _ hh A hA hD hsize
  let U : Set (Hilb K P) := chart (skew t A)
  have ho : IsOpen U := by
    refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
    refine ⟨d + t + t, 4, L, fun Y n h => hh Y n ((Nat.le_add_right _ _).trans h),
      skew t A, ?_, rfl⟩
    intro i j z
    apply (Forms K (d+t+t)).sub_mem
    · exact IsHomogeneous.mul (show (A i z).IsHomogeneous (d+t) from hA i z)
        (isHomogeneous_X_pow j t)
    · exact IsHomogeneous.mul (show (A j z).IsHomogeneous (d+t) from hA j z)
        (isHomogeneous_X_pow i t)
  have hi : U ⊆ flagImage K P d := fun Y hY =>
    OMA.MO147019.forceEquation Y hh A hA hY hsize
  refine ⟨⟨U, ho, hD, hi⟩, ?_⟩
  intro Z hZ hZD
  exact (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2 ho ⟨D, hZD, hD⟩).trans
    (closure_mono (Set.inter_subset_inter_right _ hi))
