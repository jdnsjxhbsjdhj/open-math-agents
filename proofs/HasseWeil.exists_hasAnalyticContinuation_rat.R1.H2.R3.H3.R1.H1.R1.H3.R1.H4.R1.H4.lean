import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
Each comparison map has only finitely many possible scalar errors on
nonzero vectors. A linear retraction to the source proves this even when
the target is infinite-dimensional. A minimal subspace still containing
arbitrarily late witnesses then lies in every exact kernel.
-/

open Filter

private lemma eventual_exact {V U : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup U] [Module ℂ U]
    (j : V →ₗ[ℂ] U) (r : U →ₗ[ℂ] V) (hr : r.comp j = LinearMap.id)
    (T : V →ₗ[ℂ] U) (S : ℕ → Set ℂ)
    (avoid : ∀ x : ℂ, x ≠ 0 → ∃ b : ℕ, ∀ ℓ > b, x ∉ S ℓ) :
    ∃ b : ℕ, ∀ ℓ > b, ∀ v : V, v ≠ 0 → (∃ x ∈ S ℓ, T v = x • j v) → T v = 0 := by
  let e : Module.End ℂ V := r.comp T
  have h : ∀ᶠ ℓ : ℕ in atTop, ∀ x ∈ {z : ℂ | e.HasEigenvalue z}, x ∈ S ℓ → x = 0 := by
    apply (eventually_all_finite e.finite_hasEigenvalue).mpr
    intro x _
    by_cases hx : x = 0
    · exact Eventually.of_forall fun _ _ => hx
    obtain ⟨b, hb⟩ := avoid x hx
    exact (eventually_gt_atTop b).mono fun ℓ hℓ hx' => (hb ℓ hℓ hx').elim
  obtain ⟨b, hb⟩ := eventually_atTop.mp h
  refine ⟨b, ?_⟩
  rintro ℓ hℓ v hv ⟨x, hx, he⟩
  have hrv : r (j v) = v := LinearMap.congr_fun hr v
  have hev : e.HasEigenvalue x := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    change r (T v) = x • v
    rw [he, map_smul, hrv]
  rw [he, hb ℓ hℓ.le x hev hx, zero_smul]

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro V U _ _ _ _ _ j hj T S avoid approx
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let good : Set (Submodule ℂ V) := {P | ∀ b : ℕ, ∃ ℓ > b, ∃ v ∈ P,
    v ≠ (0 : V) ∧ ∀ p < ℓ, ∃ x ∈ S ℓ, T p v = x • j v}
  have ht : (⊤ : Submodule ℂ V) ∈ good := by
    intro b
    obtain ⟨ℓ, hℓ, v, hv, he⟩ := approx b
    exact ⟨ℓ, hℓ, v, Submodule.mem_top, hv, he⟩
  obtain ⟨P, hP, hmin⟩ := IsArtinian.set_has_minimal good ⟨⊤, ht⟩
  obtain ⟨_, _, v, hv, hn, _⟩ := hP 0
  refine ⟨v, hn, ?_⟩
  intro p
  obtain ⟨B, hB⟩ := eventual_exact j r hr (T p) S avoid
  have hi : P ⊓ LinearMap.ker (T p) ∈ good := by
    intro b
    obtain ⟨ℓ, hℓ, w, hw, hne, he⟩ := hP (max b (max p B))
    obtain ⟨hb, hpB⟩ := max_lt_iff.mp hℓ
    obtain ⟨hp, hlarge⟩ := max_lt_iff.mp hpB
    have hz := hB ℓ hlarge w hne (he p hp)
    exact ⟨ℓ, hb, w, ⟨hw, LinearMap.mem_ker.mpr hz⟩, hne, he⟩
  have hle : P ≤ P ⊓ LinearMap.ker (T p) := by
    by_contra h
    exact hmin _ hi (lt_of_le_not_ge inf_le_left h)
  exact LinearMap.mem_ker.mp (hle hv).2
