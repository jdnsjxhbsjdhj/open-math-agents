import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace Diamond

open IsLocalRing

/-- Every coordinate of an element of the augmentation submodule lies in
the augmentation ideal. -/
private lemma coord_mem {S M : Type} [CommRing S] [AddCommGroup M] [Module S M]
    {d : ℕ} (e : Module.Basis (Fin d) S M) (I : Ideal S) (i : Fin d)
    {x : M} (hx : x ∈ (I • ⊤ : Submodule S M)) : e.coord i x ∈ I := by
  induction hx using Submodule.smul_induction_on' with
  | smul a ha y _ =>
    rw [map_smul, smul_eq_mul]
    exact I.mul_mem_right _ ha
  | add x _ y _ hx hy =>
    rw [map_add]
    exact I.add_mem hx hy

/-- Pass from a module at a finite auxiliary level to a matrix action over
a prescribed quotient D of its diamond algebra S. The kernel K kills the
augmentation quotient, and the lifts of augmentation scalars lie in J. -/
theorem action (B D S M : Type) [CommRing B] [CommRing D] [CommRing S]
    [AddCommGroup M] [Module S M] (d : ℕ) (K J : Ideal B) (I : Ideal S)
    (π : S →+* D) (ρ : B →+* Module.End S M) (hπ : Function.Surjective π)
    (he : Nonempty (Module.Basis (Fin d) S M))
    (hs : ∀ a : S, ∃ b, ρ b = a • 1 ∧ (a ∈ I → b ∈ J))
    (hk : ∀ b ∈ K, ∀ m, ρ b m ∈ (I • ⊤ : Submodule S M)) :
    ∃ σ : B →+* Matrix (Fin d) (Fin d) D,
      (∀ a : D, ∃ b, σ b = Matrix.scalar (Fin d) a) ∧
      ∀ b ∈ K, ∀ i j, ∃ z ∈ J, σ z = Matrix.scalar (Fin d) (σ b i j) := by
  obtain ⟨e⟩ := he
  let σ : B →+* Matrix (Fin d) (Fin d) D :=
    π.mapMatrix.comp ((LinearMap.toMatrixAlgEquiv e).toRingHom.comp ρ)
  have scalar (b : B) (a : S) (hb : ρ b = a • 1) :
      σ b = Matrix.scalar (Fin d) (π a) := by
    change π.mapMatrix (LinearMap.toMatrixAlgEquiv e (ρ b)) = _
    rw [hb, map_smul, map_one]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, hij]
  refine ⟨σ, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, hb, _⟩ := hs a
    exact ⟨b, scalar b a hb⟩
  · intro b hb i j
    have hi := coord_mem e I i (hk b hb (e j))
    obtain ⟨z, hz, hj⟩ := hs (e.coord i (ρ b (e j)))
    refine ⟨z, hj hi, ?_⟩
    have hentry : σ b i j = π (e.coord i (ρ b (e j))) := by
      change π (LinearMap.toMatrixAlgEquiv e (ρ b) i j) = _
      rw [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.coord_apply]
    rw [hentry]
    exact scalar z _ hz

end Diamond

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 :=
  Diamond.action
