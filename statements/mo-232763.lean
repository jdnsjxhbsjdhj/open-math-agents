import Mathlib

/- What an analytic C algebra is: a quotient of the ring of germs of holomorphic functions at the origin of C^n by a proper ideal. The germ ring is local with units exactly the germs nonzero at the origin, and every such quotient is local with residue field C. It does not treat Noetherianity, deformation theory, relative tangent cohomology, or supply literature references. -/
namespace OMA.S_mo_232763

open Filter Topology

/-- Germs at the origin of holomorphic functions of n complex variables. -/
def analyticGerms (n : ℕ) : Subring (Germ (𝓝 (0 : Fin n → ℂ)) ℂ) where
  carrier := {g | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = g}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

noncomputable def constGerm (n : ℕ) (c : ℂ) : analyticGerms n :=
  ⟨((fun _ => c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

/-- The germ ring is local, and every nonzero quotient of it (every analytic algebra) is local
with residue field the complex numbers. -/
theorem main : ∀ n : ℕ,
    IsLocalRing (analyticGerms n) ∧
    (∀ g : analyticGerms n, IsUnit g ↔ Germ.value g.1 ≠ 0) ∧
    ∀ I : Ideal (analyticGerms n), I ≠ ⊤ →
      IsLocalRing (analyticGerms n ⧸ I) ∧
      ∀ a : analyticGerms n ⧸ I, ∃! c : ℂ, ¬ IsUnit (a - Ideal.Quotient.mk I (constGerm n c)) := by
  sorry

end OMA.S_mo_232763
