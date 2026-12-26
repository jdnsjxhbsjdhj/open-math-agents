import Mathlib

/-!
# Minimal cell structures and p-adic twists: the height one Morava module picture

Source: https://mathoverflow.net/questions/410674

The question asks whether a K(n)-local spectrum X with N = dim K(n)_* X finite is an N-cell complex whose cells are
shifts of the K(n)-local sphere (Question 1 for localizations of finite spectra, Question 2 for all X). At height one
completed K-theory turns X into a module over the p-adic integers with an action of the group of p-adic units (Adams
operations). The sphere of dimension 2m gives the rank one module on which the unit g acts by g ^ m, m an integer. An
N-step filtration by even spheres that is short exact on completed K-theory gives an N-step filtration of the module
with these quotients.

`Built rho n F` says that the submodule F has an n-step filtration of this kind. `main` states three facts.
(1) The number of steps is the rank. (2) A module which embeds equivariantly in a finite sum of integral twists, or in a
module with such a filtration, has such a filtration with as many steps as its rank. (3) For odd p there is a continuous
character chi of the p-adic units which is not an integral power, and no module containing a nonzero chi-eigenvector has
such a filtration, whatever the number of steps; there are examples of every positive rank, in particular of rank one.
Only modules are formalized, no spectra.
-/

namespace OMA.S_mo_410674

variable {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

/-- `Built rho n F`: the submodule `F` is obtained from `0` in `n` steps, each of which adds one generator `b`, free
modulo the previous step, on which a unit `g` acts by `g ^ m` modulo the previous step, for some integer `m`. -/
inductive Built (rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M) : ℕ → Submodule ℤ_[p] M → Prop
  | zero : Built rho 0 ⊥
  | cell {n : ℕ} {F : Submodule ℤ_[p] M} (m : ℤ) (b : M) (hF : Built rho n F)
      (hfree : ∀ r : ℤ_[p], r • b ∈ F → r = 0)
      (hact : ∀ g : ℤ_[p]ˣ, rho g b - ((g ^ m : ℤ_[p]ˣ) : ℤ_[p]) • b ∈ F) :
      Built rho (n + 1) (F ⊔ Submodule.span ℤ_[p] {b})

/-- The direct sum of rank one modules on which the units act through the characters `psi i`. -/
noncomputable def diagRep {k : ℕ} (psi : Fin k → (ℤ_[p]ˣ →* ℤ_[p]ˣ)) :
    ℤ_[p]ˣ →* Module.End ℤ_[p] (Fin k → ℤ_[p]) where
  toFun g := LinearMap.pi fun i => ((psi i g : ℤ_[p]ˣ) : ℤ_[p]) • LinearMap.proj i
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp [mul_assoc]

/-- The character `g ↦ g ^ m`, given by the sphere of dimension `2 * m`. -/
noncomputable def twist (m : ℤ) : ℤ_[p]ˣ →* ℤ_[p]ˣ := zpowGroupHom m

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] [Module ℤ_[p] M]
      (rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M),
      (∀ n : ℕ, Built rho n ⊤ → n = Module.finrank ℤ_[p] M) ∧
      (∀ (k : ℕ) (w : Fin k → ℤ) (i : M →ₗ[ℤ_[p]] (Fin k → ℤ_[p])), Function.Injective i →
        (∀ g x, i (rho g x) = diagRep (fun j => twist (w j)) g (i x)) →
        Built rho (Module.finrank ℤ_[p] M) ⊤) ∧
      (∀ (M' : Type) [AddCommGroup M'] [Module ℤ_[p] M'] (rho' : ℤ_[p]ˣ →* Module.End ℤ_[p] M')
        (i : M' →ₗ[ℤ_[p]] M) (n : ℕ), Function.Injective i → (∀ g x, i (rho' g x) = rho g (i x)) →
        Built rho n ⊤ → Built rho' (Module.finrank ℤ_[p] M') ⊤)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ chi : ℤ_[p]ˣ →* ℤ_[p]ˣ, Continuous chi ∧
      (∀ m : ℤ, chi ≠ twist m) ∧
      (∀ (M : Type) [AddCommGroup M] [Module ℤ_[p] M] (rho : ℤ_[p]ˣ →* Module.End ℤ_[p] M) (n : ℕ),
        Built rho n ⊤ → ∀ v : M, (∀ g, rho g v = ((chi g : ℤ_[p]ˣ) : ℤ_[p]) • v) → v = 0) ∧
      (∀ (k : ℕ) (psi : Fin k → (ℤ_[p]ˣ →* ℤ_[p]ˣ)), (∃ i, psi i = chi) →
        ∀ n : ℕ, ¬ Built (diagRep psi) n ⊤)) := by
  sorry

end OMA.S_mo_410674
