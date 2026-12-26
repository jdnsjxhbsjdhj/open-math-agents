import Mathlib

namespace OMA.S_mo_405217

/-- The equivalence relation on `F × ℝ` defining the mapping torus of a homeomorphism `φ : F ≃ₜ F`:
    `(x₁, t₁) ~ (x₂, t₂)` iff there exists `n : ℤ` with `x₂ = (φ.toEquiv ^ n) x₁` and `t₂ = t₁ + n`. -/
def mappingTorusSetoid (F : Type*) [TopologicalSpace F] (φ : F ≃ₜ F) : Setoid (F × ℝ) where
  r p q := ∃ n : ℤ, q.1 = (φ.toEquiv ^ n) p.1 ∧ q.2 = p.2 + (n : ℝ)
  iseqv :=
    { refl := fun p => ⟨0, by simp, by simp⟩
      symm := by
        rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ⟨n, hx, ht⟩
        refine ⟨-n, ?_, ?_⟩
        · rw [hx, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
          rfl
        · push_cast
          linarith
      trans := by
        rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ⟨x₃, t₃⟩ ⟨n, hx₁, ht₁⟩ ⟨m, hx₂, ht₂⟩
        refine ⟨m + n, ?_, ?_⟩
        · rw [hx₂, hx₁, ← Equiv.Perm.mul_apply, ← zpow_add]
        · push_cast
          linarith }

/-- The mapping torus `M_φ = (F × ℝ) / ~` of a homeomorphism `φ : F ≃ₜ F`. -/
def MappingTorus (F : Type*) [TopologicalSpace F] (φ : F ≃ₜ F) : Type _ :=
  Quotient (mappingTorusSetoid F φ)

/-- Quotient topology on the mapping torus `M_φ`. -/
instance mappingTorusTopology (F : Type*) [TopologicalSpace F] (φ : F ≃ₜ F) :
    TopologicalSpace (MappingTorus F φ) :=
  inferInstanceAs (TopologicalSpace (Quotient (mappingTorusSetoid F φ)))

/-- The canonical bundle projection `M_φ → S¹ = ℝ / ℤ`. -/
noncomputable def mappingTorusProj (F : Type*) [TopologicalSpace F] (φ : F ≃ₜ F) :
    MappingTorus F φ → AddCircle (1 : ℝ) :=
  Quotient.lift (fun p : F × ℝ => (p.2 : AddCircle (1 : ℝ))) (by
    rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ⟨n, _, ht⟩
    dsimp at ht
    change (t₁ : AddCircle (1 : ℝ)) = (t₂ : AddCircle (1 : ℝ))
    rw [ht, QuotientAddGroup.eq]
    refine ⟨n, ?_⟩
    simp)

/-- The canonical projection `FreeGroup (Fin 2) → Multiplicative ℤ` killing the second generator. -/
def freeGroupProj : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)

/-- Algebraic and topological foundations of Stallings's fibration theorem:
    1. (Mapping torus fiber bundle) For any topological space `F` and homeomorphism `φ : F ≃ₜ F`,
       the projection `π : M_φ → S¹` is continuous, surjective, locally trivial (every point of
       `S¹` has an open neighborhood `U` with a homeomorphism `{q // π q ∈ U} ≃ₜ U × F` over `U`),
       and every fiber `{q // π q = z}` is homeomorphic to `F`.
    2. (Algebraic splitting, monodromy uniqueness, and finite generation) For every short exact
       sequence `1 → G →[i] Π →[p] ℤ → 1`:
       (a) there exist a monodromy action `α : Multiplicative ℤ →* MulAut G` and an isomorphism
           `e : Π ≃* SemidirectProduct G (Multiplicative ℤ) α` satisfying `e (i g) = inl g` and
           `(e x).right = p x`;
       (b) any two lifts `t₁, t₂ ∈ Π` of `1 ∈ ℤ` induce conjugation automorphisms of `G` differing
           by an inner automorphism of `G`;
       (c) if `G` is finitely generated, then `Π` is finitely generated.
    3. (Necessity of finite generation of the kernel) The surjection `freeGroupProj : F₂ → ℤ`
       is surjective, yet its kernel is not finitely generated. -/
theorem main :
    (∀ (F : Type) [TopologicalSpace F] [Nonempty F] (φ : F ≃ₜ F),
      Continuous (mappingTorusProj F φ) ∧
      Function.Surjective (mappingTorusProj F φ) ∧
      (∀ z : AddCircle (1 : ℝ),
        ∃ (U : Set (AddCircle (1 : ℝ))), IsOpen U ∧ z ∈ U ∧
          ∃ e : {q : MappingTorus F φ // mappingTorusProj F φ q ∈ U} ≃ₜ U × F,
            ∀ q, (e q).1.1 = mappingTorusProj F φ q.1) ∧
      (∀ z : AddCircle (1 : ℝ),
        Nonempty ({q : MappingTorus F φ // mappingTorusProj F φ q = z} ≃ₜ F))) ∧
    (∀ (G E : Type) [Group G] [Group E]
        (i : G →* E) (p : E →* Multiplicative ℤ),
      Function.Injective i → Function.Surjective p → p.ker = i.range →
      (∃ (α : Multiplicative ℤ →* MulAut G)
         (e : E ≃* SemidirectProduct G (Multiplicative ℤ) α),
        (∀ g : G, e (i g) = SemidirectProduct.inl g) ∧
        (∀ x : E, (e x).right = p x)) ∧
      (∀ t₁ t₂ : E, p t₁ = Multiplicative.ofAdd 1 → p t₂ = Multiplicative.ofAdd 1 →
        ∃ h : G, ∀ g : G, t₂ * i g * t₂⁻¹ = i h * (t₁ * i g * t₁⁻¹) * (i h)⁻¹) ∧
      (Group.FG G → Group.FG E)) ∧
    (Function.Surjective freeGroupProj ∧ ¬ Group.FG freeGroupProj.ker) := by
  sorry

end OMA.S_mo_405217
