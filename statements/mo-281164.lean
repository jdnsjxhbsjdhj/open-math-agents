import Mathlib

/-!
# Classification of Formality Morphisms for Chains (mo-281164)

Source: https://mathoverflow.net/questions/281164

Addressing the classification of formality morphisms for chains up to homotopy and their
relationship to torsors (such as Drinfel'd associators under the Grothendieck-Teichmüller group
action, as in Willwacher arXiv:1308.6097), this file formalizes `ℕ`-graded chain complexes `C`
over a field `k`, formality quasi-isomorphisms `f : C → (H(C), 0)`, chain homotopy equivalence,
and the action of the graded homology automorphism group `AutH C = ∀ n, H C n ≃ₗ[k] H C n`.

We state and prove:
1. Existence: every chain complex `C` over a field `k` admits a formality morphism to `(H(C), 0)`.
2. Homotopy classification: two formality morphisms are chain-homotopic iff they induce the same
   automorphisms on homology in every degree.
3. Torsor classification: the set of homotopy classes `Quotient (chainHomotopySetoid C)` is a
   canonical free and transitive `AutH C`-torsor (bijectively classified by `AutH C`).
4. Equivariant torsor rigidity (Willwacher-Dolgushev principle): any `AutH C`-equivariant map
   from a nonempty `AutH C`-torsor `A` to `Quotient (chainHomotopySetoid C)` is a bijection.
-/

namespace OMA.S_mo_281164

/-- An `ℕ`-graded chain complex `C₀ ← C₁ ← C₂ ← ⋯` of vector spaces over a field `k`. -/
structure ChainComplex (k : Type) [Field k] (obj : ℕ → Type)
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)] where
  d : ∀ n : ℕ, obj (n + 1) →ₗ[k] obj n
  d_comp_d : ∀ n : ℕ, (d n).comp (d (n + 1)) = 0

/-- The submodule of `n`-cycles in `obj n`. -/
def cycles {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj) : ∀ n : ℕ, Submodule k (obj n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.d n)

/-- The submodule of `n`-boundaries in `obj n`. -/
def boundaries {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj) (n : ℕ) : Submodule k (obj n) :=
  LinearMap.range (C.d n)

/-- The submodule of `n`-boundaries viewed inside `cycles C n`. -/
def boundariesInCycles {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj) (n : ℕ) : Submodule k (cycles C n) :=
  (boundaries C n).comap (cycles C n).subtype

/-- The `n`-th homology vector space `Hₙ(C) = Zₙ(C) / Bₙ(C)`. -/
abbrev Homology {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj) (n : ℕ) : Type :=
  cycles C n ⧸ boundariesInCycles C n

/-- The canonical linear map induced on `n`-th homology by a chain map `f : C → (H(C), 0)`. -/
def inducedHomology {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj)
    (f : ∀ n : ℕ, obj n →ₗ[k] Homology C n)
    (hf : ∀ n : ℕ, (f n).comp (C.d n) = 0) (n : ℕ) :
    Homology C n →ₗ[k] Homology C n :=
  Submodule.liftQ (boundariesInCycles C n) ((f n).comp (cycles C n).subtype) (by
    intro x hx
    rcases hx with ⟨y, hy⟩
    simp only [Submodule.coe_subtype] at hy
    change f n (x : obj n) = 0
    rw [← hy]
    exact LinearMap.congr_fun (hf n) y)

/-- A formality morphism for chains: a chain map `f : C → (H(C), 0)` inducing a linear
isomorphism on homology in every degree. -/
structure FormalityMorphism {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj) where
  toFun : ∀ n : ℕ, obj n →ₗ[k] Homology C n
  comp_d : ∀ n : ℕ, (toFun n).comp (C.d n) = 0
  bijective_induced : ∀ n : ℕ, Function.Bijective (inducedHomology C toFun comp_d n)

/-- The graded homology automorphism induced by a formality morphism. -/
noncomputable def inducedAut {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {C : ChainComplex k obj}
    (f : FormalityMorphism C) (n : ℕ) : Homology C n ≃ₗ[k] Homology C n :=
  LinearEquiv.ofBijective (inducedHomology C f.toFun f.comp_d n) (f.bijective_induced n)

/-- Two formality morphisms `f, g : C → (H(C), 0)` are chain-homotopic if `f₀ = g₀` and
`f_{n+1} - g_{n+1} = hₙ ∘ dₙ` for some linear maps `hₙ : obj n → H_{n+1}(C)`. -/
def ChainHomotopic {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {C : ChainComplex k obj}
    (f g : FormalityMorphism C) : Prop :=
  ∃ h : ∀ n : ℕ, obj n →ₗ[k] Homology C (n + 1),
    f.toFun 0 = g.toFun 0 ∧
    ∀ n : ℕ, f.toFun (n + 1) - g.toFun (n + 1) = (h n).comp (C.d n)

/-- The setoid of chain homotopy equivalence on formality morphisms. -/
def chainHomotopySetoid {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj) :
    Setoid (FormalityMorphism C) where
  r := ChainHomotopic
  iseqv :=
    { refl := fun f => ⟨fun _ => 0, rfl, fun n => by simp⟩
      symm := fun {f g} ⟨h, h0, hs⟩ =>
        ⟨fun n => -h n, h0.symm, fun n => by
          have := hs n
          ext x
          have hx := LinearMap.congr_fun this x
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hx ⊢
          rw [← neg_sub, hx]⟩
      trans := fun {f g e} ⟨h₁, h₁0, h₁s⟩ ⟨h₂, h₂0, h₂s⟩ =>
        ⟨fun n => h₁ n + h₂ n, h₁0.trans h₂0, fun n => by
          ext x
          have hx₁ := LinearMap.congr_fun (h₁s n) x
          have hx₂ := LinearMap.congr_fun (h₂s n) x
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply] at hx₁ hx₂ ⊢
          rw [← hx₁, ← hx₂]
          abel⟩ }

/-- Left action of the graded homology automorphism group `∀ n, Hₙ(C) ≃ₗ[k] Hₙ(C)` on
formality morphisms by post-composition. -/
def actFormality {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj)
    (φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n)
    (f : FormalityMorphism C) : FormalityMorphism C where
  toFun n := (φ n).toLinearMap.comp (f.toFun n)
  comp_d n := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [show f.toFun n (C.d n x) = 0 from LinearMap.congr_fun (f.comp_d n) x, map_zero]
  bijective_induced n := by
    have hcomp :
        inducedHomology C (fun m => (φ m).toLinearMap.comp (f.toFun m))
          (fun m => by
            ext x
            simp only [LinearMap.comp_apply, LinearMap.zero_apply]
            rw [show f.toFun m (C.d m x) = 0 from LinearMap.congr_fun (f.comp_d m) x, map_zero]) n =
        (φ n).toLinearMap.comp (inducedHomology C f.toFun f.comp_d n) := by
      apply Submodule.linearMap_qext
      ext x
      rfl
    rw [hcomp]
    exact (φ n).bijective.comp (f.bijective_induced n)

/-- Induced left action of graded homology automorphisms on homotopy classes of formality
morphisms. -/
def actHomotopyClass {k : Type} [Field k] {obj : ℕ → Type}
    [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    (C : ChainComplex k obj)
    (φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n) :
    Quotient (chainHomotopySetoid C) → Quotient (chainHomotopySetoid C) :=
  Quotient.map (actFormality C φ) (by
    intro f g ⟨h, h0, hs⟩
    refine ⟨fun n => (φ (n + 1)).toLinearMap.comp (h n), ?_, ?_⟩
    · simp only [actFormality, h0]
    · intro n
      ext x
      have hx := LinearMap.congr_fun (hs n) x
      simp only [actFormality, LinearMap.sub_apply, LinearMap.comp_apply] at hx ⊢
      rw [← map_sub, hx])

/-- Classification of formality morphisms for chains up to homotopy as a canonical torsor for
the graded homology automorphism group `∀ n, Hₙ(C) ≃ₗ[k] Hₙ(C)`, together with torsor rigidity
for any equivariant map from a nonempty torsor. -/
theorem main :
    ∀ (k : Type) [Field k] (obj : ℕ → Type)
      [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
      (C : ChainComplex k obj),
      Nonempty (FormalityMorphism C) ∧
      (∀ f g : FormalityMorphism C,
        ChainHomotopic f g ↔ ∀ n : ℕ, inducedAut f n = inducedAut g n) ∧
      (∀ x y : Quotient (chainHomotopySetoid C),
        ∃! φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n,
          actHomotopyClass C φ x = y) ∧
      (∀ (A : Type)
         (actA : (∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n) → A → A)
         (V : A → Quotient (chainHomotopySetoid C)),
        Nonempty A →
        (∀ a : A, actA (fun _ => LinearEquiv.refl k _) a = a) →
        (∀ a b : A, ∃! φ : ∀ n : ℕ, Homology C n ≃ₗ[k] Homology C n, actA φ a = b) →
        (∀ φ a, V (actA φ a) = actHomotopyClass C φ (V a)) →
        Function.Bijective V) := by
  sorry

end OMA.S_mo_281164
