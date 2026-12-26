import Mathlib

/-!
# Equivariant version of cyclic versus de Rham (co)homology of commutative algebras

Source: https://mathoverflow.net/questions/157344

Given a commutative algebra `A` over `ℂ` equipped with a derivation action of an Abelian Lie
algebra `G`, Connes's theorem expresses the non-equivariant cyclic cohomology `HC^k(A)` as the
direct sum of `ker (dᵀ : (Ω^k(A))* → (Ω^{k-1}(A))*)` and the de Rham homology groups
`H_{k-2}^{dR}(A) ⊕ H_{k-4}^{dR}(A) ⊕ ...`. The question asks whether this relation still holds
when both sides are replaced by their `G`-equivariant (`G`-invariant) versions, with the
polynomial ring `A = ℂ[x_1, ..., x_n]` over `ℂ^n` as the primary example.

Conventions:
* `PolyAlg n = MvPolynomial (Fin n) ℂ` is the polynomial ring over `ℂ^n`.
* `G` is an Abelian Lie algebra over `ℂ` acting on `PolyAlg n` via commuting `ℂ`-derivations
  `act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)`.
* `CyclicCochainG act k` is the `ℂ`-subspace of `G`-invariant cyclic `(k + 1)`-multilinear
  functionals `φ : (Fin (k + 1) → PolyAlg n) → ℂ`, with Hochschild coboundary `hochschildB`,
  yielding `G`-invariant cyclic cohomology `HC_G act k`.
* Algebraic `k`-forms on `ℂ^n` are represented on the standard basis by alternating functions
  `(Fin k → Fin n) → PolyAlg n`; `altProj n k` is the alternating projection, so `k`-currents
  `(Ω^k)*` are linear functionals satisfying `α ∘ altProj n k = α`. `CurrentG act k` is the
  subspace of `G`-invariant `k`-currents under the Lie derivative `lieDerivForm`, with transpose
  de Rham differential `dTranspose`, yielding `kerDTransposeG act k` and `HdR_G act j`.
* `DeRhamRHS act k` is the direct sum `ker(dᵀ_k) ⊕ H_{k-2}^{dR,G} ⊕ H_{k-4}^{dR,G} ⊕ ...`.
-/

namespace OMA.S_mo_157344

/-- The polynomial algebra `ℂ[x_1, ..., x_n]` over `ℂ^n`. -/
abbrev PolyAlg (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

/-- Raw `(k + 1)`-ary `ℂ`-valued functions on `PolyAlg n`. -/
abbrev RawCochain (n k : ℕ) : Type := (Fin (k + 1) → PolyAlg n) → ℂ

/-- Multilinearity over `ℂ` in every argument. -/
def IsMultilinear {n k : ℕ} (φ : RawCochain n k) : Prop :=
  (∀ (a : Fin (k + 1) → PolyAlg n) (i : Fin (k + 1)) (x y : PolyAlg n),
    φ (Function.update a i (x + y)) =
      φ (Function.update a i x) + φ (Function.update a i y)) ∧
  (∀ (a : Fin (k + 1) → PolyAlg n) (i : Fin (k + 1)) (c : ℂ) (x : PolyAlg n),
    φ (Function.update a i (c • x)) = c * φ (Function.update a i x))

/-- A `k`-cochain is cyclic if cyclic permutation multiplies it by `(-1)^k`. -/
def IsCyclic {n k : ℕ} (φ : RawCochain n k) : Prop :=
  ∀ a : Fin (k + 1) → PolyAlg n,
    φ (fun i => a (i - 1)) = (-1 : ℂ) ^ k * φ a

/-- A `k`-cochain is `G`-invariant if every derivation `act X` annihilates it by Leibniz rule. -/
def IsGInvCochain {n k : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (φ : RawCochain n k) : Prop :=
  ∀ (X : G) (a : Fin (k + 1) → PolyAlg n),
    ∑ i : Fin (k + 1), φ (Function.update a i (act X (a i))) = 0

/-- The `ℂ`-subspace `C_λ^k(A)^G` of `G`-invariant cyclic multilinear `k`-cochains. -/
def CyclicCochainG {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (k : ℕ) :
    Submodule ℂ (RawCochain n k) where
  carrier := {φ | IsMultilinear φ ∧ IsCyclic φ ∧ IsGInvCochain act φ}
  zero_mem' :=
    ⟨⟨fun _ _ _ _ => (add_zero (0 : ℂ)).symm, fun _ _ c _ => (mul_zero c).symm⟩,
     fun _ => (mul_zero ((-1 : ℂ) ^ k)).symm,
     fun _ _ => Finset.sum_const_zero⟩
  add_mem' := fun {φ ψ} hφ hψ =>
    ⟨⟨fun a i x y =>
        Eq.trans (congrArg₂ (· + ·) (hφ.1.1 a i x y) (hψ.1.1 a i x y))
          (add_add_add_comm _ _ _ _),
      fun a i c x =>
        Eq.trans (congrArg₂ (· + ·) (hφ.1.2 a i c x) (hψ.1.2 a i c x))
          (mul_add c _ _).symm⟩,
     fun a => Eq.trans (congrArg₂ (· + ·) (hφ.2.1 a) (hψ.2.1 a))
        (mul_add ((-1 : ℂ) ^ k) (φ a) (ψ a)).symm,
     fun X a => Eq.trans Finset.sum_add_distrib
        (Eq.trans (congrArg₂ (· + ·) (hφ.2.2 X a) (hψ.2.2 X a)) (add_zero 0))⟩
  smul_mem' := fun c {φ} hφ =>
    ⟨⟨fun a i x y =>
        Eq.trans (congrArg (c * ·) (hφ.1.1 a i x y)) (mul_add c _ _),
      fun a i d x =>
        Eq.trans (congrArg (c * ·) (hφ.1.2 a i d x)) (mul_left_comm c d _)⟩,
     fun a => Eq.trans (congrArg (c * ·) (hφ.2.1 a)) (mul_left_comm c ((-1 : ℂ) ^ k) (φ a)),
     fun X a => Eq.trans (Finset.mul_sum _ _ c).symm
        (Eq.trans (congrArg (c * ·) (hφ.2.2 X a)) (mul_zero c))⟩

/-- Face map multiplying adjacent entries `i` and `i + 1`. -/
noncomputable def faceMap {n k : ℕ} (i : Fin (k + 1)) (a : Fin (k + 2) → PolyAlg n) :
    Fin (k + 1) → PolyAlg n :=
  fun j =>
    if (j : ℕ) < (i : ℕ) then a j.castSucc
    else if (j : ℕ) = (i : ℕ) then a i.castSucc * a i.succ
    else a j.succ

/-- Wrap-around face map multiplying the last entry and the first entry. -/
noncomputable def lastFaceMap {n k : ℕ} (a : Fin (k + 2) → PolyAlg n) : Fin (k + 1) → PolyAlg n :=
  fun j =>
    if (j : ℕ) = 0 then a (Fin.last (k + 1)) * a 0 else a j.castSucc

/-- The Hochschild coboundary `b : RawCochain n k →ₗ[ℂ] RawCochain n (k + 1)`. -/
noncomputable def hochschildB (n k : ℕ) : RawCochain n k →ₗ[ℂ] RawCochain n (k + 1) where
  toFun φ a :=
    (∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * φ (faceMap i a)) +
      (-1 : ℂ) ^ (k + 1) * φ (lastFaceMap a)
  map_add' _ _ := funext fun _ =>
    Eq.trans
      (congrArg₂ (· + ·)
        (Eq.trans
          (Finset.sum_congr rfl fun i _ => mul_add ((-1 : ℂ) ^ (i : ℕ)) _ _)
          Finset.sum_add_distrib)
        (mul_add ((-1 : ℂ) ^ (k + 1)) _ _))
      (add_add_add_comm _ _ _ _)
  map_smul' c _ := funext fun _ =>
    Eq.trans
      (congrArg₂ (· + ·)
        (Eq.trans
          (Finset.sum_congr rfl fun i _ => (mul_left_comm c ((-1 : ℂ) ^ (i : ℕ)) _).symm)
          (Finset.mul_sum _ _ c).symm)
        (mul_left_comm c ((-1 : ℂ) ^ (k + 1)) _).symm)
      (mul_add c _ _).symm

/-- The `ℂ`-subspace `Z_λ^k(A)^G` of `G`-invariant cyclic `k`-cocycles. -/
noncomputable def cyclicCocycleG {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (k : ℕ) :
    Submodule ℂ (RawCochain n k) :=
  CyclicCochainG act k ⊓ LinearMap.ker (hochschildB n k)

/-- The `ℂ`-subspace `B_λ^k(A)^G` of `G`-invariant cyclic `k`-coboundaries. -/
noncomputable def cyclicCoboundaryG {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) :
    (k : ℕ) → Submodule ℂ (RawCochain n k)
  | 0 => ⊥
  | k + 1 => Submodule.map (hochschildB n k) (CyclicCochainG act k)

/-- `G`-invariant cyclic cohomology `HC_G^k(A) = Z_λ^k(A)^G / B_λ^k(A)^G`. -/
abbrev HC_G {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (k : ℕ) : Type :=
  cyclicCocycleG act k ⧸
    (cyclicCoboundaryG act k).comap (cyclicCocycleG act k).subtype

/-- Coordinate tensor space `(Fin k → Fin n) → PolyAlg n` containing algebraic `k`-forms. -/
abbrev FormSpace (n k : ℕ) : Type := (Fin k → Fin n) → PolyAlg n

/-- The alternating projection onto `Ω^k(ℂ[x_1, ..., x_n])`. -/
noncomputable def altProj (n k : ℕ) : FormSpace n k →ₗ[ℂ] FormSpace n k where
  toFun ω v :=
    ((Nat.factorial k : ℂ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) • ω (v ∘ σ)
  map_add' _ _ := funext fun _ =>
    Eq.trans
      (congrArg (((Nat.factorial k : ℂ)⁻¹) • ·)
        (Eq.trans
          (Finset.sum_congr rfl fun σ _ => smul_add (((Equiv.Perm.sign σ : ℤ) : ℂ)) _ _)
          Finset.sum_add_distrib))
      (smul_add ((Nat.factorial k : ℂ)⁻¹) _ _)
  map_smul' c _ := funext fun _ =>
    Eq.trans
      (congrArg (((Nat.factorial k : ℂ)⁻¹) • ·)
        (Eq.trans
          (Finset.sum_congr rfl fun σ _ => smul_comm (((Equiv.Perm.sign σ : ℤ) : ℂ)) c _)
          (Finset.smul_sum).symm))
      (smul_comm ((Nat.factorial k : ℂ)⁻¹) c _)

/-- The exterior derivative `d : FormSpace n k →ₗ[ℂ] FormSpace n (k + 1)`. -/
noncomputable def dForm (n k : ℕ) : FormSpace n k →ₗ[ℂ] FormSpace n (k + 1) where
  toFun ω v :=
    ∑ i : Fin (k + 1),
      (-1 : ℂ) ^ (i : ℕ) • MvPolynomial.pderiv (v i) (ω (v ∘ i.succAbove))
  map_add' _ _ := funext fun v =>
    Eq.trans
      (Finset.sum_congr rfl fun i _ =>
        Eq.trans
          (congrArg ((-1 : ℂ) ^ (i : ℕ) • ·) ((MvPolynomial.pderiv (v i)).map_add _ _))
          (smul_add ((-1 : ℂ) ^ (i : ℕ)) _ _))
      Finset.sum_add_distrib
  map_smul' c _ := funext fun v =>
    Eq.trans
      (Finset.sum_congr rfl fun i _ =>
        Eq.trans
          (congrArg ((-1 : ℂ) ^ (i : ℕ) • ·) ((MvPolynomial.pderiv (v i)).map_smul c _))
          (smul_comm ((-1 : ℂ) ^ (i : ℕ)) c _))
      Finset.smul_sum.symm

/-- Lie derivative of an algebraic `k`-form along a `ℂ`-derivation `D` of `PolyAlg n`. -/
noncomputable def lieDerivForm (n k : ℕ) (D : Derivation ℂ (PolyAlg n) (PolyAlg n))
    (ω : FormSpace n k) : FormSpace n k :=
  fun v =>
    D (ω v) +
      ∑ i : Fin k, ∑ j : Fin n,
        MvPolynomial.pderiv (v i) (D (MvPolynomial.X j)) * ω (Function.update v i j)

/-- Linear functionals on `FormSpace n k`. -/
abbrev RawCurrent (n k : ℕ) : Type := FormSpace n k →ₗ[ℂ] ℂ

/-- A `G`-invariant `k`-current: an alternating linear functional on `Ω^k` invariant under `G`. -/
noncomputable def CurrentG {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (k : ℕ) :
    Submodule ℂ (RawCurrent n k) where
  carrier :=
    {α | (∀ ω : FormSpace n k, α (altProj n k ω) = α ω) ∧
         (∀ (X : G) (ω : FormSpace n k), α (lieDerivForm n k (act X) ω) = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun {_ _} hα hβ =>
    ⟨fun ω => congrArg₂ (· + ·) (hα.1 ω) (hβ.1 ω),
     fun X ω => Eq.trans (congrArg₂ (· + ·) (hα.2 X ω) (hβ.2 X ω)) (add_zero 0)⟩
  smul_mem' := fun c {_} hα =>
    ⟨fun ω => congrArg (c * ·) (hα.1 ω),
     fun X ω => Eq.trans (congrArg (c * ·) (hα.2 X ω)) (mul_zero c)⟩

/-- Transpose of the de Rham differential `dᵀ : RawCurrent n (k + 1) →ₗ[ℂ] RawCurrent n k`. -/
noncomputable def dTranspose (n k : ℕ) : RawCurrent n (k + 1) →ₗ[ℂ] RawCurrent n k where
  toFun α := α.comp (dForm n k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The kernel `ker(dᵀ_k)` inside `G`-invariant `k`-currents `(Ω^k)*^G`. -/
noncomputable def kerDTransposeG {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) :
    (k : ℕ) → Submodule ℂ (RawCurrent n k)
  | 0 => CurrentG act 0
  | k + 1 => CurrentG act (k + 1) ⊓ LinearMap.ker (dTranspose n k)

/-- The image `im(dᵀ_{j+1})` of `G`-invariant `(j + 1)`-currents under `dᵀ`. -/
noncomputable def imDTransposeG {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (j : ℕ) :
    Submodule ℂ (RawCurrent n j) :=
  Submodule.map (dTranspose n j) (CurrentG act (j + 1))

/-- `G`-invariant de Rham homology `H_j^{dR,G}(A) = ker(dᵀ_j) / im(dᵀ_{j+1})`. -/
abbrev HdR_G {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (j : ℕ) : Type :=
  kerDTransposeG act j ⧸
    (imDTransposeG act j).comap (kerDTransposeG act j).subtype

/-- The de Rham direct-sum right-hand side `ker(dᵀ_k) ⊕ H_{k-2}^{dR,G} ⊕ H_{k-4}^{dR,G} ⊕ ...`. -/
abbrev DeRhamRHS {n : ℕ} {G : Type} [AddCommGroup G] [Module ℂ G]
    (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)) (k : ℕ) : Type :=
  kerDTransposeG act k × (∀ i : Fin (k / 2), HdR_G act (k - 2 * (i.1 + 1)))

/-- Does the Connes relation between cyclic cohomology and de Rham homology hold in the
`G`-equivariant setting for every polynomial algebra `ℂ[x_1, ..., x_n]` and Abelian Lie algebra
`G` acting by commuting derivations? -/
theorem main :
    ∀ (n : ℕ) (G : Type) [LieRing G] [LieAlgebra ℂ G] [IsLieAbelian G]
      (act : G →ₗ[ℂ] Derivation ℂ (PolyAlg n) (PolyAlg n)),
      (∀ (X Y : G) (f : PolyAlg n), act X (act Y f) = act Y (act X f)) →
      ∀ k : ℕ, Nonempty (HC_G act k ≃ₗ[ℂ] DeRhamRHS act k) := by
  sorry

end OMA.S_mo_157344
