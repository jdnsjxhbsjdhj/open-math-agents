import OMAReductions.R_mo_198739_R1
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Proof of mo-198739.R1.H2: Solvable Galois closure of degree ≤ 4 points

If a scheme X over Spec Q with a Q-rational basepoint e admits a non-basepoint over a finite
extension L/Q with [L : Q] ≤ 4, then passing to the normal closure K of L in an algebraic
closure of Q gives a finite Galois extension K/Q whose Galois group embeds faithfully into
Equiv.Perm (L →ₐ[ℚ] K), a symmetric group on at most 4 elements (hence solvable). Pulling the
L-point back along the flat surjective morphism Spec K ⟶ Spec L yields a non-basepoint over K.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

namespace OMA.P_mo_198739_R1_H2

private def pairOf (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private def pairRep (i : Fin 3) : Fin 4 × Fin 4 :=
  match i with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)

private lemma pairOf_eq_iff (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) :
    pairOf a b = pairOf c d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
      (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
  revert a b c d hab hcd
  decide

private def pairActFun (σ : Equiv.Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  pairOf (σ (pairRep i).1) (σ (pairRep i).2)

private lemma pairOf_map (σ : Equiv.Perm (Fin 4)) (a b : Fin 4) (hab : a ≠ b) :
    pairOf (σ a) (σ b) = pairActFun σ (pairOf a b) := by
  have hrep : pairOf (pairRep (pairOf a b)).1 (pairRep (pairOf a b)).2 = pairOf a b := by
    revert a b hab; decide
  have hne : (pairRep (pairOf a b)).1 ≠ (pairRep (pairOf a b)).2 := by
    revert a b hab; decide
  have hrel := (pairOf_eq_iff _ _ _ _ hab hne).mp hrep.symm
  rw [pairActFun]
  rw [pairOf_eq_iff _ _ _ _ (σ.injective.ne hab) (σ.injective.ne hne)]
  rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨congrArg σ h1, congrArg σ h2⟩
  · exact Or.inr (Or.inl ⟨congrArg σ h1, congrArg σ h2⟩)
  · exact Or.inr (Or.inr ⟨σ.injective.ne h1, σ.injective.ne h2,
      σ.injective.ne h3, σ.injective.ne h4⟩)

private def pairActEquiv (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 3) where
  toFun := pairActFun σ
  invFun := pairActFun σ⁻¹
  left_inv i := by
    have hne : (pairRep i).1 ≠ (pairRep i).2 := by revert i; decide
    have h1 := pairOf_map σ⁻¹ (σ (pairRep i).1) (σ (pairRep i).2) (σ.injective.ne hne)
    change pairOf (σ⁻¹ (σ (pairRep i).1)) (σ⁻¹ (σ (pairRep i).2)) = pairActFun σ⁻¹ (pairActFun σ i) at h1
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1 ⊢
    rw [← h1]
    fin_cases i <;> rfl
  right_inv i := by
    have hne : (pairRep i).1 ≠ (pairRep i).2 := by revert i; decide
    have h1 := pairOf_map σ (σ⁻¹ (pairRep i).1) (σ⁻¹ (pairRep i).2) (σ⁻¹.injective.ne hne)
    change pairOf (σ (σ⁻¹ (pairRep i).1)) (σ (σ⁻¹ (pairRep i).2)) = pairActFun σ (pairActFun σ⁻¹ i) at h1
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1 ⊢
    rw [← h1]
    fin_cases i <;> rfl

private def pairHom : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun := pairActEquiv
  map_one' := by
    apply Equiv.ext
    intro i
    change pairOf (pairRep i).1 (pairRep i).2 = i
    revert i; decide
  map_mul' σ τ := by
    apply Equiv.ext
    intro i
    change pairOf (σ (τ (pairRep i).1)) (σ (τ (pairRep i).2)) =
      pairActFun σ (pairOf (τ (pairRep i).1) (τ (pairRep i).2))
    have hne : (pairRep i).1 ≠ (pairRep i).2 := by revert i; decide
    exact pairOf_map σ _ _ (τ.injective.ne hne)

private lemma mem_ker_pairHom_vals {σ : Equiv.Perm (Fin 4)} (hσ : σ ∈ pairHom.ker) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3) ∨
    (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 2) ∨
    (σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1) ∨
    (σ 0 = 3 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 0) := by
  have h0 : pairOf (σ 0) (σ 1) = 0 := congrArg (fun e => e 0) hσ
  have h1 : pairOf (σ 0) (σ 2) = 1 := congrArg (fun e => e 1) hσ
  have h2 : pairOf (σ 0) (σ 3) = 2 := congrArg (fun e => e 2) hσ
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have hvals : ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      pairOf a b = 0 → pairOf a c = 1 → pairOf a d = 2 →
      (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
      (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2) ∨
      (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1) ∨
      (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0) := by
    decide
  exact hvals (σ 0) (σ 1) (σ 2) (σ 3) h01 h02 h03 h12 h13 h23 h0 h1 h2

private lemma comm_ker_pairHom (a b : pairHom.ker) : a * b = b * a := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change a.1 (b.1 x) = b.1 (a.1 x)
  rcases mem_ker_pairHom_vals a.2 with
    ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2, a3⟩ <;>
  rcases mem_ker_pairHom_vals b.2 with
    ⟨b0, b1, b2, b3⟩ | ⟨b0, b1, b2, b3⟩ | ⟨b0, b1, b2, b3⟩ | ⟨b0, b1, b2, b3⟩ <;>
  fin_cases x <;> simp [a0, a1, a2, a3, b0, b1, b2, b3]

private lemma isSolvable_perm_fin3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have : Group.IsSolvable (Equiv.Perm.sign (α := Fin 3)).ker := by
    refine Group.isSolvable_of_comm fun a b => ?_
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h : ∀ σ τ : Equiv.Perm (Fin 3),
        Equiv.Perm.sign σ = 1 → Equiv.Perm.sign τ = 1 → (σ * τ) x = (τ * σ) x := by
      revert x; decide
    exact h a.1 b.1 a.2 b.2
  exact Group.isSolvable_of_ker_le_range (Equiv.Perm.sign (α := Fin 3)).ker.subtype
    Equiv.Perm.sign (by simp [Subgroup.range_subtype])

private lemma isSolvable_perm_fin4 : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have : Group.IsSolvable pairHom.ker := Group.isSolvable_of_comm comm_ker_pairHom
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm_fin3
  exact Group.isSolvable_of_ker_le_range pairHom.ker.subtype pairHom
    (by simp [Subgroup.range_subtype])

private lemma isSolvable_perm_of_card_le_four {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ 4) : Group.IsSolvable (Equiv.Perm α) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let emb : α ↪ Fin 4 := e.toEmbedding.trans (Fin.castLEEmb hcard)
  let eqv : α ≃ Subtype (· ∈ Set.range emb) := Equiv.ofInjective emb emb.injective
  let φ : Equiv.Perm α →* Equiv.Perm (Fin 4) := Equiv.Perm.extendDomainHom eqv
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := isSolvable_perm_fin4
  exact Group.isSolvable_of_isSolvable_injective (f := φ) (Equiv.Perm.extendDomainHom_injective eqv)

private lemma isSolvable_gal_of_normalClosure_le_four
    (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hdeg : Module.finrank ℚ L ≤ 4) :
    let K := IntermediateField.normalClosure ℚ L (AlgebraicClosure ℚ)
    Group.IsSolvable (K ≃ₐ[ℚ] K) := by
  intro K
  classical
  have hcard_alg : Fintype.card (L →ₐ[ℚ] AlgebraicClosure ℚ) = Module.finrank ℚ L :=
    AlgHom.card ℚ L (AlgebraicClosure ℚ)
  let liftHom : (L →ₐ[ℚ] K) → (L →ₐ[ℚ] AlgebraicClosure ℚ) := fun φ => K.val.comp φ
  have hlift_inj : Function.Injective liftHom := by
    intro φ₁ φ₂ h
    ext x
    exact AlgHom.congr_fun h x
  have : Finite (L →ₐ[ℚ] K) := Finite.of_injective liftHom hlift_inj
  let _ : Fintype (L →ₐ[ℚ] K) := Fintype.ofFinite _
  have hcard : Fintype.card (L →ₐ[ℚ] K) ≤ 4 := by
    calc Fintype.card (L →ₐ[ℚ] K)
        ≤ Fintype.card (L →ₐ[ℚ] AlgebraicClosure ℚ) := Fintype.card_le_of_injective liftHom hlift_inj
      _ = Module.finrank ℚ L := hcard_alg
      _ ≤ 4 := hdeg
  let act : (K ≃ₐ[ℚ] K) →* Equiv.Perm (L →ₐ[ℚ] K) :=
    { toFun := fun σ =>
        { toFun := fun φ => σ.toAlgHom.comp φ
          invFun := fun φ => σ.symm.toAlgHom.comp φ
          left_inv := fun φ => by ext x; simp
          right_inv := fun φ => by ext x; simp }
      map_one' := by ext φ x; rfl
      map_mul' := fun σ τ => by ext φ x; rfl }
  have hact_inj : Function.Injective act := by
    intro σ₁ σ₂ h
    have hfix : ∀ φ : L →ₐ[ℚ] K, ∀ y : L, (σ₁ (φ y) : AlgebraicClosure ℚ) = (σ₂ (φ y) : AlgebraicClosure ℚ) := by
      intro φ y
      have h' : act σ₁ φ = act σ₂ φ := congrArg (fun g => g φ) h
      have hy : σ₁ (φ y) = σ₂ (φ y) := AlgHom.congr_fun h' y
      exact congrArg Subtype.val hy
    let E : IntermediateField ℚ (AlgebraicClosure ℚ) :=
      { carrier := {x : AlgebraicClosure ℚ | ∃ hx : x ∈ K, (σ₁ ⟨x, hx⟩ : AlgebraicClosure ℚ) = (σ₂ ⟨x, hx⟩ : AlgebraicClosure ℚ)}
        mul_mem' := by
          rintro a b ⟨ha, hae⟩ ⟨hb, hbe⟩
          refine ⟨K.mul_mem ha hb, ?_⟩
          have hm : (⟨a * b, K.mul_mem ha hb⟩ : K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [hm, map_mul, map_mul]
          change (σ₁ ⟨a, ha⟩ : AlgebraicClosure ℚ) * (σ₁ ⟨b, hb⟩ : AlgebraicClosure ℚ) =
            (σ₂ ⟨a, ha⟩ : AlgebraicClosure ℚ) * (σ₂ ⟨b, hb⟩ : AlgebraicClosure ℚ)
          rw [hae, hbe]
        one_mem' := ⟨K.one_mem, by change (σ₁ 1 : AlgebraicClosure ℚ) = (σ₂ 1 : AlgebraicClosure ℚ); simp⟩
        add_mem' := by
          rintro a b ⟨ha, hae⟩ ⟨hb, hbe⟩
          refine ⟨K.add_mem ha hb, ?_⟩
          have ha' : (⟨a + b, K.add_mem ha hb⟩ : K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [ha', map_add, map_add]
          change (σ₁ ⟨a, ha⟩ : AlgebraicClosure ℚ) + (σ₁ ⟨b, hb⟩ : AlgebraicClosure ℚ) =
            (σ₂ ⟨a, ha⟩ : AlgebraicClosure ℚ) + (σ₂ ⟨b, hb⟩ : AlgebraicClosure ℚ)
          rw [hae, hbe]
        zero_mem' := ⟨K.zero_mem, by change (σ₁ 0 : AlgebraicClosure ℚ) = (σ₂ 0 : AlgebraicClosure ℚ); simp⟩
        inv_mem' := by
          rintro a ⟨ha, hae⟩
          refine ⟨K.inv_mem ha, ?_⟩
          have hi : (⟨a⁻¹, K.inv_mem ha⟩ : K) = (⟨a, ha⟩ : K)⁻¹ := rfl
          rw [hi, map_inv₀, map_inv₀]
          change (σ₁ ⟨a, ha⟩ : AlgebraicClosure ℚ)⁻¹ = (σ₂ ⟨a, ha⟩ : AlgebraicClosure ℚ)⁻¹
          rw [hae]
        algebraMap_mem' := by
          intro q
          refine ⟨K.algebraMap_mem q, ?_⟩
          have hq : (⟨algebraMap ℚ (AlgebraicClosure ℚ) q, K.algebraMap_mem q⟩ : K) = algebraMap ℚ K q := rfl
          rw [hq, AlgEquiv.commutes, AlgEquiv.commutes] }
    have hKE : K ≤ E := by
      rw [normalClosure_le_iff]
      intro f x hx
      rcases hx with ⟨y, rfl⟩
      let φ : L →ₐ[ℚ] K := f.codRestrict K.toSubalgebra (fun z => AlgHom.fieldRange_le_normalClosure f ⟨z, rfl⟩)
      refine ⟨AlgHom.fieldRange_le_normalClosure f ⟨y, rfl⟩, ?_⟩
      exact hfix φ y
    ext x
    rcases hKE x.2 with ⟨_, hxe⟩
    exact hxe
  have : Group.IsSolvable (Equiv.Perm (L →ₐ[ℚ] K)) := isSolvable_perm_of_card_le_four hcard
  exact Group.isSolvable_of_isSolvable_injective hact_inj

end OMA.P_mo_198739_R1_H2

theorem OMA.solution : OMA.R_mo_198739_R1.H2 := by
  dsimp only [OMA.R_mo_198739_R1.H2]
  intro X e he ⟨L, hFieldL, hAlgL, hFinL, hDegL, q, hqHom, hqNe⟩
  let Ω := AlgebraicClosure ℚ
  let K : Type := IntermediateField.normalClosure ℚ L Ω
  have : FiniteDimensional ℚ K := inferInstance
  have : IsNormalClosure ℚ L K := Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ K := IsNormalClosure.normal (F := ℚ) (K := L) (L := K)
  have : IsGalois ℚ K := {}
  have hSolv : Group.IsSolvable (K ≃ₐ[ℚ] K) :=
    OMA.P_mo_198739_R1_H2.isSolvable_gal_of_normalClosure_le_four L hDegL
  let f0 : L →ₐ[ℚ] Ω := IsAlgClosed.lift
  let embL : L →ₐ[ℚ] K :=
    f0.codRestrict (IntermediateField.normalClosure ℚ L Ω).toSubalgebra
      (fun z => AlgHom.fieldRange_le_normalClosure f0 ⟨z, rfl⟩)
  let j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of L) :=
    Spec.map (CommRingCat.ofHom embL.toRingHom)
  have hflat : Flat j := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ : Algebra L K := embL.toRingHom.toAlgebra
    exact inferInstanceAs (Module.Flat L K)
  have hsurj : Surjective j := ⟨Function.surjective_to_subsingleton _⟩
  have hepi : Epi j := AlgebraicGeometry.Flat.epi_of_flat_of_surjective j
  have hs_comp : j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ K)) := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact congrArg Subtype.val (embL.commutes x)
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hSolv, j ≫ q, ?_, ?_⟩
  · rw [Category.assoc, hqHom, hs_comp]
  · intro heq
    have hcomp : j ≫ q = j ≫ (Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) ≫ e) := by
      rw [← Category.assoc, hs_comp]
      exact heq
    exact hqNe ((cancel_epi j).mp hcomp)
