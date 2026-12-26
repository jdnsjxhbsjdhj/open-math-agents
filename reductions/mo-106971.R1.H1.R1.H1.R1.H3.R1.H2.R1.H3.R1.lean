import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic

-- Credit: @bigdegenenergy

open CategoryTheory AlgebraicTopology Simplicial

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

noncomputable section

/-- Homology of the divided-power bar complex B(Gamma_Z[x_2]) is Z in degree 3 and finite in all other positive degrees. -/
def H1 : Prop :=
  let barStep : List ℕ → (List ℕ →₀ ℤ) := fun l =>
    ∑ i : Fin (l.length - 1),
      ((-1 : ℤ) ^ i.val * (Nat.choose (l[i.val]! + l[i.val + 1]!) l[i.val]! : ℤ)) •
        Finsupp.single (l.take i.val ++ (l[i.val]! + l[i.val + 1]!) :: l.drop (i.val + 2)) 1
  let barDiff : (List ℕ →₀ ℤ) →ₗ[ℤ] (List ℕ →₀ ℤ) :=
    Finsupp.linearCombination ℤ barStep
  let Deg : ℕ → Submodule ℤ (List ℕ →₀ ℤ) := fun k =>
    Finsupp.supported ℤ ℤ { l | (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k }
  let Zk : ℕ → Submodule ℤ (List ℕ →₀ ℤ) := fun k =>
    LinearMap.ker barDiff ⊓ Deg k
  let Bk : ∀ k : ℕ, Submodule ℤ ↥(Zk k) := fun k =>
    ((Deg (k + 1)).map barDiff).comap (Zk k).subtype
  Nonempty ((↥(Zk 3) ⧸ Bk 3) ≃+ ℤ) ∧
  ∀ k : ℕ, 1 ≤ k → k ≠ 3 → Finite (↥(Zk k) ⧸ Bk k)

/-- Eilenberg-MacLane bar equivalence between simplicial integral homology of K(Z, 3) and the divided-power bar complex B(Gamma_Z[x_2]). -/
def H2 : Prop :=
  let K3 : SSet.{0} :=
    { obj := fun n =>
        { c : (⦋3⦌ ⟶ n.unop) → ℤ //
          (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
          (∀ w : ⦋4⦌ ⟶ n.unop,
            ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
      map := fun f => TypeCat.ofHom fun c =>
        ⟨fun v => c.1 (v ≫ f.unop),
          fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
            change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
            rw [hab]))),
          fun w => by
            have h := c.2.2 (w ≫ f.unop)
            simpa [Category.assoc] using h⟩ }
  let barStep : List ℕ → (List ℕ →₀ ℤ) := fun l =>
    ∑ i : Fin (l.length - 1),
      ((-1 : ℤ) ^ i.val * (Nat.choose (l[i.val]! + l[i.val + 1]!) l[i.val]! : ℤ)) •
        Finsupp.single (l.take i.val ++ (l[i.val]! + l[i.val + 1]!) :: l.drop (i.val + 2)) 1
  let barDiff : (List ℕ →₀ ℤ) →ₗ[ℤ] (List ℕ →₀ ℤ) :=
    Finsupp.linearCombination ℤ barStep
  let Deg : ℕ → Submodule ℤ (List ℕ →₀ ℤ) := fun k =>
    Finsupp.supported ℤ ℤ { l | (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k }
  let Zk : ℕ → Submodule ℤ (List ℕ →₀ ℤ) := fun k =>
    LinearMap.ker barDiff ⊓ Deg k
  let Bk : ∀ k : ℕ, Submodule ℤ ↥(Zk k) := fun k =>
    ((Deg (k + 1)).map barDiff).comap (Zk k).subtype
  ∀ k : ℕ, Nonempty ((SSet.homology (C := AddCommGrpCat.{0}) K3 (AddCommGrpCat.of ℤ) k) ≃+ (↥(Zk k) ⧸ Bk k))

theorem main : H1 → H2 → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3
  dsimp only at h1 h2 ⊢
  obtain ⟨⟨e3⟩, hfin⟩ := h1
  constructor
  · obtain ⟨eK3⟩ := h2 3
    exact ⟨eK3.trans e3⟩
  · intro k hk1 hk3
    obtain ⟨eKk⟩ := h2 k
    exact @Finite.of_equiv _ _ (hfin k hk1 hk3) eKk.symm.toEquiv

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
