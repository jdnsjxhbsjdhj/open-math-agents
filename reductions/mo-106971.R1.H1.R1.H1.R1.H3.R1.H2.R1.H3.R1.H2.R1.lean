import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib.LinearAlgebra.Finsupp.Supported

-- Credit: @bigdegenenergy

open CategoryTheory AlgebraicTopology Simplicial

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

noncomputable section

private def K3 : SSet.{0} where
  obj n :=
    { c : (⦋3⦌ ⟶ n.unop) → ℤ //
      (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
      (∀ w : ⦋4⦌ ⟶ n.unop,
        ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
  map f := TypeCat.ofHom fun c =>
    ⟨fun v => c.1 (v ≫ f.unop),
      fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
        change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
        rw [hab]))),
      fun w => by
        have h := c.2.2 (w ≫ f.unop)
        simpa [Category.assoc] using h⟩

private abbrev Z := AddCommGrpCat.of ℤ

private abbrev KHom (k : ℕ) := SSet.homology (C := AddCommGrpCat.{0}) K3 Z k

private def barStep (l : List ℕ) : List ℕ →₀ ℤ :=
  ∑ i : Fin (l.length - 1),
    ((-1 : ℤ) ^ i.val * (Nat.choose (l[i.val]! + l[i.val + 1]!) l[i.val]! : ℤ)) •
      Finsupp.single (l.take i.val ++ (l[i.val]! + l[i.val + 1]!) :: l.drop (i.val + 2)) 1

private def barDiff : (List ℕ →₀ ℤ) →ₗ[ℤ] (List ℕ →₀ ℤ) :=
  Finsupp.linearCombination ℤ barStep

private def words (k : ℕ) : Set (List ℕ) :=
  { l | (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k }

private def deg (k : ℕ) : Submodule ℤ (List ℕ →₀ ℤ) := Finsupp.supported ℤ ℤ (words k)

private def cycles (k : ℕ) : Submodule ℤ (List ℕ →₀ ℤ) := LinearMap.ker barDiff ⊓ deg k

private def boundaries (k : ℕ) : Submodule ℤ ↥(cycles k) :=
  ((deg (k + 1)).map barDiff).comap (cycles k).subtype

private abbrev BarH (k : ℕ) := ↥(cycles k) ⧸ boundaries k

-- Each letter adds one to the degree of its chain in the preceding bar.
private def barWeight {A : Type} (weight : A → ℕ) (l : List A) : ℕ :=
  (l.map fun a => weight a + 1).sum

private def shuffle {A : Type} (weight : A → ℕ) (l r : List A) :
    List (List A × ℤ) := match l, r with
  | [], l => [(l, 1)]
  | a :: as, [] => [(a :: as, 1)]
  | a :: as, b :: bs =>
    let sign := (-1 : ℤ) ^ (barWeight weight (a :: as) * (weight b + 1))
    ((shuffle weight as (b :: bs)).map fun (l, c) => (a :: l, c)) ++
      ((shuffle weight (a :: as) bs).map fun (l, c) => (b :: l, sign * c))
termination_by l.length + r.length
decreasing_by all_goals simp_wf

private def barBoundary {A : Type} (weight : A → ℕ) (d : A → List (A × ℤ))
    (mul : A → A → List (A × ℤ)) (l : List A) : List (List A × ℤ) := match l with
  | [] => []
  | a :: tail =>
    let sign := (-1 : ℤ) ^ weight a
    let internal := (d a).map fun (b, c) => (b :: tail, -c)
    let suffix := (barBoundary weight d mul tail).map fun (l, c) => (a :: l, -sign * c)
    let merge := match tail with
      | [] => []
      | b :: bs => (mul a b).map fun (p, c) => (p :: bs, sign * c)
    internal ++ suffix ++ merge

private abbrev GroupBar := List ℤ
private abbrev DoubleBar := List GroupBar
private abbrev TripleBar := List DoubleBar

private def groupWeight₁ : GroupBar → ℕ := barWeight (fun _ : ℤ => 0)

private def groupWeight₂ : DoubleBar → ℕ := barWeight groupWeight₁

private def groupWeight₃ : TripleBar → ℕ := barWeight groupWeight₂

private def augmentationMul (a b : ℤ) : List (ℤ × ℤ) :=
  (if a + b = 0 then [] else [(a + b, 1)]) ++ [(a, -1), (b, -1)]

private def groupDifferential₁ : GroupBar → List (GroupBar × ℤ) :=
  barBoundary (fun _ : ℤ => 0) (fun _ => []) augmentationMul

private def groupDifferential₂ : DoubleBar → List (DoubleBar × ℤ) :=
  barBoundary groupWeight₁ groupDifferential₁ (shuffle (fun _ : ℤ => 0))

private def groupDifferential₃ : TripleBar → List (TripleBar × ℤ) :=
  barBoundary groupWeight₂ groupDifferential₂ (shuffle groupWeight₁)

private def tripleDiff : (TripleBar →₀ ℤ) →ₗ[ℤ] (TripleBar →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun l => ((groupDifferential₃ l).map
    fun (r, c) => Finsupp.single r c).sum

private def tripleDeg (k : ℕ) : Submodule ℤ (TripleBar →₀ ℤ) :=
  Finsupp.supported ℤ ℤ { l | groupWeight₃ l = k ∧
    ∀ u ∈ l, u ≠ [] ∧ ∀ v ∈ u, v ≠ [] ∧ ∀ a ∈ v, a ≠ 0 }

private def tripleCycles (k : ℕ) : Submodule ℤ (TripleBar →₀ ℤ) :=
  LinearMap.ker tripleDiff ⊓ tripleDeg k

private def tripleBoundaries (k : ℕ) : Submodule ℤ ↥(tripleCycles k) :=
  ((tripleDeg (k + 1)).map tripleDiff).comap (tripleCycles k).subtype

private abbrev TripleH (k : ℕ) := ↥(tripleCycles k) ⧸ tripleBoundaries k

/-- The comparison in degrees zero through three. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 3 → Nonempty (KHom k ≃+ BarH k)

/-- The Cartan comparison with the third reduced bar of the integral group ring of ℤ.
The group ring bar uses the augmentation ideal basis indexed by nonzero integers.
Its basis element indexed by a is the group ring element t to the power a minus one. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → Nonempty (KHom k ≃+ TripleH k)

/-- Comparison of the iterated group ring bar with the divided power bar.
The projection keeps the terms in which every innermost bar is a singleton.
It sends each middle bar to its length and multiplies the coefficient by
the product of the integers in the singletons. A section uses the singleton
with entry one throughout. Filter the kernel by the sum of the outer bar
length and all middle bar lengths. On the associated graded, only the
innermost differential survives. -/
def H3 : Prop := ∀ k : ℕ, 4 ≤ k → Nonempty (TripleH k ≃+ BarH k)

theorem main : H1 → H2 → H3 → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro hLow hTop hBar
  change ∀ k : ℕ, Nonempty (KHom k ≃+ BarH k)
  intro k
  by_cases hk : k ≤ 3
  · exact hLow k hk
  · have hk' : 4 ≤ k := by omega
    obtain ⟨e⟩ := hTop k hk'
    obtain ⟨f⟩ := hBar k hk'
    exact ⟨e.trans f⟩

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
