import OMAStatements.S_mo_319053
import Mathlib

namespace OMA_Helpers
open TensorProduct OMA.S_mo_319053

section
variable (k A : Type) [Field k] [Ring A] [Algebra k A]

lemma b1_tmul (a b : A) : b1 k A (a ⊗ₜ b) = a * b - b * a := by
  simp [b1]

lemma le_ker : hochB k A ⊔ cyc k A ≤ LinearMap.ker (b1 k A) := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, b, c, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, b1_tmul, mul_assoc]
    abel
  · rintro _ ⟨a, b, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, b1_tmul]
    abel

/-- the class modulo boundaries and cyclic relations -/
noncomputable def q : A ⊗[k] A →ₗ[k] (A ⊗[k] A) ⧸ (hochB k A ⊔ cyc k A) :=
  (hochB k A ⊔ cyc k A).mkQ

lemma q_hoch (a b c : A) :
    q k A (a ⊗ₜ (b * c)) - q k A ((c * a) ⊗ₜ b) = q k A ((a * b) ⊗ₜ c) := by
  have h : q k A ((a * b) ⊗ₜ c - a ⊗ₜ (b * c) + (c * a) ⊗ₜ b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_sup_left (Submodule.subset_span ⟨a, b, c, rfl⟩))
  rw [map_add, map_sub] at h
  rw [← sub_eq_zero, ← neg_eq_zero, ← h]
  abel

lemma q_cyc (a b : A) : q k A (a ⊗ₜ b) = - q k A (b ⊗ₜ a) := by
  have h : q k A (a ⊗ₜ b + b ⊗ₜ a) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, rfl⟩))
  rw [map_add] at h
  exact eq_neg_of_add_eq_zero_left h

lemma q_one (a : A) : q k A (a ⊗ₜ 1) = 0 := by
  have h := q_hoch k A a 1 1
  simp only [one_mul, mul_one, sub_self] at h
  exact h.symm

end

section
variable (k X : Type) [Field k]

/-- words -/
noncomputable def W : FreeMonoid X →* FreeAlgebra k X := FreeMonoid.lift (FreeAlgebra.ι k)

/-- word of a list -/
noncomputable def L (l : List X) : FreeAlgebra k X := W k X (FreeMonoid.ofList l)

lemma L_append (l m : List X) : L k X (l ++ m) = L k X l * L k X m := by
  simp [L, FreeMonoid.ofList_append]

/-- deconcatenation -/
noncomputable def h (l : List X) :
    (FreeAlgebra k X ⊗[k] FreeAlgebra k X) ⧸ (hochB k (FreeAlgebra k X) ⊔ cyc k (FreeAlgebra k X)) :=
  ∑ j ∈ Finset.range l.length, q k _ (L k X (l.take j) ⊗ₜ L k X (l.drop j))

lemma h_append (u v : List X) : h k X (u ++ v) =
    ∑ j ∈ Finset.range u.length, q k _ (L k X (u.take j) ⊗ₜ (L k X (u.drop j) * L k X v)) +
    ∑ j ∈ Finset.range v.length, q k _ ((L k X u * L k X (v.take j)) ⊗ₜ L k X (v.drop j)) := by
  unfold h
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ u.length := (Finset.mem_range.1 hj).le
    rw [List.take_append_of_le_length hj', List.drop_append_of_le_length hj', L_append]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.take_length_add_append, List.drop_length_add_append, L_append]

lemma h_comm (u v : List X) : h k X (u ++ v) - h k X (v ++ u) =
    ((u.length + v.length : ℕ) : k) • q k _ (L k X u ⊗ₜ L k X v) := by
  have e1 : ∀ u v : List X,
      ∑ j ∈ Finset.range u.length, q k _ (L k X (u.take j) ⊗ₜ (L k X (u.drop j) * L k X v)) -
      ∑ j ∈ Finset.range u.length, q k _ ((L k X v * L k X (u.take j)) ⊗ₜ L k X (u.drop j)) =
      (u.length : k) • q k _ (L k X u ⊗ₜ L k X v) := by
    intro u v
    rw [← Finset.sum_sub_distrib]
    have : ∀ j ∈ Finset.range u.length,
        q k _ (L k X (u.take j) ⊗ₜ (L k X (u.drop j) * L k X v)) -
        q k _ ((L k X v * L k X (u.take j)) ⊗ₜ L k X (u.drop j)) =
        q k _ (L k X u ⊗ₜ L k X v) := by
      intro j _
      rw [q_hoch, ← L_append, List.take_append_drop]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have h1 := e1 u v
  have h2 := e1 v u
  rw [q_cyc k _ (L k X v), smul_neg] at h2
  rw [h_append, h_append, Nat.cast_add, add_smul, ← h1, ← neg_eq_iff_eq_neg.2 h2]
  abel

lemma key [CharZero k] : ∃ g : FreeAlgebra k X →ₗ[k] _, g ∘ₗ b1 k (FreeAlgebra k X) = q k _ := by
  let B := FreeAlgebra.basisFreeMonoid k X
  have hB : ∀ l, B l = L k X (FreeMonoid.toList l) := by
    intro l
    simp [B, L, W, FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  let g := B.constr k (fun l => ((FreeMonoid.toList l).length : k)⁻¹ • h k X (FreeMonoid.toList l))
  have hg : ∀ l : List X, g (L k X l) = ((l.length : ℕ) : k)⁻¹ • h k X l := by
    intro l
    have := B.constr_basis k
      (fun l => ((FreeMonoid.toList l).length : k)⁻¹ • h k X (FreeMonoid.toList l))
      (FreeMonoid.ofList l)
    rw [hB] at this
    exact this
  refine ⟨g, (B.tensorProduct B).ext ?_⟩
  rintro ⟨u, v⟩
  rw [Module.Basis.tensorProduct_apply, hB, hB]
  generalize FreeMonoid.toList u = u
  generalize FreeMonoid.toList v = v
  rw [LinearMap.comp_apply, b1_tmul, ← L_append, ← L_append, map_sub, hg, hg,
    List.length_append, List.length_append, Nat.add_comm v.length, ← smul_sub, h_comm, smul_smul]
  by_cases h0 : u.length + v.length = 0
  · have hv : v = [] := List.length_eq_zero_iff.1 (by omega)
    subst hv
    have : L k X [] = 1 := by simp [L]
    rw [this, q_one, smul_zero]
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 h0), one_smul]

open Polynomial in
/-- `a ⊗ b ↦ a db` -/
noncomputable def F : FreeAlgebra k X ⊗[k] FreeAlgebra k X →ₗ[k] k[X] :=
  let φ := (FreeAlgebra.lift k (fun _ : X => (Polynomial.X : k[X]))).toLinearMap
  LinearMap.mul' k k[X] ∘ₗ TensorProduct.map φ (Polynomial.derivative ∘ₗ φ)

open Polynomial in
lemma F_tmul (a b : FreeAlgebra k X) : F k X (a ⊗ₜ b) =
    FreeAlgebra.lift k (fun _ : X => (Polynomial.X : k[X])) a *
    derivative (FreeAlgebra.lift k (fun _ : X => (Polynomial.X : k[X])) b) := by
  simp [F]

lemma F_hoch : hochB k (FreeAlgebra k X) ≤ LinearMap.ker (F k X) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, c, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub, F_tmul, map_mul,
    Polynomial.derivative_mul]
  ring

end
end OMA_Helpers

open OMA.S_mo_319053 OMA_Helpers TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_319053.main := by
  refine ⟨fun k A _ _ _ => le_ker k A, ?_, ?_, ?_⟩
  · intro k X _ _
    refine Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ?_)
    intro t ht
    obtain ⟨g, hg⟩ := key k X
    refine (Submodule.Quotient.mk_eq_zero _).1 (?_ : q k _ t = 0)
    rw [← hg, LinearMap.comp_apply, LinearMap.mem_ker.1 ht, map_zero]
  · intro k X _ _
    obtain ⟨x⟩ := ‹Nonempty X›
    refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
    have h1 := Submodule.comap_subtype_eq_top.1 htop
      (x := (1 : FreeAlgebra k X) ⊗ₜ FreeAlgebra.ι k x)
      (by rw [LinearMap.mem_ker, b1_tmul]; simp)
    have h2 := LinearMap.mem_ker.1 (F_hoch k X h1)
    simp [F_tmul] at h2
  · intro p _ k _ _
    have hp : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
    refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
    have h1 := Submodule.comap_subtype_eq_top.1 htop
      (x := (FreeAlgebra.ι k () ^ (p - 1) : FreeAlgebra k Unit) ⊗ₜ FreeAlgebra.ι k ())
      (by rw [LinearMap.mem_ker, b1_tmul, ← pow_succ, ← pow_succ', sub_self])
    have h3 : hochB k (FreeAlgebra k Unit) ⊔ cyc k (FreeAlgebra k Unit) ≤
        LinearMap.ker (Polynomial.lcoeff k (p - 1) ∘ₗ F k Unit) := by
      refine sup_le ((F_hoch k Unit).trans (LinearMap.ker_le_ker_comp _ _))
        (Submodule.span_le.2 ?_)
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_add, F_tmul, F_tmul,
        mul_comm (FreeAlgebra.lift k _ b), add_comm, ← Polynomial.derivative_mul,
        Polynomial.lcoeff_apply, Polynomial.coeff_derivative]
      have : ((p - 1 : ℕ) : k) + 1 = 0 := by
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hp, CharP.cast_eq_zero]
      rw [this, mul_zero]
    have h2 := LinearMap.mem_ker.1 (h3 h1)
    simp [F_tmul, Polynomial.coeff_X_pow] at h2
