import OMAStatements.S_mo_261306

open OMA.S_mo_261306 TensorProduct
open scoped Classical

namespace OMA.P261306

lemma supp_single {k G : Type} [Field k] [Group G] (g : G) :
    (↑(MonoidAlgebra.single g (1 : k)).coeff.support : Set G) = {g} := by
  rw [MonoidAlgebra.coeff_single, Finsupp.support_single_ne_zero _ one_ne_zero,
    Finset.coe_singleton]

noncomputable def ev {k G : Type} [Field k] [Group G] (h : G) : MonoidAlgebra k G →ₗ[k] k :=
  (Finsupp.lapply h) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma ev_apply {k G : Type} [Field k] [Group G] (h : G) (x : MonoidAlgebra k G) :
    ev h x = x.coeff h := rfl

noncomputable def gmap {k G : Type} [Field k] [Group G] (h : G) :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
  (TensorProduct.rid k _).toLinearMap ∘ₗ (TensorProduct.map LinearMap.id (ev h))

lemma gmap_comul {k G : Type} [Field k] [Group G] (h : G) (b : MonoidAlgebra k G) :
    gmap h (Coalgebra.comul (R := k) b) = b.coeff h • MonoidAlgebra.single h (1 : k) := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  | single m r =>
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply]
    simp only [gmap, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.rid_tmul, ev_apply]
    by_cases hm : m = h
    · subst hm; simp
    · simp [Finsupp.single_apply, hm]

lemma key {k G : Type} [Field k] [Group G] (B : Subalgebra k (MonoidAlgebra k G))
    (hB : IsLeftCoideal k G B) (b : MonoidAlgebra k G) (hb : b ∈ B) (h : G) :
    b.coeff h • MonoidAlgebra.single h (1 : k) ∈ B := by
  obtain ⟨t, ht⟩ := hB b hb
  rw [← gmap_comul, ← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply, gmap,
      LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    exact B.smul_mem ((Subalgebra.mem_toSubmodule B).1 x.2) _
  | add x y hx hy => rw [map_add, map_add]; exact B.add_mem hx hy

lemma eq_sum {k G : Type} [Field k] [Group G] (x : MonoidAlgebra k G) :
    x = ∑ g ∈ x.coeff.support, x.coeff g • MonoidAlgebra.single g (1 : k) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  simp [Finsupp.sum, MonoidAlgebra.smul_single']

lemma coideal_of {k G : Type} [Field k] [Group G] (B : Subalgebra k (MonoidAlgebra k G))
    (S : Submonoid G) (hS : ∀ x, x ∈ B ↔ (↑x.coeff.support : Set G) ⊆ (S : Set G)) :
    IsLeftCoideal k G B := by
  intro b hb
  rw [eq_sum b, map_sum]
  refine Submodule.sum_mem _ (fun g hg => ?_)
  have hg' : MonoidAlgebra.single g (1 : k) ∈ B := by
    rw [hS, supp_single, Set.singleton_subset_iff]
    exact (hS b).1 hb hg
  refine ⟨(⟨_, hg'⟩ : Subalgebra.toSubmodule B) ⊗ₜ MonoidAlgebra.single g (b.coeff g), ?_⟩
  simp [MonoidAlgebra.comul_single]

lemma exists_of {k G : Type} [Field k] [Group G] (S : Submonoid G) :
    ∃ B : Subalgebra k (MonoidAlgebra k G), IsLeftCoideal k G B ∧
      ∀ x, x ∈ B ↔ (↑x.coeff.support : Set G) ⊆ (S : Set G) := by
  let P : Submodule k (MonoidAlgebra k G) := MonoidAlgebra.supported k k (S : Set G)
  have h1 : (1 : MonoidAlgebra k G) ∈ P := by
    rw [MonoidAlgebra.mem_supported]
    intro g hg
    have := MonoidAlgebra.support_coeff_one_subset (k := k) (G := G) hg
    rw [Finset.mem_one] at this
    rw [this]; exact S.one_mem
  have hm : ∀ x y, x ∈ P → y ∈ P → x * y ∈ P := by
    intro x y hx hy
    rw [MonoidAlgebra.mem_supported] at hx hy ⊢
    intro g hg
    have := MonoidAlgebra.support_coeff_mul_subset x y hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 this
    exact S.mul_mem (hx ha) (hy hb)
  let B : Subalgebra k (MonoidAlgebra k G) := P.toSubalgebra h1 hm
  have hS : ∀ x, x ∈ B ↔ (↑x.coeff.support : Set G) ⊆ (S : Set G) := fun x =>
    Iff.rfl
  exact ⟨B, coideal_of B S hS, hS⟩
end OMA.P261306

open OMA.P261306

theorem OMA.solution : type_of% @OMA.S_mo_261306.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k G _ _ B
    constructor
    · intro hB
      let S : Submonoid G :=
        { carrier := {g | MonoidAlgebra.single g (1 : k) ∈ B}
          one_mem' := by
            show MonoidAlgebra.single 1 (1 : k) ∈ B
            rw [← MonoidAlgebra.one_def]; exact B.one_mem
          mul_mem' := by
            intro a b ha hb
            have := B.mul_mem ha hb
            rw [MonoidAlgebra.single_mul_single, one_mul] at this
            exact this }
      refine ⟨S, fun x => ⟨fun hx g hg => ?_, fun hx => ?_⟩⟩
      · have h1 := key B hB x hx g
        have hne : x.coeff g ≠ 0 := Finsupp.mem_support_iff.1 hg
        show MonoidAlgebra.single g (1 : k) ∈ B
        have h2 := B.smul_mem h1 (x.coeff g)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
      · rw [eq_sum x]
        exact sum_mem (fun g hg => B.smul_mem (hx hg) _)
    · rintro ⟨S, hS⟩
      exact coideal_of B S hS
  · intro k G _ _ S
    exact exists_of S
  · intro k G _ _ S T h
    ext g
    have := h (MonoidAlgebra.single g (1 : k))
    rw [supp_single, Set.singleton_subset_iff, Set.singleton_subset_iff] at this
    exact this
  · intro G _ _ S g hg
    have h1 : g ^ (orderOf g - 1) * g = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact S.pow_mem hg _
  · intro k _
    let S0 : Submonoid (Multiplicative ℤ) :=
      { carrier := {g | 0 ≤ Multiplicative.toAdd g}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_setOf_eq, toAdd_mul] at *
          omega }
    obtain ⟨B, hB, hS⟩ := exists_of (k := k) S0
    refine ⟨B, hB, ?_⟩
    rintro ⟨H, hH⟩
    have e1 : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : k) ∈ B := by
      rw [hS, supp_single, Set.singleton_subset_iff]
      show (0 : ℤ) ≤ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ))
      simp
    rw [hH, supp_single, Set.singleton_subset_iff] at e1
    have e2 := H.inv_mem e1
    have e3 : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ))⁻¹ (1 : k) ∈ B := by
      rw [hH, supp_single, Set.singleton_subset_iff]
      exact e2
    rw [hS, supp_single, Set.singleton_subset_iff] at e3
    change (0 : ℤ) ≤ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ))⁻¹ at e3
    simp at e3
