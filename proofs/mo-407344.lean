import OMAStatements.S_mo_407344
import Mathlib

open OMA.S_mo_407344 TensorProduct

namespace OMA_Helpers

theorem gen_le {A : Type} [Lattice A] {s : Set A} (L : Sublattice A) (h : s ⊆ L) {a : A}
    (ha : a ∈ generated s) : a ∈ L := by
  have : generated s ≤ L := sInf_le h
  exact this ha

theorem koszul_triv {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (R : Submodule K (TensorAlgebra K V))
    (h : R = ⊥ ∨ R = (LinearMap.range (TensorAlgebra.ι K (M := V))) ^ 2) : IsKoszul R := by
  intro n
  obtain ⟨W, hW⟩ : ∃ W, slices R n ⊆ {W} := by
    rcases h with h | h
    · refine ⟨⊥, ?_⟩
      rintro _ ⟨i, j, _, rfl⟩
      simp [h]
    · refine ⟨(LinearMap.range (TensorAlgebra.ι K (M := V))) ^ n, ?_⟩
      rintro _ ⟨i, j, hn, rfl⟩
      rw [h, ← pow_add, ← pow_add, Set.mem_singleton_iff]
      congr 1
      omega
  let L : Sublattice (Submodule K (TensorAlgebra K V)) :=
    { carrier := {W}
      supClosed' := by rintro a rfl b rfl; simp
      infClosed' := by rintro a rfl b rfl; simp }
  intro a ha b hb c hc
  have h1 : a = W := gen_le L hW ha
  have h2 : b = W := gen_le L hW hb
  have h3 : c = W := gen_le L hW hc
  rw [h1, h2, h3]
  simp

theorem basis_eq {K V κ : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis κ K V) (w : FreeMonoid κ) :
    b.tensorAlgebra w = FreeMonoid.lift (fun k => TensorAlgebra.ι K (b k)) w := by
  let ψ : FreeMonoid κ →* TensorAlgebra K V :=
    (((TensorAlgebra.equivFreeAlgebra b).symm.toAlgHom.comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := K) (X := κ)).symm.toAlgHom :
        MonoidAlgebra K (FreeMonoid κ) →ₐ[K] TensorAlgebra K V) :
        MonoidAlgebra K (FreeMonoid κ) →* TensorAlgebra K V).comp (MonoidAlgebra.of K _)
  have h1 : b.tensorAlgebra w = ψ w := by
    simp [Module.Basis.tensorAlgebra, FreeAlgebra.basisFreeMonoid, ψ]
  have h2 : ψ = FreeMonoid.lift (fun k => TensorAlgebra.ι K (b k)) := by
    apply FreeMonoid.hom_eq
    intro k
    simp [ψ, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [h1, h2]

theorem koszul_mono {K V κ : Type} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis κ K V) (s : Set (κ × κ)) :
    IsKoszul (Submodule.span K
      ((fun q : κ × κ => TensorAlgebra.ι K (b q.1) * TensorAlgebra.ι K (b q.2)) '' s)) := by
  classical
  intro n
  let φ : FreeMonoid κ →* TensorAlgebra K V := FreeMonoid.lift (fun k => TensorAlgebra.ι K (b k))
  let B := b.tensorAlgebra
  have hB' : (B : FreeMonoid κ → TensorAlgebra K V) = φ := funext (basis_eq b)
  have hV : LinearMap.range (TensorAlgebra.ι K (M := V))
      = Submodule.span K (φ '' (Set.range FreeMonoid.of)) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 1
  have inter : ∀ S T : Set (FreeMonoid κ), Submodule.span K (B '' S) ⊓ Submodule.span K (B '' T)
      = Submodule.span K (B '' (S ∩ T)) := by
    intro S T
    ext x
    simp only [Submodule.mem_inf, Module.Basis.mem_span_image, Set.subset_inter_iff]
  have union : ∀ S T : Set (FreeMonoid κ), Submodule.span K (B '' S) ⊔ Submodule.span K (B '' T)
      = Submodule.span K (B '' (S ∪ T)) := by
    intro S T
    rw [Set.image_union, Submodule.span_union]
  let L : Sublattice (Submodule K (TensorAlgebra K V)) :=
    { carrier := Set.range (fun S : Set (FreeMonoid κ) => Submodule.span K (B '' S))
      supClosed' := by
        rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩
        exact ⟨S ∪ T, (union S T).symm⟩
      infClosed' := by
        rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩
        exact ⟨S ∩ T, (inter S T).symm⟩ }
  have hL : slices (Submodule.span K
      ((fun q : κ × κ => TensorAlgebra.ι K (b q.1) * TensorAlgebra.ι K (b q.2)) '' s)) n ⊆ L := by
    rintro _ ⟨i, j, _, rfl⟩
    have hs : (fun q : κ × κ => TensorAlgebra.ι K (b q.1) * TensorAlgebra.ι K (b q.2)) '' s
        = φ '' ((fun q : κ × κ => FreeMonoid.of q.1 * FreeMonoid.of q.2) '' s) := by
      rw [Set.image_image]
      simp [φ]
    open Pointwise in
    refine ⟨(Set.range FreeMonoid.of) ^ i *
      ((fun q : κ × κ => FreeMonoid.of q.1 * FreeMonoid.of q.2) '' s) *
      (Set.range FreeMonoid.of) ^ j, ?_⟩
    simp only [hB']
    rw [hs, hV, Submodule.span_pow, Submodule.span_pow, Submodule.span_mul_span,
      Submodule.span_mul_span, Set.image_mul, Set.image_mul, Set.image_pow, Set.image_pow]
  intro x hx y hy z hz
  obtain ⟨S, rfl⟩ := gen_le L hL hx
  obtain ⟨T, rfl⟩ := gen_le L hL hy
  obtain ⟨U, rfl⟩ := gen_le L hL hz
  simp only [inter, union, Set.inter_union_distrib_left]

theorem range_eq (l : ℕ) [Fact l.Prime] (F : Type) [Field F] :
    LinearMap.range (TensorAlgebra.ι (ZMod l) (M := KOne l F))
      = Submodule.span (ZMod l) (Set.range (symb l F)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul r a =>
      have : (r ⊗ₜ[ℤ] a : KOne l F) = r • ((1 : ZMod l) ⊗ₜ[ℤ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a.toMul, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩

theorem st_le (l : ℕ) [Fact l.Prime] (F : Type) [Field F] :
    steinberg l F ≤ (LinearMap.range (TensorAlgebra.ι (ZMod l) (M := KOne l F))) ^ 2 := by
  rw [steinberg, Submodule.span_le]
  rintro _ ⟨a, b, _, rfl⟩
  rw [pow_two]
  exact Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩

theorem case2 (l : ℕ) [Fact l.Prime] (F : Type) [Field F]
    (h : ∀ a b : Fˣ, symb l F a * symb l F b ∈ steinberg l F) : IsKoszul (steinberg l F) := by
  apply koszul_triv
  right
  apply le_antisymm (st_le l F)
  rw [range_eq, pow_two, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact h a b

theorem case3 (l : ℕ) [Fact l.Prime] (F : Type) [Field F]
    (h : ∃ g : Fˣ, ∀ a : Fˣ, ∃ (m : ℤ) (c : Fˣ), a = g ^ m * c ^ l) :
    IsKoszul (steinberg l F) := by
  obtain ⟨g, hg⟩ := h
  have key : ∀ a : Fˣ, ∃ r : ZMod l, symb l F a = r • symb l F g := by
    intro a
    obtain ⟨m, c, rfl⟩ := hg a
    refine ⟨(m : ZMod l), ?_⟩
    let f : Additive Fˣ →+ TensorAlgebra (ZMod l) (KOne l F) :=
      (TensorAlgebra.ι (ZMod l) (M := KOne l F)).toAddMonoidHom.comp
        (TensorProduct.mk ℤ (ZMod l) (Additive Fˣ) 1).toAddMonoidHom
    change f (Additive.ofMul (g ^ m * c ^ l)) = (m : ZMod l) • f (Additive.ofMul g)
    rw [ofMul_mul, ofMul_zpow, ofMul_pow, map_add, map_zsmul, map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_self, zero_smul, add_zero,
      Int.cast_smul_eq_zsmul]
  by_cases h0 : steinberg l F = ⊥
  · exact koszul_triv _ (Or.inl h0)
  apply case2
  have hgg : symb l F g * symb l F g ∈ steinberg l F := by
    by_contra hn
    apply h0
    rw [steinberg, Submodule.span_eq_bot]
    rintro _ ⟨a, b, hab, rfl⟩
    by_contra hne
    apply hn
    have hm : symb l F a * symb l F b ∈ steinberg l F := Submodule.subset_span ⟨a, b, hab, rfl⟩
    obtain ⟨r, hr⟩ := key a
    obtain ⟨t, ht⟩ := key b
    rw [hr, ht, smul_mul_smul_comm] at hm hne
    have hrt : r * t ≠ 0 := fun h => hne (by rw [h, zero_smul])
    exact (Submodule.smul_mem_iff _ hrt).1 hm
  intro a b
  obtain ⟨r, hr⟩ := key a
  obtain ⟨t, ht⟩ := key b
  rw [hr, ht, smul_mul_smul_comm]
  exact Submodule.smul_mem _ _ hgg

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_407344.main := by
  intro l _ F _
  refine ⟨?_, case2 l F, case3 l F, ?_, ?_⟩
  · rintro ⟨κ, b, s, h⟩
    rw [h]
    exact koszul_mono b s
  · intro hF
    apply case3
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    refine ⟨g, fun a => ?_⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hg a)
    exact ⟨m, 1, by simp [hm]⟩
  · apply case3
    have hl : l ≠ 0 := (Fact.out : l.Prime).ne_zero
    have pos : ∀ a : ℝˣ, 0 < (a : ℝ) → ∃ c : ℝˣ, a = c ^ l := by
      intro a ha
      refine ⟨Units.mk0 ((a : ℝ) ^ ((l : ℝ)⁻¹)) (Real.rpow_pos_of_pos ha _).ne', ?_⟩
      ext
      simp [Real.rpow_inv_natCast_pow ha.le hl]
    refine ⟨-1, fun a => ?_⟩
    rcases lt_or_gt_of_ne a.ne_zero with ha | ha
    · obtain ⟨c, hc⟩ := pos (-a) (by simpa using ha)
      exact ⟨1, c, by rw [← hc]; simp⟩
    · obtain ⟨c, hc⟩ := pos a ha
      exact ⟨0, c, by rw [← hc]; simp⟩
