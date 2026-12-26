import OMAStatements.S_mo_253352
import Mathlib

open OMA.S_mo_253352
open scoped TensorProduct

namespace OMA253352

universe u

-- Helper: alternating 2-form `![x, y] ↦ f x * g y - g x * f y`.
noncomputable def wedgeForm {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (f g : V →ₗ[k] k) : ⋀[k]^2 V →ₗ[k] k :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => f (v 0) * g (v 1) - g (v 0) * f (v 1)
      map_update_add' := fun v i x y => by
        fin_cases i <;> simp <;> ring
      map_update_smul' := fun v i c x => by
        fin_cases i <;> simp <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij => by
        fin_cases i <;> fin_cases j <;> simp_all <;> ring }

lemma wedgeForm_apply {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (f g : V →ₗ[k] k) (x y : V) :
    wedgeForm f g (exteriorPower.ιMulti k 2 ![x, y]) = f x * g y - g x * f y := by
  simp [wedgeForm, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

-- Helper: `⋀[k]^2 V` is spanned by `ιMulti ![b i, b j]` for `i < j`.
lemma ext2_eq_of_basis {k V W : Type u} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {n : ℕ} (b : Module.Basis (Fin n) k V)
    {φ₁ φ₂ : ⋀[k]^2 V →ₗ[k] W}
    (h : ∀ i j : Fin n, φ₁ (exteriorPower.ιMulti k 2 ![b i, b j]) =
      φ₂ (exteriorPower.ιMulti k 2 ![b i, b j])) :
    φ₁ = φ₂ := by
  apply exteriorPower.alternatingMapLinearEquiv.symm.injective
  ext v
  have hv0 : v 0 = ∑ i : Fin n, b.repr (v 0) i • b i := (b.sum_repr (v 0)).symm
  have hv1 : v 1 = ∑ j : Fin n, b.repr (v 1) j • b j := (b.sum_repr (v 1)).symm
  have hv : v = ![v 0, v 1] := by ext t; fin_cases t <;> rfl
  change φ₁ (exteriorPower.ιMulti k 2 v) = φ₂ (exteriorPower.ιMulti k 2 v)
  rw [hv]
  have hlin : ∀ (ψ : ⋀[k]^2 V →ₗ[k] W) (x y : V),
      ψ (exteriorPower.ιMulti k 2 ![x, y]) =
      ∑ i : Fin n, ∑ j : Fin n, (b.repr x i * b.repr y j) • ψ (exteriorPower.ιMulti k 2 ![b i, b j]) := by
    intro ψ x y
    let B : V →ₗ[k] V →ₗ[k] W :=
      { toFun := fun a =>
          { toFun := fun c => ψ (exteriorPower.ιMulti k 2 ![a, c])
            map_add' := fun c₁ c₂ => by
              have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_add ![a, c₁] 1 c₁ c₂
              have h1 : Function.update ![a, c₁] 1 (c₁ + c₂) = ![a, c₁ + c₂] := by ext t; fin_cases t <;> simp
              have h2 : Function.update ![a, c₁] 1 c₁ = ![a, c₁] := by ext t; fin_cases t <;> simp
              have h3 : Function.update ![a, c₁] 1 c₂ = ![a, c₂] := by ext t; fin_cases t <;> simp
              rw [h1, h2, h3] at h; rw [h, map_add]
            map_smul' := fun r c => by
              have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_smul ![a, c] 1 r c
              have h1 : Function.update ![a, c] 1 (r • c) = ![a, r • c] := by ext t; fin_cases t <;> simp
              have h2 : Function.update ![a, c] 1 c = ![a, c] := by ext t; fin_cases t <;> simp
              rw [h1, h2] at h; simp [h] }
        map_add' := fun a₁ a₂ => by
          apply LinearMap.ext; intro c
          have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_add ![a₁, c] 0 a₁ a₂
          have h1 : Function.update ![a₁, c] 0 (a₁ + a₂) = ![a₁ + a₂, c] := by ext t; fin_cases t <;> simp
          have h2 : Function.update ![a₁, c] 0 a₁ = ![a₁, c] := by ext t; fin_cases t <;> simp
          have h3 : Function.update ![a₁, c] 0 a₂ = ![a₂, c] := by ext t; fin_cases t <;> simp
          rw [h1, h2, h3] at h; change ψ _ = ψ _ + ψ _; rw [h, map_add]
        map_smul' := fun r a => by
          apply LinearMap.ext; intro c
          have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_smul ![a, c] 0 r a
          have h1 : Function.update ![a, c] 0 (r • a) = ![r • a, c] := by ext t; fin_cases t <;> simp
          have h2 : Function.update ![a, c] 0 a = ![a, c] := by ext t; fin_cases t <;> simp
          rw [h1, h2] at h; change ψ _ = r • ψ _; simp [h] }
    change B x y = _
    conv_lhs => rw [(b.sum_repr x).symm, (b.sum_repr y).symm]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]; rfl
  rw [hlin φ₁, hlin φ₂]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]

-- Bilinear wedge `V →ₗ[k] V →ₗ[k] ⋀[k]^2 V`.
noncomputable def wedgeBil {k V : Type u} [Field k] [AddCommGroup V] [Module k V] :
    V →ₗ[k] V →ₗ[k] ⋀[k]^2 V where
  toFun a :=
    { toFun := fun c => exteriorPower.ιMulti k 2 ![a, c]
      map_add' := fun c₁ c₂ => by
        have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_add ![a, c₁] 1 c₁ c₂
        have h1 : Function.update ![a, c₁] 1 (c₁ + c₂) = ![a, c₁ + c₂] := by ext t; fin_cases t <;> simp
        have h2 : Function.update ![a, c₁] 1 c₁ = ![a, c₁] := by ext t; fin_cases t <;> simp
        have h3 : Function.update ![a, c₁] 1 c₂ = ![a, c₂] := by ext t; fin_cases t <;> simp
        rw [h1, h2, h3] at h; exact h
      map_smul' := fun r c => by
        have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_smul ![a, c] 1 r c
        have h1 : Function.update ![a, c] 1 (r • c) = ![a, r • c] := by ext t; fin_cases t <;> simp
        have h2 : Function.update ![a, c] 1 c = ![a, c] := by ext t; fin_cases t <;> simp
        rw [h1, h2] at h; exact h }
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro c
    have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_add ![a₁, c] 0 a₁ a₂
    have h1 : Function.update ![a₁, c] 0 (a₁ + a₂) = ![a₁ + a₂, c] := by ext t; fin_cases t <;> simp
    have h2 : Function.update ![a₁, c] 0 a₁ = ![a₁, c] := by ext t; fin_cases t <;> simp
    have h3 : Function.update ![a₁, c] 0 a₂ = ![a₂, c] := by ext t; fin_cases t <;> simp
    rw [h1, h2, h3] at h; exact h
  map_smul' r a := by
    apply LinearMap.ext; intro c
    have h := (exteriorPower.ιMulti k 2 (M := V)).map_update_smul ![a, c] 0 r a
    have h1 : Function.update ![a, c] 0 (r • a) = ![r • a, c] := by ext t; fin_cases t <;> simp
    have h2 : Function.update ![a, c] 0 a = ![a, c] := by ext t; fin_cases t <;> simp
    rw [h1, h2] at h; exact h

lemma wedge_self {k V : Type u} [Field k] [AddCommGroup V] [Module k V] (v : V) :
    exteriorPower.ιMulti k 2 ![v, v] = 0 :=
  (exteriorPower.ιMulti k 2 (M := V)).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)

lemma wedge_swap {k V : Type u} [Field k] [AddCommGroup V] [Module k V] (x y : V) :
    exteriorPower.ιMulti k 2 ![x, y] = -exteriorPower.ιMulti k 2 ![y, x] := by
  have h := wedge_self (k := k) (x + y)
  have he : exteriorPower.ιMulti k 2 ![x + y, x + y] =
      exteriorPower.ιMulti k 2 ![x, x] + exteriorPower.ιMulti k 2 ![x, y] +
      exteriorPower.ιMulti k 2 ![y, x] + exteriorPower.ιMulti k 2 ![y, y] := by
    change wedgeBil (x + y) (x + y) = wedgeBil x x + wedgeBil x y + wedgeBil y x + wedgeBil y y
    have h1 : wedgeBil (k := k) (x + y) = wedgeBil x + wedgeBil y := map_add (wedgeBil (k := k)) x y
    rw [h1, LinearMap.add_apply, map_add, map_add]; abel
  rw [he, wedge_self, wedge_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

-- Helper: build adapted basis `v₀, v₁, v₂` for `L ≤ H ≤ V` with dims `1, 2, 3`.
lemma exists_adapted_basis {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (L H : Submodule k V) (hV : Module.finrank k V = 3)
    (hL : Module.finrank k L = 1) (hH : Module.finrank k H = 2) (hLH : L ≤ H) :
    ∃ b : Module.Basis (Fin 3) k V,
      L = Submodule.span k {b 0} ∧ H = Submodule.span k {b 0, b 1} := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k H := Submodule.finiteDimensional_of_le (le_top : H ≤ ⊤)
  have : FiniteDimensional k L := Submodule.finiteDimensional_of_le (le_top : L ≤ ⊤)
  have hL_ne : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL; norm_num at hL
  obtain ⟨v₀, hv₀L, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
  have hspanL : L = Submodule.span k {v₀} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀L)) ?_).symm
    rw [finrank_span_singleton hv₀_ne, hL]
  have hLH_ne : ¬ H ≤ L := fun h => by
    have := Submodule.finrank_mono h; omega
  obtain ⟨v₁, hv₁H, hv₁_notL⟩ := Set.not_subset.mp hLH_ne
  have hv₀H : v₀ ∈ H := hLH hv₀L
  have hli01 : LinearIndependent k ![v₀, v₁] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    rw [Fin.sum_univ_two] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hv₁_notL
      have : v₁ = (-(c 1)⁻¹ * c 0) • v₀ := by
        have h := eq_neg_of_add_eq_zero_right hc
        have h' := congrArg (fun x => (c 1)⁻¹ • x) h
        simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg] at h'
        simpa [neg_mul] using h'
      rw [this, hspanL]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hv₀_ne
    intro i; fin_cases i <;> assumption
  have hspanH : H = Submodule.span k {v₀, v₁} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by intro x hx; rcases hx with rfl | rfl <;> assumption)) ?_).symm
    have hcard : Fintype.card (Fin 2) = 2 := by simp
    have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
      ext x; simp [Fin.exists_fin_two, or_comm]
    rw [← hrange, finrank_span_eq_card hli01, hcard, hH]
  have hH_lt : ¬ (⊤ : Submodule k V) ≤ H := fun h => by
    have := Submodule.finrank_mono h; rw [finrank_top, hV, hH] at this; omega
  obtain ⟨v₂, _, hv₂_notH⟩ := Set.not_subset.mp hH_lt
  have hli012 : LinearIndependent k ![v₀, v₁, v₂] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    rw [Fin.sum_univ_three] at hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      apply hv₂_notH
      have h : c 2 • v₂ = -(c 0 • v₀ + c 1 • v₁) := eq_neg_of_add_eq_zero_right hc
      have hv2_eq : v₂ = (c 2)⁻¹ • (-(c 0 • v₀ + c 1 • v₁)) := by
        have := congrArg (fun x => (c 2)⁻¹ • x) h
        simpa [smul_smul, inv_mul_cancel₀ h2] using this
      rw [hv2_eq, hspanH]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
    rw [hc2, zero_smul, add_zero] at hc
    have h01 := Fintype.linearIndependent_iff.mp hli01 ![c 0, c 1] (by rwa [Fin.sum_univ_two])
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli012 (by simp [hV]), ?_, ?_⟩
  · simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hspanL
  · simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hspanH

set_option maxHeartbeats 2400000 in
lemma part1 (k V : Type u) [Field k] [AddCommGroup V] [Module k V]
    (L H : Submodule k V) (hV : Module.finrank k V = 3)
    (hL : Module.finrank k L = 1) (hH : Module.finrank k H = 2) (hLH : L ≤ H) :
    (∃! φ : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H),
      ∀ (h : H) (v : V), φ (exteriorPower.ιMulti k 2 ![h.1, v]) = h ⊗ₜ[k] Submodule.Quotient.mk v) ∧
    (∃ (φ : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H))
       (ιV : L ⊗[k] (V ⧸ L) →ₗ[k] ⋀[k]^2 V)
       (ψ : (H ⧸ L.comap H.subtype) ⊗[k] (V ⧸ H) ≃ₗ[k] ⋀[k]^2 (V ⧸ L)),
      (∀ (h : H) (v : V), φ (exteriorPower.ιMulti k 2 ![h.1, v]) = h ⊗ₜ[k] Submodule.Quotient.mk v) ∧
      (∀ (l : L) (v : V), ιV (l ⊗ₜ[k] Submodule.Quotient.mk v) = exteriorPower.ιMulti k 2 ![l.1, v]) ∧
      (∀ (h : H) (v : V), ψ (Submodule.Quotient.mk h ⊗ₜ[k] Submodule.Quotient.mk v) =
        exteriorPower.ιMulti k 2 ![Submodule.Quotient.mk h.1, Submodule.Quotient.mk v]) ∧
      Function.Injective (ext2Incl H) ∧
      Function.Surjective φ ∧
      LinearMap.ker φ = LinearMap.range (ext2Incl H) ∧
      Function.Injective ιV ∧
      Function.Surjective (ext2Proj L) ∧
      LinearMap.ker (ext2Proj L) = LinearMap.range ιV ∧
      (∀ x, φ (ιV x) = TensorProduct.map (Submodule.inclusion hLH) (quotProj hLH) x) ∧
      (∀ y, ψ (TensorProduct.map (L.comap H.subtype).mkQ LinearMap.id (φ y)) = ext2Proj L y) ∧
      Module.finrank k (⋀[k]^2 H) = 1 ∧
      Module.finrank k (V ⧸ H) = 1 ∧
      Module.finrank k (H ⧸ L.comap H.subtype) = 1 ∧
      Module.finrank k (⋀[k]^2 (V ⧸ L)) = 1) := by
  obtain ⟨b, hspanL, hspanH⟩ := exists_adapted_basis L H hV hL hH hLH
  have hb0L : b 0 ∈ L := hspanL ▸ Submodule.subset_span (Set.mem_singleton _)
  have hb0H : b 0 ∈ H := hLH hb0L
  have hb1H : b 1 ∈ H := hspanH ▸ Submodule.subset_span (by simp)
  have hmemL_iff : ∀ v : V, v ∈ L ↔ b.repr v 1 = 0 ∧ b.repr v 2 = 0 := fun v => by
    constructor
    · intro hv
      rw [hspanL, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      simp
    · rintro ⟨h1, h2⟩
      have hv : v = b.repr v 0 • b 0 := by
        rw [← b.sum_repr v, Fin.sum_univ_three, h1, h2]; simp
      rw [hv, hspanL]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hmemH_iff : ∀ v : V, v ∈ H ↔ b.repr v 2 = 0 := fun v => by
    constructor
    · intro hv
      rw [hspanH, Submodule.mem_span_pair] at hv
      obtain ⟨c, d, rfl⟩ := hv
      simp
    · intro h2
      have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
        rw [← b.sum_repr v, Fin.sum_univ_three, h2]; simp
      rw [hv, hspanH]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  -- Coordinate functionals
  let c0 : V →ₗ[k] k := b.coord 0
  let c1 : V →ₗ[k] k := b.coord 1
  let c2 : V →ₗ[k] k := b.coord 2
  -- Basis of `⋀[k]^2 V ≃ₗ[k] Fin 3 → k`
  let w01 : ⋀[k]^2 V →ₗ[k] k := wedgeForm c0 c1
  let w02 : ⋀[k]^2 V →ₗ[k] k := wedgeForm c0 c2
  let w12 : ⋀[k]^2 V →ₗ[k] k := wedgeForm c1 c2
  let ext2ToF3 : ⋀[k]^2 V →ₗ[k] (Fin 3 → k) :=
    { toFun := fun x => ![w01 x, w02 x, w12 x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  let e01 : ⋀[k]^2 V := exteriorPower.ιMulti k 2 ![b 0, b 1]
  let e02 : ⋀[k]^2 V := exteriorPower.ιMulti k 2 ![b 0, b 2]
  let e12 : ⋀[k]^2 V := exteriorPower.ιMulti k 2 ![b 1, b 2]
  let f3ToExt2 : (Fin 3 → k) →ₗ[k] ⋀[k]^2 V :=
    { toFun := fun t => t 0 • e01 + t 1 • e02 + t 2 • e12
      map_add' := fun s t => by simp [add_smul]; abel
      map_smul' := fun r t => by simp [smul_add, mul_smul] }
  have hext2_left : f3ToExt2.comp ext2ToF3 = LinearMap.id := by
    apply ext2_eq_of_basis b; intro i j
    fin_cases i <;> fin_cases j
    · simp [wedge_self]
    · simp [f3ToExt2, ext2ToF3, w01, w02, w12, c0, c1, c2, e01, e02, e12, wedgeForm_apply]
    · simp [f3ToExt2, ext2ToF3, w01, w02, w12, c0, c1, c2, e01, e02, e12, wedgeForm_apply]
    · dsimp only
      change f3ToExt2 (ext2ToF3 (exteriorPower.ιMulti k 2 ![b 1, b 0])) = exteriorPower.ιMulti k 2 ![b 1, b 0]
      rw [wedge_swap (k := k) (b 1) (b 0), map_neg, map_neg]
      simp [f3ToExt2, ext2ToF3, w01, w02, w12, c0, c1, c2, e01, e02, e12, wedgeForm_apply]
    · simp [wedge_self]
    · simp [f3ToExt2, ext2ToF3, w01, w02, w12, c0, c1, c2, e01, e02, e12, wedgeForm_apply]
    · dsimp only
      change f3ToExt2 (ext2ToF3 (exteriorPower.ιMulti k 2 ![b 2, b 0])) = exteriorPower.ιMulti k 2 ![b 2, b 0]
      rw [wedge_swap (k := k) (b 2) (b 0), map_neg, map_neg]
      simp [f3ToExt2, ext2ToF3, w01, w02, w12, c0, c1, c2, e01, e02, e12, wedgeForm_apply]
    · dsimp only
      change f3ToExt2 (ext2ToF3 (exteriorPower.ιMulti k 2 ![b 2, b 1])) = exteriorPower.ιMulti k 2 ![b 2, b 1]
      rw [wedge_swap (k := k) (b 2) (b 1), map_neg, map_neg]
      simp [f3ToExt2, ext2ToF3, w01, w02, w12, c0, c1, c2, e01, e02, e12, wedgeForm_apply]
    · simp [wedge_self]
  have hext2_right : ext2ToF3.comp f3ToExt2 = LinearMap.id := by
    apply LinearMap.ext; intro t; ext i
    fin_cases i <;>
      simp [f3ToExt2, ext2ToF3, w01, w02, w12, c0, c1, c2, e01, e02, e12, wedgeForm_apply]
  let eExt2V : ⋀[k]^2 V ≃ₗ[k] (Fin 3 → k) :=
    LinearEquiv.ofLinearMap ext2ToF3 f3ToExt2 hext2_right hext2_left
  -- Define `φ : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H)`
  let h0 : H := ⟨b 0, hb0H⟩
  let h1 : H := ⟨b 1, hb1H⟩
  let q2 : V ⧸ H := Submodule.Quotient.mk (b 2)
  let φ : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H) :=
    { toFun := fun x => (w02 x • h0 + w12 x • h1) ⊗ₜ[k] q2
      map_add' := fun x y => by simp [add_smul, TensorProduct.add_tmul]; abel
      map_smul' := fun r x => by simp [mul_smul, TensorProduct.smul_tmul', smul_add] }
  have hφ_spec : ∀ (h : H) (v : V),
      φ (exteriorPower.ιMulti k 2 ![h.1, v]) = h ⊗ₜ[k] Submodule.Quotient.mk v := by
    intro h v
    have hh_eq : h = b.repr h.1 0 • h0 + b.repr h.1 1 • h1 := Subtype.ext (by
      have h2 := (hmemH_iff h.1).mp h.2
      rw [← b.sum_repr h.1, Fin.sum_univ_three, h2]; simp [h0, h1])
    have hv_q : (Submodule.Quotient.mk v : V ⧸ H) = b.repr v 2 • q2 := by
      have hsub : v - b.repr v 2 • b 2 ∈ H := (hmemH_iff _).mpr (by simp)
      rw [show q2 = Submodule.Quotient.mk (b 2) from rfl, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq]; exact hsub
    have h20 : b.repr h.1 2 = 0 := (hmemH_iff h.1).mp h.2
    rw [hv_q, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, w02, w12, wedgeForm_apply, c0, c1, c2,
      Module.Basis.coord_apply, Matrix.cons_val_one, Matrix.head_cons,
      h20, zero_mul, sub_zero]
    conv_rhs => rw [hh_eq]
    congr 1; simp only [smul_add, smul_smul]; congr 2 <;> ring
  have hφ_uniq : ∀ φ' : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H),
      (∀ (h : H) (v : V), φ' (exteriorPower.ιMulti k 2 ![h.1, v]) = h ⊗ₜ[k] Submodule.Quotient.mk v) →
      φ' = φ := by
    intro φ' h'
    apply ext2_eq_of_basis b; intro i j
    match i, j with
    | 0, 0 => rw [wedge_self, map_zero, map_zero]
    | 0, 1 => exact (h' h0 (b 1)).trans (hφ_spec h0 (b 1)).symm
    | 0, 2 => exact (h' h0 (b 2)).trans (hφ_spec h0 (b 2)).symm
    | 1, 0 =>
      rw [wedge_swap (k := k) (b 1) (b 0), map_neg, map_neg]
      exact congrArg Neg.neg ((h' h0 (b 1)).trans (hφ_spec h0 (b 1)).symm)
    | 1, 1 => rw [wedge_self, map_zero, map_zero]
    | 1, 2 => exact (h' h1 (b 2)).trans (hφ_spec h1 (b 2)).symm
    | 2, 0 =>
      rw [wedge_swap (k := k) (b 2) (b 0), map_neg, map_neg]
      exact congrArg Neg.neg ((h' h0 (b 2)).trans (hφ_spec h0 (b 2)).symm)
    | 2, 1 =>
      rw [wedge_swap (k := k) (b 2) (b 1), map_neg, map_neg]
      exact congrArg Neg.neg ((h' h1 (b 2)).trans (hφ_spec h1 (b 2)).symm)
    | 2, 2 => rw [wedge_self, map_zero, map_zero]
  -- Define `ιV : L ⊗[k] (V ⧸ L) →ₗ[k] ⋀[k]^2 V`
  let l0 : L := ⟨b 0, hb0L⟩
  let ιV : L ⊗[k] (V ⧸ L) →ₗ[k] ⋀[k]^2 V :=
    TensorProduct.lift
      { toFun := fun l => L.liftQ (wedgeBil l.1) fun v hv => by
          change exteriorPower.ιMulti k 2 ![l.1, v] = 0
          rw [hspanL, Submodule.mem_span_singleton] at hv
          obtain ⟨cv, hcv⟩ := hv
          have hlL : l.1 ∈ Submodule.span k {b 0} := hspanL ▸ l.2
          rw [Submodule.mem_span_singleton] at hlL
          obtain ⟨cl, hcl⟩ := hlL
          rw [← hcl, ← hcv]
          change wedgeBil (cl • b 0) (cv • b 0) = 0
          rw [map_smul, map_smul (wedgeBil (k := k)) cl (b 0), LinearMap.smul_apply, smul_smul]
          change (cv * cl) • exteriorPower.ιMulti k 2 ![b 0, b 0] = 0
          rw [wedge_self, smul_zero]
        map_add' := fun l₁ l₂ => by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H v =>
            exact LinearMap.congr_fun ((wedgeBil (k := k) (V := V)).map_add l₁.1 l₂.1) v
        map_smul' := fun r l => by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H v =>
            exact LinearMap.congr_fun ((wedgeBil (k := k) (V := V)).map_smul r l.1) v }
  have hιV_spec : ∀ (l : L) (v : V),
      ιV (l ⊗ₜ[k] Submodule.Quotient.mk v) = exteriorPower.ιMulti k 2 ![l.1, v] := fun _ _ => rfl
  -- Equivalences for 1-dim quotients and `⋀[k]^2 H`, `⋀[k]^2 (V ⧸ L)`
  let eVH : (V ⧸ H) ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap
      (H.liftQ c2 fun v hv => (hmemH_iff v).mp hv)
      (LinearMap.toSpanSingleton k (V ⧸ H) q2)
      (by apply LinearMap.ext; intro r
          change (H.liftQ c2 fun v hv => (hmemH_iff v).mp hv) (r • q2) = r
          rw [map_smul]; change r * b.repr (b 2) 2 = r; simp)
      (by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change b.repr v 2 • q2 = Submodule.Quotient.mk v
          rw [show q2 = Submodule.Quotient.mk (b 2) from rfl, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.eq]
          exact (hmemH_iff _).mpr (by simp))
  let L' : Submodule k H := L.comap H.subtype
  let c1H : H →ₗ[k] k := c1.comp H.subtype
  let q1 : H ⧸ L' := Submodule.Quotient.mk h1
  let eHL : (H ⧸ L') ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap
      (L'.liftQ c1H fun h hh => ((hmemL_iff h.1).mp hh).1)
      (LinearMap.toSpanSingleton k (H ⧸ L') q1)
      (by apply LinearMap.ext; intro r
          change (L'.liftQ c1H fun h hh => ((hmemL_iff h.1).mp hh).1) (r • q1) = r
          rw [map_smul]; change r * b.repr (b 1) 1 = r; simp)
      (by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H h =>
          change b.repr h.1 1 • q1 = Submodule.Quotient.mk h
          rw [show q1 = Submodule.Quotient.mk h1 from rfl, ← Submodule.Quotient.mk_smul,
            Submodule.Quotient.eq]
          change b.repr h.1 1 • b 1 - h.1 ∈ L
          have hrepr := b.sum_repr h.1
          rw [Fin.sum_univ_three, (hmemH_iff h.1).mp h.2, zero_smul, add_zero] at hrepr
          have hsub_eq : b.repr h.1 1 • b 1 - h.1 = -(b.repr h.1 0 • b 0) := by
            calc b.repr h.1 1 • b 1 - h.1
                = b.repr h.1 1 • b 1 - (b.repr h.1 0 • b 0 + b.repr h.1 1 • b 1) := by
                    conv_lhs => arg 2; rw [← hrepr]
              _ = -(b.repr h.1 0 • b 0) := by abel
          rw [hsub_eq]; exact L.neg_mem (L.smul_mem _ hb0L))
  let c1Q : (V ⧸ L) →ₗ[k] k := L.liftQ c1 fun v hv => ((hmemL_iff v).mp hv).1
  let c2Q : (V ⧸ L) →ₗ[k] k := L.liftQ c2 fun v hv => ((hmemL_iff v).mp hv).2
  have hc1Q_mk : ∀ v : V, c1Q (Submodule.Quotient.mk v) = b.repr v 1 := fun _ => rfl
  have hc2Q_mk : ∀ v : V, c2Q (Submodule.Quotient.mk v) = b.repr v 2 := fun _ => rfl
  have heHL_mk : ∀ x : H, eHL (Submodule.Quotient.mk x) = b.repr x.1 1 := fun _ => rfl
  have heVH_mk : ∀ x : V, eVH (Submodule.Quotient.mk x) = b.repr x 2 := fun _ => rfl
  let w12Q : ⋀[k]^2 (V ⧸ L) →ₗ[k] k := wedgeForm c1Q c2Q
  let e12Q : ⋀[k]^2 (V ⧸ L) :=
    exteriorPower.ιMulti k 2 ![Submodule.Quotient.mk (b 1), Submodule.Quotient.mk (b 2)]
  let bVL : Module.Basis (Fin 2) k (V ⧸ L) :=
    Module.Basis.ofEquivFun
      (LinearEquiv.ofLinearMap
        { toFun := fun q => ![c1Q q, c2Q q]
          map_add' := fun a b' => by ext i; fin_cases i <;> simp
          map_smul' := fun r a => by ext i; fin_cases i <;> simp }
        { toFun := fun t => t 0 • Submodule.Quotient.mk (b 1) + t 1 • Submodule.Quotient.mk (b 2)
          map_add' := fun s t => by simp [add_smul]; abel
          map_smul' := fun r t => by simp [smul_add, mul_smul] }
        (by apply LinearMap.ext; intro t; ext i; fin_cases i <;> simp [hc1Q_mk, hc2Q_mk])
        (by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H v =>
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
              Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.id_apply, hc1Q_mk, hc2Q_mk]
            rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
              ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
            exact (hmemL_iff _).mpr ⟨by simp, by simp⟩))
  have hbVL_0 : bVL 0 = Submodule.Quotient.mk (b 1) := by
    apply bVL.equivFun.injective; ext i; fin_cases i <;> simp [bVL, hc1Q_mk, hc2Q_mk]
  have hbVL_1 : bVL 1 = Submodule.Quotient.mk (b 2) := by
    apply bVL.equivFun.injective; ext i; fin_cases i <;> simp [bVL, hc1Q_mk, hc2Q_mk]
  let eExt2VL : ⋀[k]^2 (V ⧸ L) ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap w12Q (LinearMap.toSpanSingleton k _ e12Q)
      (by apply LinearMap.ext; intro r; simp [w12Q, e12Q, hc1Q_mk, hc2Q_mk, wedgeForm_apply])
      (by
        apply ext2_eq_of_basis bVL; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [hbVL_0, hbVL_1, w12Q, e12Q, hc1Q_mk, hc2Q_mk, wedgeForm_apply, wedge_self,
            wedge_swap (k := k) (Submodule.Quotient.mk (b 2)) (Submodule.Quotient.mk (b 1))])
  -- `ψ : (H ⧸ L') ⊗[k] (V ⧸ H) ≃ₗ[k] ⋀[k]^2 (V ⧸ L)`
  let ψ : (H ⧸ L') ⊗[k] (V ⧸ H) ≃ₗ[k] ⋀[k]^2 (V ⧸ L) :=
    (TensorProduct.congr eHL eVH).trans ((TensorProduct.lid k k).trans eExt2VL.symm)
  have hψ_spec : ∀ (h : H) (v : V),
      ψ (Submodule.Quotient.mk h ⊗ₜ[k] Submodule.Quotient.mk v) =
      exteriorPower.ιMulti k 2 ![Submodule.Quotient.mk h.1, Submodule.Quotient.mk v] := by
    intro h v
    apply eExt2VL.injective
    have h20 : b.repr h.1 2 = 0 := (hmemH_iff h.1).mp h.2
    simp [ψ, eExt2VL, w12Q, e12Q, wedgeForm_apply, heHL_mk, heVH_mk, hc1Q_mk, hc2Q_mk, h20]
  -- Basis of `H` and `⋀[k]^2 H ≃ₗ[k] k`
  let bH : Module.Basis (Fin 2) k H :=
    Module.Basis.ofEquivFun
      (LinearEquiv.ofLinearMap
        { toFun := fun h => ![c0 h.1, c1 h.1]
          map_add' := fun a b' => by ext i; fin_cases i <;> simp
          map_smul' := fun r a => by ext i; fin_cases i <;> simp }
        { toFun := fun t => t 0 • h0 + t 1 • h1
          map_add' := fun s t => by simp [add_smul]; abel
          map_smul' := fun r t => by simp [smul_add, mul_smul] }
        (by apply LinearMap.ext; intro t; ext i; fin_cases i <;> simp [c0, c1, h0, h1])
        (by
          apply LinearMap.ext; intro h; apply Subtype.ext
          change b.repr h.1 0 • b 0 + b.repr h.1 1 • b 1 = h.1
          rw [← b.sum_repr h.1, Fin.sum_univ_three, (hmemH_iff h.1).mp h.2]; simp))
  have hbH_0 : bH 0 = h0 := by apply bH.equivFun.injective; ext i; fin_cases i <;> simp [bH, c0, c1, h0]
  have hbH_1 : bH 1 = h1 := by apply bH.equivFun.injective; ext i; fin_cases i <;> simp [bH, c0, c1, h1]
  let w01H : ⋀[k]^2 H →ₗ[k] k := wedgeForm (c0.comp H.subtype) (c1.comp H.subtype)
  let e01H : ⋀[k]^2 H := exteriorPower.ιMulti k 2 ![h0, h1]
  let eExt2H : ⋀[k]^2 H ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap w01H (LinearMap.toSpanSingleton k _ e01H)
      (by apply LinearMap.ext; intro r; simp [w01H, e01H, c0, c1, h0, h1, wedgeForm_apply])
      (by
        apply ext2_eq_of_basis bH; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [hbH_0, hbH_1, w01H, e01H, c0, c1, h0, h1, wedgeForm_apply, wedge_self,
            wedge_swap (k := k) h1 h0])
  -- Helper: `ext2Incl H e01H = e01`
  have hincl_e01 : ext2Incl H e01H = e01 := by
    simp only [ext2Incl, e01H, e01, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact congrArg (exteriorPower.ιMulti k 2) (by funext i; fin_cases i <;> rfl)
  have hproj_e : ext2Proj L e01 = 0 ∧ ext2Proj L e02 = 0 ∧ ext2Proj L e12 = e12Q := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [ext2Proj, e01, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      have hz : L.mkQ (b 0) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hb0L
      exact (exteriorPower.ιMulti k 2 (M := V ⧸ L)).toMultilinearMap.map_coord_zero 0 hz
    · simp only [ext2Proj, e02, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      have hz : L.mkQ (b 0) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hb0L
      exact (exteriorPower.ιMulti k 2 (M := V ⧸ L)).toMultilinearMap.map_coord_zero 0 hz
    · simp only [ext2Proj, e12, e12Q, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      exact congrArg (exteriorPower.ιMulti k 2) (by funext i; fin_cases i <;> rfl)
  -- Equivalence for `L ⊗[k] (V ⧸ L) ≃ₗ[k] k × k`
  let eL : L ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap (c0.comp L.subtype) (LinearMap.toSpanSingleton k L l0)
      (by apply LinearMap.ext; intro r; simp [c0, l0])
      (by
        apply LinearMap.ext; intro l; apply Subtype.ext
        have ⟨h1', h2'⟩ := (hmemL_iff l.1).mp l.2
        change b.repr l.1 0 • b 0 = l.1
        rw [← b.sum_repr l.1, Fin.sum_univ_three, h1', h2']; simp)
  let eVL : (V ⧸ L) ≃ₗ[k] (k × k) :=
    LinearEquiv.ofLinearMap
      { toFun := fun q => (c1Q q, c2Q q)
        map_add' := fun a b' => by ext <;> simp
        map_smul' := fun r a => by ext <;> simp }
      { toFun := fun p => p.1 • Submodule.Quotient.mk (b 1) + p.2 • Submodule.Quotient.mk (b 2)
        map_add' := fun p q => by simp [add_smul]; abel
        map_smul' := fun r p => by simp [smul_add, mul_smul] }
      (by apply LinearMap.ext; intro p; ext <;> simp [hc1Q_mk, hc2Q_mk])
      (by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.id_apply, hc1Q_mk, hc2Q_mk]
          rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
            ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
          exact (hmemL_iff _).mpr ⟨by simp, by simp⟩)
  let eH_ten : H ⊗[k] (V ⧸ H) ≃ₗ[k] (k × k) :=
    (TensorProduct.congr bH.equivFun eVH).trans
      ((TensorProduct.congr (LinearEquiv.ofLinearMap
        { toFun := fun f => (f 0, f 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun p => ![p.1, p.2]
          map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
          map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }
        (by apply LinearMap.ext; intro p; rfl)
        (by apply LinearMap.ext; intro f; ext i; fin_cases i <;> rfl)) (LinearEquiv.refl k k)).trans
        (TensorProduct.rid k (k × k)))
  have hφ_inj_aux : ∀ x : ⋀[k]^2 V, φ x = 0 ↔ w02 x = 0 ∧ w12 x = 0 := fun x => by
    have hval : eH_ten (φ x) = (w02 x, w12 x) := by
      simp [eH_ten, φ, bH, h0, h1, q2, c0, c1, c2, heVH_mk]
    constructor
    · intro h; rw [h, map_zero] at hval; exact Prod.mk.inj hval.symm
    · rintro ⟨ha, hb⟩; apply eH_ten.injective; rw [hval, map_zero, ha, hb]; rfl
  -- Collect all properties
  refine ⟨⟨φ, hφ_spec, hφ_uniq⟩, φ, ιV, ψ, hφ_spec, hιV_spec, hψ_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of `ext2Incl H`
    intro x y hxy
    apply eExt2H.injective
    have hx : x = eExt2H x • e01H := by simpa [eExt2H] using (eExt2H.symm_apply_apply x).symm
    have hy : y = eExt2H y • e01H := by simpa [eExt2H] using (eExt2H.symm_apply_apply y).symm
    rw [hx, hy, map_smul, map_smul, hincl_e01] at hxy
    have := congrArg w01 hxy
    simpa [w01, e01, c0, c1, wedgeForm_apply] using this
  · -- Surjectivity of `φ`
    intro y
    let a := (eH_ten y).1
    let d := (eH_ten y).2
    refine ⟨a • e02 + d • e12, ?_⟩
    apply eH_ten.injective
    have : eH_ten (φ (a • e02 + d • e12)) = (a, d) := by
      simp [eH_ten, φ, bH, h0, h1, q2, e02, e12, w02, w12, c0, c1, c2, wedgeForm_apply, heVH_mk]
    exact this
  · -- `ker φ = range (ext2Incl H)`
    ext x; constructor
    · intro hx
      obtain ⟨h02, h12⟩ := (hφ_inj_aux x).mp hx
      refine ⟨w01 x • e01H, ?_⟩
      rw [map_smul, hincl_e01]
      apply eExt2V.injective; ext i
      fin_cases i <;> simp [eExt2V, ext2ToF3, w01, w02, w12, e01, c0, c1, c2, wedgeForm_apply, h02, h12]
    · rintro ⟨y, rfl⟩
      have hy : y = eExt2H y • e01H := by simpa [eExt2H] using (eExt2H.symm_apply_apply y).symm
      rw [hy, map_smul, hincl_e01]
      exact (hφ_inj_aux _).mpr ⟨by simp [w02, e01, c0, c2, wedgeForm_apply], by simp [w12, e01, c1, c2, wedgeForm_apply]⟩
  · -- Injectivity of `ιV`
    intro x y hxy
    let eLV : L ⊗[k] (V ⧸ L) ≃ₗ[k] (k × k) :=
      (TensorProduct.congr eL eVL).trans (TensorProduct.lid k (k × k))
    apply eLV.injective
    have hcheck : ∀ z : L ⊗[k] (V ⧸ L), eLV z = (w01 (ιV z), w02 (ιV z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp; rfl
      | add a b' ha hb => simp [ha, hb]
      | tmul l q =>
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          have ⟨h1', h2'⟩ := (hmemL_iff l.1).mp l.2
          simp [eLV, eL, eVL, hιV_spec, w01, w02, c0, hc1Q_mk, hc2Q_mk, c1, c2, wedgeForm_apply, h1', h2']
    rw [hcheck x, hcheck y, hxy]
  · -- Surjectivity of `ext2Proj L`
    intro y
    refine ⟨eExt2VL y • e12, ?_⟩
    rw [map_smul, hproj_e.2.2]
    simpa [eExt2VL] using eExt2VL.symm_apply_apply y
  · -- `ker (ext2Proj L) = range ιV`
    ext x; constructor
    · intro hx
      have h12 : w12 x = 0 := by
        have hx' : x = w01 x • e01 + w02 x • e02 + w12 x • e12 := by
          simpa [eExt2V, ext2ToF3, f3ToExt2] using (eExt2V.symm_apply_apply x).symm
        have hp : ext2Proj L x = w12 x • e12Q := by
          conv_lhs => rw [hx']
          rw [map_add, map_add, map_smul, map_smul, map_smul, hproj_e.1, hproj_e.2.1, hproj_e.2.2]
          simp
        change ext2Proj L x = 0 at hx
        rw [hp] at hx
        have := congrArg w12Q hx
        simpa [w12Q, e12Q, hc1Q_mk, hc2Q_mk, c1, c2, wedgeForm_apply] using this
      refine ⟨l0 ⊗ₜ[k] (w01 x • Submodule.Quotient.mk (b 1) + w02 x • Submodule.Quotient.mk (b 2)), ?_⟩
      simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul, hιV_spec]
      apply eExt2V.injective; ext i
      fin_cases i <;> simp [eExt2V, ext2ToF3, w01, w02, w12, l0, c0, c1, c2, wedgeForm_apply, h12]
    · rintro ⟨z, rfl⟩
      change ext2Proj L (ιV z) = 0
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add a b' ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | tmul l q =>
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          rw [hιV_spec]
          simp only [ext2Proj, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
          have hz : L.mkQ l.1 = 0 := (Submodule.Quotient.mk_eq_zero L).mpr l.2
          exact (exteriorPower.ιMulti k 2 (M := V ⧸ L)).toMultilinearMap.map_coord_zero 0 hz
  · -- Commutativity of left square
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b' ha hb => simp [ha, hb]
    | tmul l q =>
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        rw [hιV_spec, hφ_spec ⟨l.1, hLH l.2⟩ v]; rfl
  · -- Commutativity of right square
    intro y
    have hfun : (ψ.toLinearMap.comp ((TensorProduct.map (L.comap H.subtype).mkQ LinearMap.id).comp φ)) =
        ext2Proj L := by
      let lhs := ψ.toLinearMap.comp ((TensorProduct.map (L.comap H.subtype).mkQ LinearMap.id).comp φ)
      let midMap : H ⊗[k] (V ⧸ H) →ₗ[k] (H ⧸ L') ⊗[k] (V ⧸ H) :=
        TensorProduct.map (L.comap H.subtype).mkQ LinearMap.id
      have hψ0 : ψ 0 = 0 := ψ.map_zero
      have hmid0 : midMap 0 = 0 := midMap.map_zero
      have h01 : lhs e01 = ext2Proj L e01 := by
        have hφ01 : φ e01 = 0 := by
          rw [show e01 = exteriorPower.ιMulti k 2 ![h0.1, b 1] from rfl, hφ_spec h0 (b 1),
            (Submodule.Quotient.mk_eq_zero H).mpr hb1H, TensorProduct.tmul_zero]
        have hl : lhs e01 = ψ (midMap (φ e01)) := rfl
        rw [hl, hφ01, hmid0, hψ0, hproj_e.1]
      have h02 : lhs e02 = ext2Proj L e02 := by
        have hφ02 : φ e02 = h0 ⊗ₜ[k] Submodule.Quotient.mk (b 2) := hφ_spec h0 (b 2)
        have hl : lhs e02 = ψ (midMap (φ e02)) := rfl
        have hm : midMap (h0 ⊗ₜ[k] Submodule.Quotient.mk (b 2)) =
            (Submodule.Quotient.mk h0 : H ⧸ L') ⊗ₜ[k] Submodule.Quotient.mk (b 2) :=
          TensorProduct.map_tmul _ _ _ _
        have hz : (Submodule.Quotient.mk h0 : H ⧸ L') = 0 :=
          (Submodule.Quotient.mk_eq_zero L').mpr hb0L
        rw [hl, hφ02, hm, hz, TensorProduct.zero_tmul, hψ0, hproj_e.2.1]
      have h12' : lhs e12 = ext2Proj L e12 := by
        have hφ12 : φ e12 = h1 ⊗ₜ[k] Submodule.Quotient.mk (b 2) := hφ_spec h1 (b 2)
        have hl : lhs e12 = ψ (midMap (φ e12)) := rfl
        have hm : midMap (h1 ⊗ₜ[k] Submodule.Quotient.mk (b 2)) =
            (Submodule.Quotient.mk h1 : H ⧸ L') ⊗ₜ[k] Submodule.Quotient.mk (b 2) :=
          TensorProduct.map_tmul _ _ _ _
        rw [hl, hφ12, hm, hψ_spec h1 (b 2), hproj_e.2.2]
      apply ext2_eq_of_basis b; intro i j
      fin_cases i <;> fin_cases j
      · exact by rw [wedge_self, map_zero, map_zero]
      · exact h01
      · exact h02
      · change lhs (exteriorPower.ιMulti k 2 ![b 1, b 0]) = ext2Proj L (exteriorPower.ιMulti k 2 ![b 1, b 0])
        rw [wedge_swap (k := k) (b 1) (b 0), map_neg, map_neg, h01]
      · exact by rw [wedge_self, map_zero, map_zero]
      · exact h12'
      · change lhs (exteriorPower.ιMulti k 2 ![b 2, b 0]) = ext2Proj L (exteriorPower.ιMulti k 2 ![b 2, b 0])
        rw [wedge_swap (k := k) (b 2) (b 0), map_neg, map_neg, h02]
      · change lhs (exteriorPower.ιMulti k 2 ![b 2, b 1]) = ext2Proj L (exteriorPower.ιMulti k 2 ![b 2, b 1])
        rw [wedge_swap (k := k) (b 2) (b 1), map_neg, map_neg, h12']
      · exact by rw [wedge_self, map_zero, map_zero]
    exact congrArg (fun f => f y) hfun
  · rw [eExt2H.finrank_eq, Module.finrank_self]
  · rw [eVH.finrank_eq, Module.finrank_self]
  · rw [eHL.finrank_eq, Module.finrank_self]
  · rw [eExt2VL.finrank_eq, Module.finrank_self]

lemma part2 (k : Type u) [Field k] :
    Subsingleton (H0P1 k (-1)) ∧ Subsingleton (H1P1 k (-1)) ∧
    Nonempty (H0P1 k 0 ≃ₗ[k] k) ∧ Subsingleton (H1P1 k 0) ∧
    Nonempty (H0P1 k 1 ≃ₗ[k] (k × k)) ∧ Subsingleton (H1P1 k 1) ∧
    Nonempty (H1P1 k (-2) ≃ₗ[k] k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a b => Subtype.ext (Prod.ext ?_ ?_)⟩
    · ext i; rw [a.2.1 i, b.2.1 i]; simp [show ¬ ((i : ℤ) ≤ -1) by omega]
    · ext j; rw [a.2.2 j (by omega), b.2.2 j (by omega)]
  · refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | H x =>
    induction b using Submodule.Quotient.induction_on with | H y =>
    exact (Submodule.Quotient.eq _).mpr fun m hm1 hm2 => by omega
  · let e : H0P1 k 0 ≃ₗ[k] k :=
      LinearEquiv.ofLinearMap
        { toFun := fun a => a.1.1.coeff 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun c => ⟨(Polynomial.C c, Polynomial.C c),
            ⟨fun i => by
              cases i with
              | zero => simp
              | succ n =>
                rw [if_neg (by omega), Polynomial.coeff_C_succ],
             fun j hj => by
              cases j with
              | zero => omega
              | succ n => exact Polynomial.coeff_C_succ⟩⟩
          map_add' := fun a b => Subtype.ext (Prod.ext (map_add _ a b) (map_add _ a b))
          map_smul' := fun r a => Subtype.ext (Prod.ext
            (by ext n; change Polynomial.coeff (Polynomial.C (r * a)) n = r * Polynomial.coeff (Polynomial.C a) n; cases n <;> simp)
            (by ext n; change Polynomial.coeff (Polynomial.C (r * a)) n = r * Polynomial.coeff (Polynomial.C a) n; cases n <;> simp)) }
        (by apply LinearMap.ext; intro c; exact Polynomial.coeff_C_zero)
        (by
          apply LinearMap.ext; intro a; apply Subtype.ext; apply Prod.ext
          · ext i; cases i with
            | zero => exact Polynomial.coeff_C_zero
            | succ n =>
              change Polynomial.coeff (Polynomial.C (a.1.1.coeff 0)) (n + 1) = a.1.1.coeff (n + 1)
              rw [Polynomial.coeff_C_succ, a.2.1 (n + 1), if_neg (by omega)]
          · ext j; cases j with
            | zero =>
              have h := a.2.1 0
              rw [if_pos (by omega)] at h
              exact Polynomial.coeff_C_zero.trans h
            | succ n =>
              change Polynomial.coeff (Polynomial.C (a.1.1.coeff 0)) (n + 1) = a.1.2.coeff (n + 1)
              rw [Polynomial.coeff_C_succ, a.2.2 (n + 1) (by omega)])
    exact ⟨e⟩
  · refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | H x =>
    induction b using Submodule.Quotient.induction_on with | H y =>
    exact (Submodule.Quotient.eq _).mpr fun m hm1 hm2 => by omega
  · let e : H0P1 k 1 ≃ₗ[k] (k × k) :=
      LinearEquiv.ofLinearMap
        { toFun := fun a => (a.1.1.coeff 0, a.1.1.coeff 1)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        { toFun := fun p => ⟨(Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X,
                              Polynomial.C p.2 + Polynomial.C p.1 * Polynomial.X),
            ⟨fun i => by
              cases i with
              | zero => simp [Polynomial.coeff_C_mul_X_pow]
              | succ n =>
                cases n with
                | zero => simp [Polynomial.coeff_C_succ]
                | succ m =>
                  rw [if_neg (by omega), Polynomial.coeff_add, Polynomial.coeff_C_succ,
                    Polynomial.coeff_C_mul_X, if_neg (by omega), add_zero],
             fun j hj => by
              cases j with
              | zero => omega
              | succ n =>
                cases n with
                | zero => omega
                | succ m =>
                  rw [Polynomial.coeff_add, Polynomial.coeff_C_succ,
                    Polynomial.coeff_C_mul_X, if_neg (by omega), add_zero]⟩⟩
          map_add' := fun p q => Subtype.ext (Prod.ext
            (by ext n; cases n with
                | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X]
                | succ m => cases m with
                  | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X]
                  | succ r => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X])
            (by ext n; cases n with
                | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X]
                | succ m => cases m with
                  | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X]
                  | succ r => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X]))
          map_smul' := fun r p => Subtype.ext (Prod.ext
            (by ext n; cases n with
                | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X]
                | succ m => cases m with
                  | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X]
                  | succ s => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X])
            (by ext n; cases n with
                | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X]
                | succ m => cases m with
                  | zero => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X]
                  | succ s => simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X])) }
        (by
          apply LinearMap.ext; intro p; apply Prod.ext
          · change (Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X).coeff 0 = p.1
            simp [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X]
          · change (Polynomial.C p.1 + Polynomial.C p.2 * Polynomial.X).coeff 1 = p.2
            simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X])
        (by
          apply LinearMap.ext; intro a; apply Subtype.ext; apply Prod.ext
          · ext i; cases i with
            | zero =>
              change Polynomial.coeff (Polynomial.C (a.1.1.coeff 0) + Polynomial.C (a.1.1.coeff 1) * Polynomial.X) 0 = a.1.1.coeff 0
              simp [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X]
            | succ n =>
              cases n with
              | zero =>
                change Polynomial.coeff (Polynomial.C (a.1.1.coeff 0) + Polynomial.C (a.1.1.coeff 1) * Polynomial.X) 1 = a.1.1.coeff 1
                simp [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X]
              | succ m =>
                change Polynomial.coeff (Polynomial.C _ + Polynomial.C _ * Polynomial.X) (m + 2) = a.1.1.coeff (m + 2)
                rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
                  if_neg (by omega), add_zero, a.2.1 (m + 2), if_neg (by omega)]
          · ext j; cases j with
            | zero =>
              have h := a.2.1 1; rw [if_pos (by omega)] at h
              change Polynomial.coeff (Polynomial.C (a.1.1.coeff 1) + Polynomial.C (a.1.1.coeff 0) * Polynomial.X) 0 = a.1.2.coeff 0
              rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X, if_neg (by omega), add_zero]
              exact h
            | succ n =>
              cases n with
              | zero =>
                have h := a.2.1 0; rw [if_pos (by omega)] at h
                change Polynomial.coeff (Polynomial.C (a.1.1.coeff 1) + Polynomial.C (a.1.1.coeff 0) * Polynomial.X) 1 = a.1.2.coeff 1
                rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X, if_pos rfl, zero_add]
                exact h
              | succ m =>
                change Polynomial.coeff (Polynomial.C (a.1.1.coeff 1) + Polynomial.C (a.1.1.coeff 0) * Polynomial.X) (m + 2) = a.1.2.coeff (m + 2)
                rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
                  if_neg (by omega), add_zero, a.2.2 (m + 2) (by omega)])
    exact ⟨e⟩
  · refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with | H x =>
    induction b using Submodule.Quotient.induction_on with | H y =>
    exact (Submodule.Quotient.eq _).mpr fun m hm1 hm2 => by omega
  · let ev : (ℤ →₀ k) →ₗ[k] k :=
      { toFun := fun f => f (-1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let e : H1P1 k (-2) ≃ₗ[k] k :=
      LinearEquiv.ofLinearMap
        ((B1P1 k (-2)).liftQ ev fun f hf => hf (-1) (by omega) (by omega))
        ((B1P1 k (-2)).mkQ.comp (LinearMap.toSpanSingleton k (ℤ →₀ k) (Finsupp.single (-1) 1)))
        (by apply LinearMap.ext; intro c; change (c • Finsupp.single (-1) (1 : k)) (-1) = c; simp)
        (by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H f =>
            change Submodule.Quotient.mk (f (-1) • Finsupp.single (-1) 1) = Submodule.Quotient.mk f
            rw [Submodule.Quotient.eq]
            intro m hm1 hm2
            have hm : m = -1 := by omega
            subst hm; simp)
    exact ⟨e⟩

lemma part3 (k : Type u) [Field k] :
    Subsingleton (H0P2 k (-1)) ∧
    (∀ i : Fin 3, coordP2 k i ∈ H0P2 k 1) ∧
    Nonempty (H0P2 k 1 ≃ₗ[k] (Fin 3 → k)) ∧
    (∀ s : Fin 3 → H0P2 k (-1),
      (s 0).1.1 * (coordP2 k 0).1 + (s 1).1.1 * (coordP2 k 1).1 + (s 2).1.1 * (coordP2 k 2).1 ≠ 1) := by
  have hsub : Subsingleton (H0P2 k (-1)) := by
    refine ⟨fun a b => Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · ext e; rw [a.2.1 e (by omega), b.2.1 e (by omega)]
    · ext e; rw [a.2.2.1 e, b.2.2.1 e, if_neg (by omega), if_neg (by omega)]
    · ext e; rw [a.2.2.2 e, b.2.2.2 e, if_neg (by omega), if_neg (by omega)]
  have hmk : ∀ (e : Fin 2 →₀ ℕ) (a b : ℕ), e 0 = a → e 1 = b →
      e = Finsupp.single 0 a + Finsupp.single 1 b := fun e a b h0 h1 => by
    ext t; fin_cases t <;> simp [h0, h1]
  have hcoord : ∀ i : Fin 3, coordP2 k i ∈ H0P2 k 1 := fun i => by
    fin_cases i
    · refine ⟨fun e he => ?_, fun e => ?_, fun e => ?_⟩
      · change MvPolynomial.coeff e 1 = 0
        rw [MvPolynomial.coeff_one, if_neg]; intro h; subst h; simp at he
      · change MvPolynomial.coeff e (MvPolynomial.X 0) = _
        rw [MvPolynomial.coeff_X]
        by_cases hsum : ((e 0 + e 1 : ℕ) : ℤ) ≤ 1
        · rw [if_pos hsum]; dsimp only [coordP2]; rw [MvPolynomial.coeff_one]
          by_cases h1 : Finsupp.single (0 : Fin 2) 1 = e
          · subst h1; simp
          · rw [if_neg h1, if_neg]; intro h0
            have ha := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
            have hb := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
            simp at ha hb
            exact h1 (by simpa using (hmk e 1 0 (by omega) (by omega)).symm)
        · rw [if_neg hsum, if_neg]; intro h1; subst h1; simp at hsum
      · change MvPolynomial.coeff e (MvPolynomial.X 0) = _
        rw [MvPolynomial.coeff_X]
        by_cases hsum : ((e 0 + e 1 : ℕ) : ℤ) ≤ 1
        · rw [if_pos hsum]; dsimp only [coordP2]; rw [MvPolynomial.coeff_one]
          by_cases h1 : Finsupp.single (0 : Fin 2) 1 = e
          · subst h1; simp
          · rw [if_neg h1, if_neg]; intro h0
            have ha := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h0
            have hb := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h0
            simp at ha hb
            exact h1 (by simpa using (hmk e 1 0 (by omega) (by omega)).symm)
        · rw [if_neg hsum, if_neg]; intro h1; subst h1; simp at hsum
    · refine ⟨fun e he => ?_, fun e => ?_, fun e => ?_⟩
      · change MvPolynomial.coeff e (MvPolynomial.X 0) = 0
        rw [MvPolynomial.coeff_X, if_neg]; intro h; subst h; simp at he
      · change MvPolynomial.coeff e 1 = _
        rw [MvPolynomial.coeff_one]
        by_cases hsum : ((e 0 + e 1 : ℕ) : ℤ) ≤ 1
        · rw [if_pos hsum]; dsimp only [coordP2]; rw [MvPolynomial.coeff_X]
          by_cases h0 : 0 = e
          · subst h0; simp
          · rw [if_neg h0, if_neg]; intro h1
            have ha := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
            have hb := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
            simp at ha hb
            exact h0 (by ext t; fin_cases t <;> simp <;> omega)
        · rw [if_neg hsum, if_neg]; intro h0; subst h0; simp at hsum
      · change MvPolynomial.coeff e (MvPolynomial.X 1) = _
        rw [MvPolynomial.coeff_X]
        by_cases hsum : ((e 0 + e 1 : ℕ) : ℤ) ≤ 1
        · rw [if_pos hsum]; dsimp only [coordP2]; rw [MvPolynomial.coeff_X]
          by_cases h1 : Finsupp.single (1 : Fin 2) 1 = e
          · subst h1; simp
          · rw [if_neg h1, if_neg]; intro h2
            have ha := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h2
            have hb := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h2
            simp at ha hb
            exact h1 (by simpa using (hmk e 0 1 (by omega) (by omega)).symm)
        · rw [if_neg hsum, if_neg]; intro h1; subst h1; simp at hsum
    · refine ⟨fun e he => ?_, fun e => ?_, fun e => ?_⟩
      · change MvPolynomial.coeff e (MvPolynomial.X 1) = 0
        rw [MvPolynomial.coeff_X, if_neg]; intro h; subst h; simp at he
      · change MvPolynomial.coeff e (MvPolynomial.X 1) = _
        rw [MvPolynomial.coeff_X]
        by_cases hsum : ((e 0 + e 1 : ℕ) : ℤ) ≤ 1
        · rw [if_pos hsum]; dsimp only [coordP2]; rw [MvPolynomial.coeff_X]
          by_cases h1 : Finsupp.single (1 : Fin 2) 1 = e
          · subst h1; simp
          · rw [if_neg h1, if_neg]; intro h2
            have ha := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h2
            have hb := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h2
            simp at ha hb
            exact h1 (by simpa using (hmk e 0 1 (by omega) (by omega)).symm)
        · rw [if_neg hsum, if_neg]; intro h1; subst h1; simp at hsum
      · change MvPolynomial.coeff e 1 = _
        rw [MvPolynomial.coeff_one]
        by_cases hsum : ((e 0 + e 1 : ℕ) : ℤ) ≤ 1
        · rw [if_pos hsum]; dsimp only [coordP2]; rw [MvPolynomial.coeff_X]
          by_cases h0 : 0 = e
          · subst h0; simp
          · rw [if_neg h0, if_neg]; intro h1
            have ha := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h1
            have hb := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h1
            simp at ha hb
            exact h0 (by ext t; fin_cases t <;> simp <;> omega)
        · rw [if_neg hsum, if_neg]; intro h0; subst h0; simp at hsum
  let e0 : Fin 2 →₀ ℕ := 0
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e2 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let equiv1 : H0P2 k 1 ≃ₗ[k] (Fin 3 → k) :=
    LinearEquiv.ofLinearMap
      { toFun := fun t => ![MvPolynomial.coeff e0 t.1.1, MvPolynomial.coeff e1 t.1.1, MvPolynomial.coeff e2 t.1.1]
        map_add' := fun a b => by funext i; fin_cases i <;> exact MvPolynomial.coeff_add _ a.1.1 b.1.1
        map_smul' := fun r a => by funext i; fin_cases i <;> simp }
      { toFun := fun c => c 0 • ⟨coordP2 k 0, hcoord 0⟩ + c 1 • ⟨coordP2 k 1, hcoord 1⟩ + c 2 • ⟨coordP2 k 2, hcoord 2⟩
        map_add' := fun a b => by simp [add_smul]; abel
        map_smul' := fun r a => by simp [smul_add, mul_smul] }
      (by
        have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
        have h12 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        apply LinearMap.ext; intro c; ext i
        fin_cases i <;>
          simp [e0, e1, e2, coordP2, MvPolynomial.coeff_add, MvPolynomial.coeff_one,
            MvPolynomial.coeff_X, h01, h02, h12, h01.symm, h02.symm, h12.symm])
      (by
        apply LinearMap.ext; intro t; apply Subtype.ext
        have h1_eq : t.1.1 = (MvPolynomial.coeff e0 t.1.1) • (1 : MvPolynomial (Fin 2) k) +
            (MvPolynomial.coeff e1 t.1.1) • MvPolynomial.X 0 +
            (MvPolynomial.coeff e2 t.1.1) • MvPolynomial.X 1 := by
          ext e
          simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul,
            MvPolynomial.coeff_one, MvPolynomial.coeff_X]
          by_cases hsum : e 0 + e 1 ≤ 1
          · have hcase : e = e0 ∨ e = e1 ∨ e = e2 := by
              by_cases h0 : e 0 = 0
              · by_cases h1 : e 1 = 0
                · left; ext j; fin_cases j <;> simp [e0, h0, h1]
                · right; right; ext j; fin_cases j <;> simp [e2] <;> omega
              · right; left; ext j; fin_cases j <;> simp [e1] <;> omega
            have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
            have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
            have h12 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
              have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
            rcases hcase with rfl | rfl | rfl <;>
              simp [e0, e1, e2, h01, h02, h12, h01.symm, h02.symm, h12.symm]
          · rw [t.2.1 e (by omega)]
            have hne0 : 0 ≠ e := fun h => hsum (by rw [← h]; simp)
            have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ e := fun h => hsum (by rw [← h]; simp)
            have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ e := fun h => hsum (by rw [← h]; simp)
            simp [hne0, hne1, hne2]
        let rhs : H0P2 k 1 := (MvPolynomial.coeff e0 t.1.1 • ⟨coordP2 k 0, hcoord 0⟩ +
            MvPolynomial.coeff e1 t.1.1 • ⟨coordP2 k 1, hcoord 1⟩ +
            MvPolynomial.coeff e2 t.1.1 • ⟨coordP2 k 2, hcoord 2⟩ : H0P2 k 1)
        have hmem_rhs : rhs.1.1 = t.1.1 := by
          change _ = t.1.1
          simpa [rhs, coordP2] using h1_eq.symm
        apply Prod.ext
        · exact hmem_rhs
        · apply Prod.ext
          · ext e
            change MvPolynomial.coeff e rhs.1.2.1 = MvPolynomial.coeff e t.1.2.1
            rw [rhs.2.2.1 e, t.2.2.1 e, hmem_rhs]
          · ext e
            change MvPolynomial.coeff e rhs.1.2.2 = MvPolynomial.coeff e t.1.2.2
            rw [rhs.2.2.2 e, t.2.2.2 e, hmem_rhs])
  have hnonsplit : ∀ s : Fin 3 → H0P2 k (-1),
      (s 0).1.1 * (coordP2 k 0).1 + (s 1).1.1 * (coordP2 k 1).1 + (s 2).1.1 * (coordP2 k 2).1 ≠ 1 := by
    intro s
    have h0 : (s 0).1.1 = 0 := congrArg (fun x : H0P2 k (-1) => x.1.1) (@Subsingleton.elim _ hsub (s 0) 0)
    have h1 : (s 1).1.1 = 0 := congrArg (fun x : H0P2 k (-1) => x.1.1) (@Subsingleton.elim _ hsub (s 1) 0)
    have h2 : (s 2).1.1 = 0 := congrArg (fun x : H0P2 k (-1) => x.1.1) (@Subsingleton.elim _ hsub (s 2) 0)
    rw [h0, h1, h2]; simp
  exact ⟨hsub, hcoord, ⟨equiv1⟩, hnonsplit⟩

end OMA253352

theorem OMA.solution : type_of% @OMA.S_mo_253352.main :=
  ⟨OMA253352.part1, OMA253352.part2, OMA253352.part3⟩
