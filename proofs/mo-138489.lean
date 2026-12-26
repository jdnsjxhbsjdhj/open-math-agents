import OMAStatements.S_mo_138489
import Mathlib

namespace OMA.P_mo_138489

open OMA.S_mo_138489

universe u

section Pillar1

lemma distinct_eigenvectors_zero {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (a0 a1 a2 : K) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (v0 v1 v2 : V) (hv0 : T v0 = a0 • v0) (hv1 : T v1 = a1 • v1) (hv2 : T v2 = a2 • v2)
    (hsum : v0 + v1 + v2 = 0) : v0 = 0 ∧ v1 = 0 ∧ v2 = 0 := by
  have h1 : a0 • v0 + a1 • v1 + a2 • v2 = 0 := by
    have hT := congrArg T hsum
    rw [map_add, map_add, map_zero, hv0, hv1, hv2] at hT
    exact hT
  have h2 : a0 ^ 2 • v0 + a1 ^ 2 • v1 + a2 ^ 2 • v2 = 0 := by
    have hT := congrArg T h1
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, hv0, hv1, hv2,
      smul_smul, smul_smul, smul_smul, ← sq, ← sq, ← sq] at hT
    exact hT
  -- Eliminate v0: (a1 - a0) • v1 + (a2 - a0) • v2 = 0
  have he1 : (a1 - a0) • v1 + (a2 - a0) • v2 = 0 := by
    calc (a1 - a0) • v1 + (a2 - a0) • v2
        = a0 • v0 + a1 • v1 + a2 • v2 - a0 • (v0 + v1 + v2) := by
          rw [smul_add, smul_add, sub_smul, sub_smul]; abel
      _ = 0 := by rw [h1, hsum, smul_zero, sub_zero]
  -- Apply T to he1 and subtract a1 • he1 to eliminate v1: (a2 - a1)*(a2 - a0) • v2 = 0
  have he2 : ((a2 - a1) * (a2 - a0)) • v2 = 0 := by
    have hTe1 := congrArg T he1
    rw [map_add, map_smul, map_smul, map_zero, hv1, hv2, smul_smul, smul_smul] at hTe1
    have hsub : ((a1 - a0) * a1) • v1 + ((a2 - a0) * a2) • v2 -
        a1 • ((a1 - a0) • v1 + (a2 - a0) • v2) = 0 := by
      rw [hTe1, he1, smul_zero, sub_zero]
    calc ((a2 - a1) * (a2 - a0)) • v2
        = ((a2 - a0) * a2 - a1 * (a2 - a0)) • v2 := by ring_nf
      _ = ((a1 - a0) * a1) • v1 + ((a2 - a0) * a2) • v2 -
            a1 • ((a1 - a0) • v1 + (a2 - a0) • v2) := by
          rw [smul_add, smul_smul, smul_smul, sub_smul, mul_comm (a1 - a0) a1]; abel
      _ = 0 := hsub
  have hv2_zero : v2 = 0 := by
    have hne : (a2 - a1) * (a2 - a0) ≠ 0 := mul_ne_zero (sub_ne_zero.2 h12.symm) (sub_ne_zero.2 h02.symm)
    exact (smul_eq_zero.1 he2).resolve_left hne
  have hv1_zero : v1 = 0 := by
    rw [hv2_zero, smul_zero, add_zero] at he1
    exact (smul_eq_zero.1 he1).resolve_left (sub_ne_zero.2 h01.symm)
  have hv0_zero : v0 = 0 := by
    rw [hv1_zero, hv2_zero, add_zero, add_zero] at hsum
    exact hsum
  exact ⟨hv0_zero, hv1_zero, hv2_zero⟩

lemma pillar1 (G : Type u) [Group G] (K : Type u) [Field K] (χ : G →* Kˣ)
    (V V' : Type u) [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (ρ : G →* (V ≃ₗ[K] V)) (ρ' : G →* (V' ≃ₗ[K] V'))
    (V0 V1 V2 : Submodule K V) (V0' V1' V2' : Submodule K V')
    (hg : ∃ g : G, (χ g : K) ≠ 1 ∧ (χ g : K) ^ 2 ≠ 1)
    (hspan : ∀ v : V, ∃ v0 ∈ V0, ∃ v1 ∈ V1, ∃ v2 ∈ V2, v = v0 + v1 + v2)
    (hspan' : ∀ w : V', ∃ w0 ∈ V0', ∃ w1 ∈ V1', ∃ w2 ∈ V2', w = w0 + w1 + w2)
    (hV0 : ∀ g : G, ∀ v ∈ V0, ρ g v = v)
    (hV1 : ∀ g : G, ∀ v ∈ V1, ρ g v = ((χ g)⁻¹ : Kˣ) • v)
    (hV2 : ∀ g : G, ∀ v ∈ V2, ρ g v = (((χ g)⁻¹ : Kˣ) ^ 2) • v)
    (hV0' : ∀ g : G, ∀ w ∈ V0', ρ' g w = w)
    (hV1' : ∀ g : G, ∀ w ∈ V1', ρ' g w = ((χ g)⁻¹ : Kˣ) • w)
    (hV2' : ∀ g : G, ∀ w ∈ V2', ρ' g w = (((χ g)⁻¹ : Kˣ) ^ 2) • w) :
    (∀ v0 ∈ V0, ∀ v1 ∈ V1, ∀ v2 ∈ V2, v0 + v1 + v2 = 0 → v0 = 0 ∧ v1 = 0 ∧ v2 = 0) ∧
    (∀ φ : V →ₗ[K] V', (∀ g v, φ (ρ g v) = ρ' g (φ v)) →
      (∀ v ∈ V0, φ v ∈ V0') ∧ (∀ v ∈ V1, φ v ∈ V1') ∧ (∀ v ∈ V2, φ v ∈ V2')) := by
  obtain ⟨g, hne1, hne2⟩ := hg
  set c : K := (((χ g)⁻¹ : Kˣ) : K)
  have hc_mul : (χ g : K) * c = 1 := by
    change (χ g : K) * (((χ g)⁻¹ : Kˣ) : K) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc_ne0 : c ≠ 0 := Units.ne_zero _
  have h01 : (1 : K) ≠ c := by
    intro h
    have : (χ g : K) = 1 := by
      have := hc_mul; rw [← h, mul_one] at this; exact this
    exact hne1 this
  have h02 : (1 : K) ≠ c ^ 2 := by
    intro h
    have : (χ g : K) ^ 2 = 1 := by
      have hsq : ((χ g : K) * c) ^ 2 = 1 := by rw [hc_mul]; ring
      rw [mul_pow, ← h, mul_one] at hsq
      exact hsq
    exact hne2 this
  have h12 : c ≠ c ^ 2 := by
    intro h
    have : c * (1 - c) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · exact hc_ne0 h0
    · exact h01 (sub_eq_zero.1 h1)
  have hsmul1 : ∀ (x : V), ((χ g)⁻¹ : Kˣ) • x = c • x := fun _ => rfl
  have hsmul2 : ∀ (x : V), (((χ g)⁻¹ : Kˣ) ^ 2) • x = c ^ 2 • x := fun x => by
    change (((((χ g)⁻¹ : Kˣ) ^ 2 : Kˣ) : K) • x) = _
    rw [Units.val_pow_eq_pow_val]
  have hsmul1' : ∀ (x : V'), ((χ g)⁻¹ : Kˣ) • x = c • x := fun _ => rfl
  have hsmul2' : ∀ (x : V'), (((χ g)⁻¹ : Kˣ) ^ 2) • x = c ^ 2 • x := fun x => by
    change (((((χ g)⁻¹ : Kˣ) ^ 2 : Kˣ) : K) • x) = _
    rw [Units.val_pow_eq_pow_val]
  constructor
  · intro v0 hv0 v1 hv1 v2 hv2 hsum
    exact distinct_eigenvectors_zero (ρ g).toLinearMap 1 c (c ^ 2) h01 h02 h12 v0 v1 v2
      (by simp [hV0 g v0 hv0])
      (by change ρ g v1 = c • v1; rw [hV1 g v1 hv1]; rfl)
      (by change ρ g v2 = c ^ 2 • v2; rw [hV2 g v2 hv2, hsmul2])
      hsum
  · intro φ hφ
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨w0, hw0, w1, hw1, w2, hw2, hdec⟩ := hspan' (φ v)
      have hT : ρ' g (φ v) = (1 : K) • (φ v) := by
        rw [one_smul, ← hφ g v, hV0 g v hv]
      have hTdec : w0 + c • w1 + c ^ 2 • w2 = w0 + w1 + w2 := by
        calc w0 + c • w1 + c ^ 2 • w2
            = ρ' g w0 + ρ' g w1 + ρ' g w2 := by
              rw [hV0' g w0 hw0, hV1' g w1 hw1, hV2' g w2 hw2, hsmul1', hsmul2']
          _ = ρ' g (w0 + w1 + w2) := by rw [map_add, map_add]
          _ = ρ' g (φ v) := by rw [← hdec]
          _ = φ v := by simpa using hT
          _ = w0 + w1 + w2 := hdec
      have hzero : (0 : V') + (c - 1) • w1 + (c ^ 2 - 1) • w2 = 0 := by
        rw [zero_add, sub_smul, sub_smul, one_smul, one_smul]
        have : w0 + c • w1 + c ^ 2 • w2 - (w0 + w1 + w2) = 0 := sub_eq_zero.2 hTdec
        calc c • w1 - w1 + (c ^ 2 • w2 - w2)
            = w0 + c • w1 + c ^ 2 • w2 - (w0 + w1 + w2) := by abel
          _ = 0 := this
      have hres := distinct_eigenvectors_zero (ρ' g).toLinearMap 1 c (c ^ 2) h01 h02 h12
        0 ((c - 1) • w1) ((c ^ 2 - 1) • w2)
        (by simp)
        (by
          change ρ' g ((c - 1) • w1) = c • ((c - 1) • w1)
          rw [map_smul, hV1' g w1 hw1, hsmul1', smul_comm])
        (by
          change ρ' g ((c ^ 2 - 1) • w2) = c ^ 2 • ((c ^ 2 - 1) • w2)
          rw [map_smul, hV2' g w2 hw2, hsmul2', smul_comm])
        hzero
      have hw1_0 : w1 = 0 := (smul_eq_zero.1 hres.2.1).resolve_left (sub_ne_zero.2 h01.symm)
      have hw2_0 : w2 = 0 := (smul_eq_zero.1 hres.2.2).resolve_left (sub_ne_zero.2 h02.symm)
      rw [hdec, hw1_0, hw2_0, add_zero, add_zero]
      exact hw0
    · intro v hv
      obtain ⟨w0, hw0, w1, hw1, w2, hw2, hdec⟩ := hspan' (φ v)
      have hT : ρ' g (φ v) = c • (φ v) := by
        rw [← hφ g v, hV1 g v hv, hsmul1, map_smul]
      have hTdec : w0 + c • w1 + c ^ 2 • w2 = c • w0 + c • w1 + c • w2 := by
        calc w0 + c • w1 + c ^ 2 • w2
            = ρ' g w0 + ρ' g w1 + ρ' g w2 := by
              rw [hV0' g w0 hw0, hV1' g w1 hw1, hV2' g w2 hw2, hsmul1', hsmul2']
          _ = ρ' g (w0 + w1 + w2) := by rw [map_add, map_add]
          _ = ρ' g (φ v) := by rw [← hdec]
          _ = c • (w0 + w1 + w2) := by rw [hT, hdec]
          _ = c • w0 + c • w1 + c • w2 := by rw [smul_add, smul_add]
      have hzero : (1 - c) • w0 + (0 : V') + (c ^ 2 - c) • w2 = 0 := by
        rw [add_zero, sub_smul, sub_smul, one_smul]
        have : w0 + c • w1 + c ^ 2 • w2 - (c • w0 + c • w1 + c • w2) = 0 := sub_eq_zero.2 hTdec
        calc w0 - c • w0 + (c ^ 2 • w2 - c • w2)
            = w0 + c • w1 + c ^ 2 • w2 - (c • w0 + c • w1 + c • w2) := by abel
          _ = 0 := this
      have hres := distinct_eigenvectors_zero (ρ' g).toLinearMap 1 c (c ^ 2) h01 h02 h12
        ((1 - c) • w0) 0 ((c ^ 2 - c) • w2)
        (by
          change ρ' g ((1 - c) • w0) = (1 : K) • ((1 - c) • w0)
          rw [map_smul, hV0' g w0 hw0, one_smul])
        (by simp)
        (by
          change ρ' g ((c ^ 2 - c) • w2) = c ^ 2 • ((c ^ 2 - c) • w2)
          rw [map_smul, hV2' g w2 hw2, hsmul2', smul_comm])
        hzero
      have hw0_0 : w0 = 0 := (smul_eq_zero.1 hres.1).resolve_left (sub_ne_zero.2 h01)
      have hw2_0 : w2 = 0 := (smul_eq_zero.1 hres.2.2).resolve_left (sub_ne_zero.2 h12.symm)
      rw [hdec, hw0_0, hw2_0, zero_add, add_zero]
      exact hw1
    · intro v hv
      obtain ⟨w0, hw0, w1, hw1, w2, hw2, hdec⟩ := hspan' (φ v)
      have hT : ρ' g (φ v) = c ^ 2 • (φ v) := by
        rw [← hφ g v, hV2 g v hv, hsmul2, map_smul]
      have hTdec : w0 + c • w1 + c ^ 2 • w2 = c ^ 2 • w0 + c ^ 2 • w1 + c ^ 2 • w2 := by
        calc w0 + c • w1 + c ^ 2 • w2
            = ρ' g w0 + ρ' g w1 + ρ' g w2 := by
              rw [hV0' g w0 hw0, hV1' g w1 hw1, hV2' g w2 hw2, hsmul1', hsmul2']
          _ = ρ' g (w0 + w1 + w2) := by rw [map_add, map_add]
          _ = ρ' g (φ v) := by rw [← hdec]
          _ = c ^ 2 • (w0 + w1 + w2) := by rw [hT, hdec]
          _ = c ^ 2 • w0 + c ^ 2 • w1 + c ^ 2 • w2 := by rw [smul_add, smul_add]
      have hzero : (1 - c ^ 2) • w0 + (c - c ^ 2) • w1 + (0 : V') = 0 := by
        rw [add_zero, sub_smul, sub_smul, one_smul]
        have : w0 + c • w1 + c ^ 2 • w2 - (c ^ 2 • w0 + c ^ 2 • w1 + c ^ 2 • w2) = 0 :=
          sub_eq_zero.2 hTdec
        calc w0 - c ^ 2 • w0 + (c • w1 - c ^ 2 • w1)
            = w0 + c • w1 + c ^ 2 • w2 - (c ^ 2 • w0 + c ^ 2 • w1 + c ^ 2 • w2) := by abel
          _ = 0 := this
      have hres := distinct_eigenvectors_zero (ρ' g).toLinearMap 1 c (c ^ 2) h01 h02 h12
        ((1 - c ^ 2) • w0) ((c - c ^ 2) • w1) 0
        (by
          change ρ' g ((1 - c ^ 2) • w0) = (1 : K) • ((1 - c ^ 2) • w0)
          rw [map_smul, hV0' g w0 hw0, one_smul])
        (by
          change ρ' g ((c - c ^ 2) • w1) = c • ((c - c ^ 2) • w1)
          rw [map_smul, hV1' g w1 hw1, hsmul1', smul_comm])
        (by simp)
        hzero
      have hw0_0 : w0 = 0 := (smul_eq_zero.1 hres.1).resolve_left (sub_ne_zero.2 h02)
      have hw1_0 : w1 = 0 := (smul_eq_zero.1 hres.2.1).resolve_left (sub_ne_zero.2 h12)
      rw [hdec, hw0_0, hw1_0, zero_add, zero_add]
      exact hw2

end Pillar1

section Pillar2

lemma pillar2 (R : Type u) [CommRing R] (V V' : Type u) [AddCommGroup V] [Module R V]
    [AddCommGroup V'] [Module R V']
    (B : V →ₗ[R] V →ₗ[R] R) (B' : V' →ₗ[R] V' →ₗ[R] R)
    (F2 : Submodule R V) (F2' : Submodule R V') (φ : V ≃ₗ[R] V')
    (hiso : ∀ u ∈ F2, ∀ v ∈ F2, B u v = 0)
    (hisom : ∀ x y, B' (φ x) (φ y) = B x y)
    (hF2 : Submodule.map φ.toLinearMap F2 = F2') :
    F2 ≤ bilinOrth B F2 ∧
    Submodule.map φ.toLinearMap (bilinOrth B F2) = bilinOrth B' F2' := by
  refine ⟨fun u hu v hv => hiso u hu v hv, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩ w' hw'
    rw [← hF2, Submodule.mem_map] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    change B' (φ x) (φ w) = 0
    rw [hisom]
    exact hx w hw
  · intro hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    intro w hw
    rw [← hisom, φ.apply_symm_apply]
    have hfw : φ w ∈ F2' := by
      rw [← hF2]
      exact Submodule.mem_map_of_mem hw
    exact hy (φ w) hfw

end Pillar2

section Pillar3

lemma pillar3 (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : Type u) [Group G] (M : Type u) [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] R) (ρ : G →* (M ≃ₗ[R] M)) (F2 : Submodule R M)
    (hsym : ∀ x y, B x y = B y x)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    ((∀ x y, B (-x) (-y) = B x y) ∧
     (∀ g x, -(ρ g x) = ρ g (-x)) ∧
     (∀ (W : Submodule R M) x, x ∈ W → -x ∈ W) ∧
     (∀ h : M, 0 < B h h → B h (-h) < 0)) ∧
    (∀ δ : M, B δ δ = -2 →
      (∀ x, plReflection B δ (plReflection B δ x) = x) ∧
      (∀ x y, B (plReflection B δ x) (plReflection B δ y) = B x y) ∧
      plReflection B δ δ = -δ ∧
      (∀ x, B x δ = 0 → plReflection B δ x = x) ∧
      ((∀ g, ρ g δ = δ) → ∀ g x, plReflection B δ (ρ g x) = ρ g (plReflection B δ x)) ∧
      (δ ∈ bilinOrth B F2 →
        (∀ ω ∈ F2, plReflection B δ ω = ω) ∧
        (∀ x ∈ bilinOrth B F2, plReflection B δ x ∈ bilinOrth B F2)) ∧
      (∀ h : M, 0 < B h δ → B (plReflection B δ h) δ < 0) ∧
      (∀ (φ : M ≃ₗ[R] M) (h : M), B (φ h) δ < 0 →
        0 < B (plReflection B δ (φ h)) δ)) := by
  constructor
  · refine ⟨fun x y => by simp, fun g x => by simp, fun W x hx => W.neg_mem hx, fun h hh => ?_⟩
    rw [map_neg]
    exact neg_lt_zero.2 hh
  · intro δ hδ
    have hinv : ∀ x, plReflection B δ (plReflection B δ x) = x := by
      intro x
      simp only [plReflection, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hδ]
      module
    have hisom : ∀ x y, B (plReflection B δ x) (plReflection B δ y) = B x y := by
      intro x y
      simp only [plReflection, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hδ, hsym δ y]
      ring
    have hneg : plReflection B δ δ = -δ := by
      simp only [plReflection, LinearMap.coe_mk, AddHom.coe_mk, hδ]
      have h2 : (-2 : R) • δ = -(δ + δ) := by
        rw [neg_smul, show (2 : R) = 1 + 1 from by ring, add_smul, one_smul]
      rw [h2]
      abel
    have hfix : ∀ x, B x δ = 0 → plReflection B δ x = x := by
      intro x hx
      simp [plReflection, hx]
    have hequiv : (∀ g, ρ g δ = δ) → ∀ g x, plReflection B δ (ρ g x) = ρ g (plReflection B δ x) := by
      intro hδg g x
      simp only [plReflection, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hδg g]
      have hB : B (ρ g x) δ = B x δ := by
        conv_lhs => rw [← hδg g]
        exact hρ g x δ
      rw [hB]
    have hfilt : δ ∈ bilinOrth B F2 →
        (∀ ω ∈ F2, plReflection B δ ω = ω) ∧
        (∀ x ∈ bilinOrth B F2, plReflection B δ x ∈ bilinOrth B F2) := by
      intro hδF2
      have hfixF2 : ∀ ω ∈ F2, plReflection B δ ω = ω := fun ω hω =>
        hfix ω (by rw [hsym]; exact hδF2 ω hω)
      refine ⟨hfixF2, fun x hx ω hω => ?_⟩
      rw [← hfixF2 ω hω, hisom]
      exact hx ω hω
    have hflip : ∀ h : M, B (plReflection B δ h) δ = -B h δ := by
      intro h
      calc B (plReflection B δ h) δ = B (plReflection B δ h) (plReflection B δ (plReflection B δ δ)) := by
            rw [hinv]
        _ = B h (plReflection B δ δ) := hisom h (plReflection B δ δ)
        _ = B h (-δ) := by rw [hneg]
        _ = -B h δ := map_neg _ _
    refine ⟨hinv, hisom, hneg, hfix, hequiv, hfilt,
      fun h hh => by rw [hflip]; exact neg_lt_zero.2 hh,
      fun φ h hh => by rw [hflip]; exact neg_pos.2 hh⟩

end Pillar3

section Pillar4

lemma pillar4 :
    (∀ x y : ℤ × ℤ, hypBilin x y = hypBilin y x) ∧
    (∀ x : ℤ × ℤ, Even (hypBilin x x)) ∧
    hypGram.det = -1 ∧
    hypBilin (1, -1) (1, -1) = -2 ∧
    (∀ a b : ℤ, plReflection hypBilin (1, -1) (a, b) = (b, a)) ∧
    0 < hypBilin (1, 2) (1, 2) ∧
    0 < hypBilin (1, 2) (1, -1) ∧
    hypBilin (plReflection hypBilin (1, -1) (1, 2)) (1, -1) < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; change x.1 * y.2 + x.2 * y.1 = y.1 * x.2 + y.2 * x.1; ring
  · intro x; refine ⟨x.1 * x.2, ?_⟩; change x.1 * x.2 + x.2 * x.1 = _; ring
  · rw [Matrix.det_fin_two]
    decide
  · decide
  · intro a b
    ext
    · change a + (a * (-1) + b * 1) * 1 = b; ring
    · change b + (a * (-1) + b * 1) * (-1) = a; ring
  · decide
  · decide
  · decide

end Pillar4

end OMA.P_mo_138489

open OMA.S_mo_138489 OMA.P_mo_138489

theorem OMA.solution : type_of% @OMA.S_mo_138489.main :=
  ⟨fun G _ K _ χ V V' _ _ _ _ ρ ρ' V0 V1 V2 V0' V1' V2' hg hs hs' h0 h1 h2 h0' h1' h2' =>
     pillar1 G K χ V V' ρ ρ' V0 V1 V2 V0' V1' V2' hg hs hs' h0 h1 h2 h0' h1' h2',
   fun R _ V V' _ _ _ _ B B' F2 F2' φ hiso hisom hF2 =>
     pillar2 R V V' B B' F2 F2' φ hiso hisom hF2,
   fun R _ _ _ G _ M _ _ B ρ F2 hsym hρ =>
     pillar3 R G M B ρ F2 hsym hρ,
   pillar4⟩
