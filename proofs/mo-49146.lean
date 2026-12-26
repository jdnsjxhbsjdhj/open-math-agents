import OMAStatements.S_mo_49146
import Mathlib

namespace OMA.P_mo_49146

open OMA.S_mo_49146

/-! ### Helper lemmas for `Proj1` -/

section Proj1Helpers

variable {K : Type*} [Field K]

private lemma proj1_mk_eq_iff {u₁ v₁ u₂ v₂ : K}
    (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0) :
    Proj1.mk u₁ v₁ h₁ = Proj1.mk u₂ v₂ h₂ ↔ u₁ * v₂ = v₁ * u₂ := by
  change Quotient.mk (proj1Setoid K) ⟨(u₁, v₁), h₁⟩ =
         Quotient.mk (proj1Setoid K) ⟨(u₂, v₂), h₂⟩ ↔ u₁ * v₂ = v₁ * u₂
  rw [Quotient.eq]
  rfl

private lemma proj1_zeroOne_ne_oneZero : (Proj1.zeroOne : Proj1 K) ≠ Proj1.oneZero := by
  intro h
  unfold Proj1.zeroOne Proj1.oneZero at h
  rw [proj1_mk_eq_iff] at h
  simp at h

private lemma proj1_satisfiesEq_mk (a b u v : K) (h : u ≠ 0 ∨ v ≠ 0) :
    (Proj1.mk u v h).satisfiesEq a b ↔ a * v = b * u := Iff.rfl

private lemma proj1_compatEq_mk (g u₁ v₁ u₂ v₂ : K)
    (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0) :
    Proj1.compatEq g (Proj1.mk u₁ v₁ h₁) (Proj1.mk u₂ v₂ h₂) ↔ u₁ * v₂ = g * v₁ * u₂ := Iff.rfl

private lemma proj1_eq_mk_of_satisfies_left {a b : K} (ha : a ≠ 0) (ξ : Proj1 K)
    (h : ξ.satisfiesEq a b) : ξ = Proj1.mk a b (Or.inl ha) := by
  refine Quotient.inductionOn ξ ?_ h
  intro ⟨⟨u, v⟩, huv⟩ hsat
  change a * v = b * u at hsat
  change Proj1.mk u v huv = Proj1.mk a b (Or.inl ha)
  rw [proj1_mk_eq_iff]
  calc u * b = b * u := mul_comm _ _
    _ = a * v := hsat.symm
    _ = v * a := mul_comm _ _

private lemma proj1_eq_mk_of_satisfies_right {a b : K} (hb : b ≠ 0) (ξ : Proj1 K)
    (h : ξ.satisfiesEq a b) : ξ = Proj1.mk a b (Or.inr hb) := by
  refine Quotient.inductionOn ξ ?_ h
  intro ⟨⟨u, v⟩, huv⟩ hsat
  change a * v = b * u at hsat
  change Proj1.mk u v huv = Proj1.mk a b (Or.inr hb)
  rw [proj1_mk_eq_iff]
  calc u * b = b * u := mul_comm _ _
    _ = a * v := hsat.symm
    _ = v * a := mul_comm _ _

private lemma proj1_eq_zeroOne_of_satisfies {b : K} (hb : b ≠ 0) (ξ : Proj1 K)
    (h : ξ.satisfiesEq 0 b) : ξ = Proj1.zeroOne := by
  have h1 := proj1_eq_mk_of_satisfies_right hb ξ h
  rw [h1]
  unfold Proj1.zeroOne
  rw [proj1_mk_eq_iff]
  ring

private lemma proj1_eq_oneZero_of_satisfies {a : K} (ha : a ≠ 0) (ξ : Proj1 K)
    (h : ξ.satisfiesEq a 0) : ξ = Proj1.oneZero := by
  have h1 := proj1_eq_mk_of_satisfies_left ha ξ h
  rw [h1]
  unfold Proj1.oneZero
  rw [proj1_mk_eq_iff]
  ring

end Proj1Helpers

/-! ### Pillar 1: Conifold ($cA_1$) Small Resolutions, Smooth Atlas, and Atiyah Flop -/

section Pillar1

variable (K : Type) [Field K]

private lemma conifoldRes1_unique_away (p : Conifold K) (hp : p ≠ Conifold.origin K) :
    ∃! ξ : Proj1 K, ∃ q : ConifoldRes1 K, q.1 = (p, ξ) := by
  rcases p with ⟨⟨x, y, z, w⟩, hxy⟩
  have hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 := by
    by_contra h
    push Not at h
    apply hp
    apply Subtype.ext
    simp [Conifold.origin, h]
  by_cases hx : x ≠ 0
  · refine ⟨Proj1.mk x z (Or.inl hx), ?_, ?_⟩
    · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.mk x z (Or.inl hx)), ?_, ?_⟩, rfl⟩
      · change x * z = z * x; ring
      · change w * z = y * x
        calc w * z = z * w := mul_comm _ _
          _ = x * y := hxy.symm
          _ = y * x := mul_comm _ _
    · rintro ξ ⟨⟨⟨p', ξ'⟩, h1, _⟩, heq⟩
      cases heq
      exact proj1_eq_mk_of_satisfies_left hx ξ h1
  · push Not at hx
    by_cases hy : y ≠ 0
    · refine ⟨Proj1.mk w y (Or.inr hy), ?_, ?_⟩
      · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.mk w y (Or.inr hy)), ?_, ?_⟩, rfl⟩
        · change x * y = z * w; exact hxy
        · change w * y = y * w; ring
      · rintro ξ ⟨⟨⟨p', ξ'⟩, _, h2⟩, heq⟩
        cases heq
        exact proj1_eq_mk_of_satisfies_right hy ξ h2
    · push Not at hy
      by_cases hz : z ≠ 0
      · refine ⟨Proj1.zeroOne, ?_, ?_⟩
        · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.zeroOne), ?_, ?_⟩, rfl⟩
          · change x * 1 = z * 0; rw [hx]; ring
          · have hw : w = 0 := by
              have hzw : z * w = 0 := by rw [← hxy, hx]; ring
              exact (mul_eq_zero.mp hzw).resolve_left hz
            change w * 1 = y * 0; rw [hw, hy]; ring
        · rintro ξ ⟨⟨⟨p', ξ'⟩, h1, _⟩, heq⟩
          cases heq
          dsimp only at h1
          rw [hx] at h1
          exact proj1_eq_zeroOne_of_satisfies hz ξ h1
      · push Not at hz
        have hw : w ≠ 0 := by
          rcases hne with h | h | h | h
          · exact absurd hx (by exact fun hh => h hh)
          · exact absurd hy (by exact fun hh => h hh)
          · exact absurd hz (by exact fun hh => h hh)
          · exact h
        refine ⟨Proj1.oneZero, ?_, ?_⟩
        · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.oneZero), ?_, ?_⟩, rfl⟩
          · change x * 0 = z * 1; rw [hx, hz]; ring
          · change w * 0 = y * 1; rw [hy]; ring
        · rintro ξ ⟨⟨⟨p', ξ'⟩, _, h2⟩, heq⟩
          cases heq
          dsimp only at h2
          rw [hy] at h2
          exact proj1_eq_oneZero_of_satisfies hw ξ h2

private lemma conifoldRes2_unique_away (p : Conifold K) (hp : p ≠ Conifold.origin K) :
    ∃! ξ : Proj1 K, ∃ q : ConifoldRes2 K, q.1 = (p, ξ) := by
  rcases p with ⟨⟨x, y, z, w⟩, hxy⟩
  have hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 := by
    by_contra h
    push Not at h
    apply hp
    apply Subtype.ext
    simp [Conifold.origin, h]
  by_cases hx : x ≠ 0
  · refine ⟨Proj1.mk x w (Or.inl hx), ?_, ?_⟩
    · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.mk x w (Or.inl hx)), ?_, ?_⟩, rfl⟩
      · change x * w = w * x; ring
      · change z * w = y * x
        calc z * w = x * y := hxy.symm
          _ = y * x := mul_comm _ _
    · rintro ξ ⟨⟨⟨p', ξ'⟩, h1, _⟩, heq⟩
      cases heq
      exact proj1_eq_mk_of_satisfies_left hx ξ h1
  · push Not at hx
    by_cases hy : y ≠ 0
    · refine ⟨Proj1.mk z y (Or.inr hy), ?_, ?_⟩
      · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.mk z y (Or.inr hy)), ?_, ?_⟩, rfl⟩
        · change x * y = w * z
          calc x * y = z * w := hxy
            _ = w * z := mul_comm _ _
        · change z * y = y * z; ring
      · rintro ξ ⟨⟨⟨p', ξ'⟩, _, h2⟩, heq⟩
        cases heq
        exact proj1_eq_mk_of_satisfies_right hy ξ h2
    · push Not at hy
      by_cases hw : w ≠ 0
      · refine ⟨Proj1.zeroOne, ?_, ?_⟩
        · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.zeroOne), ?_, ?_⟩, rfl⟩
          · change x * 1 = w * 0; rw [hx]; ring
          · have hz : z = 0 := by
              have hzw : z * w = 0 := by rw [← hxy, hx]; ring
              exact (mul_eq_zero.mp hzw).resolve_right hw
            change z * 1 = y * 0; rw [hz, hy]; ring
        · rintro ξ ⟨⟨⟨p', ξ'⟩, h1, _⟩, heq⟩
          cases heq
          dsimp only at h1
          rw [hx] at h1
          exact proj1_eq_zeroOne_of_satisfies hw ξ h1
      · push Not at hw
        have hz : z ≠ 0 := by
          rcases hne with h | h | h | h
          · exact absurd hx (fun hh => h hh)
          · exact absurd hy (fun hh => h hh)
          · exact h
          · exact absurd hw (fun hh => h hh)
        refine ⟨Proj1.oneZero, ?_, ?_⟩
        · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, Proj1.oneZero), ?_, ?_⟩, rfl⟩
          · change x * 0 = w * 1; rw [hx, hw]; ring
          · change z * 0 = y * 1; rw [hy]; ring
        · rintro ξ ⟨⟨⟨p', ξ'⟩, _, h2⟩, heq⟩
          cases heq
          dsimp only at h2
          rw [hy] at h2
          exact proj1_eq_oneZero_of_satisfies hz ξ h2

private lemma conifold_exc_fibers (ξ : Proj1 K) :
    (∃ q : ConifoldRes1 K, q.1 = (Conifold.origin K, ξ)) ∧
    (∃ q : ConifoldRes2 K, q.1 = (Conifold.origin K, ξ)) := by
  refine Quotient.inductionOn ξ ?_
  intro ⟨⟨u, v⟩, huv⟩
  constructor
  · exact ⟨⟨(Conifold.origin K, Proj1.mk u v huv),
      by change 0 * v = 0 * u; ring,
      by change 0 * v = 0 * u; ring⟩, rfl⟩
  · exact ⟨⟨(Conifold.origin K, Proj1.mk u v huv),
      by change 0 * v = 0 * u; ring,
      by change 0 * v = 0 * u; ring⟩, rfl⟩

private lemma conifoldChart0_inj : Function.Injective (conifoldChart0 K) := by
  rintro ⟨y₁, z₁, lam₁⟩ ⟨y₂, z₂, lam₂⟩ h
  have hp : (conifoldChart0 K (y₁, z₁, lam₁)).1.1.1 = (conifoldChart0 K (y₂, z₂, lam₂)).1.1.1 :=
    congrArg (fun q => q.1.1.1) h
  have hξ : (conifoldChart0 K (y₁, z₁, lam₁)).1.2 = (conifoldChart0 K (y₂, z₂, lam₂)).1.2 :=
    congrArg (fun q => q.1.2) h
  simp only [conifoldChart0] at hp hξ
  rw [proj1_mk_eq_iff] at hξ
  have hy : y₁ = y₂ := congrArg (fun t => t.2.1) hp
  have hz : z₁ = z₂ := congrArg (fun t => t.2.2.1) hp
  have hlam : lam₁ = lam₂ := by simpa using hξ
  simp [hy, hz, hlam]

private lemma conifoldChart1_inj : Function.Injective (conifoldChart1 K) := by
  rintro ⟨x₁, w₁, mu₁⟩ ⟨x₂, w₂, mu₂⟩ h
  have hp : (conifoldChart1 K (x₁, w₁, mu₁)).1.1.1 = (conifoldChart1 K (x₂, w₂, mu₂)).1.1.1 :=
    congrArg (fun q => q.1.1.1) h
  have hξ : (conifoldChart1 K (x₁, w₁, mu₁)).1.2 = (conifoldChart1 K (x₂, w₂, mu₂)).1.2 :=
    congrArg (fun q => q.1.2) h
  simp only [conifoldChart1] at hp hξ
  rw [proj1_mk_eq_iff] at hξ
  have hx : x₁ = x₂ := congrArg (fun t => t.1) hp
  have hw : w₁ = w₂ := congrArg (fun t => t.2.2.2) hp
  have hmu : mu₁ = mu₂ := by simpa using hξ.symm
  simp [hx, hw, hmu]

private lemma conifoldChart_cover (q : ConifoldRes1 K) :
    (∃ c : K × K × K, conifoldChart0 K c = q) ∨
    (∃ c : K × K × K, conifoldChart1 K c = q) := by
  rcases q with ⟨⟨⟨⟨x, y, z, w⟩, hxy⟩, ξ⟩, h1, h2⟩
  refine Quotient.inductionOn ξ ?_ h1 h2
  intro ⟨⟨u, v⟩, huv⟩ h1 h2
  change x * v = z * u at h1
  change w * v = y * u at h2
  by_cases hv : v ≠ 0
  · left
    refine ⟨(y, z, u * v⁻¹), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have hx : u * v⁻¹ * z = x := by
        calc u * v⁻¹ * z = (z * u) * v⁻¹ := by ring
          _ = (x * v) * v⁻¹ := by rw [← h1]
          _ = x := mul_inv_cancel_right₀ hv x
      have hw : u * v⁻¹ * y = w := by
        calc u * v⁻¹ * y = (y * u) * v⁻¹ := by ring
          _ = (w * v) * v⁻¹ := by rw [← h2]
          _ = w := mul_inv_cancel_right₀ hv w
      simp [conifoldChart0, hx, hw]
    · change Proj1.mk (u * v⁻¹) 1 (Or.inr one_ne_zero) = Proj1.mk u v huv
      rw [proj1_mk_eq_iff]
      calc u * v⁻¹ * v = u := inv_mul_cancel_right₀ hv u
        _ = 1 * u := (one_mul u).symm
  · push_neg at hv
    have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    right
    refine ⟨(x, w, v * u⁻¹), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have hz : v * u⁻¹ * x = z := by
        calc v * u⁻¹ * x = (x * v) * u⁻¹ := by ring
          _ = (z * u) * u⁻¹ := by rw [h1]
          _ = z := mul_inv_cancel_right₀ hu z
      have hy : v * u⁻¹ * w = y := by
        calc v * u⁻¹ * w = (w * v) * u⁻¹ := by ring
          _ = (y * u) * u⁻¹ := by rw [h2]
          _ = y := mul_inv_cancel_right₀ hu y
      simp [conifoldChart1, hz, hy]
    · change Proj1.mk 1 (v * u⁻¹) (Or.inl one_ne_zero) = Proj1.mk u v huv
      rw [proj1_mk_eq_iff]
      calc 1 * v = v := one_mul v
        _ = v * u⁻¹ * u := (inv_mul_cancel_right₀ hu v).symm

private lemma conifoldChart_transition (y z lam : K) (hlam : lam ≠ 0) :
    conifoldChart0 K (y, z, lam) = conifoldChart1 K (lam * z, lam * y, lam⁻¹) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    simp only [conifoldChart0, conifoldChart1]
    have hz : lam⁻¹ * (lam * z) = z := inv_mul_cancel_left₀ hlam z
    have hy : lam⁻¹ * (lam * y) = y := inv_mul_cancel_left₀ hlam y
    simp [hz, hy]
  · change Proj1.mk lam 1 (Or.inr one_ne_zero) = Proj1.mk 1 lam⁻¹ (Or.inl one_ne_zero)
    rw [proj1_mk_eq_iff]
    simp [mul_inv_cancel₀ hlam]

private lemma atiyah_flop_bijection :
    ∃ (f : { q : ConifoldRes1 K // q.1.1 ≠ Conifold.origin K } →
           { q : ConifoldRes2 K // q.1.1 ≠ Conifold.origin K }),
      Function.Bijective f ∧ ∀ q, (f q).1.1.1 = q.1.1.1 := by
  classical
  let f : { q : ConifoldRes1 K // q.1.1 ≠ Conifold.origin K } →
          { q : ConifoldRes2 K // q.1.1 ≠ Conifold.origin K } := fun q =>
    let hex := (conifoldRes2_unique_away K q.1.1.1 q.2).exists
    let ξ₂ := Classical.choose hex
    let hξ₂ := Classical.choose_spec hex
    ⟨Classical.choose hξ₂, by
      have hspec := Classical.choose_spec hξ₂
      have hp : (Classical.choose hξ₂).1.1 = q.1.1.1 := by rw [hspec]
      rw [hp]
      exact q.2⟩
  have hf_proj : ∀ q, (f q).1.1.1 = q.1.1.1 := fun q => by
    dsimp only [f]
    rw [Classical.choose_spec (Classical.choose_spec
      (conifoldRes2_unique_away K q.1.1.1 q.2).exists)]
  refine ⟨f, ⟨?_, ?_⟩, hf_proj⟩
  · intro q₁ q₂ heq
    have hp : q₁.1.1.1 = q₂.1.1.1 := by
      have h1 := hf_proj q₁
      have h2 := hf_proj q₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have huniq := conifoldRes1_unique_away K q₁.1.1.1 q₁.2
    have hξ : q₁.1.1.2 = q₂.1.1.2 := by
      apply huniq.unique ⟨q₁.1, rfl⟩
      refine ⟨q₂.1, ?_⟩
      ext
      · exact hp.symm
      · rfl
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hp hξ
  · intro r
    have hex1 := (conifoldRes1_unique_away K r.1.1.1 r.2).exists
    let ξ₁ := Classical.choose hex1
    let hξ₁ := Classical.choose_spec hex1
    let q₁ : ConifoldRes1 K := Classical.choose hξ₁
    have hq₁_eq : q₁.1 = (r.1.1.1, ξ₁) := Classical.choose_spec hξ₁
    have hq₁_ne : q₁.1.1 ≠ Conifold.origin K := by
      rw [hq₁_eq]
      exact r.2
    refine ⟨⟨q₁, hq₁_ne⟩, ?_⟩
    have hp : (f ⟨q₁, hq₁_ne⟩).1.1.1 = r.1.1.1 := by
      rw [hf_proj]
      dsimp only
      rw [hq₁_eq]
    have huniq := conifoldRes2_unique_away K r.1.1.1 r.2
    have hξ : (f ⟨q₁, hq₁_ne⟩).1.1.2 = r.1.1.2 := by
      apply huniq.unique
      · refine ⟨(f ⟨q₁, hq₁_ne⟩).1, ?_⟩
        exact Prod.ext hp rfl
      · exact ⟨r.1, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hp hξ

end Pillar1

/-! ### Pillar 2: General Factorized $cA_m$ Small Resolution & $A_m$ Dynkin Chain -/

section Pillar2

variable {K : Type*} [Field K]

private lemma prefixProd_mul_suffixProd {m : ℕ} (a : Fin (m + 1) → K) (k : Fin m) (z w : K) :
    prefixProd a k z w * suffixProd a k z w = ∏ i : Fin (m + 1), branchFactor a i z w := by
  unfold prefixProd suffixProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i.val ≤ k.val
  · have hlt : ¬ k.val < i.val := by omega
    simp [h, hlt]
  · have hlt : k.val < i.val := by omega
    simp [h, hlt]

private lemma prefixProd_succ {m : ℕ} (a : Fin (m + 1) → K) (k : Fin m) (hk : k.val + 1 < m)
    (z w : K) :
    prefixProd a ⟨k.val + 1, hk⟩ z w =
      prefixProd a k z w * branchFactor a ⟨k.val + 1, by omega⟩ z w := by
  unfold prefixProd
  let idx : Fin (m + 1) := ⟨k.val + 1, by omega⟩
  have hmem : idx ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ idx
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have h1 : (if idx.val ≤ k.val + 1 then branchFactor a idx z w else 1) =
      branchFactor a idx z w := by simp [idx]
  have h2 : (if idx.val ≤ k.val then branchFactor a idx z w else 1) = 1 := by
    have : ¬ idx.val ≤ k.val := by simp [idx]
    simp [this]
  rw [h1, h2, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ idx := Finset.ne_of_mem_erase hi
  have hne_val : i.val ≠ k.val + 1 := fun h => hne (Fin.ext h)
  have hiff : i.val ≤ k.val + 1 ↔ i.val ≤ k.val := by omega
  simp [hiff]

private lemma suffixProd_succ {m : ℕ} (a : Fin (m + 1) → K) (k : Fin m) (hk : k.val + 1 < m)
    (z w : K) :
    suffixProd a k z w =
      branchFactor a ⟨k.val + 1, by omega⟩ z w * suffixProd a ⟨k.val + 1, hk⟩ z w := by
  unfold suffixProd
  let idx : Fin (m + 1) := ⟨k.val + 1, by omega⟩
  have hmem : idx ∈ (Finset.univ : Finset (Fin (m + 1))) := Finset.mem_univ idx
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have h1 : (if k.val < idx.val then branchFactor a idx z w else 1) =
      branchFactor a idx z w := by simp [idx]
  have h2 : (if k.val + 1 < idx.val then branchFactor a idx z w else 1) = 1 := by
    have : ¬ k.val + 1 < idx.val := by simp [idx]
    simp [this]
  rw [h1, h2, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ idx := Finset.ne_of_mem_erase hi
  have hne_val : i.val ≠ k.val + 1 := fun h => hne (Fin.ext h)
  have hiff : k.val < i.val ↔ k.val + 1 < i.val := by omega
  simp [hiff]

private lemma cASmallRes_unique_away {m : ℕ} (a : Fin (m + 1) → K) (ha : Function.Injective a)
    (p : cASing a) (hp : p ≠ cASing.origin a) :
    ∃! ξ : Fin m → Proj1 K, ∃ q : cASmallRes a, q.1 = (p, ξ) := by
  rcases p with ⟨⟨x, y, z, w⟩, hxy⟩
  by_cases hx : x ≠ 0
  · let ξ₀ : Fin m → Proj1 K := fun k => Proj1.mk x (prefixProd a k z w) (Or.inl hx)
    refine ⟨ξ₀, ?_, ?_⟩
    · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, ξ₀), ?_, ?_, ?_⟩, rfl⟩
      · intro k; rw [proj1_satisfiesEq_mk]; ring
      · intro k
        rw [proj1_satisfiesEq_mk]
        calc suffixProd a k z w * prefixProd a k z w
            = prefixProd a k z w * suffixProd a k z w := mul_comm _ _
          _ = ∏ i : Fin (m + 1), branchFactor a i z w := prefixProd_mul_suffixProd a k z w
          _ = x * y := hxy.symm
          _ = y * x := mul_comm _ _
      · intro k hk
        rw [proj1_compatEq_mk, prefixProd_succ a k hk z w]
        ring
    · rintro ξ ⟨⟨⟨p', ξ'⟩, h1, _, _⟩, heq⟩
      cases heq
      funext k
      exact proj1_eq_mk_of_satisfies_left hx (ξ k) (h1 k)
  · push_neg at hx
    by_cases hy : y ≠ 0
    · let ξ₀ : Fin m → Proj1 K := fun k => Proj1.mk (suffixProd a k z w) y (Or.inr hy)
      refine ⟨ξ₀, ?_, ?_⟩
      · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, ξ₀), ?_, ?_, ?_⟩, rfl⟩
        · intro k
          rw [proj1_satisfiesEq_mk]
          calc x * y = ∏ i : Fin (m + 1), branchFactor a i z w := hxy
            _ = prefixProd a k z w * suffixProd a k z w := (prefixProd_mul_suffixProd a k z w).symm
        · intro k; rw [proj1_satisfiesEq_mk]; ring
        · intro k hk
          rw [proj1_compatEq_mk, suffixProd_succ a k hk z w]
          ring
      · rintro ξ ⟨⟨⟨p', ξ'⟩, _, h2, _⟩, heq⟩
        cases heq
        funext k
        exact proj1_eq_mk_of_satisfies_right hy (ξ k) (h2 k)
    · push_neg at hy
      have hzw_ne : z ≠ 0 ∨ w ≠ 0 := by
        by_contra h
        push Not at h
        apply hp
        apply Subtype.ext
        simp [cASing.origin, hx, hy, h.1, h.2]
      have hprod0 : (∏ i : Fin (m + 1), branchFactor a i z w) = 0 := by
        rw [← hxy, hx]; ring
      obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hj_uniq : ∀ i : Fin (m + 1), branchFactor a i z w = 0 → i = j := by
        intro i hi
        unfold branchFactor at hi hj0
        have hdiff : (a j - a i) * w = 0 := by
          calc (a j - a i) * w = (z - a i * w) - (z - a j * w) := by ring
            _ = 0 - 0 := by rw [hi, hj0]
            _ = 0 := sub_self 0
        rcases mul_eq_zero.mp hdiff with hda | hw0
        · exact ha (sub_eq_zero.mp hda).symm
        · have hz0 : z = 0 := by rw [hw0, mul_zero, sub_zero] at hi; exact hi
          exact absurd ⟨hz0, hw0⟩ (not_and_or.mpr hzw_ne)
      let ξ₀ : Fin m → Proj1 K := fun k =>
        if k.val < j.val then Proj1.zeroOne else Proj1.oneZero
      refine ⟨ξ₀, ?_, ?_⟩
      · refine ⟨⟨(⟨(x, y, z, w), hxy⟩, ξ₀), ?_, ?_, ?_⟩, rfl⟩
        · intro k
          dsimp only [ξ₀]
          split_ifs with hkj
          · rw [Proj1.zeroOne, proj1_satisfiesEq_mk, hx]; ring
          · have hPk0 : prefixProd a k z w = 0 := by
              unfold prefixProd
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              have hjle : j.val ≤ k.val := by omega
              simp [hjle, hj0]
            rw [Proj1.oneZero, proj1_satisfiesEq_mk, hx, hPk0]; ring
        · intro k
          dsimp only [ξ₀]
          split_ifs with hkj
          · have hQk0 : suffixProd a k z w = 0 := by
              unfold suffixProd
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              simp [hkj, hj0]
            rw [Proj1.zeroOne, proj1_satisfiesEq_mk, hy, hQk0]; ring
          · rw [Proj1.oneZero, proj1_satisfiesEq_mk, hy]; ring
        · intro k hk
          dsimp only [ξ₀]
          by_cases h1 : k.val + 1 < j.val
          · have h0 : k.val < j.val := by omega
            simp only [h0, h1, ↓reduceIte, Proj1.zeroOne, proj1_compatEq_mk]
            ring
          · by_cases h2 : k.val + 1 = j.val
            · have h0 : k.val < j.val := by omega
              have hidx : (⟨k.val + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext h2
              simp only [h0, h1, ↓reduceIte, Proj1.zeroOne, Proj1.oneZero, proj1_compatEq_mk,
                hidx, hj0]
              ring
            · have h0 : ¬ k.val < j.val := by omega
              simp only [h0, h1, ↓reduceIte, Proj1.oneZero, proj1_compatEq_mk]
              ring
      · rintro ξ ⟨⟨⟨p', ξ'⟩, h1, h2, _⟩, heq⟩
        cases heq
        funext k
        dsimp only [ξ₀]
        split_ifs with hkj
        · have hPk_ne : prefixProd a k z w ≠ 0 := by
            unfold prefixProd
            rw [Finset.prod_ne_zero_iff]
            intro i _
            split_ifs with hik
            · intro hi0
              have hij := hj_uniq i hi0
              rw [hij] at hik
              omega
            · exact one_ne_zero
          have h1k := h1 k
          dsimp only at h1k
          rw [hx] at h1k
          exact proj1_eq_zeroOne_of_satisfies hPk_ne (ξ k) h1k
        · have hQk_ne : suffixProd a k z w ≠ 0 := by
            unfold suffixProd
            rw [Finset.prod_ne_zero_iff]
            intro i _
            split_ifs with hik
            · intro hi0
              have hij := hj_uniq i hi0
              rw [hij] at hik
              omega
            · exact one_ne_zero
          have h2k := h2 k
          dsimp only at h2k
          rw [hy] at h2k
          exact proj1_eq_oneZero_of_satisfies hQk_ne (ξ k) h2k

private lemma compatEq_zero_iff (ξ₁ ξ₂ : Proj1 K) :
    Proj1.compatEq (0 : K) ξ₁ ξ₂ ↔ ξ₁ = Proj1.zeroOne ∨ ξ₂ = Proj1.oneZero := by
  refine Quotient.inductionOn₂ ξ₁ ξ₂ ?_
  intro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩
  change u₁ * v₂ = 0 * v₁ * u₂ ↔
    Proj1.mk u₁ v₁ h₁ = Proj1.zeroOne ∨ Proj1.mk u₂ v₂ h₂ = Proj1.oneZero
  simp only [zero_mul, mul_eq_zero, Proj1.zeroOne, Proj1.oneZero, proj1_mk_eq_iff,
    mul_one, mul_zero]
  constructor
  · rintro (hu1 | hv2)
    · left; rw [hu1]
    · right; rw [hv2]
  · rintro (hu1 | hv2)
    · left; exact hu1
    · right; exact hv2.symm

private lemma cAExcFiber_eq_iUnion {m : ℕ} (hm : 1 ≤ m) (a : Fin (m + 1) → K) :
    cAExcFiber a = ⋃ r : Fin m, dynkinComponent K m r := by
  ext ξ
  simp only [cAExcFiber, Set.mem_ofPred_eq, Set.mem_iUnion, dynkinComponent]
  constructor
  · rintro ⟨⟨⟨p, ξ'⟩, _, _, hcompat⟩, hp, hξ⟩
    cases hp
    dsimp only at hξ
    subst ξ'
    have hstep : ∀ (k : Fin m) (hk : k.val + 1 < m),
        ξ k = Proj1.zeroOne ∨ ξ ⟨k.val + 1, hk⟩ = Proj1.oneZero := by
      intro k hk
      have hck := hcompat k hk
      have hg0 : branchFactor a ⟨k.val + 1, by omega⟩ 0 0 = 0 := by simp [branchFactor]
      change Proj1.compatEq (branchFactor a ⟨k.val + 1, by omega⟩ 0 0) (ξ k) (ξ ⟨k.val + 1, hk⟩)
        at hck
      rw [hg0, compatEq_zero_iff] at hck
      exact hck
    by_cases hall : ∀ k : Fin m, ξ k = Proj1.zeroOne
    · refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
      · intro k _; exact hall k
      · intro k hk; dsimp only at hk; omega
    · push_neg at hall
      have hex : ∃ n : ℕ, ∃ hn : n < m, ξ ⟨n, hn⟩ ≠ Proj1.zeroOne := by
        rcases hall with ⟨k, hk⟩
        exact ⟨k.val, k.isLt, hk⟩
      classical
      let rVal := Nat.find hex
      have hrSpec := Nat.find_spec hex
      rcases hrSpec with ⟨hrLt, hrNe⟩
      have hmin : ∀ k : Fin m, k.val < rVal → ξ k = Proj1.zeroOne := by
        intro k hkr
        by_contra hkne
        exact Nat.find_min hex hkr ⟨k.isLt, hkne⟩
      have hafter : ∀ d : ℕ, ∀ hd : rVal + 1 + d < m,
          ξ ⟨rVal + 1 + d, hd⟩ = Proj1.oneZero := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hst := hstep ⟨rVal, hrLt⟩ hd
          exact hst.resolve_left hrNe
        | succ d ih =>
          intro hd
          have hd' : rVal + 1 + d < m := by omega
          have hprev : ξ ⟨rVal + 1 + d, hd'⟩ = Proj1.oneZero := ih hd'
          have hst := hstep ⟨rVal + 1 + d, hd'⟩ (by simpa [Nat.add_assoc] using hd)
          have hne01 : ξ ⟨rVal + 1 + d, hd'⟩ ≠ Proj1.zeroOne := by
            rw [hprev]; exact proj1_zeroOne_ne_oneZero.symm
          exact hst.resolve_left hne01
      refine ⟨⟨rVal, hrLt⟩, hmin, ?_⟩
      intro k hk
      dsimp only at hk
      have hk_eq : k = ⟨rVal + 1 + (k.val - (rVal + 1)), by omega⟩ := by
        ext; dsimp; omega
      rw [hk_eq]
      exact hafter (k.val - (rVal + 1)) (by omega)
  · rintro ⟨r, hlt, hgt⟩
    have hP0 : ∀ k : Fin m, prefixProd a k 0 0 = 0 := by
      intro k
      unfold prefixProd
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.zero_lt_succ m⟩) ?_
      simp [branchFactor]
    have hQ0 : ∀ k : Fin m, suffixProd a k 0 0 = 0 := by
      intro k
      unfold suffixProd
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨m, Nat.lt_succ_self m⟩) ?_
      have : k.val < m := k.isLt
      simp [this, branchFactor]
    refine ⟨⟨(cASing.origin a, ξ), ?_, ?_, ?_⟩, rfl, rfl⟩
    · intro k
      change (ξ k).satisfiesEq 0 (prefixProd a k 0 0)
      rw [hP0 k]
      refine Quotient.inductionOn (ξ k) fun ⟨⟨u, v⟩, _⟩ => ?_
      change 0 * v = 0 * u; ring
    · intro k
      change (ξ k).satisfiesEq (suffixProd a k 0 0) 0
      rw [hQ0 k]
      refine Quotient.inductionOn (ξ k) fun ⟨⟨u, v⟩, _⟩ => ?_
      change 0 * v = 0 * u; ring
    · intro k hk
      change Proj1.compatEq (branchFactor a ⟨k.val + 1, by omega⟩ 0 0) (ξ k) (ξ ⟨k.val + 1, hk⟩)
      have hg0 : branchFactor a ⟨k.val + 1, by omega⟩ 0 0 = 0 := by simp [branchFactor]
      rw [hg0, compatEq_zero_iff]
      by_cases hkr : k.val < r.val
      · left; exact hlt k hkr
      · right; exact hgt ⟨k.val + 1, hk⟩ (by dsimp; omega)

private lemma dynkinComponent_bijective (K : Type) [Field K] (m : ℕ) (r : Fin m) :
    ∃ e : Proj1 K → dynkinComponent K m r, Function.Bijective e := by
  let e : Proj1 K → dynkinComponent K m r := fun t =>
    ⟨fun k => if k.val < r.val then Proj1.zeroOne
              else if r.val < k.val then Proj1.oneZero
              else t,
     ⟨fun k h => by simp [h],
      fun k h => by
        have hnot : ¬ k.val < r.val := by omega
        simp [hnot, h]⟩⟩
  refine ⟨e, ?_, ?_⟩
  · intro t₁ t₂ h
    have hr := congrArg (fun x => x.1 r) h
    simp [e] at hr
    exact hr
  · rintro ⟨ξ, hlt, hgt⟩
    refine ⟨ξ r, ?_⟩
    apply Subtype.ext
    funext k
    dsimp only [e]
    split_ifs with h1 h2
    · exact (hlt k h1).symm
    · exact (hgt k h2).symm
    · have hkr : k = r := Fin.ext (by omega)
      rw [hkr]

private lemma dynkinComponent_adj_unique (K : Type) [Field K] (m : ℕ) (r s : Fin m)
    (hrs : r.val + 1 = s.val) :
    ∃! ξ : Fin m → Proj1 K, ξ ∈ dynkinComponent K m r ∩ dynkinComponent K m s := by
  let ξ₀ : Fin m → Proj1 K := fun k => if k.val ≤ r.val then Proj1.zeroOne else Proj1.oneZero
  refine ⟨ξ₀, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · intro k hk; exact if_pos (by omega)
  · intro k hk; exact if_neg (by omega)
  · intro k hk; exact if_pos (by omega)
  · intro k hk; exact if_neg (by omega)
  · rintro ξ ⟨⟨hr1, hr2⟩, ⟨hs1, hs2⟩⟩
    funext k
    dsimp only [ξ₀]
    split_ifs with hk
    · exact hs1 k (by omega)
    · exact hr2 k (by omega)

private lemma dynkinComponent_nonadj_disjoint (K : Type) [Field K] (m : ℕ) (r s : Fin m)
    (hrs : r.val + 1 < s.val) :
    dynkinComponent K m r ∩ dynkinComponent K m s = ∅ := by
  ext ξ
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, hr2⟩, ⟨hs1, _⟩⟩
  let k : Fin m := ⟨r.val + 1, by omega⟩
  have h1 : ξ k = Proj1.oneZero := hr2 k (by dsimp [k]; omega)
  have h2 : ξ k = Proj1.zeroOne := hs1 k (by dsimp [k]; omega)
  exact proj1_zeroOne_ne_oneZero (h2.symm.trans h1)

end Pillar2

/-! ### Pillar 3: Kleiman–Moishezon Kähler Cone Criterion & Algebraic Obstructions -/

section Pillar3

private lemma hasKahlerClass_iff_not_relation (d m : ℕ) (C : Fin m → (Fin d → ℝ)) :
    HasKahlerClass C ↔ ¬ HasNonnegCurveRelation C := by
  constructor
  · rintro ⟨ω, hω⟩ ⟨lam, hlam0, ⟨i₀, hi₀⟩, hsum⟩
    have hpos : 0 < ∑ i : Fin m, lam i * ω (C i) := by
      refine Finset.sum_pos' (fun i _ => mul_nonneg (hlam0 i) (le_of_lt (hω i))) ?_
      exact ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hω i₀)⟩
    have hzero : (∑ i : Fin m, lam i * ω (C i)) = 0 := by
      calc ∑ i : Fin m, lam i * ω (C i)
          = ∑ i : Fin m, ω (lam i • C i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul]
        _ = ω (∑ i : Fin m, lam i • C i) := (map_sum ω _ _).symm
        _ = ω 0 := by rw [hsum]
        _ = 0 := map_zero ω
    linarith
  · intro hno
    let s : Set (Fin d → ℝ) := convexHull ℝ (Set.range C)
    have h0 : (0 : Fin d → ℝ) ∉ s := by
      intro hmem
      dsimp only [s] at hmem
      rw [convexHull_range_eq_exists_affineCombination] at hmem
      rcases hmem with ⟨t, w, hw0, hw1, hcomb⟩
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
      let lam : Fin m → ℝ := fun i => if i ∈ t then w i else 0
      apply hno
      refine ⟨lam, ?_, ?_, ?_⟩
      · intro i
        dsimp only [lam]
        split_ifs with hi
        · exact hw0 i hi
        · exact le_rfl
      · by_contra hall
        push_neg at hall
        have hsum0 : ∑ i ∈ t, w i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hle : lam i ≤ 0 := hall i
          have hge : 0 ≤ w i := hw0 i hi
          simp only [lam, hi, ↓reduceIte] at hle
          linarith
        linarith
      · rw [← hcomb]
        rw [← Finset.sum_subset (Finset.subset_univ t)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          simp [lam, hi]
        · intro i _ hi
          simp [lam, hi]
    have hconv : Convex ℝ s := convex_convexHull ℝ (Set.range C)
    have hcomp : IsCompact s := (Set.finite_range C).isCompact_convexHull (𝕜 := ℝ)
    have hclosed : IsClosed s := hcomp.isClosed
    obtain ⟨f, u, hf0, hfs⟩ := geometric_hahn_banach_point_closed hconv hclosed h0
    refine ⟨f.toLinearMap, fun i => ?_⟩
    have hfzero : f 0 = 0 := map_zero f
    have hmem : C i ∈ s := subset_convexHull ℝ (Set.range C) ⟨i, rfl⟩
    have hlt := hfs (C i) hmem
    change 0 < f (C i)
    linarith

private lemma not_kahler_of_opp_pair (d m : ℕ) (C : Fin m → (Fin d → ℝ))
    (hopp : ∃ i j : Fin m, C i + C j = 0) :
    ¬ HasKahlerClass C := by
  rintro ⟨ω, hω⟩
  rcases hopp with ⟨i, j, hij⟩
  have h1 := hω i
  have h2 := hω j
  have hsum : ω (C i) + ω (C j) = 0 := by
    rw [← map_add, hij, map_zero]
  linarith

private lemma kahler_not_q_cartier_pullback (d m k : ℕ) (C : Fin m → (Fin d → ℝ))
    (push : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hcontract : ∃ i : Fin m, push (C i) = 0)
    (ω : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hω : ∀ i : Fin m, 0 < ω (C i)) :
    ¬ ∃ (q : ℝ) (L : (Fin k → ℝ) →ₗ[ℝ] ℝ), 0 < q ∧ q • ω = L.comp push := by
  rintro ⟨q, L, hq, heq⟩
  rcases hcontract with ⟨i, hi⟩
  have hval := congrArg (fun f : (Fin d → ℝ) →ₗ[ℝ] ℝ => f (C i)) heq
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, hi, map_zero] at hval
  have hpos : 0 < q * ω (C i) := mul_pos hq (hω i)
  linarith

end Pillar3

/-! ### Pillar 4: Toric Kählerity Dichotomy (Conifold Square vs. 6-Vertex Pinwheel) -/

section Pillar4

private lemma conifold_square_kahler :
    0 < det2 (conifoldSquareV 0) (conifoldSquareV 1) (conifoldSquareV 2) ∧
    0 < det2 (conifoldSquareV 0) (conifoldSquareV 2) (conifoldSquareV 3) ∧
    (∃ ψ : Fin 4 → ℝ,
      WallConvex (conifoldSquareV 0) (conifoldSquareV 2)
        (conifoldSquareV 1) (conifoldSquareV 3) (ψ 0) (ψ 2) (ψ 1) (ψ 3)) ∧
    (∃ ψ : Fin 4 → ℝ,
      WallConvex (conifoldSquareV 1) (conifoldSquareV 3)
        (conifoldSquareV 0) (conifoldSquareV 2) (ψ 1) (ψ 3) (ψ 0) (ψ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [det2, conifoldSquareV]
  · norm_num [det2, conifoldSquareV]
  · refine ⟨fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1, ?_⟩
    intro ar as_ bp bq har has_ hsum hx hy
    simp only [conifoldSquareV] at hx hy
    linarith
  · refine ⟨fun i => match i with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0, ?_⟩
    intro ar as_ bp bq har has_ hsum hx hy
    simp only [conifoldSquareV] at hx hy
    linarith

private lemma pinwheel_non_kahler :
    (∀ t : Fin 7,
      let tri := pinwheelTris t
      0 < det2 (pinwheelV tri.1) (pinwheelV tri.2.1) (pinwheelV tri.2.2)) ∧
    (∑ t : Fin 7,
      let tri := pinwheelTris t
      det2 (pinwheelV tri.1) (pinwheelV tri.2.1) (pinwheelV tri.2.2)) =
      det2 (pinwheelV 0) (pinwheelV 1) (pinwheelV 2) ∧
    ¬ ∃ ψ : Fin 6 → ℝ,
        WallConvex (pinwheelV 1) (pinwheelV 3) (pinwheelV 0) (pinwheelV 4)
          (ψ 1) (ψ 3) (ψ 0) (ψ 4) ∧
        WallConvex (pinwheelV 2) (pinwheelV 4) (pinwheelV 1) (pinwheelV 5)
          (ψ 2) (ψ 4) (ψ 1) (ψ 5) ∧
        WallConvex (pinwheelV 0) (pinwheelV 5) (pinwheelV 2) (pinwheelV 3)
          (ψ 0) (ψ 5) (ψ 2) (ψ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    fin_cases t <;> norm_num [pinwheelTris, pinwheelV, det2]
  · have h7 : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [h7]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, pinwheelTris, pinwheelV, det2]
    norm_num
  · rintro ⟨ψ, h1, h2, h3⟩
    have hi1 : 0 < 1 * ψ 0 + 4 * ψ 4 - 1 * ψ 1 - 4 * ψ 3 :=
      h1 1 4 1 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pinwheelV]) (by norm_num [pinwheelV])
    have hi2 : 0 < 1 * ψ 1 + 4 * ψ 5 - 1 * ψ 2 - 4 * ψ 4 :=
      h2 1 4 1 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pinwheelV]) (by norm_num [pinwheelV])
    have hi3 : 0 < 1 * ψ 2 + 4 * ψ 3 - 1 * ψ 0 - 4 * ψ 5 :=
      h3 1 4 1 4 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [pinwheelV]) (by norm_num [pinwheelV])
    linarith

end Pillar4

end OMA.P_mo_49146

open OMA.S_mo_49146 OMA.P_mo_49146

theorem OMA.solution : type_of% @OMA.S_mo_49146.main :=
  ⟨fun K _ =>
    ⟨fun p hp => ⟨conifoldRes1_unique_away K p hp, conifoldRes2_unique_away K p hp⟩,
     conifold_exc_fibers K,
     ⟨conifoldChart0_inj K, conifoldChart1_inj K, conifoldChart_cover K,
      conifoldChart_transition K⟩,
     atiyah_flop_bijection K⟩,
   fun K _ m hm a ha =>
    ⟨cASmallRes_unique_away a ha,
     cAExcFiber_eq_iUnion hm a,
     dynkinComponent_bijective K m,
     dynkinComponent_adj_unique K m,
     dynkinComponent_nonadj_disjoint K m⟩,
   fun d m C =>
    ⟨hasKahlerClass_iff_not_relation d m C,
     not_kahler_of_opp_pair d m C,
     fun k push hcontract ω hω => kahler_not_q_cartier_pullback d m k C push hcontract ω hω⟩,
   ⟨conifold_square_kahler, pinwheel_non_kahler⟩⟩
