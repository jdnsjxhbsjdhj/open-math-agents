import OMAStatements.S_mo_424809
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

namespace OMA

open scoped BigOperators
open OMA.S_mo_424809

section Helpers

variable {E : Type} [Field E]

/-! ### 1. DVR and Involution Arithmetic -/

private lemma σ_ne_zero (D : DVRQuadExt E) {x : E} (hx : x ≠ 0) : D.σ x ≠ 0 := by
  intro h
  have h1 : D.σ (D.σ x) = D.σ 0 := congrArg D.σ h
  rw [D.σ_invol, map_zero] at h1
  exact hx h1

private lemma σ_ϖ_ne_zero (D : DVRQuadExt E) : D.σ D.ϖ ≠ 0 :=
  σ_ne_zero D D.ϖ_ne_zero

private lemma ε_ne_zero (D : DVRQuadExt E) : D.ε ≠ 0 := by
  intro h
  have h1 := D.σ_ϖ
  rw [h, zero_mul] at h1
  exact σ_ϖ_ne_zero D h1

private lemma σ_ε_mul_ε (D : DVRQuadExt E) : D.σ D.ε * D.ε = 1 := by
  have h : D.σ (D.σ D.ϖ) = D.ϖ := D.σ_invol D.ϖ
  rw [D.σ_ϖ, map_mul, D.σ_ϖ, ← mul_assoc] at h
  exact mul_right_cancel₀ D.ϖ_ne_zero (by rw [one_mul]; exact h)

private lemma σ_ε_inv (D : DVRQuadExt E) : (D.σ D.ε)⁻¹ = D.ε :=
  inv_eq_of_mul_eq_one_right (σ_ε_mul_ε D)

private lemma σ_inv_eq (D : DVRQuadExt E) (x : E) : D.σ x⁻¹ = (D.σ x)⁻¹ :=
  map_inv₀ D.σ x

private lemma mem_O_of_mul_ϖ_inv (D : DVRQuadExt E) {x : E} (h : x * D.ϖ⁻¹ ∈ D.O) : x ∈ D.O := by
  have h1 : x * D.ϖ⁻¹ * D.ϖ ∈ D.O := D.O.mul_mem h D.ϖ_mem
  rwa [mul_assoc, inv_mul_cancel₀ D.ϖ_ne_zero, mul_one] at h1

private lemma σ_mul_ϖ_inv_mem (D : DVRQuadExt E) {x : E} (h : x * D.ϖ⁻¹ ∈ D.O) :
    D.σ x * D.ϖ⁻¹ ∈ D.O := by
  have h1 : D.σ (x * D.ϖ⁻¹) ∈ D.O := D.O_σ _ h
  have h2 : D.σ (x * D.ϖ⁻¹) * D.ε ∈ D.O := D.O.mul_mem h1 D.ε_mem
  have heq : D.σ (x * D.ϖ⁻¹) * D.ε = D.σ x * D.ϖ⁻¹ := by
    rw [map_mul, σ_inv_eq, D.σ_ϖ, mul_inv]
    calc D.σ x * (D.ε⁻¹ * D.ϖ⁻¹) * D.ε
        = D.σ x * D.ϖ⁻¹ * (D.ε⁻¹ * D.ε) := by ring
      _ = D.σ x * D.ϖ⁻¹ * 1 := by rw [inv_mul_cancel₀ (ε_ne_zero D)]
      _ = D.σ x * D.ϖ⁻¹ := mul_one _
  rwa [heq] at h2

private lemma zpow_mem_O (D : DVRQuadExt E) {k : ℤ} (hk : 0 ≤ k) : D.ϖ ^ k ∈ D.O := by
  have h1 : (D.ϖ ^ k.toNat : E) ∈ D.O := D.O.pow_mem D.ϖ_mem k.toNat
  have h2 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  rw [← zpow_natCast, h2] at h1
  exact h1

private lemma zpow_not_mem_O (D : DVRQuadExt E) {k : ℤ} (hk : k < 0) : D.ϖ ^ k ∉ D.O := by
  intro h
  have h1 : 0 ≤ -1 - k := by omega
  have h2 : D.ϖ ^ (-1 - k) ∈ D.O := zpow_mem_O D h1
  have h3 : D.ϖ ^ (-1 - k) * D.ϖ ^ k ∈ D.O := D.O.mul_mem h2 h
  rw [← zpow_add₀ D.ϖ_ne_zero] at h3
  have h4 : (-1 - k) + k = -1 := by omega
  rw [h4, zpow_neg_one] at h3
  exact D.ϖ_inv_not_mem h3

private lemma unit_of_mem_O_not_div (D : DVRQuadExt E) {x : E}
    (hx : x ∈ D.O) (hnd : x * D.ϖ⁻¹ ∉ D.O) : x ≠ 0 ∧ x⁻¹ ∈ D.O := by
  have hne : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnd
    exact hnd D.O.zero_mem
  obtain ⟨k, u, hu, huinv, hxu⟩ := D.val_decomp x hne
  have hk_nonneg : 0 ≤ k := by
    by_contra hlt
    have hk_lt : k < 0 := not_le.mp hlt
    have hmem : D.ϖ ^ k ∈ D.O := by
      have h1 : u⁻¹ * x ∈ D.O := D.O.mul_mem huinv hx
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hxu; exact hne hxu
      rw [hxu, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul] at h1
      exact h1
    exact zpow_not_mem_O D hk_lt hmem
  have hk_le : k ≤ 0 := by
    by_contra hgt
    have hmem : x * D.ϖ⁻¹ ∈ D.O := by
      rw [hxu, mul_assoc, ← zpow_neg_one, ← zpow_add₀ D.ϖ_ne_zero]
      exact D.O.mul_mem hu (zpow_mem_O D (by omega))
    exact hnd hmem
  have hk0 : k = 0 := le_antisymm hk_le hk_nonneg
  rw [hk0, zpow_zero, mul_one] at hxu
  exact ⟨hne, hxu ▸ huinv⟩

private lemma exists_min_val_fin (D : DVRQuadExt E) :
    ∀ {n : ℕ} (f : Fin n → E), (∃ i, f i ≠ 0) →
      ∃ m : ℤ, (∀ i, D.ϖ ^ (-m) * f i ∈ D.O) ∧ (∃ i, D.ϖ ^ (-m) * f i * D.ϖ⁻¹ ∉ D.O)
  | 0, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, hne => by
    by_cases htail : ∃ j : Fin n, f j.succ ≠ 0
    · obtain ⟨m₁, hm₁_mem, j₁, hj₁_nd⟩ := exists_min_val_fin D (fun j : Fin n => f j.succ) htail
      by_cases hf0 : f 0 = 0
      · refine ⟨m₁, ?_, j₁.succ, hj₁_nd⟩
        intro i
        refine Fin.cases ?_ (fun j => hm₁_mem j) i
        rw [hf0, mul_zero]; exact D.O.zero_mem
      · obtain ⟨m₀, u₀, hu₀, hu₀inv, hf0_eq⟩ := D.val_decomp (f 0) hf0
        have hu₀_eq : D.ϖ ^ (-m₀) * f 0 = u₀ := by
          rw [hf0_eq, ← mul_assoc, mul_comm (D.ϖ ^ (-m₀)) u₀, mul_assoc,
            ← zpow_add₀ D.ϖ_ne_zero, neg_add_cancel, zpow_zero, mul_one]
        have hu₀_nd : u₀ * D.ϖ⁻¹ ∉ D.O := by
          intro h
          have h1 : u₀⁻¹ * (u₀ * D.ϖ⁻¹) ∈ D.O := D.O.mul_mem hu₀inv h
          have hu₀_ne : u₀ ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hf0_eq; exact hf0 hf0_eq
          rw [← mul_assoc, inv_mul_cancel₀ hu₀_ne, one_mul] at h1
          exact D.ϖ_inv_not_mem h1
        by_cases hcmp : m₀ ≤ m₁
        · refine ⟨m₀, ?_, 0, ?_⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · rw [hu₀_eq]; exact hu₀
            · intro j
              have h1 : D.ϖ ^ (m₁ - m₀) * (D.ϖ ^ (-m₁) * f j.succ) ∈ D.O :=
                D.O.mul_mem (zpow_mem_O D (by omega)) (hm₁_mem j)
              rw [← mul_assoc, ← zpow_add₀ D.ϖ_ne_zero] at h1
              have heq : (m₁ - m₀) + -m₁ = -m₀ := by omega
              rwa [heq] at h1
          · rw [hu₀_eq]; exact hu₀_nd
        · refine ⟨m₁, ?_, j₁.succ, hj₁_nd⟩
          intro i
          refine Fin.cases ?_ (fun j => hm₁_mem j) i
          rw [hf0_eq, ← mul_assoc, mul_comm (D.ϖ ^ (-m₁)) u₀, mul_assoc,
            ← zpow_add₀ D.ϖ_ne_zero]
          exact D.O.mul_mem hu₀ (zpow_mem_O D (by omega))
    · have hf0 : f 0 ≠ 0 := by
        obtain ⟨i, hi⟩ := hne
        refine Fin.cases (fun h => h) (fun j hj => False.elim (htail ⟨j, hj⟩)) i hi
      obtain ⟨m₀, u₀, hu₀, hu₀inv, hf0_eq⟩ := D.val_decomp (f 0) hf0
      have hu₀_eq : D.ϖ ^ (-m₀) * f 0 = u₀ := by
        rw [hf0_eq, ← mul_assoc, mul_comm (D.ϖ ^ (-m₀)) u₀, mul_assoc,
          ← zpow_add₀ D.ϖ_ne_zero, neg_add_cancel, zpow_zero, mul_one]
      have hu₀_nd : u₀ * D.ϖ⁻¹ ∉ D.O := by
        intro h
        have h1 : u₀⁻¹ * (u₀ * D.ϖ⁻¹) ∈ D.O := D.O.mul_mem hu₀inv h
        have hu₀_ne : u₀ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hf0_eq; exact hf0 hf0_eq
        rw [← mul_assoc, inv_mul_cancel₀ hu₀_ne, one_mul] at h1
        exact D.ϖ_inv_not_mem h1
      refine ⟨m₀, ?_, 0, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · rw [hu₀_eq]; exact hu₀
        · intro j
          have hj0 : f j.succ = 0 := by
            by_contra h
            exact htail ⟨j, h⟩
          rw [hj0, mul_zero]; exact D.O.zero_mem
      · rw [hu₀_eq]; exact hu₀_nd

/-! ### 2. Basic Properties of `hermForm`, `UnitaryGroup`, `stdLattice`, `stdIsoFlag` -/

private lemma hermForm_herm {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w : HSpace D r K₀) : hermForm w u = D.σ (hermForm u w) := by
  unfold hermForm
  rw [map_add, map_sum, K₀.h₀_herm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add, map_mul, map_mul, D.σ_invol, D.σ_invol, add_comm, mul_comm (D.σ (u.2.1 i)),
    mul_comm (D.σ (u.1 i))]

private lemma hermForm_add_left {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u₁ u₂ w : HSpace D r K₀) : hermForm (u₁ + u₂) w = hermForm u₁ w + hermForm u₂ w := by
  unfold hermForm
  rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, K₀.h₀_add_left]
  have hsum : ∑ i : Fin r, ((u₁.1 + u₂.1) i * D.σ (w.2.1 i) + (u₁.2.1 + u₂.2.1) i * D.σ (w.1 i)) =
      (∑ i : Fin r, (u₁.1 i * D.σ (w.2.1 i) + u₁.2.1 i * D.σ (w.1 i))) +
      (∑ i : Fin r, (u₂.1 i * D.σ (w.2.1 i) + u₂.2.1 i * D.σ (w.1 i))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.add_apply]; ring
  rw [hsum]; ring

private lemma hermForm_add_right {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w₁ w₂ : HSpace D r K₀) : hermForm u (w₁ + w₂) = hermForm u w₁ + hermForm u w₂ := by
  rw [← D.σ_invol (hermForm u (w₁ + w₂)), ← hermForm_herm, hermForm_add_left, map_add,
    ← hermForm_herm, ← hermForm_herm]

private lemma hermForm_smul_left {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a : E) (u w : HSpace D r K₀) : hermForm (a • u) w = a * hermForm u w := by
  unfold hermForm
  rw [Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd, K₀.h₀_smul_left, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma hermForm_smul_right {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a : E) (u w : HSpace D r K₀) : hermForm u (a • w) = D.σ a * hermForm u w := by
  rw [← D.σ_invol (hermForm u (a • w)), ← hermForm_herm, hermForm_smul_left, map_mul,
    hermForm_herm, D.σ_invol]

private lemma hermForm_neg_left {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w : HSpace D r K₀) : hermForm (-u) w = -hermForm u w := by
  have h := hermForm_smul_left (-1 : E) u w
  simpa using h

private lemma hermForm_neg_right {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w : HSpace D r K₀) : hermForm u (-w) = -hermForm u w := by
  have h := hermForm_smul_right (-1 : E) u w
  simpa using h

private lemma hermForm_sub_left {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u₁ u₂ w : HSpace D r K₀) : hermForm (u₁ - u₂) w = hermForm u₁ w - hermForm u₂ w := by
  rw [sub_eq_add_neg, hermForm_add_left, hermForm_neg_left, ← sub_eq_add_neg]

private lemma hermForm_sub_right {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w₁ w₂ : HSpace D r K₀) : hermForm u (w₁ - w₂) = hermForm u w₁ - hermForm u w₂ := by
  rw [sub_eq_add_neg, hermForm_add_right, hermForm_neg_right, ← sub_eq_add_neg]

private lemma h₀_zero_left {D : DVRQuadExt E} (K₀ : AnisoKernel D) (y : Fin K₀.d₀ → E) :
    K₀.h₀ 0 y = 0 := by
  have h := K₀.h₀_smul_left 0 0 y
  simpa using h

private lemma h₀_zero_right {D : DVRQuadExt E} (K₀ : AnisoKernel D) (x : Fin K₀.d₀ → E) :
    K₀.h₀ x 0 = 0 := by
  rw [← D.σ_invol (K₀.h₀ x 0), ← K₀.h₀_herm, h₀_zero_left, map_zero]

private lemma hermForm_basisE_right {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u : HSpace D r K₀) (i : Fin r) : hermForm u (basisE i) = u.2.1 i := by
  unfold hermForm basisE
  simp only [Pi.zero_apply, map_zero, mul_zero, zero_add, h₀_zero_right, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma hermForm_basisF_right {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u : HSpace D r K₀) (i : Fin r) : hermForm u (basisF i) = u.1 i := by
  unfold hermForm basisF
  simp only [Pi.zero_apply, map_zero, mul_zero, add_zero, h₀_zero_right]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma hermForm_basisE_left {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (i : Fin r) (w : HSpace D r K₀) : hermForm (basisE i) w = D.σ (w.2.1 i) := by
  rw [hermForm_herm, hermForm_basisE_right]

private def unitaryId {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} : UnitaryGroup D r K₀ where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_herm _ _ := rfl

private lemma unitary_inv_add {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) (u v : HSpace D r K₀) :
    g.invFun (u + v) = g.invFun u + g.invFun v := by
  have h := congrArg g.invFun (g.map_add (g.invFun u) (g.invFun v))
  rw [g.right_inv, g.right_inv, g.left_inv] at h
  exact h.symm

private lemma unitary_inv_smul {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) (a : E) (v : HSpace D r K₀) :
    g.invFun (a • v) = a • g.invFun v := by
  have h := congrArg g.invFun (g.map_smul a (g.invFun v))
  rw [g.right_inv, g.left_inv] at h
  exact h.symm

private lemma unitary_inv_herm {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) (u v : HSpace D r K₀) :
    hermForm (g.invFun u) (g.invFun v) = hermForm u v := by
  have h := g.map_herm (g.invFun u) (g.invFun v)
  rw [g.right_inv, g.right_inv] at h
  exact h.symm

private def unitarySymm {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) : UnitaryGroup D r K₀ where
  toFun := g.invFun
  invFun := g.toFun
  left_inv := g.right_inv
  right_inv := g.left_inv
  map_add := unitary_inv_add g
  map_smul := unitary_inv_smul g
  map_herm := unitary_inv_herm g

private lemma unitary_map_zero {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) : g.toFun 0 = 0 := by
  have h := g.map_smul 0 0
  simpa using h

private lemma unitary_inv_zero {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) : g.invFun 0 = 0 :=
  unitary_map_zero (unitarySymm g)

private lemma isLatticeStab_id {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} (s : ℕ) :
    IsLatticeStab s (unitaryId : UnitaryGroup D r K₀) :=
  fun _ => Iff.rfl

private lemma isLatticeStab_comp {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    {g₁ g₂ : UnitaryGroup D r K₀} (h₁ : IsLatticeStab s g₁) (h₂ : IsLatticeStab s g₂) :
    IsLatticeStab s (g₁.comp g₂) :=
  fun v => (h₂ v).trans (h₁ (g₂.toFun v))

private lemma isLatticeStab_symm {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    {g : UnitaryGroup D r K₀} (h : IsLatticeStab s g) :
    IsLatticeStab s (unitarySymm g) := fun v => by
  have h1 := h (g.invFun v)
  rw [g.right_inv] at h1
  exact h1.symm

private lemma stdLattice_smul {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    {a : E} {v : HSpace D r K₀} (ha : a ∈ D.O) (hv : stdLattice s v) :
    stdLattice s (a • v) := by
  rcases hv with ⟨h1, h2, h3, h4⟩
  refine ⟨fun i => D.O.mul_mem ha (h1 i), fun i hi => D.O.mul_mem ha (h2 i hi), ?_,
    fun j => D.O.mul_mem ha (h4 j)⟩
  intro i hi
  simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact D.O.mul_mem ha (h3 i hi)

private lemma stdLattice_add {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    {u v : HSpace D r K₀} (hu : stdLattice s u) (hv : stdLattice s v) :
    stdLattice s (u + v) := by
  rcases hu with ⟨hu1, hu2, hu3, hu4⟩
  rcases hv with ⟨hv1, hv2, hv3, hv4⟩
  refine ⟨fun i => D.O.add_mem (hu1 i) (hv1 i),
    fun i hi => D.O.add_mem (hu2 i hi) (hv2 i hi), ?_,
    fun j => D.O.add_mem (hu4 j) (hv4 j)⟩
  intro i hi
  simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul]
  exact D.O.add_mem (hu3 i hi) (hv3 i hi)

private lemma stdLattice_neg {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    {v : HSpace D r K₀} (hv : stdLattice s v) : stdLattice s (-v) := by
  have h := stdLattice_smul (D.O.neg_mem D.O.one_mem) hv
  simpa using h

private lemma stdLattice_sub {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    {u v : HSpace D r K₀} (hu : stdLattice s u) (hv : stdLattice s v) :
    stdLattice s (u - v) := by
  rw [sub_eq_add_neg]
  exact stdLattice_add hu (stdLattice_neg hv)

private lemma basisE_mem_stdLattice {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (s : ℕ) (i : Fin r) : stdLattice s (basisE i : HSpace D r K₀) := by
  refine ⟨fun j => ?_, fun j _ => D.O.zero_mem, fun j _ => ?_, fun _ => D.O.zero_mem⟩
  · dsimp [basisE]; split_ifs
    · exact D.O.one_mem
    · exact D.O.zero_mem
  · dsimp [basisE]; rw [zero_mul]; exact D.O.zero_mem

private lemma basisF_mem_stdLattice {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    {s : ℕ} {i : Fin r} (hi : i.val < r - s) : stdLattice s (basisF i : HSpace D r K₀) := by
  refine ⟨fun _ => D.O.zero_mem, fun j _ => ?_, fun j hj => ?_, fun _ => D.O.zero_mem⟩
  · dsimp [basisF]; split_ifs
    · exact D.O.one_mem
    · exact D.O.zero_mem
  · dsimp [basisF]
    have hne : j ≠ i := fun h => by subst h; omega
    simp [hne, D.O.zero_mem]

private lemma ϖ_smul_basisF_mem_stdLattice {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (s : ℕ) (i : Fin r) : stdLattice s (D.ϖ • (basisF i : HSpace D r K₀)) := by
  refine ⟨fun _ => ?_, fun j _ => ?_, fun j _ => ?_, fun _ => ?_⟩
  · dsimp [basisF]; rw [mul_zero]; exact D.O.zero_mem
  · dsimp [basisF]; split_ifs
    · rw [mul_one]; exact D.ϖ_mem
    · rw [mul_zero]; exact D.O.zero_mem
  · dsimp [basisF]; split_ifs
    · rw [mul_one, mul_inv_cancel₀ D.ϖ_ne_zero]; exact D.O.one_mem
    · rw [mul_zero, zero_mul]; exact D.O.zero_mem
  · dsimp [basisF]; rw [mul_zero]; exact D.O.zero_mem

private lemma stdLattice_snd_mem_O {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    {v : HSpace D r K₀} (hv : stdLattice s v) (i : Fin r) : v.2.1 i ∈ D.O := by
  by_cases hi : i.val < r - s
  · exact hv.2.1 i hi
  · exact mem_O_of_mul_ϖ_inv D (hv.2.2.1 i (not_lt.mp hi))

/-! ### 3. Part (1): Bruhat–Tits Parahoric Chain `ϖ L_s# ⊆ L_s ⊆ L_s#` -/

private lemma part1_subset {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    (v : HSpace D r K₀) (hv : stdLattice s v) : dualStdLattice s v := by
  intro u hu
  unfold hermForm
  refine D.O.add_mem ?_ (K₀.h₀_int v.2.2 u.2.2 hv.2.2.2 hu.2.2.2)
  refine D.O.sum_mem (fun i _ => D.O.add_mem ?_ ?_)
  · exact D.O.mul_mem (hv.1 i) (D.O_σ _ (stdLattice_snd_mem_O hu i))
  · exact D.O.mul_mem (stdLattice_snd_mem_O hv i) (D.O_σ _ (hu.1 i))

private lemma part1_dual_chain {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    (v : HSpace D r K₀) (hv : dualStdLattice s v) : stdLattice s (D.ϖ • v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have h1 : hermForm v (D.ϖ • basisF i) ∈ D.O := hv _ (ϖ_smul_basisF_mem_stdLattice s i)
    rw [hermForm_smul_right, hermForm_basisF_right, D.σ_ϖ] at h1
    have h2 : D.ε⁻¹ * (D.ε * D.ϖ * v.1 i) ∈ D.O := D.O.mul_mem D.ε_inv_mem h1
    have heq : D.ε⁻¹ * (D.ε * D.ϖ * v.1 i) = D.ϖ * v.1 i := by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ε_ne_zero D), one_mul]
    rwa [heq] at h2
  · intro i _
    have h1 : hermForm v (basisE i) ∈ D.O := hv _ (basisE_mem_stdLattice s i)
    rw [hermForm_basisE_right] at h1
    exact D.O.mul_mem D.ϖ_mem h1
  · intro i _
    have h1 : hermForm v (basisE i) ∈ D.O := hv _ (basisE_mem_stdLattice s i)
    rw [hermForm_basisE_right] at h1
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    have heq : D.ϖ * v.2.1 i * D.ϖ⁻¹ = v.2.1 i := by
      rw [mul_comm D.ϖ, mul_assoc, mul_inv_cancel₀ D.ϖ_ne_zero, mul_one]
    rwa [heq]
  · intro j₀
    by_contra hnot
    have hne : ∃ j, v.2.2 j ≠ 0 := by
      refine ⟨j₀, fun h0 => hnot ?_⟩
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
      exact D.O.zero_mem
    obtain ⟨m, hm_mem, j₁, hj₁_nd⟩ := exists_min_val_fin D v.2.2 hne
    have hm_le : m ≤ -2 := by
      by_contra hgt
      have h1 : D.ϖ ^ (m + 1) * (D.ϖ ^ (-m) * v.2.2 j₀) ∈ D.O :=
        D.O.mul_mem (zpow_mem_O D (by omega)) (hm_mem j₀)
      rw [← mul_assoc, ← zpow_add₀ D.ϖ_ne_zero] at h1
      have heq : (m + 1) + -m = 1 := by omega
      rw [heq, zpow_one] at h1
      exact hnot h1
    let y : Fin K₀.d₀ → E := fun j => D.ϖ ^ (-m) * v.2.2 j
    have hy_mem : stdLattice s ((0, 0, y) : HSpace D r K₀) :=
      ⟨fun _ => D.O.zero_mem, fun _ _ => D.O.zero_mem,
       fun _ _ => by simp only [Pi.zero_apply, zero_mul]; exact D.O.zero_mem, hm_mem⟩
    have hvy : hermForm v (0, 0, y) ∈ D.O := hv _ hy_mem
    have hvy_eq : hermForm v (0, 0, y) = K₀.h₀ v.2.2 y := by
      unfold hermForm; simp
    rw [hvy_eq] at hvy
    have hyy_eq : K₀.h₀ y y = D.ϖ ^ (-m) * K₀.h₀ v.2.2 y := by
      have hy_smul : y = (D.ϖ ^ (-m)) • v.2.2 := rfl
      rw [hy_smul, K₀.h₀_smul_left]
    have hyy_div : K₀.h₀ y y * (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O := by
      rw [hyy_eq, D.σ_ϖ, mul_inv, mul_inv]
      have h1 : D.ϖ ^ (-m - 2) * D.ε⁻¹ * K₀.h₀ v.2.2 y ∈ D.O :=
        D.O.mul_mem (D.O.mul_mem (zpow_mem_O D (by omega)) D.ε_inv_mem) hvy
      have hpow : D.ϖ ^ (-m) * D.ϖ⁻¹ * D.ϖ⁻¹ = D.ϖ ^ (-m - 2) := by
        rw [← zpow_neg_one, ← zpow_add₀ D.ϖ_ne_zero, ← zpow_add₀ D.ϖ_ne_zero]
        congr 1; omega
      have heq : D.ϖ ^ (-m - 2) * D.ε⁻¹ * K₀.h₀ v.2.2 y =
          D.ϖ ^ (-m) * K₀.h₀ v.2.2 y * (D.ϖ⁻¹ * (D.ε⁻¹ * D.ϖ⁻¹)) := by
        rw [← hpow]; ring
      rwa [heq] at h1
    exact hj₁_nd (K₀.h₀_aniso_L0 y hm_mem hyy_div j₁)

/-! ### 4. Part (2): Specialness (`IsSpecialLattice ↔ s = 0 ∨ s = r`) -/

private def weylRep0 {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) : UnitaryGroup D r K₀ where
  toFun v :=
    (fun j => if δ (τ.symm j) then v.2.1 (τ.symm j) else v.1 (τ.symm j),
     fun j => if δ (τ.symm j) then v.1 (τ.symm j) else v.2.1 (τ.symm j),
     v.2.2)
  invFun v :=
    (fun i => if δ i then v.2.1 (τ i) else v.1 (τ i),
     fun i => if δ i then v.1 (τ i) else v.2.1 (τ i),
     v.2.2)
  left_inv v := by
    ext i
    · dsimp only; rw [Equiv.symm_apply_apply]; cases δ i <;> rfl
    · dsimp only; rw [Equiv.symm_apply_apply]; cases δ i <;> rfl
    · rfl
  right_inv v := by
    ext j
    · dsimp only; rw [Equiv.apply_symm_apply]; cases δ (τ.symm j) <;> rfl
    · dsimp only; rw [Equiv.apply_symm_apply]; cases δ (τ.symm j) <;> rfl
    · rfl
  map_add u v := by
    ext j
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; cases δ (τ.symm j) <;> rfl
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; cases δ (τ.symm j) <;> rfl
    · rfl
  map_smul a v := by
    ext j
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      cases δ (τ.symm j) <;> rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      cases δ (τ.symm j) <;> rfl
    · rfl
  map_herm u w := by
    unfold hermForm
    congr 1
    refine Equiv.sum_comp τ.symm (fun i =>
      (if δ i then u.2.1 i else u.1 i) * D.σ (if δ i then w.1 i else w.2.1 i) +
      (if δ i then u.1 i else u.2.1 i) * D.σ (if δ i then w.2.1 i else w.1 i)) |>.trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases δ i <;> simp [add_comm]

private lemma weylRep0_stab {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) :
    IsLatticeStab 0 (weylRep0 (D := D) (r := r) (K₀ := K₀) δ τ) := by
  intro v
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨fun j => ?_, fun j _ => ?_, fun j hj => by omega, h4⟩
    · dsimp [weylRep0]; cases δ (τ.symm j)
      · exact h1 (τ.symm j)
      · exact h2 (τ.symm j) (by simp)
    · dsimp [weylRep0]; cases δ (τ.symm j)
      · exact h2 (τ.symm j) (by simp)
      · exact h1 (τ.symm j)
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨fun i => ?_, fun i _ => ?_, fun i hi => by omega, h4⟩
    · have ha := h1 (τ i); have hb := h2 (τ i) (by simp)
      dsimp [weylRep0] at ha hb; rw [Equiv.symm_apply_apply] at ha hb
      cases hδ : δ i <;> simp [hδ] at ha hb
      · exact ha
      · exact hb
    · have ha := h1 (τ i); have hb := h2 (τ i) (by simp)
      dsimp [weylRep0] at ha hb; rw [Equiv.symm_apply_apply] at ha hb
      cases hδ : δ i <;> simp [hδ] at ha hb
      · exact hb
      · exact ha

private lemma weylRep0_represents {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) :
    RepresentsWeyl (weylRep0 (D := D) (r := r) (K₀ := K₀) δ τ) δ τ := by
  intro i
  constructor
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    cases hδ : δ i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ext j
      · dsimp [weylRep0, basisE]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · dsimp [weylRep0, basisE]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · rfl
    · simp only [↓reduceIte]
      ext j
      · dsimp [weylRep0, basisE, basisF]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · dsimp [weylRep0, basisE, basisF]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · rfl
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    cases hδ : δ i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ext j
      · dsimp [weylRep0, basisF]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · dsimp [weylRep0, basisF]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · rfl
    · simp only [↓reduceIte]
      ext j
      · dsimp [weylRep0, basisE, basisF]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · dsimp [weylRep0, basisE, basisF]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · rfl

private def weylRepR {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) : UnitaryGroup D r K₀ where
  toFun v :=
    (fun j => if δ (τ.symm j) then D.ϖ⁻¹ * D.ε⁻¹ * v.2.1 (τ.symm j) else v.1 (τ.symm j),
     fun j => if δ (τ.symm j) then D.ϖ * v.1 (τ.symm j) else v.2.1 (τ.symm j),
     v.2.2)
  invFun v :=
    (fun i => if δ i then D.ϖ⁻¹ * v.2.1 (τ i) else v.1 (τ i),
     fun i => if δ i then D.ϖ * D.ε * v.1 (τ i) else v.2.1 (τ i),
     v.2.2)
  left_inv v := by
    ext i
    · dsimp only; rw [Equiv.symm_apply_apply]
      cases δ i
      · rfl
      · simp only [ite_true, ← mul_assoc, inv_mul_cancel₀ D.ϖ_ne_zero, one_mul]
    · dsimp only; rw [Equiv.symm_apply_apply]
      cases δ i
      · rfl
      · simp only [ite_true]
        calc D.ϖ * D.ε * (D.ϖ⁻¹ * D.ε⁻¹ * v.2.1 i)
            = (D.ϖ * D.ϖ⁻¹) * (D.ε * D.ε⁻¹) * v.2.1 i := by ring
          _ = 1 * 1 * v.2.1 i := by
              rw [mul_inv_cancel₀ D.ϖ_ne_zero, mul_inv_cancel₀ (ε_ne_zero D)]
          _ = v.2.1 i := by ring
    · rfl
  right_inv v := by
    ext j
    · dsimp only; rw [Equiv.apply_symm_apply]
      cases δ (τ.symm j)
      · rfl
      · simp only [ite_true]
        calc D.ϖ⁻¹ * D.ε⁻¹ * (D.ϖ * D.ε * v.1 j)
            = (D.ϖ⁻¹ * D.ϖ) * (D.ε⁻¹ * D.ε) * v.1 j := by ring
          _ = 1 * 1 * v.1 j := by
              rw [inv_mul_cancel₀ D.ϖ_ne_zero, inv_mul_cancel₀ (ε_ne_zero D)]
          _ = v.1 j := by ring
    · dsimp only; rw [Equiv.apply_symm_apply]
      cases δ (τ.symm j)
      · rfl
      · simp only [ite_true, ← mul_assoc, mul_inv_cancel₀ D.ϖ_ne_zero, one_mul]
    · rfl
  map_add u v := by
    ext j
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      cases δ (τ.symm j)
      · rfl
      · simp only [ite_true, mul_add]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      cases δ (τ.symm j)
      · rfl
      · simp only [ite_true, mul_add]
    · rfl
  map_smul a v := by
    ext j
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      cases δ (τ.symm j)
      · rfl
      · simp only [ite_true]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      cases δ (τ.symm j)
      · rfl
      · simp only [ite_true]; ring
    · rfl
  map_herm u w := by
    unfold hermForm
    congr 1
    refine Equiv.sum_comp τ.symm (fun i =>
      (if δ i then D.ϖ⁻¹ * D.ε⁻¹ * u.2.1 i else u.1 i) *
        D.σ (if δ i then D.ϖ * w.1 i else w.2.1 i) +
      (if δ i then D.ϖ * u.1 i else u.2.1 i) *
        D.σ (if δ i then D.ϖ⁻¹ * D.ε⁻¹ * w.2.1 i else w.1 i)) |>.trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    cases δ i
    · rfl
    · simp only [ite_true, map_mul, σ_inv_eq, D.σ_ϖ, mul_inv, σ_ε_inv]
      have h1 : D.ϖ⁻¹ * D.ε⁻¹ * u.2.1 i * (D.ε * D.ϖ * D.σ (w.1 i)) = u.2.1 i * D.σ (w.1 i) := by
        calc D.ϖ⁻¹ * D.ε⁻¹ * u.2.1 i * (D.ε * D.ϖ * D.σ (w.1 i))
            = (D.ϖ⁻¹ * D.ϖ) * (D.ε⁻¹ * D.ε) * (u.2.1 i * D.σ (w.1 i)) := by ring
          _ = 1 * 1 * (u.2.1 i * D.σ (w.1 i)) := by
              rw [inv_mul_cancel₀ D.ϖ_ne_zero, inv_mul_cancel₀ (ε_ne_zero D)]
          _ = u.2.1 i * D.σ (w.1 i) := by ring
      have h2 : D.ϖ * u.1 i * (D.ε⁻¹ * D.ϖ⁻¹ * D.ε * D.σ (w.2.1 i)) = u.1 i * D.σ (w.2.1 i) := by
        calc D.ϖ * u.1 i * (D.ε⁻¹ * D.ϖ⁻¹ * D.ε * D.σ (w.2.1 i))
            = (D.ϖ * D.ϖ⁻¹) * (D.ε⁻¹ * D.ε) * (u.1 i * D.σ (w.2.1 i)) := by ring
          _ = 1 * 1 * (u.1 i * D.σ (w.2.1 i)) := by
              rw [mul_inv_cancel₀ D.ϖ_ne_zero, inv_mul_cancel₀ (ε_ne_zero D)]
          _ = u.1 i * D.σ (w.2.1 i) := by ring
      rw [h1, h2, add_comm]

private lemma weylRepR_stab {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) :
    IsLatticeStab r (weylRepR (D := D) (r := r) (K₀ := K₀) δ τ) := by
  intro v
  constructor
  · rintro ⟨h1, _, h3, h4⟩
    refine ⟨fun j => ?_, fun j hj => by omega, fun j _ => ?_, h4⟩
    · dsimp [weylRepR]; cases δ (τ.symm j)
      · exact h1 (τ.symm j)
      · have hm : D.ε⁻¹ * (v.2.1 (τ.symm j) * D.ϖ⁻¹) ∈ D.O :=
          D.O.mul_mem D.ε_inv_mem (h3 (τ.symm j) (by simp))
        have heq : D.ε⁻¹ * (v.2.1 (τ.symm j) * D.ϖ⁻¹) =
            D.ϖ⁻¹ * D.ε⁻¹ * v.2.1 (τ.symm j) := by ring
        rwa [heq] at hm
    · dsimp [weylRepR]; cases δ (τ.symm j)
      · exact h3 (τ.symm j) (by simp)
      · simp only [ite_true]
        have heq : D.ϖ * v.1 (τ.symm j) * D.ϖ⁻¹ = v.1 (τ.symm j) := by
          rw [mul_comm D.ϖ, mul_assoc, mul_inv_cancel₀ D.ϖ_ne_zero, mul_one]
        rw [heq]; exact h1 (τ.symm j)
  · rintro ⟨h1, _, h3, h4⟩
    refine ⟨fun i => ?_, fun i hi => by omega, fun i _ => ?_, h4⟩
    · have ha := h1 (τ i); have hb := h3 (τ i) (by simp)
      dsimp [weylRepR] at ha hb; rw [Equiv.symm_apply_apply] at ha hb
      cases hδ : δ i <;> simp [hδ] at ha hb
      · exact ha
      · have heq : D.ϖ * v.1 i * D.ϖ⁻¹ = v.1 i := by
          rw [mul_comm D.ϖ, mul_assoc, mul_inv_cancel₀ D.ϖ_ne_zero, mul_one]
        rwa [heq] at hb
    · have ha := h1 (τ i); have hb := h3 (τ i) (by simp)
      dsimp [weylRepR] at ha hb; rw [Equiv.symm_apply_apply] at ha hb
      cases hδ : δ i <;> simp [hδ] at ha hb
      · exact hb
      · have hm : D.ε * (D.ϖ⁻¹ * D.ε⁻¹ * v.2.1 i) ∈ D.O := D.O.mul_mem D.ε_mem ha
        have heq : D.ε * (D.ϖ⁻¹ * D.ε⁻¹ * v.2.1 i) = v.2.1 i * D.ϖ⁻¹ := by
          calc D.ε * (D.ϖ⁻¹ * D.ε⁻¹ * v.2.1 i)
              = (D.ε * D.ε⁻¹) * (v.2.1 i * D.ϖ⁻¹) := by ring
            _ = 1 * (v.2.1 i * D.ϖ⁻¹) := by rw [mul_inv_cancel₀ (ε_ne_zero D)]
            _ = v.2.1 i * D.ϖ⁻¹ := one_mul _
        rwa [heq] at hm

private lemma weylRepR_represents {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) :
    RepresentsWeyl (weylRepR (D := D) (r := r) (K₀ := K₀) δ τ) δ τ := by
  intro i
  constructor
  · cases hδ : δ i
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]; simp only [Bool.false_eq_true, ↓reduceIte]
      ext j
      · dsimp [weylRepR, basisE]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · dsimp [weylRepR, basisE]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · rfl
    · refine ⟨D.ϖ, D.ϖ_ne_zero, ?_⟩
      simp only [↓reduceIte]
      ext j
      · dsimp [weylRepR, basisE, basisF]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · dsimp [weylRepR, basisE, basisF]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · simp [weylRepR, basisE, basisF]
  · cases hδ : δ i
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]; simp only [Bool.false_eq_true, ↓reduceIte]
      ext j
      · dsimp [weylRepR, basisF]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · dsimp [weylRepR, basisF]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · rfl
    · refine ⟨D.ϖ⁻¹ * D.ε⁻¹, mul_ne_zero (inv_ne_zero D.ϖ_ne_zero) (inv_ne_zero (ε_ne_zero D)), ?_⟩
      simp only [↓reduceIte]
      ext j
      · dsimp [weylRepR, basisE, basisF]
        by_cases h : τ.symm j = i
        · have hj : j = τ i := by rw [← h, Equiv.apply_symm_apply]
          rw [h, hj, hδ]; simp
        · have hj : j ≠ τ i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
          cases δ (τ.symm j) <;> simp [h, hj]
      · dsimp [weylRepR, basisE, basisF]
        by_cases h : τ.symm j = i
        · rw [h, hδ]; simp
        · cases δ (τ.symm j) <;> simp [h]
      · simp [weylRepR, basisE, basisF]

private lemma no_stab_maps_last_to_first {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    (hs0 : 0 < s) (hsr : s < r)
    (k : UnitaryGroup D r K₀) (hk : IsLatticeStab s k) (c : E)
    (hmap : k.toFun (basisE ⟨r - 1, by omega⟩) = c • basisE ⟨0, by omega⟩) : False := by
  have hc_nd : c * D.ϖ⁻¹ ∉ D.O := by
    intro hdiv
    have hL : stdLattice s ((c * D.ϖ⁻¹) • (basisE ⟨0, by omega⟩ : HSpace D r K₀)) :=
      stdLattice_smul hdiv (basisE_mem_stdLattice s _)
    have hL2 : stdLattice s (D.ϖ⁻¹ • (basisE ⟨r - 1, by omega⟩ : HSpace D r K₀)) := by
      rw [hk]
      rw [k.map_smul, hmap, smul_smul, mul_comm D.ϖ⁻¹ c]
      exact hL
    have h1 := hL2.1 ⟨r - 1, by omega⟩
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, basisE, ite_true, mul_one] at h1
    exact D.ϖ_inv_not_mem h1
  let i0 : Fin r := ⟨0, by omega⟩
  let ir : Fin r := ⟨r - 1, by omega⟩
  have hf0 : stdLattice s (basisF i0 : HSpace D r K₀) :=
    basisF_mem_stdLattice (by simp [i0]; omega)
  have hw : stdLattice s (k.invFun (basisF i0)) := by
    have h := (hk (k.invFun (basisF i0))).mpr
    rw [k.right_inv] at h
    exact h hf0
  have hceq : c = D.σ ((k.invFun (basisF i0)).2.1 ir) := by
    have h1 : hermForm (k.toFun (basisE ir)) (k.toFun (k.invFun (basisF i0))) =
        hermForm (basisE ir) (k.invFun (basisF i0)) := k.map_herm _ _
    rw [hmap, k.right_inv, hermForm_smul_left, hermForm_basisF_right, hermForm_basisE_left] at h1
    simpa [basisE, i0] using h1
  have hw_div : (k.invFun (basisF i0)).2.1 ir * D.ϖ⁻¹ ∈ D.O :=
    hw.2.2.1 ir (by simp [ir]; omega)
  have hc_div : c * D.ϖ⁻¹ ∈ D.O := by
    rw [hceq]; exact σ_mul_ϖ_inv_mem D hw_div
  exact hc_nd hc_div

private lemma part2_special {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    (hs : s ≤ r) : IsSpecialLattice D r K₀ s ↔ s = 0 ∨ s = r := by
  constructor
  · intro hsp
    by_contra hne
    push Not at hne
    have hs0 : 0 < s := Nat.pos_of_ne_zero hne.1
    have hsr : s < r := lt_of_le_of_ne hs hne.2
    let i0 : Fin r := ⟨0, by omega⟩
    let ir : Fin r := ⟨r - 1, by omega⟩
    obtain ⟨k, hk_stab, hk_rep⟩ := hsp (fun _ => false) (Equiv.swap i0 ir)
    obtain ⟨c, _, hc_eq⟩ := (hk_rep ir).1
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.swap_apply_right] at hc_eq
    exact no_stab_maps_last_to_first hs0 hsr k hk_stab c hc_eq
  · rintro (rfl | rfl) δ τ
    · exact ⟨weylRep0 δ τ, weylRep0_stab δ τ, weylRep0_represents δ τ⟩
    · exact ⟨weylRepR δ τ, weylRepR_stab δ τ, weylRepR_represents δ τ⟩

/-! ### 5. Part (3): Goodness / Iwasawa Decomposition (`IsGoodLattice ↔ s = 0 ∨ s = r`) -/

/-- Eichler transformation `E(v₀)` for an isotropic vector `v₀` with `v₀.1 0 = 1`.
Maps `basisE 0 ↦ v₀` and fixes `basisF 0`. -/
private def eichler {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v₀ : HSpace D (r + 1) K₀) (hv₀_iso : hermForm v₀ v₀ = 0) (hv₀_x0 : v₀.1 0 = 1) :
    UnitaryGroup D (r + 1) K₀ :=
  let c : E := v₀.2.1 0
  let z : HSpace D (r + 1) K₀ :=
    (fun i => if i = 0 then 0 else v₀.1 i,
     fun i => if i = 0 then 0 else v₀.2.1 i,
     v₀.2.2)
  have hz_f0 : hermForm z (basisF 0) = 0 := by
    rw [hermForm_basisF_right]; simp [z]
  have hf0_z : hermForm (basisF 0) z = 0 := by
    rw [hermForm_herm, hz_f0, map_zero]
  have hf0_f0 : hermForm (basisF 0 : HSpace D (r + 1) K₀) (basisF 0) = 0 := by
    rw [hermForm_basisF_right]; rfl
  have hv₀_decomp : v₀ = basisE 0 + c • basisF 0 + z := by
    ext i
    · dsimp [basisE, basisF, z, c]; by_cases h : i = 0 <;> simp [h, hv₀_x0]
    · dsimp [basisE, basisF, z, c]; by_cases h : i = 0 <;> simp [h]
    · dsimp [basisE, basisF, z]; simp
  have hcz : c + D.σ c + hermForm z z = 0 := by
    have h := hv₀_iso
    rw [hv₀_decomp] at h
    have he0_e0 : hermForm (basisE 0 : HSpace D (r + 1) K₀) (basisE 0) = 0 := by
      rw [hermForm_basisE_right]; rfl
    have he0_f0 : hermForm (basisE 0 : HSpace D (r + 1) K₀) (basisF 0) = 1 := by
      rw [hermForm_basisF_right]; simp [basisE]
    have hf0_e0 : hermForm (basisF 0 : HSpace D (r + 1) K₀) (basisE 0) = 1 := by
      rw [hermForm_basisE_right]; simp [basisF]
    have he0_z : hermForm (basisE 0) z = 0 := by
      rw [hermForm_basisE_left]; simp [z]
    have hz_e0 : hermForm z (basisE 0) = 0 := by
      rw [hermForm_basisE_right]; simp [z]
    simp only [hermForm_add_left, hermForm_add_right, hermForm_smul_left, hermForm_smul_right,
      he0_e0, he0_f0, hf0_e0, hf0_f0, he0_z, hz_e0, hf0_z, hz_f0, mul_zero, mul_one,
      add_zero, zero_add] at h
    simpa [add_comm, add_left_comm, add_assoc] using h
  { toFun := fun u =>
      u + hermForm u (basisF 0) • z - hermForm u z • basisF 0 +
        (c * hermForm u (basisF 0)) • basisF 0
    invFun := fun u =>
      u - hermForm u (basisF 0) • z + hermForm u z • basisF 0 +
        (D.σ c * hermForm u (basisF 0)) • basisF 0
    left_inv := fun u => by
      have hf : hermForm (u + hermForm u (basisF 0) • z - hermForm u z • basisF 0 +
          (c * hermForm u (basisF 0)) • basisF 0) (basisF 0) = hermForm u (basisF 0) := by
        simp only [hermForm_add_left, hermForm_sub_left, hermForm_smul_left,
          hz_f0, hf0_f0, mul_zero, sub_zero, add_zero]
      have hz : hermForm (u + hermForm u (basisF 0) • z - hermForm u z • basisF 0 +
          (c * hermForm u (basisF 0)) • basisF 0) z =
          hermForm u z + hermForm u (basisF 0) * hermForm z z := by
        simp only [hermForm_add_left, hermForm_sub_left, hermForm_smul_left,
          hf0_z, mul_zero, sub_zero, add_zero]
      rw [hf, hz]
      have hcoef : (c + D.σ c + hermForm z z) * hermForm u (basisF 0) = 0 := by
        rw [hcz, zero_mul]
      ext i
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, basisF, Pi.zero_apply, mul_zero, sub_zero, add_zero]
        ring
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.fst_add, Prod.fst_sub, Prod.smul_snd,
          Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisF]
        by_cases hi : i = 0
        · subst hi; simp only [ite_true, mul_one, z]
          calc u.2.1 0 + hermForm u (basisF 0) * 0 - hermForm u z +
                c * hermForm u (basisF 0) - hermForm u (basisF 0) * 0 +
                (hermForm u z + hermForm u (basisF 0) * hermForm z z) +
                D.σ c * hermForm u (basisF 0)
              = u.2.1 0 + (c + D.σ c + hermForm z z) * hermForm u (basisF 0) := by ring
            _ = u.2.1 0 := by rw [hcoef, add_zero]
        · simp only [hi, ite_false, mul_zero, sub_zero, add_zero]; ring
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, basisF, Pi.zero_apply, mul_zero, sub_zero, add_zero]
        ring
    right_inv := fun u => by
      have hf : hermForm (u - hermForm u (basisF 0) • z + hermForm u z • basisF 0 +
          (D.σ c * hermForm u (basisF 0)) • basisF 0) (basisF 0) = hermForm u (basisF 0) := by
        simp only [hermForm_add_left, hermForm_sub_left, hermForm_smul_left,
          hz_f0, hf0_f0, mul_zero, sub_zero, add_zero]
      have hz : hermForm (u - hermForm u (basisF 0) • z + hermForm u z • basisF 0 +
          (D.σ c * hermForm u (basisF 0)) • basisF 0) z =
          hermForm u z - hermForm u (basisF 0) * hermForm z z := by
        simp only [hermForm_add_left, hermForm_sub_left, hermForm_smul_left,
          hf0_z, mul_zero, add_zero]
      rw [hf, hz]
      have hcoef : (c + D.σ c + hermForm z z) * hermForm u (basisF 0) = 0 := by
        rw [hcz, zero_mul]
      ext i
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, basisF, Pi.zero_apply, mul_zero, sub_zero, add_zero]
        ring
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.fst_add, Prod.fst_sub, Prod.smul_snd,
          Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisF]
        by_cases hi : i = 0
        · subst hi; simp only [ite_true, mul_one, z]
          calc u.2.1 0 - hermForm u (basisF 0) * 0 + hermForm u z +
                D.σ c * hermForm u (basisF 0) + hermForm u (basisF 0) * 0 -
                (hermForm u z - hermForm u (basisF 0) * hermForm z z) +
                c * hermForm u (basisF 0)
              = u.2.1 0 + (c + D.σ c + hermForm z z) * hermForm u (basisF 0) := by ring
            _ = u.2.1 0 := by rw [hcoef, add_zero]
        · simp only [hi, ite_false, mul_zero, sub_zero, add_zero]; ring
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, basisF, Pi.zero_apply, mul_zero, sub_zero, add_zero]
        ring
    map_add := fun u w => by
      simp only [hermForm_add_left, mul_add]
      ext i <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    map_smul := fun a u => by
      simp only [hermForm_smul_left]
      ext i <;> simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    map_herm := fun u w => by
      simp only [hermForm_add_left, hermForm_sub_left, hermForm_add_right, hermForm_sub_right,
        hermForm_smul_left, hermForm_smul_right, hz_f0, hf0_z, hf0_f0, map_mul,
        mul_zero, add_zero, sub_zero]
      have h1 : hermForm z w = D.σ (hermForm w z) := hermForm_herm w z
      have h2 : hermForm (basisF 0) w = D.σ (hermForm w (basisF 0)) := hermForm_herm w (basisF 0)
      rw [h1, h2]
      have hzero : hermForm u (basisF 0) * D.σ (hermForm w (basisF 0)) *
          (c + D.σ c + hermForm z z) = 0 := by rw [hcz, mul_zero]
      calc hermForm u w + hermForm u (basisF 0) * D.σ (hermForm w z) -
            hermForm u z * D.σ (hermForm w (basisF 0)) +
            c * hermForm u (basisF 0) * D.σ (hermForm w (basisF 0)) +
            D.σ (hermForm w (basisF 0)) * (hermForm u z + hermForm u (basisF 0) * hermForm z z) -
            D.σ (hermForm w z) * hermForm u (basisF 0) +
            D.σ c * D.σ (hermForm w (basisF 0)) * hermForm u (basisF 0)
          = hermForm u w + hermForm u (basisF 0) * D.σ (hermForm w (basisF 0)) *
              (c + D.σ c + hermForm z z) := by ring
        _ = hermForm u w := by rw [hzero, add_zero] }

private lemma eichler_basisE0 {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v₀ : HSpace D (r + 1) K₀) (hv₀_iso : hermForm v₀ v₀ = 0) (hv₀_x0 : v₀.1 0 = 1) :
    (eichler v₀ hv₀_iso hv₀_x0).toFun (basisE 0) = v₀ := by
  dsimp [eichler]
  have hf : hermForm (basisE 0 : HSpace D (r + 1) K₀) (basisF 0) = 1 := by
    rw [hermForm_basisF_right]; simp [basisE]
  have hz : hermForm (basisE 0 : HSpace D (r + 1) K₀)
      (fun i => if i = 0 then 0 else v₀.1 i,
       fun i => if i = 0 then 0 else v₀.2.1 i, v₀.2.2) = 0 := by
    rw [hermForm_basisE_left]; simp
  rw [hf, hz]
  ext i
  · dsimp [basisE, basisF]; by_cases h : i = 0 <;> simp [h, hv₀_x0]
  · dsimp [basisE, basisF]; by_cases h : i = 0 <;> simp [h]
  · dsimp [basisE, basisF]; simp

private lemma eichler_stab0 {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v₀ : HSpace D (r + 1) K₀) (hv₀_iso : hermForm v₀ v₀ = 0) (hv₀_x0 : v₀.1 0 = 1)
    (hv₀_L : stdLattice 0 v₀) :
    IsLatticeStab 0 (eichler v₀ hv₀_iso hv₀_x0) := by
  let z : HSpace D (r + 1) K₀ :=
    (fun i => if i = 0 then 0 else v₀.1 i,
     fun i => if i = 0 then 0 else v₀.2.1 i, v₀.2.2)
  have hz_L : stdLattice 0 z := by
    refine ⟨fun i => ?_, fun i _ => ?_, fun i hi => by omega, hv₀_L.2.2.2⟩
    · dsimp [z]; split_ifs
      · exact D.O.zero_mem
      · exact hv₀_L.1 i
    · dsimp [z]; split_ifs
      · exact D.O.zero_mem
      · exact hv₀_L.2.1 i (by simp)
  have hc_O : v₀.2.1 0 ∈ D.O := hv₀_L.2.1 0 (by simp)
  have hf0_L : stdLattice 0 (basisF 0 : HSpace D (r + 1) K₀) :=
    basisF_mem_stdLattice (by simp)
  have hfwd : ∀ u, stdLattice 0 u → stdLattice 0 ((eichler v₀ hv₀_iso hv₀_x0).toFun u) := by
    intro u hu
    change stdLattice 0 (u + hermForm u (basisF 0) • z - hermForm u z • basisF 0 +
      (v₀.2.1 0 * hermForm u (basisF 0)) • basisF 0)
    have hα : hermForm u (basisF 0) ∈ D.O := by rw [hermForm_basisF_right]; exact hu.1 0
    have hβ : hermForm u z ∈ D.O := part1_subset u hu z hz_L
    exact stdLattice_add
      (stdLattice_sub (stdLattice_add hu (stdLattice_smul hα hz_L))
        (stdLattice_smul hβ hf0_L))
      (stdLattice_smul (D.O.mul_mem hc_O hα) hf0_L)
  have hbwd : ∀ u, stdLattice 0 u → stdLattice 0 ((eichler v₀ hv₀_iso hv₀_x0).invFun u) := by
    intro u hu
    change stdLattice 0 (u - hermForm u (basisF 0) • z + hermForm u z • basisF 0 +
      (D.σ (v₀.2.1 0) * hermForm u (basisF 0)) • basisF 0)
    have hα : hermForm u (basisF 0) ∈ D.O := by rw [hermForm_basisF_right]; exact hu.1 0
    have hβ : hermForm u z ∈ D.O := part1_subset u hu z hz_L
    exact stdLattice_add
      (stdLattice_add (stdLattice_sub hu (stdLattice_smul hα hz_L))
        (stdLattice_smul hβ hf0_L))
      (stdLattice_smul (D.O.mul_mem (D.O_σ _ hc_O) hα) hf0_L)
  intro u
  refine ⟨hfwd u, fun hu => ?_⟩
  rw [← (eichler v₀ hv₀_iso hv₀_x0).left_inv u]
  exact hbwd _ hu

private lemma eichler_stabR {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v₀ : HSpace D (r + 1) K₀) (hv₀_iso : hermForm v₀ v₀ = 0) (hv₀_x0 : v₀.1 0 = 1)
    (hv₀_L : stdLattice (r + 1) v₀) :
    IsLatticeStab (r + 1) (eichler v₀ hv₀_iso hv₀_x0) := by
  let z : HSpace D (r + 1) K₀ :=
    (fun i => if i = 0 then 0 else v₀.1 i,
     fun i => if i = 0 then 0 else v₀.2.1 i, v₀.2.2)
  have hz_L : stdLattice (r + 1) z := by
    refine ⟨fun i => ?_, fun i hi => by omega, fun i _ => ?_, hv₀_L.2.2.2⟩
    · dsimp [z]; split_ifs
      · exact D.O.zero_mem
      · exact hv₀_L.1 i
    · dsimp [z]; split_ifs
      · rw [zero_mul]; exact D.O.zero_mem
      · exact hv₀_L.2.2.1 i (by simp)
  have hc_div : v₀.2.1 0 * D.ϖ⁻¹ ∈ D.O := hv₀_L.2.2.1 0 (by simp)
  have hσc_div : D.σ (v₀.2.1 0) * D.ϖ⁻¹ ∈ D.O := σ_mul_ϖ_inv_mem D hc_div
  have hzz_div : hermForm z z * D.ϖ⁻¹ ∈ D.O := by
    have hv₀_decomp : v₀ = basisE 0 + v₀.2.1 0 • basisF 0 + z := by
      ext i
      · dsimp [basisE, basisF, z]; by_cases h : i = 0 <;> simp [h, hv₀_x0]
      · dsimp [basisE, basisF, z]; by_cases h : i = 0 <;> simp [h]
      · dsimp [basisE, basisF, z]; simp
    have hcz : v₀.2.1 0 + D.σ (v₀.2.1 0) + hermForm z z = 0 := by
      have h := hv₀_iso
      rw [hv₀_decomp] at h
      have he0_e0 : hermForm (basisE 0 : HSpace D (r + 1) K₀) (basisE 0) = 0 := by
        rw [hermForm_basisE_right]; rfl
      have he0_f0 : hermForm (basisE 0 : HSpace D (r + 1) K₀) (basisF 0) = 1 := by
        rw [hermForm_basisF_right]; simp [basisE]
      have hf0_e0 : hermForm (basisF 0 : HSpace D (r + 1) K₀) (basisE 0) = 1 := by
        rw [hermForm_basisE_right]; simp [basisF]
      have hf0_f0 : hermForm (basisF 0 : HSpace D (r + 1) K₀) (basisF 0) = 0 := by
        rw [hermForm_basisF_right]; rfl
      have he0_z : hermForm (basisE 0) z = 0 := by
        rw [hermForm_basisE_left]; simp [z]
      have hz_e0 : hermForm z (basisE 0) = 0 := by
        rw [hermForm_basisE_right]; simp [z]
      have hz_f0 : hermForm z (basisF 0) = 0 := by
        rw [hermForm_basisF_right]; simp [z]
      have hf0_z : hermForm (basisF 0) z = 0 := by
        rw [hermForm_herm, hz_f0, map_zero]
      simp only [hermForm_add_left, hermForm_add_right, hermForm_smul_left, hermForm_smul_right,
        he0_e0, he0_f0, hf0_e0, hf0_f0, he0_z, hz_e0, hf0_z, hz_f0, mul_zero, mul_one,
        add_zero, zero_add] at h
      simpa [add_comm, add_left_comm, add_assoc] using h
    have heq : hermForm z z * D.ϖ⁻¹ = -(v₀.2.1 0 * D.ϖ⁻¹ + D.σ (v₀.2.1 0) * D.ϖ⁻¹) := by
      have h1 : hermForm z z = -(v₀.2.1 0 + D.σ (v₀.2.1 0)) := eq_neg_of_add_eq_zero_right hcz
      rw [h1]; ring
    rw [heq]; exact D.O.neg_mem (D.O.add_mem hc_div hσc_div)
  have hhyp_div : ∀ u : HSpace D (r + 1) K₀, stdLattice (r + 1) u →
      (∑ i : Fin (r + 1), (u.1 i * D.σ (z.2.1 i) + u.2.1 i * D.σ (z.1 i))) * D.ϖ⁻¹ ∈ D.O := by
    intro u hu
    rw [Finset.sum_mul]
    refine D.O.sum_mem (fun i _ => ?_)
    rw [add_mul]
    refine D.O.add_mem ?_ ?_
    · rw [mul_assoc]
      exact D.O.mul_mem (hu.1 i) (σ_mul_ϖ_inv_mem D (hz_L.2.2.1 i (by simp)))
    · have heq : u.2.1 i * D.σ (z.1 i) * D.ϖ⁻¹ = (u.2.1 i * D.ϖ⁻¹) * D.σ (z.1 i) := by ring
      rw [heq]
      exact D.O.mul_mem (hu.2.2.1 i (by simp)) (D.O_σ _ (hz_L.1 i))
  have hh0_zz_div : K₀.h₀ z.2.2 z.2.2 * D.ϖ⁻¹ ∈ D.O := by
    have h1 := D.O.sub_mem hzz_div (hhyp_div z hz_L)
    have heq : hermForm z z * D.ϖ⁻¹ -
        (∑ i : Fin (r + 1), (z.1 i * D.σ (z.2.1 i) + z.2.1 i * D.σ (z.1 i))) * D.ϖ⁻¹ =
        K₀.h₀ z.2.2 z.2.2 * D.ϖ⁻¹ := by
      unfold hermForm; ring
    rwa [heq] at h1
  have hβ_div : ∀ u : HSpace D (r + 1) K₀, stdLattice (r + 1) u →
      hermForm u z * D.ϖ⁻¹ ∈ D.O := by
    intro u hu
    unfold hermForm
    rw [add_mul]
    exact D.O.add_mem (hhyp_div u hu) (K₀.h₀_aniso_Lr z.2.2 hz_L.2.2.2 hh0_zz_div u.2.2 hu.2.2.2)
  have hsmul_f0 : ∀ a : E, a * D.ϖ⁻¹ ∈ D.O →
      stdLattice (r + 1) (a • (basisF 0 : HSpace D (r + 1) K₀)) := by
    intro a ha
    refine ⟨fun _ => by simp [basisF, D.O.zero_mem], fun _ hi => by omega, fun i _ => ?_,
      fun _ => by simp [basisF, D.O.zero_mem]⟩
    dsimp [basisF]; split_ifs
    · rwa [mul_one]
    · rw [mul_zero, zero_mul]; exact D.O.zero_mem
  have hfwd : ∀ u, stdLattice (r + 1) u →
      stdLattice (r + 1) ((eichler v₀ hv₀_iso hv₀_x0).toFun u) := by
    intro u hu
    change stdLattice (r + 1) (u + hermForm u (basisF 0) • z - hermForm u z • basisF 0 +
      (v₀.2.1 0 * hermForm u (basisF 0)) • basisF 0)
    have hα : hermForm u (basisF 0) ∈ D.O := by rw [hermForm_basisF_right]; exact hu.1 0
    have hcα : (v₀.2.1 0 * hermForm u (basisF 0)) * D.ϖ⁻¹ ∈ D.O := by
      have heq : v₀.2.1 0 * hermForm u (basisF 0) * D.ϖ⁻¹ =
          (v₀.2.1 0 * D.ϖ⁻¹) * hermForm u (basisF 0) := by ring
      rw [heq]; exact D.O.mul_mem hc_div hα
    exact stdLattice_add
      (stdLattice_sub (stdLattice_add hu (stdLattice_smul hα hz_L))
        (hsmul_f0 _ (hβ_div u hu)))
      (hsmul_f0 _ hcα)
  have hbwd : ∀ u, stdLattice (r + 1) u →
      stdLattice (r + 1) ((eichler v₀ hv₀_iso hv₀_x0).invFun u) := by
    intro u hu
    change stdLattice (r + 1) (u - hermForm u (basisF 0) • z + hermForm u z • basisF 0 +
      (D.σ (v₀.2.1 0) * hermForm u (basisF 0)) • basisF 0)
    have hα : hermForm u (basisF 0) ∈ D.O := by rw [hermForm_basisF_right]; exact hu.1 0
    have hcα : (D.σ (v₀.2.1 0) * hermForm u (basisF 0)) * D.ϖ⁻¹ ∈ D.O := by
      have heq : D.σ (v₀.2.1 0) * hermForm u (basisF 0) * D.ϖ⁻¹ =
          (D.σ (v₀.2.1 0) * D.ϖ⁻¹) * hermForm u (basisF 0) := by ring
      rw [heq]; exact D.O.mul_mem hσc_div hα
    exact stdLattice_add
      (stdLattice_add (stdLattice_sub hu (stdLattice_smul hα hz_L))
        (hsmul_f0 _ (hβ_div u hu)))
      (hsmul_f0 _ hcα)
  intro u
  refine ⟨hfwd u, fun hu => ?_⟩
  rw [← (eichler v₀ hv₀_iso hv₀_x0).left_inv u]
  exact hbwd _ hu

/-- Embedding `H^r ⊕ V₀ ↪ H^{r+1} ⊕ V₀` as `H_0⊥`. -/
private def embedTail {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (w : HSpace D r K₀) : HSpace D (r + 1) K₀ :=
  (Fin.cons 0 w.1, Fin.cons 0 w.2.1, w.2.2)

/-- Projection `H^{r+1} ⊕ V₀ → H^r ⊕ V₀` dropping `H_0`. -/
private def projTail {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (v : HSpace D (r + 1) K₀) : HSpace D r K₀ :=
  (Fin.tail v.1, Fin.tail v.2.1, v.2.2)

private lemma projTail_embedTail {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (w : HSpace D r K₀) : projTail (embedTail w) = w := by
  ext i <;> rfl

private lemma projTail_add {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u v : HSpace D (r + 1) K₀) : projTail (u + v) = projTail u + projTail v := by
  ext i <;> rfl

private lemma projTail_smul {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a : E) (v : HSpace D (r + 1) K₀) : projTail (a • v) = a • projTail v := by
  ext i <;> rfl

private lemma projTail_basisE0 {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} :
    projTail (basisE 0 : HSpace D (r + 1) K₀) = 0 := by
  ext i
  · simp [projTail, basisE, Fin.tail]
  · rfl
  · rfl

private lemma embedTail_add {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w : HSpace D r K₀) : embedTail (u + w) = embedTail u + embedTail w := by
  ext i
  · refine Fin.cases ?_ (fun j => rfl) i; simp [embedTail]
  · refine Fin.cases ?_ (fun j => rfl) i; simp [embedTail]
  · rfl

private lemma embedTail_smul {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (a : E) (w : HSpace D r K₀) : embedTail (a • w) = a • embedTail w := by
  ext i
  · refine Fin.cases ?_ (fun j => rfl) i; simp [embedTail]
  · refine Fin.cases ?_ (fun j => rfl) i; simp [embedTail]
  · rfl

private lemma hermForm_embedTail {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w : HSpace D r K₀) : hermForm (embedTail u) (embedTail w) = hermForm u w := by
  unfold hermForm embedTail
  rw [Fin.sum_univ_succ]
  simp

private lemma eq_embedTail_add_basisE0 {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    {v : HSpace D (r + 1) K₀} (hy0 : v.2.1 0 = 0) :
    v = embedTail (projTail v) + v.1 0 • basisE 0 := by
  ext i
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [embedTail, projTail, basisE]
    · simp [embedTail, projTail, basisE, Fin.tail]
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [embedTail, projTail, basisE, hy0]
    · simp [embedTail, projTail, basisE, Fin.tail]
  · simp [embedTail, projTail, basisE]

/-- Lift `g ∈ U(H^r ⊕ V₀)` to `U(H^{r+1} ⊕ V₀)` acting as identity on `H_0`. -/
private def liftTail {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) : UnitaryGroup D (r + 1) K₀ where
  toFun v :=
    let w := g.toFun (projTail v)
    (Fin.cons (v.1 0) w.1, Fin.cons (v.2.1 0) w.2.1, w.2.2)
  invFun v :=
    let w := g.invFun (projTail v)
    (Fin.cons (v.1 0) w.1, Fin.cons (v.2.1 0) w.2.1, w.2.2)
  left_inv v := by
    have hproj : projTail (Fin.cons (v.1 0) (g.toFun (projTail v)).1,
        Fin.cons (v.2.1 0) (g.toFun (projTail v)).2.1,
        (g.toFun (projTail v)).2.2) = g.toFun (projTail v) := by
      ext i <;> rfl
    ext i
    · refine Fin.cases rfl (fun j => ?_) i
      dsimp only [Fin.cons_succ]
      rw [hproj, g.left_inv]; rfl
    · refine Fin.cases rfl (fun j => ?_) i
      dsimp only [Fin.cons_succ]
      rw [hproj, g.left_inv]; rfl
    · dsimp only
      rw [hproj, g.left_inv]; rfl
  right_inv v := by
    have hproj : projTail (Fin.cons (v.1 0) (g.invFun (projTail v)).1,
        Fin.cons (v.2.1 0) (g.invFun (projTail v)).2.1,
        (g.invFun (projTail v)).2.2) = g.invFun (projTail v) := by
      ext i <;> rfl
    ext i
    · refine Fin.cases rfl (fun j => ?_) i
      dsimp only [Fin.cons_succ]
      rw [hproj, g.right_inv]; rfl
    · refine Fin.cases rfl (fun j => ?_) i
      dsimp only [Fin.cons_succ]
      rw [hproj, g.right_inv]; rfl
    · dsimp only
      rw [hproj, g.right_inv]; rfl
  map_add u v := by
    ext i
    · refine Fin.cases rfl (fun j => ?_) i
      simp only [Fin.cons_succ, Prod.fst_add, Pi.add_apply, projTail_add, g.map_add]
    · refine Fin.cases rfl (fun j => ?_) i
      simp only [Fin.cons_succ, Prod.snd_add, Prod.fst_add, Pi.add_apply, projTail_add, g.map_add]
    · simp only [Prod.snd_add, projTail_add, g.map_add]
  map_smul a v := by
    ext i
    · refine Fin.cases rfl (fun j => ?_) i
      simp only [Fin.cons_succ, Prod.smul_fst, Pi.smul_apply, projTail_smul, g.map_smul]
    · refine Fin.cases rfl (fun j => ?_) i
      simp only [Fin.cons_succ, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, projTail_smul,
        g.map_smul]
    · simp only [Prod.smul_snd, projTail_smul, g.map_smul]
  map_herm u v := by
    unfold hermForm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hg := g.map_herm (projTail u) (projTail v)
    unfold hermForm at hg
    dsimp [projTail, Fin.tail] at hg ⊢
    rw [add_assoc, hg, ← add_assoc]

private lemma liftTail_stab0 {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    {g : UnitaryGroup D r K₀} (hg : IsLatticeStab 0 g) :
    IsLatticeStab 0 (liftTail g) := by
  intro v
  have hv_iff : stdLattice 0 v ↔
      v.1 0 ∈ D.O ∧ v.2.1 0 ∈ D.O ∧ stdLattice 0 (projTail v) := by
    constructor
    · rintro ⟨h1, h2, _, h4⟩
      exact ⟨h1 0, h2 0 (by simp), ⟨fun j => h1 j.succ, fun j _ => h2 j.succ (by simp),
        fun j hj => by omega, h4⟩⟩
    · rintro ⟨h10, h20, ⟨h1t, h2t, _, h4⟩⟩
      refine ⟨fun i => Fin.cases h10 h1t i,
        fun i _ => Fin.cases h20 (fun j => h2t j (by simp)) i,
        fun i hi => by omega, h4⟩
  have hgv_iff : stdLattice 0 ((liftTail g).toFun v) ↔
      v.1 0 ∈ D.O ∧ v.2.1 0 ∈ D.O ∧ stdLattice 0 (g.toFun (projTail v)) := by
    constructor
    · rintro ⟨h1, h2, _, h4⟩
      exact ⟨h1 0, h2 0 (by simp), ⟨fun j => h1 j.succ, fun j _ => h2 j.succ (by simp),
        fun j hj => by omega, h4⟩⟩
    · rintro ⟨h10, h20, ⟨h1t, h2t, _, h4⟩⟩
      refine ⟨fun i => Fin.cases h10 h1t i,
        fun i _ => Fin.cases h20 (fun j => h2t j (by simp)) i,
        fun i hi => by omega, h4⟩
  rw [hv_iff, hgv_iff, hg (projTail v)]

private lemma liftTail_stabR {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    {g : UnitaryGroup D r K₀} (hg : IsLatticeStab r g) :
    IsLatticeStab (r + 1) (liftTail g) := by
  intro v
  have hv_iff : stdLattice (r + 1) v ↔
      v.1 0 ∈ D.O ∧ v.2.1 0 * D.ϖ⁻¹ ∈ D.O ∧ stdLattice r (projTail v) := by
    constructor
    · rintro ⟨h1, _, h3, h4⟩
      exact ⟨h1 0, h3 0 (by simp), ⟨fun j => h1 j.succ, fun j hj => by omega,
        fun j _ => h3 j.succ (by simp), h4⟩⟩
    · rintro ⟨h10, h30, ⟨h1t, _, h3t, h4⟩⟩
      refine ⟨fun i => Fin.cases h10 h1t i, fun i hi => by omega,
        fun i _ => Fin.cases h30 (fun j => h3t j (by simp)) i, h4⟩
  have hgv_iff : stdLattice (r + 1) ((liftTail g).toFun v) ↔
      v.1 0 ∈ D.O ∧ v.2.1 0 * D.ϖ⁻¹ ∈ D.O ∧ stdLattice r (g.toFun (projTail v)) := by
    constructor
    · rintro ⟨h1, _, h3, h4⟩
      exact ⟨h1 0, h3 0 (by simp), ⟨fun j => h1 j.succ, fun j hj => by omega,
        fun j _ => h3 j.succ (by simp), h4⟩⟩
    · rintro ⟨h10, h30, ⟨h1t, _, h3t, h4⟩⟩
      refine ⟨fun i => Fin.cases h10 h1t i, fun i hi => by omega,
        fun i _ => Fin.cases h30 (fun j => h3t j (by simp)) i, h4⟩
  rw [hv_iff, hgv_iff, hg (projTail v)]

/-- Given `g ∈ U(H^{r+1} ⊕ V₀)` stabilizing the line `E e_0`, restrict/project `g` to `U(H^r ⊕ V₀)`. -/
private def restrictTail {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D (r + 1) K₀) (a : E) (ha : a ≠ 0)
    (hge0 : g.toFun (basisE 0) = a • basisE 0) : UnitaryGroup D r K₀ :=
  have hginv_e0 : g.invFun (basisE 0) = a⁻¹ • basisE 0 := by
    have h1 := congrArg g.invFun hge0
    rw [g.left_inv, unitary_inv_smul] at h1
    have h2 := congrArg (a⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
    exact h2.symm
  have hfy0 : ∀ w : HSpace D r K₀, (g.toFun (embedTail w)).2.1 0 = 0 := by
    intro w
    have h1 : D.σ a * (g.toFun (embedTail w)).2.1 0 = 0 := by
      rw [← hermForm_basisE_right, ← hermForm_smul_right, ← hge0, g.map_herm,
        hermForm_basisE_right]
      rfl
    exact (mul_eq_zero.mp h1).resolve_left (σ_ne_zero D ha)
  have hby0 : ∀ w : HSpace D r K₀, (g.invFun (embedTail w)).2.1 0 = 0 := by
    intro w
    have h1 : D.σ a⁻¹ * (g.invFun (embedTail w)).2.1 0 = 0 := by
      rw [← hermForm_basisE_right, ← hermForm_smul_right, ← hginv_e0,
        unitary_inv_herm, hermForm_basisE_right]
      rfl
    exact (mul_eq_zero.mp h1).resolve_left (σ_ne_zero D (inv_ne_zero ha))
  { toFun := fun w => projTail (g.toFun (embedTail w))
    invFun := fun w => projTail (g.invFun (embedTail w))
    left_inv := fun w => by
      have hdecomp := eq_embedTail_add_basisE0 (hfy0 w)
      have h1 := congrArg g.invFun hdecomp
      rw [g.left_inv, unitary_inv_add, unitary_inv_smul, hginv_e0] at h1
      have h2 := congrArg projTail h1
      rw [projTail_embedTail, projTail_add, projTail_smul, projTail_smul,
        projTail_basisE0, smul_zero, smul_zero, add_zero] at h2
      exact h2.symm
    right_inv := fun w => by
      have hdecomp := eq_embedTail_add_basisE0 (hby0 w)
      have h1 := congrArg g.toFun hdecomp
      rw [g.right_inv, g.map_add, g.map_smul, hge0] at h1
      have h2 := congrArg projTail h1
      rw [projTail_embedTail, projTail_add, projTail_smul, projTail_smul,
        projTail_basisE0, smul_zero, smul_zero, add_zero] at h2
      exact h2.symm
    map_add := fun u w => by rw [embedTail_add, g.map_add, projTail_add]
    map_smul := fun c w => by rw [embedTail_smul, g.map_smul, projTail_smul]
    map_herm := fun u w => by
      have hu := eq_embedTail_add_basisE0 (hfy0 u)
      have hw := eq_embedTail_add_basisE0 (hfy0 w)
      have h := g.map_herm (embedTail u) (embedTail w)
      rw [hermForm_embedTail] at h
      rw [hu, hw] at h
      have he0_e0 : hermForm (basisE 0 : HSpace D (r + 1) K₀) (basisE 0) = 0 := by
        rw [hermForm_basisE_right]; rfl
      have he0_emb : ∀ x : HSpace D r K₀, hermForm (basisE 0) (embedTail x) = 0 := by
        intro x; rw [hermForm_basisE_left]; simp [embedTail]
      have hemb_e0 : ∀ x : HSpace D r K₀, hermForm (embedTail x) (basisE 0) = 0 := by
        intro x; rw [hermForm_basisE_right]; rfl
      simp only [hermForm_add_left, hermForm_add_right, hermForm_smul_left, hermForm_smul_right,
        he0_e0, he0_emb, hemb_e0, mul_zero, add_zero] at h
      rwa [hermForm_embedTail] at h }

private lemma parabolic_from_tail {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g₁ : UnitaryGroup D (r + 1) K₀) (a : E) (ha : a ≠ 0)
    (hge0 : g₁.toFun (basisE 0) = a • basisE 0)
    (p₂ k₂ : UnitaryGroup D r K₀)
    (hp₂ : IsMinParabolic p₂)
    (hfac : (restrictTail g₁ a ha hge0).toFun = (p₂.comp k₂).toFun) :
    IsMinParabolic (g₁.comp (unitarySymm (liftTail k₂))) := by
  let p := g₁.comp (unitarySymm (liftTail k₂))
  have hpe0 : p.toFun (basisE 0) = a • basisE 0 := by
    have hk0 : (unitarySymm (liftTail k₂)).toFun (basisE 0) = basisE 0 := by
      dsimp [unitarySymm, liftTail]
      rw [projTail_basisE0, unitary_inv_zero k₂]
      ext i
      · refine Fin.cases rfl (fun j => ?_) i; simp [basisE]
      · refine Fin.cases rfl (fun j => ?_) i; simp [basisE]
      · rfl
    dsimp [p, UnitaryGroup.comp]
    rw [hk0, hge0]
  have hpy0 : ∀ v : HSpace D (r + 1) K₀, v.2.1 0 = 0 ↔ (p.toFun v).2.1 0 = 0 := by
    intro v
    have h1 : D.σ a * (p.toFun v).2.1 0 = v.2.1 0 := by
      rw [← hermForm_basisE_right, ← hermForm_smul_right, ← hpe0, p.map_herm,
        hermForm_basisE_right]
    constructor
    · intro hv0; rw [hv0] at h1
      exact (mul_eq_zero.mp h1).resolve_left (σ_ne_zero D ha)
    · intro hp0; rw [hp0, mul_zero] at h1; exact h1.symm
  have hp_proj : ∀ v : HSpace D (r + 1) K₀, v.2.1 0 = 0 →
      projTail (p.toFun v) = p₂.toFun (projTail v) := by
    intro v hv0
    have hv_dec := eq_embedTail_add_basisE0 hv0
    have h1 : p.toFun v = p.toFun (embedTail (projTail v)) + (v.1 0 * a) • basisE 0 := by
      conv_lhs => rw [hv_dec]
      rw [p.map_add, p.map_smul, hpe0, smul_smul]
    rw [h1, projTail_add, projTail_smul, projTail_basisE0, smul_zero, add_zero]
    have hkl : (unitarySymm (liftTail k₂)).toFun (embedTail (projTail v)) =
        embedTail (k₂.invFun (projTail v)) := by
      dsimp [unitarySymm, liftTail]
      rw [projTail_embedTail]
      rfl
    dsimp [p, UnitaryGroup.comp]
    rw [hkl]
    have hfe := congrFun hfac (k₂.invFun (projTail v))
    dsimp [restrictTail, UnitaryGroup.comp] at hfe
    rw [k₂.right_inv] at hfe
    exact hfe
  intro k hk v
  cases k with
  | zero =>
    have h0 : ∀ u : HSpace D (r + 1) K₀, stdIsoFlag 0 u ↔ u = 0 := by
      intro u
      constructor
      · rintro ⟨h1, h2, h3⟩
        ext i
        · exact h1 i (Nat.zero_le _)
        · exact congrFun h2 i
        · exact congrFun h3 i
      · rintro rfl
        exact ⟨fun _ _ => rfl, rfl, rfl⟩
    rw [h0, h0]
    constructor
    · rintro rfl; exact unitary_map_zero p
    · intro h
      have h1 := congrArg p.invFun h
      rw [p.left_inv, unitary_inv_zero p] at h1
      exact h1
  | succ k' =>
    have hflag : ∀ u : HSpace D (r + 1) K₀,
        stdIsoFlag (k' + 1) u ↔ u.2.1 0 = 0 ∧ stdIsoFlag k' (projTail u) := by
      intro u
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨congrFun h2 0, fun j hj => h1 j.succ (Nat.succ_le_succ hj), ?_, h3⟩
        ext j; exact congrFun h2 j.succ
      · rintro ⟨hy0, h1, h2, h3⟩
        refine ⟨fun i hi => ?_, ?_, h3⟩
        · refine Fin.cases (fun h => by simp at h) (fun j hj => h1 j (Nat.le_of_succ_le_succ hj))
            i hi
        · ext i
          refine Fin.cases hy0 (fun j => congrFun h2 j) i
    rw [hflag v, hflag (p.toFun v)]
    constructor
    · rintro ⟨hv0, htail⟩
      exact ⟨(hpy0 v).mp hv0, by rw [hp_proj v hv0]; exact (hp₂ k' (by omega) _).mp htail⟩
    · rintro ⟨hp0, htail⟩
      have hv0 := (hpy0 v).mpr hp0
      rw [hp_proj v hv0] at htail
      exact ⟨hv0, (hp₂ k' (by omega) _).mpr htail⟩

/-- Scale a nonzero vector `u` to a primitive vector in `L_0` with some hyperbolic coordinate
a unit in `O_E`. -/
private lemma primitive_iso_unit_L0 {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u : HSpace D (r + 1) K₀) (hu_ne : u ≠ 0) (hu_iso : hermForm u u = 0) :
    ∃ (c : E), c ≠ 0 ∧ stdLattice 0 (c • u) ∧
      ∃ i : Fin (r + 1), (c • u).1 i * D.ϖ⁻¹ ∉ D.O ∨ (c • u).2.1 i * D.ϖ⁻¹ ∉ D.O := by
  let n := (r + 1) + (r + 1) + K₀.d₀
  let f : Fin n → E := fun idx =>
    if h1 : idx.val < r + 1 then u.1 ⟨idx.val, h1⟩
    else if h2 : idx.val < (r + 1) + (r + 1) then u.2.1 ⟨idx.val - (r + 1), by omega⟩
    else u.2.2 ⟨idx.val - ((r + 1) + (r + 1)), by omega⟩
  have hf_ne : ∃ idx : Fin n, f idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu_ne
    ext i
    · have h := hall ⟨i.val, by omega⟩
      simp [f, i.isLt] at h; exact h
    · have h := hall ⟨(r + 1) + i.val, by omega⟩
      have h1 : ¬ ((r + 1) + i.val < r + 1) := by omega
      have h2 : (r + 1) + i.val < (r + 1) + (r + 1) := by omega
      simp only [f, h1, h2, dite_false, dite_true, Nat.add_sub_cancel_left] at h
      exact h
    · have h := hall ⟨(r + 1) + (r + 1) + i.val, by omega⟩
      have h1 : ¬ ((r + 1) + (r + 1) + i.val < r + 1) := by omega
      have h2 : ¬ ((r + 1) + (r + 1) + i.val < (r + 1) + (r + 1)) := by omega
      simp only [f, h1, h2, dite_false, Nat.add_sub_cancel_left] at h
      exact h
  obtain ⟨m, hm_mem, idx₀, hidx₀_nd⟩ := exists_min_val_fin D f hf_ne
  let c : E := D.ϖ ^ (-m)
  have hc_ne : c ≠ 0 := zpow_ne_zero (-m) D.ϖ_ne_zero
  have hv_L : stdLattice 0 (c • u) := by
    refine ⟨fun i => ?_, fun i _ => ?_, fun i hi => by omega, fun j => ?_⟩
    · have h := hm_mem ⟨i.val, by omega⟩
      simpa [f, i.isLt, c] using h
    · have h := hm_mem ⟨(r + 1) + i.val, by omega⟩
      have h1 : ¬ ((r + 1) + i.val < r + 1) := by omega
      have h2 : (r + 1) + i.val < (r + 1) + (r + 1) := by omega
      simp only [f, h1, h2, dite_false, dite_true, Nat.add_sub_cancel_left] at h
      exact h
    · have h := hm_mem ⟨(r + 1) + (r + 1) + j.val, by omega⟩
      have h1 : ¬ ((r + 1) + (r + 1) + j.val < r + 1) := by omega
      have h2 : ¬ ((r + 1) + (r + 1) + j.val < (r + 1) + (r + 1)) := by omega
      simp only [f, h1, h2, dite_false, Nat.add_sub_cancel_left] at h
      exact h
  refine ⟨c, hc_ne, hv_L, ?_⟩
  by_contra hno
  push Not at hno
  have hv_iso : hermForm (c • u) (c • u) = 0 := by
    rw [hermForm_smul_left, hermForm_smul_right, hu_iso, mul_zero, mul_zero]
  have hh0_div : K₀.h₀ (c • u).2.2 (c • u).2.2 * (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O := by
    have hsum : (∑ i : Fin (r + 1),
        ((c • u).1 i * D.σ ((c • u).2.1 i) + (c • u).2.1 i * D.σ ((c • u).1 i))) *
        (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O := by
      rw [Finset.sum_mul]
      refine D.O.sum_mem (fun i _ => ?_)
      rw [add_mul, mul_inv]
      refine D.O.add_mem ?_ ?_
      · have heq : (c • u).1 i * D.σ ((c • u).2.1 i) * (D.ϖ⁻¹ * (D.σ D.ϖ)⁻¹) =
            ((c • u).1 i * D.ϖ⁻¹) * D.σ ((c • u).2.1 i * D.ϖ⁻¹) := by
          rw [map_mul, σ_inv_eq]; ring
        rw [heq]; exact D.O.mul_mem (hno i).1 (D.O_σ _ (hno i).2)
      · have heq : (c • u).2.1 i * D.σ ((c • u).1 i) * (D.ϖ⁻¹ * (D.σ D.ϖ)⁻¹) =
            ((c • u).2.1 i * D.ϖ⁻¹) * D.σ ((c • u).1 i * D.ϖ⁻¹) := by
          rw [map_mul, σ_inv_eq]; ring
        rw [heq]; exact D.O.mul_mem (hno i).2 (D.O_σ _ (hno i).1)
    have heq : K₀.h₀ (c • u).2.2 (c • u).2.2 =
        -(∑ i : Fin (r + 1),
          ((c • u).1 i * D.σ ((c • u).2.1 i) + (c • u).2.1 i * D.σ ((c • u).1 i))) :=
      eq_neg_of_add_eq_zero_right hv_iso
    rw [heq, neg_mul]
    exact D.O.neg_mem hsum
  have hz_div := K₀.h₀_aniso_L0 (c • u).2.2 hv_L.2.2.2 hh0_div
  apply hidx₀_nd
  by_cases h1 : idx₀.val < r + 1
  · simp only [f, h1, dite_true]; exact (hno ⟨idx₀.val, h1⟩).1
  · by_cases h2 : idx₀.val < (r + 1) + (r + 1)
    · simp only [f, h1, h2, dite_false, dite_true]
      exact (hno ⟨idx₀.val - (r + 1), by omega⟩).2
    · simp only [f, h1, h2, dite_false]
      exact hz_div ⟨idx₀.val - ((r + 1) + (r + 1)), by omega⟩

/-- Scale a nonzero vector `u` to a primitive vector in `L_{r+1}` with some `x_i` or `y_i ϖ⁻¹`
a unit in `O_E`. -/
private lemma primitive_iso_unit_LR {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u : HSpace D (r + 1) K₀) (hu_ne : u ≠ 0) (hu_iso : hermForm u u = 0) :
    ∃ (c : E), c ≠ 0 ∧ stdLattice (r + 1) (c • u) ∧
      ∃ i : Fin (r + 1),
        (c • u).1 i * D.ϖ⁻¹ ∉ D.O ∨ (c • u).2.1 i * D.ϖ⁻¹ * D.ϖ⁻¹ ∉ D.O := by
  let n := (r + 1) + (r + 1) + K₀.d₀
  let f : Fin n → E := fun idx =>
    if h1 : idx.val < r + 1 then u.1 ⟨idx.val, h1⟩
    else if h2 : idx.val < (r + 1) + (r + 1) then u.2.1 ⟨idx.val - (r + 1), by omega⟩ * D.ϖ⁻¹
    else u.2.2 ⟨idx.val - ((r + 1) + (r + 1)), by omega⟩
  have hf_ne : ∃ idx : Fin n, f idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu_ne
    ext i
    · have h := hall ⟨i.val, by omega⟩
      simp [f, i.isLt] at h; exact h
    · have h := hall ⟨(r + 1) + i.val, by omega⟩
      have h1 : ¬ ((r + 1) + i.val < r + 1) := by omega
      have h2 : (r + 1) + i.val < (r + 1) + (r + 1) := by omega
      simp only [f, h1, h2, dite_false, dite_true, Nat.add_sub_cancel_left] at h
      exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero D.ϖ_ne_zero)
    · have h := hall ⟨(r + 1) + (r + 1) + i.val, by omega⟩
      have h1 : ¬ ((r + 1) + (r + 1) + i.val < r + 1) := by omega
      have h2 : ¬ ((r + 1) + (r + 1) + i.val < (r + 1) + (r + 1)) := by omega
      simp only [f, h1, h2, dite_false, Nat.add_sub_cancel_left] at h
      exact h
  obtain ⟨m, hm_mem, idx₀, hidx₀_nd⟩ := exists_min_val_fin D f hf_ne
  let c : E := D.ϖ ^ (-m)
  have hc_ne : c ≠ 0 := zpow_ne_zero (-m) D.ϖ_ne_zero
  have hv_L : stdLattice (r + 1) (c • u) := by
    refine ⟨fun i => ?_, fun i hi => by omega, fun i _ => ?_, fun j => ?_⟩
    · have h := hm_mem ⟨i.val, by omega⟩
      simpa [f, i.isLt, c] using h
    · have h := hm_mem ⟨(r + 1) + i.val, by omega⟩
      have h1 : ¬ ((r + 1) + i.val < r + 1) := by omega
      have h2 : (r + 1) + i.val < (r + 1) + (r + 1) := by omega
      simp only [f, h1, h2, dite_false, dite_true, Nat.add_sub_cancel_left] at h
      simpa [c, mul_assoc] using h
    · have h := hm_mem ⟨(r + 1) + (r + 1) + j.val, by omega⟩
      have h1 : ¬ ((r + 1) + (r + 1) + j.val < r + 1) := by omega
      have h2 : ¬ ((r + 1) + (r + 1) + j.val < (r + 1) + (r + 1)) := by omega
      simp only [f, h1, h2, dite_false, Nat.add_sub_cancel_left] at h
      exact h
  refine ⟨c, hc_ne, hv_L, ?_⟩
  by_contra hno
  push Not at hno
  have hv_iso : hermForm (c • u) (c • u) = 0 := by
    rw [hermForm_smul_left, hermForm_smul_right, hu_iso, mul_zero, mul_zero]
  have hh0_div : K₀.h₀ (c • u).2.2 (c • u).2.2 * (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O := by
    have hsum : (∑ i : Fin (r + 1),
        ((c • u).1 i * D.σ ((c • u).2.1 i) + (c • u).2.1 i * D.σ ((c • u).1 i))) *
        (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O := by
      rw [Finset.sum_mul]
      refine D.O.sum_mem (fun i _ => ?_)
      rw [add_mul, mul_inv]
      refine D.O.add_mem ?_ ?_
      · have heq : (c • u).1 i * D.σ ((c • u).2.1 i) * (D.ϖ⁻¹ * (D.σ D.ϖ)⁻¹) =
            ((c • u).1 i * D.ϖ⁻¹) * D.σ ((c • u).2.1 i * D.ϖ⁻¹) := by
          rw [map_mul, σ_inv_eq]; ring
        rw [heq]; exact D.O.mul_mem (hno i).1 (D.O_σ _ (hv_L.2.2.1 i (by simp)))
      · have heq : (c • u).2.1 i * D.σ ((c • u).1 i) * (D.ϖ⁻¹ * (D.σ D.ϖ)⁻¹) =
            ((c • u).2.1 i * D.ϖ⁻¹) * D.σ ((c • u).1 i * D.ϖ⁻¹) := by
          rw [map_mul, σ_inv_eq]; ring
        rw [heq]; exact D.O.mul_mem (hv_L.2.2.1 i (by simp)) (D.O_σ _ (hno i).1)
    have heq : K₀.h₀ (c • u).2.2 (c • u).2.2 =
        -(∑ i : Fin (r + 1),
          ((c • u).1 i * D.σ ((c • u).2.1 i) + (c • u).2.1 i * D.σ ((c • u).1 i))) :=
      eq_neg_of_add_eq_zero_right hv_iso
    rw [heq, neg_mul]
    exact D.O.neg_mem hsum
  have hz_div := K₀.h₀_aniso_L0 (c • u).2.2 hv_L.2.2.2 hh0_div
  apply hidx₀_nd
  by_cases h1 : idx₀.val < r + 1
  · simp only [f, h1, dite_true]; exact (hno ⟨idx₀.val, h1⟩).1
  · by_cases h2 : idx₀.val < (r + 1) + (r + 1)
    · simp only [f, h1, h2, dite_false, dite_true]
      simpa [c, mul_assoc] using (hno ⟨idx₀.val - (r + 1), by omega⟩).2
    · simp only [f, h1, h2, dite_false]
      exact hz_div ⟨idx₀.val - ((r + 1) + (r + 1)), by omega⟩

private lemma isGood_zero {D : DVRQuadExt E} {K₀ : AnisoKernel D} :
    ∀ (r : ℕ), IsGoodLattice D r K₀ 0
  | 0 => fun g => by
    refine ⟨g, unitaryId, ?_, isLatticeStab_id 0, rfl⟩
    intro k hk v
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have h0 : ∀ u : HSpace D 0 K₀, stdIsoFlag 0 u ↔ u = 0 := by
      intro u
      constructor
      · rintro ⟨_, h2, h3⟩; ext i
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · exact congrFun h3 i
      · rintro rfl; exact ⟨fun i _ => Fin.elim0 i, rfl, rfl⟩
    rw [h0, h0]
    constructor
    · rintro rfl; exact unitary_map_zero g
    · intro h
      have h1 := congrArg g.invFun h
      rw [g.left_inv, unitary_inv_zero g] at h1
      exact h1
  | r + 1 => fun g => by
    let u₀ := g.invFun (basisE 0)
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have h1 := congrArg g.toFun h0
      rw [g.right_inv, unitary_map_zero] at h1
      have h2 := congrFun (congrArg Prod.fst h1) 0
      simp [basisE] at h2
    have hu₀_iso : hermForm u₀ u₀ = 0 := by
      rw [← g.map_herm, g.right_inv, hermForm_basisE_right]; rfl
    obtain ⟨c, hc_ne, hv₀_L, i, hi_unit⟩ := primitive_iso_unit_L0 u₀ hu₀_ne hu₀_iso
    let v₀ := c • u₀
    have hw₁_ex : ∃ w₁ : UnitaryGroup D (r + 1) K₀,
        IsLatticeStab 0 w₁ ∧ (w₁.toFun v₀).1 0 * D.ϖ⁻¹ ∉ D.O := by
      by_cases hxi : v₀.1 i * D.ϖ⁻¹ ∉ D.O
      · refine ⟨weylRep0 (fun _ => false) (Equiv.swap 0 i), weylRep0_stab _ _, ?_⟩
        dsimp [weylRep0]
        simp only [Equiv.swap_apply_left]
        simpa using hxi
      · refine ⟨weylRep0 (fun j => j == i) (Equiv.swap 0 i), weylRep0_stab _ _, ?_⟩
        dsimp [weylRep0]
        simp only [Equiv.swap_apply_left]
        simp only [beq_self_eq_true, ↓reduceIte]
        exact hi_unit.resolve_left hxi
    obtain ⟨w₁, hw₁_stab, hv₁_x0_nd⟩ := hw₁_ex
    let v₁ := w₁.toFun v₀
    have hv₁_L : stdLattice 0 v₁ := (hw₁_stab v₀).mp hv₀_L
    have hv₁_unit := unit_of_mem_O_not_div D (hv₁_L.1 0) hv₁_x0_nd
    let v₂ := (v₁.1 0)⁻¹ • v₁
    have hv₂_L : stdLattice 0 v₂ := stdLattice_smul hv₁_unit.2 hv₁_L
    have hv₂_x0 : v₂.1 0 = 1 := by
      dsimp [v₂]; exact inv_mul_cancel₀ hv₁_unit.1
    have hv₂_iso : hermForm v₂ v₂ = 0 := by
      dsimp [v₂, v₁, v₀]
      rw [hermForm_smul_left, hermForm_smul_right, w₁.map_herm,
        hermForm_smul_left, hermForm_smul_right, hu₀_iso]
      simp
    let eT := eichler v₂ hv₂_iso hv₂_x0
    have heT_stab : IsLatticeStab 0 eT := eichler_stab0 v₂ hv₂_iso hv₂_x0 hv₂_L
    let k₁ := (unitarySymm w₁).comp eT
    have hk₁_stab : IsLatticeStab 0 k₁ := isLatticeStab_comp (isLatticeStab_symm hw₁_stab) heT_stab
    let g₁ := g.comp k₁
    let a : E := (v₁.1 0)⁻¹ * c
    have ha_ne : a ≠ 0 := mul_ne_zero (inv_ne_zero hv₁_unit.1) hc_ne
    have hg₁_e0 : g₁.toFun (basisE 0) = a • basisE 0 := by
      dsimp [g₁, k₁, UnitaryGroup.comp, unitarySymm]
      rw [eichler_basisE0]
      dsimp [v₂, v₁, v₀, u₀]
      rw [unitary_inv_smul w₁, w₁.left_inv, g.map_smul, g.map_smul, g.right_inv, smul_smul]
    obtain ⟨p₂, k₂, hp₂, hk₂, hfac⟩ := isGood_zero r (restrictTail g₁ a ha_ne hg₁_e0)
    let p := g₁.comp (unitarySymm (liftTail k₂))
    let k := (liftTail k₂).comp (unitarySymm k₁)
    refine ⟨p, k, parabolic_from_tail g₁ a ha_ne hg₁_e0 p₂ k₂ hp₂ hfac,
      isLatticeStab_comp (liftTail_stab0 hk₂) (isLatticeStab_symm hk₁_stab), ?_⟩
    funext v
    dsimp [p, k, g₁, UnitaryGroup.comp, unitarySymm]
    rw [(liftTail k₂).left_inv, k₁.right_inv]

private lemma isGood_r {D : DVRQuadExt E} {K₀ : AnisoKernel D} :
    ∀ (r : ℕ), IsGoodLattice D r K₀ r
  | 0 => isGood_zero 0
  | r + 1 => fun g => by
    let u₀ := g.invFun (basisE 0)
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have h1 := congrArg g.toFun h0
      rw [g.right_inv, unitary_map_zero] at h1
      have h2 := congrFun (congrArg Prod.fst h1) 0
      simp [basisE] at h2
    have hu₀_iso : hermForm u₀ u₀ = 0 := by
      rw [← g.map_herm, g.right_inv, hermForm_basisE_right]; rfl
    obtain ⟨c, hc_ne, hv₀_L, i, hi_unit⟩ := primitive_iso_unit_LR u₀ hu₀_ne hu₀_iso
    let v₀ := c • u₀
    have hw₁_ex : ∃ w₁ : UnitaryGroup D (r + 1) K₀,
        IsLatticeStab (r + 1) w₁ ∧ (w₁.toFun v₀).1 0 * D.ϖ⁻¹ ∉ D.O := by
      by_cases hxi : v₀.1 i * D.ϖ⁻¹ ∉ D.O
      · refine ⟨weylRepR (fun _ => false) (Equiv.swap 0 i), weylRepR_stab _ _, ?_⟩
        dsimp [weylRepR]
        simp only [Equiv.swap_apply_left]
        simpa using hxi
      · refine ⟨weylRepR (fun j => j == i) (Equiv.swap 0 i), weylRepR_stab _ _, ?_⟩
        dsimp [weylRepR]
        simp only [Equiv.swap_apply_left]
        simp only [beq_self_eq_true, ↓reduceIte]
        intro hmem
        have h1 : D.ε * (D.ϖ⁻¹ * D.ε⁻¹ * v₀.2.1 i * D.ϖ⁻¹) ∈ D.O := D.O.mul_mem D.ε_mem hmem
        have heq : D.ε * (D.ϖ⁻¹ * D.ε⁻¹ * v₀.2.1 i * D.ϖ⁻¹) =
            v₀.2.1 i * D.ϖ⁻¹ * D.ϖ⁻¹ := by
          calc D.ε * (D.ϖ⁻¹ * D.ε⁻¹ * v₀.2.1 i * D.ϖ⁻¹)
              = (D.ε * D.ε⁻¹) * (v₀.2.1 i * D.ϖ⁻¹ * D.ϖ⁻¹) := by ring
            _ = 1 * (v₀.2.1 i * D.ϖ⁻¹ * D.ϖ⁻¹) := by rw [mul_inv_cancel₀ (ε_ne_zero D)]
            _ = v₀.2.1 i * D.ϖ⁻¹ * D.ϖ⁻¹ := one_mul _
        rw [heq] at h1
        exact hi_unit.resolve_left hxi h1
    obtain ⟨w₁, hw₁_stab, hv₁_x0_nd⟩ := hw₁_ex
    let v₁ := w₁.toFun v₀
    have hv₁_L : stdLattice (r + 1) v₁ := (hw₁_stab v₀).mp hv₀_L
    have hv₁_unit := unit_of_mem_O_not_div D (hv₁_L.1 0) hv₁_x0_nd
    let v₂ := (v₁.1 0)⁻¹ • v₁
    have hv₂_L : stdLattice (r + 1) v₂ := stdLattice_smul hv₁_unit.2 hv₁_L
    have hv₂_x0 : v₂.1 0 = 1 := by
      dsimp [v₂]; exact inv_mul_cancel₀ hv₁_unit.1
    have hv₂_iso : hermForm v₂ v₂ = 0 := by
      dsimp [v₂, v₁, v₀]
      rw [hermForm_smul_left, hermForm_smul_right, w₁.map_herm,
        hermForm_smul_left, hermForm_smul_right, hu₀_iso]
      simp
    let eT := eichler v₂ hv₂_iso hv₂_x0
    have heT_stab : IsLatticeStab (r + 1) eT := eichler_stabR v₂ hv₂_iso hv₂_x0 hv₂_L
    let k₁ := (unitarySymm w₁).comp eT
    have hk₁_stab : IsLatticeStab (r + 1) k₁ :=
      isLatticeStab_comp (isLatticeStab_symm hw₁_stab) heT_stab
    let g₁ := g.comp k₁
    let a : E := (v₁.1 0)⁻¹ * c
    have ha_ne : a ≠ 0 := mul_ne_zero (inv_ne_zero hv₁_unit.1) hc_ne
    have hg₁_e0 : g₁.toFun (basisE 0) = a • basisE 0 := by
      dsimp [g₁, k₁, UnitaryGroup.comp, unitarySymm]
      rw [eichler_basisE0]
      dsimp [v₂, v₁, v₀, u₀]
      rw [unitary_inv_smul w₁, w₁.left_inv, g.map_smul, g.map_smul, g.right_inv, smul_smul]
    obtain ⟨p₂, k₂, hp₂, hk₂, hfac⟩ := isGood_r r (restrictTail g₁ a ha_ne hg₁_e0)
    let p := g₁.comp (unitarySymm (liftTail k₂))
    let k := (liftTail k₂).comp (unitarySymm k₁)
    refine ⟨p, k, parabolic_from_tail g₁ a ha_ne hg₁_e0 p₂ k₂ hp₂ hfac,
      isLatticeStab_comp (liftTail_stabR hk₂) (isLatticeStab_symm hk₁_stab), ?_⟩
    funext v
    dsimp [p, k, g₁, UnitaryGroup.comp, unitarySymm]
    rw [(liftTail k₂).left_inv, k₁.right_inv]

private lemma part3_good {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D} {s : ℕ}
    (hs : s ≤ r) : IsGoodLattice D r K₀ s ↔ s = 0 ∨ s = r := by
  constructor
  · intro hgood
    by_contra hne
    push Not at hne
    have hs0 : 0 < s := Nat.pos_of_ne_zero hne.1
    have hsr : s < r := lt_of_le_of_ne hs hne.2
    let i0 : Fin r := ⟨0, by omega⟩
    let ir : Fin r := ⟨r - 1, by omega⟩
    let g : UnitaryGroup D r K₀ := weylRep0 (fun _ => false) (Equiv.swap i0 ir)
    obtain ⟨p, k, hp, hk, hfac⟩ := hgood g
    have hge_ir : g.toFun (basisE ir) = basisE i0 := by
      ext j
      · dsimp [g, weylRep0, basisE]
        by_cases hj : j = i0
        · subst hj; simp
        · have hne_sw : Equiv.swap i0 ir j ≠ ir := by
            intro h
            have h1 := congrArg (Equiv.swap i0 ir) h
            simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
            exact hj h1
          simp [hj, hne_sw]
      · rfl
      · rfl
    have hke_ir : k.toFun (basisE ir) = p.invFun (basisE i0) := by
      have h1 := congrFun hfac (basisE ir)
      dsimp [UnitaryGroup.comp] at h1
      rw [hge_ir] at h1
      have h2 := congrArg p.invFun h1
      rw [p.left_inv] at h2
      exact h2.symm
    have hflag0 : stdIsoFlag 1 (basisE i0 : HSpace D r K₀) := by
      refine ⟨fun j hj => ?_, rfl, rfl⟩
      have hne : j ≠ i0 := fun h => by subst h; simp [i0] at hj
      simp [basisE, hne]
    have hflag_p : stdIsoFlag 1 (p.invFun (basisE i0)) := by
      have h := (hp 1 (by omega) (p.invFun (basisE i0))).mpr
      rw [p.right_inv] at h
      exact h hflag0
    let c : E := (p.invFun (basisE i0)).1 i0
    have hpeq : p.invFun (basisE i0) = c • basisE i0 := by
      rcases hflag_p with ⟨h1, h2, h3⟩
      ext j
      · by_cases hj : j = i0
        · subst hj; simp [c, basisE]
        · have hj1 : 1 ≤ j.val := by
            by_contra hlt
            have hj0 : j.val = 0 := by omega
            exact hj (Fin.ext hj0)
          have h0 : (p.invFun (basisE i0)).1 j = 0 := h1 j hj1
          rw [h0]; simp [basisE, hj]
      · have h0 : (p.invFun (basisE i0)).2.1 j = 0 := congrFun h2 j
        rw [h0]; simp [basisE]
      · have h0 : (p.invFun (basisE i0)).2.2 j = 0 := congrFun h3 j
        rw [h0]; simp [basisE]
    rw [hpeq] at hke_ir
    exact no_stab_maps_last_to_first hs0 hsr k hk c hke_ir
  · rintro (rfl | rfl)
    · exact isGood_zero _
    · exact isGood_r _

end Helpers

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_424809.main := by
  open OMA in
  intro E _ D r K₀ s hs
  refine ⟨⟨part1_subset, part1_dual_chain⟩, part2_special hs, part3_good hs, ?_⟩
  exact (part2_special hs).trans (part3_good hs).symm
