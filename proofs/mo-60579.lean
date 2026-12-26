import OMAStatements.S_mo_60579
import Mathlib

namespace OMA_Helpers
open Finset OMA.S_mo_60579

lemma fiber_sum {E E' M : Type} [AddCommMonoid E] [HasAntidiagonal E] [AddCommMonoid E']
    [HasAntidiagonal E'] [AddCommMonoid M] (π : E →+ E')
    (hfin : ∀ β' : E', {β : E | π β = β'}.Finite) (β' : E') (f : E → E → M) :
    ∑ x ∈ antidiagonal β', ∑ u ∈ (hfin x.1).toFinset, ∑ v ∈ (hfin x.2).toFinset, f u v
      = ∑ β ∈ (hfin β').toFinset, ∑ y ∈ antidiagonal β, f y.1 y.2 := by
  simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2.1 + p.2.2, p.2⟩)
    (fun p _ => ⟨(π p.2.1, π p.2.2), p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨x1, x2⟩, ⟨u, v⟩⟩ h
    simp at h ⊢
    rw [h.2.1, h.2.2, h.1]
  · rintro ⟨β, ⟨u, v⟩⟩ h
    simp at h ⊢
    rw [← map_add, h.2, h.1]
  · rintro ⟨⟨x1, x2⟩, ⟨u, v⟩⟩ h
    simp at h ⊢
    simp [h.2.1, h.2.2]
  · rintro ⟨β, ⟨u, v⟩⟩ h
    simp at h ⊢
    exact h.2
  · rintro ⟨⟨x1, x2⟩, ⟨u, v⟩⟩ h
    rfl

lemma qs_ext {K H E : Type} [Field K] [AddCommGroup H] [Module K H] [AddCommMonoid E]
    [HasAntidiagonal E] (A B : QuantumSystem K H E) (h1 : A.pairing = B.pairing)
    (h2 : A.inv = B.inv) (h3 : A.prod = B.prod) (h4 : A.one = B.one) : A = B := by
  cases A; cases B; simp_all

section
variable {K H E E' G : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    [AddCommMonoid E] [HasAntidiagonal E] [AddCommMonoid E'] [HasAntidiagonal E'] [Group G] [Fintype G]
    [DistribMulAction G E] (ρ : Representation K G H) (D : QuantumSystem K H E) (π : E →+ E')
    (hfin : ∀ β' : E', {β : E | π β = β'}.Finite)

include D in
lemma nondeg (hp : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b) (a : ρ.invariants)
    (h : ∀ b : ρ.invariants, D.pairing a b = 0) : a = 0 := by
  apply Subtype.ext
  refine D.pairing_nondeg _ fun b => ?_
  have hb : (∑ g : G, ρ g b) ∈ ρ.invariants := by
    intro g
    rw [map_sum]
    simp_rw [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have h1 := h ⟨_, hb⟩
  have h2 : ∀ g : G, D.pairing (a : H) (ρ g b) = D.pairing (a : H) b := by
    intro g
    have := hp g a b
    rwa [a.2 g] at this
  simp only [map_sum, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma prod_equiv (hp : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (hi : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c)
    (g : G) (β : E) (a b : H) : ρ g (D.prod β a b) = D.prod (g • β) (ρ g a) (ρ g b) := by
  rw [← sub_eq_zero]
  refine D.pairing_nondeg _ fun c => ?_
  have hc : c = ρ g (ρ g⁻¹ c) := by simp
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, D.pairing_prod, hc, hp, hi, D.pairing_prod]

lemma sum_mem (hp : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (hi : ∀ g β a b c, D.inv (g • β) (ρ g a) (ρ g b) (ρ g c) = D.inv β a b c)
    (hπ : ∀ (g : G) (β : E), π (g • β) = π β) (β' : E') (a b : ρ.invariants) :
    ∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H) ∈ ρ.invariants := by
  intro g
  rw [map_sum]
  simp_rw [prod_equiv ρ D hp hi, a.2 g, b.2 g]
  refine Finset.sum_bij' (fun β _ => g • β) (fun β _ => g⁻¹ • β) ?_ ?_ ?_ ?_ ?_ <;>
    simp [hπ]

lemma fiber_zero (h0 : ∀ β, π β = 0 → β = 0) : (hfin 0).toFinset = {0} := by
  ext β
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_singleton]
  exact ⟨h0 β, fun h => by rw [h, map_zero]⟩

noncomputable def P (hm : ∀ (β' : E') (a b : ρ.invariants),
    ∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H) ∈ ρ.invariants) (β' : E') :
    ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] ρ.invariants :=
  LinearMap.mk₂ K (fun a b => ⟨_, hm β' a b⟩)
    (fun a b c => Subtype.ext (by simp [Finset.sum_add_distrib]))
    (fun r a b => Subtype.ext (by simp [Finset.smul_sum]))
    (fun a b c => Subtype.ext (by simp [Finset.sum_add_distrib]))
    (fun r a b => Subtype.ext (by simp [Finset.smul_sum]))

lemma P_coe (hm : ∀ (β' : E') (a b : ρ.invariants),
    ∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H) ∈ ρ.invariants) (β' : E')
    (a b : ρ.invariants) : (P ρ D π hfin hm β' a b : H) =
      ∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H) := rfl

noncomputable def Q : ρ.invariants →ₗ[K] ρ.invariants →ₗ[K] K :=
  (Fintype.card G : K)⁻¹ • D.pairing.domRestrict₁₂ ρ.invariants ρ.invariants

lemma Q_app (a b : ρ.invariants) :
    Q ρ D a b = (Fintype.card G : K)⁻¹ * D.pairing (a : H) (b : H) := rfl

lemma QP (hm : ∀ (β' : E') (a b : ρ.invariants),
    ∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H) ∈ ρ.invariants) (β' : E')
    (a b c : ρ.invariants) : Q ρ D (P ρ D π hfin hm β' a b) c =
      (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β (a : H) (b : H) (c : H) := by
  rw [Q_app, P_coe, map_sum, LinearMap.sum_apply]
  simp_rw [D.pairing_prod]

noncomputable def sys (hm : ∀ (β' : E') (a b : ρ.invariants),
    ∑ β ∈ (hfin β').toFinset, D.prod β (a : H) (b : H) ∈ ρ.invariants)
    (h1 : ∀ g, ρ g D.one = D.one)
    (hp : ∀ g a b, D.pairing (ρ g a) (ρ g b) = D.pairing a b)
    (h0 : ∀ β, π β = 0 → β = 0) : QuantumSystem K ρ.invariants E' where
  pairing := Q ρ D
  inv β' := (P ρ D π hfin hm β').compr₂ (Q ρ D)
  prod := P ρ D π hfin hm
  one := ⟨D.one, h1⟩
  pairing_symm a b := by rw [Q_app, Q_app, D.pairing_symm]
  pairing_nondeg a h := nondeg ρ D hp a fun b =>
    (mul_eq_zero.mp (h b)).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  inv_swap_left β a b c := by
    simp only [LinearMap.compr₂_apply, QP]
    simp_rw [D.inv_swap_left _ (a : H) b c]
  inv_swap_right β a b c := by
    simp only [LinearMap.compr₂_apply, QP]
    simp_rw [D.inv_swap_right _ (a : H) b c]
  pairing_prod β a b c := rfl
  one_prod a := Subtype.ext (by
    rw [P_coe, fiber_zero π hfin h0, Finset.sum_singleton, D.one_prod])
  one_prod_pos β a hβ := Subtype.ext (by
    rw [P_coe]
    refine Finset.sum_eq_zero fun x hx => D.one_prod_pos x _ ?_
    rintro rfl
    simp at hx
    exact hβ hx.symm)
  assoc β a b c := Subtype.ext (by
    simp only [AddSubmonoidClass.coe_finset_sum, P_coe, map_sum, LinearMap.sum_apply]
    rw [fiber_sum π hfin β (fun u v => D.prod u (a : H) (D.prod v (b : H) (c : H))),
      ← Finset.sum_congr rfl (fun β _ => D.assoc β (a : H) b c),
      ← fiber_sum π hfin β (fun u v => D.prod v (D.prod u (a : H) (b : H)) (c : H))]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm)

end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_60579.main := by
  intro K H E E' G _ _ _ _ _ _ _ _ _ _ _ ρ D π hfin h1 hp hi hπ h0
  have hm := sum_mem ρ D π hfin hp hi hπ
  have key : ∀ D' : OMA.S_mo_60579.QuantumSystem K ρ.invariants E',
      (∀ a b : ρ.invariants, D'.pairing a b = (Fintype.card G : K)⁻¹ * D.pairing a b) →
      (∀ (β' : E') (a b c : ρ.invariants),
        D'.inv β' a b c = (Fintype.card G : K)⁻¹ * ∑ β ∈ (hfin β').toFinset, D.inv β a b c) →
      ∀ (β' : E') (a b : ρ.invariants), D'.prod β' a b = P ρ D π hfin hm β' a b := by
    intro D' h2 h3 β' a b
    rw [← sub_eq_zero]
    refine D'.pairing_nondeg _ fun c => ?_
    rw [map_sub, LinearMap.sub_apply, D'.pairing_prod, h3, h2, ← Q_app, QP, sub_self]
  refine ⟨⟨sys ρ D π hfin hm h1 hp h0, ⟨rfl, fun a b => rfl, fun β' a b c => ?_⟩, ?_⟩, ?_⟩
  · exact QP ρ D π hfin hm β' a b c
  · rintro D' ⟨e1, e2, e3⟩
    refine qs_ext _ _ ?_ ?_ ?_ (Subtype.ext e1)
    · ext a b
      exact e2 a b
    · funext β'
      refine LinearMap.ext fun a => LinearMap.ext fun b => LinearMap.ext fun c => ?_
      rw [e3]
      exact (QP ρ D π hfin hm β' a b c).symm
    · funext β'
      refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
      exact key D' e2 e3 β' a b
  · intro D' e2 e3
    refine ⟨fun β' a b => by rw [key D' e2 e3, P_coe], fun a b => ?_⟩
    rw [key D' e2 e3, P_coe, fiber_zero π hfin h0, Finset.sum_singleton]
