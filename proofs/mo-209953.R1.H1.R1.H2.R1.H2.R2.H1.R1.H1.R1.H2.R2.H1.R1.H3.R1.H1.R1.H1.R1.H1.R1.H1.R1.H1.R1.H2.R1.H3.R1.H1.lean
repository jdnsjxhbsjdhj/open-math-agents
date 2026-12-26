import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Theorem 3.4 of Bender and Glauberman: a complement of prime order without nonzero fixed vectors.

The proof is a port of the needed part of the Lean library odd-order by yawara (Apache License 2.0).

Credit: @bigdegenenergy
-/

namespace OddOrder
end OddOrder
namespace OddOrder.BG.Ch1.OperatorQuotientAction
end OddOrder.BG.Ch1.OperatorQuotientAction
namespace OddOrder.BG.Ch1.S01
end OddOrder.BG.Ch1.S01
namespace OddOrder.BG.Ch1.S02
end OddOrder.BG.Ch1.S02
namespace OddOrder.BG.Ch1.S03b
end OddOrder.BG.Ch1.S03b
namespace OddOrder.BG.Ch1.S03d
end OddOrder.BG.Ch1.S03d
namespace OddOrder.BG.Ch1.S04
end OddOrder.BG.Ch1.S04
namespace OddOrder.BG.Ch1_Preliminary
end OddOrder.BG.Ch1_Preliminary
namespace OddOrder.GroupTheory
end OddOrder.GroupTheory
namespace OddOrder.Isaacs.Ch01
end OddOrder.Isaacs.Ch01
namespace OddOrder.Isaacs.Ch03
end OddOrder.Isaacs.Ch03
namespace OddOrder.Isaacs.Ch03.IsAInvariant
end OddOrder.Isaacs.Ch03.IsAInvariant
namespace OddOrder.Isaacs.Ch04
end OddOrder.Isaacs.Ch04
namespace OddOrder.Isaacs.Ch06
end OddOrder.Isaacs.Ch06
namespace OddOrder.RepresentationTheory
end OddOrder.RepresentationTheory
namespace OddOrder.RepresentationTheory.EigenspaceUnderCyclicAction
end OddOrder.RepresentationTheory.EigenspaceUnderCyclicAction
section
namespace Subgroup
variable {G : Type*} [Group G]
open scoped Pointwise
theorem card_HK_mul_card_inf_eq_card_mul_card (H K : Subgroup G) :
    Nat.card (↑H * ↑K : Set G) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  classical
  rw [card_mul_eq_card_subgroup_mul_card_quotient K (↑H : Set G)]
  set img := (↑H : Set G).image (QuotientGroup.mk : G → G ⧸ K) with himg
  let f : H → ↥img := fun h => ⟨QuotientGroup.mk h.val, h.val, h.property, rfl⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have hsetoid_rel :
      ∀ h₁ h₂ : H,
        (QuotientGroup.leftRel (K.subgroupOf H)) h₁ h₂ ↔ (Setoid.ker f) h₁ h₂ := by
    intro h₁ h₂
    rw [QuotientGroup.leftRel_apply, mem_subgroupOf, Setoid.ker_def]
    constructor
    · intro hrel
      apply Subtype.ext
      change QuotientGroup.mk h₁.val = QuotientGroup.mk h₂.val
      rw [QuotientGroup.eq]
      exact hrel
    · intro hrel
      have : QuotientGroup.mk h₁.val = (QuotientGroup.mk h₂.val : G ⧸ K) :=
        congrArg Subtype.val hrel
      rwa [QuotientGroup.eq] at this
  have hquot_img_card : Nat.card (H ⧸ K.subgroupOf H) = Nat.card ↥img :=
    (Nat.card_congr (Quotient.congrRight hsetoid_rel)).trans
      (Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf_surj))
  have hH_split : Nat.card H = Nat.card (H ⧸ K.subgroupOf H) * Nat.card ↥(K.subgroupOf H) :=
    (K.subgroupOf H).card_eq_card_quotient_mul_card_subgroup
  have hKHinf : K.subgroupOf H = (H ⊓ K).subgroupOf H := by
    ext x
    simp only [mem_subgroupOf, mem_inf, and_iff_right x.property]
  have hker_card : Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [hKHinf]
    exact Nat.card_congr (subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).toEquiv
  rw [hquot_img_card, hker_card] at hH_split
  rw [mul_assoc, ← hH_split, Nat.mul_comm]
def fixedPointsOfMulAut {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    Subgroup G where
  carrier := {g | ∀ a : A, (φ a) g = g}
  one_mem' := fun a => map_one (φ a)
  mul_mem' := fun {x y} hx hy a => by rw [map_mul, hx, hy]
  inv_mem' := fun {x} hx a => by rw [map_inv, hx]
@[simp]
theorem mem_fixedPointsOfMulAut {A G : Type*} [Group A] [Group G]
    {φ : A →* MulAut G} {g : G} :
    g ∈ fixedPointsOfMulAut φ ↔ ∀ a : A, (φ a) g = g := Iff.rfl
theorem card_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} (hK : K ≠ ⊥) :
    Nat.card (G ⧸ K) < Nat.card G := by
  have h_eq : Nat.card (G ⧸ K) * Nat.card K = Nat.card G :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup K).symm
  have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK
  have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
  calc
    Nat.card (G ⧸ K) = Nat.card (G ⧸ K) * 1 := (mul_one _).symm
    _ < Nat.card (G ⧸ K) * Nat.card K :=
      (Nat.mul_lt_mul_left hQ_pos).mpr hK_gt
    _ = Nat.card G := h_eq
theorem inf_sup_eq_sup_inf_of_normal_of_le
    {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) :
    M ⊓ (E ⊔ A) = E ⊔ (M ⊓ A) := by
  apply le_antisymm
  · intro x hx
    have hxM : x ∈ M := hx.1
    have hxEA : x ∈ E ⊔ A := hx.2
    obtain ⟨e, he, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hxEA
    have ha_in_M : a ∈ M := by
      have : e⁻¹ * (e * a) ∈ M := M.mul_mem (M.inv_mem (hEM he)) hxM
      simpa [mul_assoc] using this
    exact Subgroup.mul_mem_sup he ⟨ha_in_M, ha⟩
  · refine sup_le ?_ ?_
    · intro x hx
      exact ⟨hEM hx, Subgroup.mem_sup_left hx⟩
    · intro x ⟨hxM, hxA⟩
      exact ⟨hxM, Subgroup.mem_sup_right hxA⟩
theorem eq_sup_inf_of_le_sup_of_normal_of_le
    {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) (hMle : M ≤ E ⊔ A) :
    M = E ⊔ (M ⊓ A) := by
  rw [← inf_sup_eq_sup_inf_of_normal_of_le hEM]
  exact (inf_eq_left.mpr hMle).symm
end Subgroup
end
section
open scoped IsMulCommutative
namespace OddOrder.GroupTheory
def IsElementaryAbelian (p : ℕ) (G : Type*) [Group G] : Prop :=
  (∀ x y : G, x * y = y * x) ∧ (∀ x : G, x ^ p = 1)
namespace IsElementaryAbelian
variable {p : ℕ} {G : Type*} [Group G]
theorem comm (h : IsElementaryAbelian p G) (x y : G) : x * y = y * x := h.1 x y
theorem pow_eq_one (h : IsElementaryAbelian p G) (x : G) : x ^ p = 1 := h.2 x
end IsElementaryAbelian
end OddOrder.GroupTheory
namespace Subgroup
variable {G : Type*} [Group G]
def IsElementaryAbelian (H : Subgroup G) (p : ℕ) : Prop :=
  OddOrder.GroupTheory.IsElementaryAbelian p ↥H
end Subgroup
end
section
open scoped Pointwise
open scoped IsMulCommutative
namespace Subgroup
variable {G : Type*} [Group G]
theorem IsComplement'.map_mk' {N K : Subgroup G} [Finite G] [N.Normal]
    (hK : IsComplement' N K) (h_cop : Nat.Coprime (Nat.card N) (Nat.card K))
    (L : Subgroup G) [L.Normal] :
    IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  ·
    refine disjoint_of_coprime_natCard ?_
    refine h_cop.coprime_dvd_left ?_ |>.coprime_dvd_right ?_
    · exact Subgroup.card_map_dvd _ _
    · exact Subgroup.card_map_dvd _ _
  ·
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg_top : g ∈ (N ⊔ K : Subgroup G) := by rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at hg_top
    obtain ⟨n, hn, k, hk, hnk⟩ := hg_top
    refine ⟨QuotientGroup.mk n, ?_, QuotientGroup.mk k, ?_, ?_⟩
    · exact mem_map.mpr ⟨n, hn, rfl⟩
    · exact mem_map.mpr ⟨k, hk, rfl⟩
    · change (QuotientGroup.mk n : G ⧸ L) * QuotientGroup.mk k = QuotientGroup.mk g
      rw [← QuotientGroup.mk_mul, hnk]
theorem IsComplement'.subgroupOf_of_le {N K U : Subgroup G} [N.Normal]
    (hK : IsComplement' N K) (hKU : K ≤ U) :
    IsComplement' (N.subgroupOf U) (K.subgroupOf U) := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  ·
    rw [disjoint_iff]
    ext ⟨u, hu⟩
    simp only [mem_inf, mem_subgroupOf, mem_bot, Subtype.ext_iff, OneMemClass.coe_one]
    refine ⟨fun ⟨hN, hKmem⟩ => ?_, fun h => by simp [h]⟩
    have : u ∈ (N ⊓ K : Subgroup G) := ⟨hN, hKmem⟩
    rwa [hK.disjoint.eq_bot, mem_bot] at this
  ·
    rw [Set.eq_univ_iff_forall]
    rintro ⟨u, hu⟩
    have hu_top : (u : G) ∈ (N ⊔ K : Subgroup G) := by rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at hu_top
    obtain ⟨n, hn, k, hk, hnk⟩ := hu_top
    have hkU : k ∈ U := hKU hk
    have hnU : n ∈ U := by
      have heq : n = u * k⁻¹ := by rw [← hnk]; group
      rw [heq]
      exact U.mul_mem hu (U.inv_mem hkU)
    refine ⟨⟨n, hnU⟩, mem_subgroupOf.mpr hn, ⟨k, hkU⟩, mem_subgroupOf.mpr hk, ?_⟩
    ext; simpa using hnk
universe u
namespace SchurZassenhausConj
private def IH (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ (G' : Type u) [Group G'] [Finite G'],
    Nat.card G' < Nat.card G → ∀ {N' : Subgroup G'} [N'.Normal],
      Nat.Coprime (Nat.card N') N'.index →
      (Group.IsSolvable N' ∨ Group.IsSolvable (G' ⧸ N')) →
      ∀ {K K' : Subgroup G'}, IsComplement' N' K → IsComplement' N' K' →
      ∃ n : G', n ∈ N' ∧ K.map (MulAut.conj n).toMonoidHom = K'
variable {G : Type u} [Group G]
private def subgroupOfInclToN (N U : Subgroup G) : ↥(N.subgroupOf U) →* ↥N where
  toFun x := ⟨x.val.val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem subgroupOfInclToN_injective (N U : Subgroup G) :
    Function.Injective (subgroupOfInclToN N U) := by
  intro x y h
  have h1 : ((x : U) : G) = ((y : U) : G) := by
    have h2 := congrArg (fun z : ↥N => (z : G)) h
    exact h2
  exact Subtype.ext (Subtype.ext h1)
instance subgroupOf_isSolvable_of_isSolvable (N U : Subgroup G) [Group.IsSolvable N] :
    Group.IsSolvable (N.subgroupOf U) :=
  Group.isSolvable_of_isSolvable_injective (subgroupOfInclToN_injective N U)
instance quotient_subgroupOf_isSolvable_of_quotient {U N : Subgroup G} [N.Normal]
    [Group.IsSolvable (G ⧸ N)] : Group.IsSolvable (U ⧸ N.subgroupOf U) := by
  let φ : ((U ⊔ N : Subgroup G) ⧸ N.subgroupOf (U ⊔ N)) →* G ⧸ N :=
    QuotientGroup.lift (N.subgroupOf (U ⊔ N))
      ((QuotientGroup.mk' N).comp (U ⊔ N).subtype)
      (fun x hx => by
        change (QuotientGroup.mk x.val : G ⧸ N) = 1
        exact (QuotientGroup.eq_one_iff _).mpr hx)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x⟩ hx
    replace hx : (QuotientGroup.mk x.val : G ⧸ N) = 1 := MonoidHom.mem_ker.mp hx
    rw [QuotientGroup.eq_one_iff] at hx
    refine Subgroup.mem_bot.mpr ?_
    exact (QuotientGroup.eq_one_iff _).mpr hx
  have hUN : Group.IsSolvable ((U ⊔ N : Subgroup G) ⧸ N.subgroupOf (U ⊔ N)) :=
    Group.isSolvable_of_isSolvable_injective hφ_inj
  let e := QuotientGroup.quotientInfEquivProdNormalQuotient U N
  exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
variable [Finite G]
variable {N : Subgroup G} [N.Normal]
omit [Finite G] in
private theorem subgroupOf_map_subtype_eq {U K : Subgroup G} (hKU : K ≤ U) :
    (K.subgroupOf U).map U.subtype = K := by
  rw [subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype, inf_of_le_right hKU]
omit [Finite G] in
private theorem subtype_comp_conj_eq {U : Subgroup G} (n' : ↥U) :
    U.subtype.comp ((MulAut.conj n').toMonoidHom) =
      ((MulAut.conj (n'.val : G)).toMonoidHom).comp U.subtype := by
  ext ⟨x, hx⟩
  rfl
omit [Finite G] in
private theorem map_subtype_conj_subgroupOf {U : Subgroup G} (n' : ↥U) (K : Subgroup G)
    (hKU : K ≤ U) :
    ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
      K.map (MulAut.conj (n'.val : G)).toMonoidHom := by
  rw [Subgroup.map_map, subtype_comp_conj_eq, ← Subgroup.map_map, subgroupOf_map_subtype_eq hKU]
private theorem step_restriction
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
    {U : Subgroup G} (hKU : K ≤ U) (hK'U : K' ≤ U) (hU_lt : U ≠ ⊤) :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  have hcard_lt : Nat.card ↥U < Nat.card G := by
    have h_idx : 1 < U.index := Subgroup.one_lt_index_of_ne_top hU_lt
    calc Nat.card ↥U = Nat.card ↥U * 1 := (mul_one _).symm
      _ < Nat.card ↥U * U.index := (Nat.mul_lt_mul_left Nat.card_pos).mpr h_idx
      _ = Nat.card G := Subgroup.card_mul_index U
  have h_card_dvd : Nat.card (N.subgroupOf U) ∣ Nat.card N :=
    Subgroup.card_comap_dvd_of_injective N U.subtype U.subtype_injective
  have h_index_dvd : (N.subgroupOf U).index ∣ N.index :=
    Subgroup.relIndex_dvd_index_of_normal N U
  have h_cop : Nat.Coprime (Nat.card (N.subgroupOf U)) (N.subgroupOf U).index :=
    (h1.coprime_dvd_left h_card_dvd).coprime_dvd_right h_index_dvd
  have h_solv : Group.IsSolvable (N.subgroupOf U) ∨ Group.IsSolvable (↥U ⧸ N.subgroupOf U) := by
    rcases hSolv with h | h
    · left; have := h; infer_instance
    · right; have := h; infer_instance
  have hK_U : IsComplement' (N.subgroupOf U) (K.subgroupOf U) := hK.subgroupOf_of_le hKU
  have hK'_U : IsComplement' (N.subgroupOf U) (K'.subgroupOf U) := hK'.subgroupOf_of_le hK'U
  obtain ⟨n', hn'_mem, hconj⟩ := ih ↥U hcard_lt h_cop h_solv hK_U hK'_U
  refine ⟨n'.val, hn'_mem, ?_⟩
  have hpush : ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
               (K'.subgroupOf U).map U.subtype := by rw [hconj]
  rw [map_subtype_conj_subgroupOf n' K hKU, subgroupOf_map_subtype_eq hK'U] at hpush
  exact hpush
omit [Finite G] in
private theorem mk'_comp_conj_eq {L : Subgroup G} [L.Normal] (g : G) :
    (QuotientGroup.mk' L).comp (MulAut.conj g).toMonoidHom =
      ((MulAut.conj (QuotientGroup.mk g : G ⧸ L)).toMonoidHom).comp (QuotientGroup.mk' L) := by
  ext x
  change (QuotientGroup.mk (g * x * g⁻¹) : G ⧸ L) =
       (QuotientGroup.mk g) * (QuotientGroup.mk x) * (QuotientGroup.mk g)⁻¹
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
private theorem step_factor
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
    {L : Subgroup G} [L.Normal] (hL_ne_bot : L ≠ ⊥) :
    ∃ g : G, g ∈ N ∧ (K.map (MulAut.conj g).toMonoidHom) ⊔ L = K' ⊔ L := by
  have hcard_lt := Subgroup.card_quotient_lt_of_ne_bot hL_ne_bot
  have h_NK_cop : Nat.Coprime (Nat.card N) (Nat.card K) := by
    rw [show Nat.card K = N.index from hK.symm.index_eq_card.symm]
    exact h1
  have h_NK'_cop : Nat.Coprime (Nat.card N) (Nat.card K') := by
    rw [show Nat.card K' = N.index from hK'.symm.index_eq_card.symm]
    exact h1
  have hK_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) :=
    hK.map_mk' h_NK_cop L
  have hK'_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K'.map (QuotientGroup.mk' L)) :=
    hK'.map_mk' h_NK'_cop L
  have h_cop_q : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' L)))
                  (N.map (QuotientGroup.mk' L)).index :=
    (h1.coprime_dvd_left (Subgroup.card_map_dvd _ _)).coprime_dvd_right
      (N.index_map_dvd (QuotientGroup.mk'_surjective L))
  have h_solv_q : Group.IsSolvable (N.map (QuotientGroup.mk' L)) ∨
                   Group.IsSolvable ((G ⧸ L) ⧸ (N.map (QuotientGroup.mk' L))) := by
    rcases hSolv with h | h
    · left
      have : Group.IsSolvable N := h
      let f : N →* ↥(N.map (QuotientGroup.mk' L)) :=
        ((QuotientGroup.mk' L).comp N.subtype).codRestrict _ (fun x =>
          Subgroup.mem_map.mpr ⟨x.val, x.property, rfl⟩)
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        obtain ⟨n, hn, hny⟩ := Subgroup.mem_map.mp hy
        exact ⟨⟨n, hn⟩, by ext; exact hny⟩
      exact Group.isSolvable_of_surjective hf_surj
    · right
      have : Group.IsSolvable (G ⧸ N) := h
      let φ : G ⧸ N →* (G ⧸ L) ⧸ (N.map (QuotientGroup.mk' L)) :=
        QuotientGroup.lift N
          ((QuotientGroup.mk' (N.map (QuotientGroup.mk' L))).comp (QuotientGroup.mk' L))
          (fun n hn => by
            change (QuotientGroup.mk (QuotientGroup.mk n : G ⧸ L) :
                  (G ⧸ L) ⧸ (N.map (QuotientGroup.mk' L))) = 1
            rw [QuotientGroup.eq_one_iff]
            exact Subgroup.mem_map.mpr ⟨n, hn, rfl⟩)
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨⟨g⟩⟩
        exact ⟨QuotientGroup.mk g, rfl⟩
      exact Group.isSolvable_of_surjective hφ_surj
  obtain ⟨x, hx_mem, hx_conj⟩ := ih (G ⧸ L) hcard_lt h_cop_q h_solv_q hK_q hK'_q
  obtain ⟨g, hg_N, hg_eq⟩ := Subgroup.mem_map.mp hx_mem
  refine ⟨g, hg_N, ?_⟩
  have key : (K.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' L) =
             K'.map (QuotientGroup.mk' L) := by
    rw [Subgroup.map_map, mk'_comp_conj_eq, ← Subgroup.map_map]
    rw [show (QuotientGroup.mk g : G ⧸ L) = x from hg_eq]
    exact hx_conj
  have heq := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' L)).mp key
  rwa [QuotientGroup.ker_mk'] at heq
omit [Finite G] in
private theorem minimal_normal_isCommutative_of_solvable
    {N L : Subgroup G} [N.Normal] [L.Normal] (hL_le : L ≤ N) (hL_ne : L ≠ ⊥)
    (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L)
    (hN_solv : Group.IsSolvable N) : IsMulCommutative L := by
  have hN_solv' : Group.IsSolvable N := hN_solv
  have h_LL_le : ⁅L, L⁆ ≤ L := Subgroup.commutator_le_self L
  have h_LL_normal : (⁅L, L⁆ : Subgroup G).Normal := Subgroup.commutator_normal L L
  by_cases h : (⁅L, L⁆ : Subgroup G) = ⊥
  ·
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha_cent : (a : G) ∈ Subgroup.centralizer L := h a.property
    rw [Subgroup.mem_centralizer_iff] at ha_cent
    apply Subtype.ext
    exact (ha_cent b.val b.property).symm
  ·
    exfalso
    have h_eq : (⁅L, L⁆ : Subgroup G) = L := hL_min _ h_LL_normal h_LL_le h
    have hL_solv : Group.IsSolvable L := by
      have : Group.IsSolvable (L.subgroupOf N) := inferInstance
      let e := (subgroupOfEquivOfLe hL_le).symm
      exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    have h_comm_map : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = ⁅L, L⁆ := by
      rw [Subgroup.map_commutator, ← L.subtype.range_eq_map, Subgroup.range_subtype]
    have h_map_range : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = L.subtype.range := by
      rw [h_comm_map, h_eq, Subgroup.range_subtype]
    have h_comm_top : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L) = ⊤ := by
      have := Subgroup.map_eq_range_iff.mp h_map_range
      rw [show L.subtype.ker = ⊥ from L.ker_subtype] at this
      exact codisjoint_bot.mp this
    have h_ds_top : ∀ n, derivedSeries L n = ⊤ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [derivedSeries_succ]; rw [ih]; exact h_comm_top
    have : Nontrivial ↥L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
    obtain ⟨n, hn⟩ := hL_solv.solvable
    rw [h_ds_top] at hn
    exact bot_lt_top.ne' hn
omit [Finite G] in
private theorem minimal_normal_isPGroup_of_solvable
    {L : Subgroup G} [Finite G] [L.Normal] [Group.IsSolvable L]
    (hL_ne : L ≠ ⊥)
    (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p L := by
  have hL_comm : IsMulCommutative L :=
    minimal_normal_isCommutative_of_solvable (N := L) le_rfl hL_ne hL_min inferInstance
  have hL_nontriv : Nontrivial L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
  have hL_card_pos : 1 < Nat.card L := Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hL_card_pos.ne'
  refine ⟨p, hp_prime, ?_⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  let T : Subgroup ↥L :=
    { carrier := {x | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := by
        intro a b ha hb
        change (a * b) ^ p = 1
        change a ^ p = 1 at ha
        change b ^ p = 1 at hb
        rw [mul_pow, ha, hb, one_mul]
      inv_mem' := by
        intro a ha
        change a⁻¹ ^ p = 1
        change a ^ p = 1 at ha
        rw [inv_pow, ha, inv_one] }
  have hT_char : T.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ x hx
    rw [Subgroup.mem_comap]
    change (φ x) ^ p = 1
    change x ^ p = 1 at hx
    rw [← map_pow, hx, map_one]
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥L) p hp_dvd
  have hx_pow : x ^ p = 1 := by rw [← hx_ord]; exact pow_orderOf_eq_one x
  have hx_ne_one : x ≠ 1 := by
    intro heq
    rw [heq, orderOf_one] at hx_ord
    exact hp_prime.ne_one hx_ord.symm
  have hT_ne_bot : T ≠ ⊥ := by
    intro hbot
    have hx_T : x ∈ T := hx_pow
    rw [hbot, Subgroup.mem_bot] at hx_T
    exact hx_ne_one hx_T
  have hTL_normal : (T.map L.subtype).Normal := inferInstance
  have hTL_le : T.map L.subtype ≤ L := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hTL_ne_bot : T.map L.subtype ≠ ⊥ := by
    intro hbot
    have hT_eq : T = ⊥ := by
      have h : T.map L.subtype = (⊥ : Subgroup ↥L).map L.subtype := by
        rw [hbot, Subgroup.map_bot]
      exact Subgroup.map_injective L.subtype_injective h
    exact hT_ne_bot hT_eq
  have hTL_eq : T.map L.subtype = L := hL_min _ hTL_normal hTL_le hTL_ne_bot
  have hT_top : T = ⊤ := by
    have h_top_map : (⊤ : Subgroup ↥L).map L.subtype = L := by
      rw [← L.subtype.range_eq_map, Subgroup.range_subtype]
    have hh : T.map L.subtype = (⊤ : Subgroup ↥L).map L.subtype := by
      rw [h_top_map, hTL_eq]
    exact Subgroup.map_injective L.subtype_injective hh
  intro x
  refine ⟨1, ?_⟩
  have hxT : x ∈ T := by rw [hT_top]; trivial
  change x ^ p = 1 at hxT
  rw [pow_one]
  exact hxT
omit [Finite G] [N.Normal] in
private theorem stabilizer_quotientDiff_eq_self {K : Subgroup G} [N.Normal]
    [IsMulCommutative N] [Finite G]
    (hN : Nat.Coprime (Nat.card N) N.index) (hK : IsComplement' N K)
    (αK : N.QuotientDiff)
    (hαK : αK =
      (Quotient.mk'' (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal) : N.QuotientDiff)) :
    MulAction.stabilizer G αK = K := by
  have hK_le : K ≤ MulAction.stabilizer G αK := by
    intro k hkK
    rw [MulAction.mem_stabilizer_iff, hαK]
    have h_set : (MulOpposite.op (k⁻¹ : G)) • (K : Set G) = (K : Set G) := by
      ext x
      refine ⟨?_, fun hxK => ⟨x * k, K.mul_mem hxK hkK, ?_⟩⟩
      · rintro ⟨y, hyK, hxy⟩
        change (y * k⁻¹ : G) = x at hxy
        rw [← hxy]
        exact K.mul_mem hyK (K.inv_mem hkK)
      ·
        change ((x * k) * k⁻¹ : G) = x
        group
    have h_trans :
        (MulOpposite.op (k⁻¹ : G)) • (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
          = ⟨(K : Set G), hK.symm⟩ := Subtype.ext h_set
    exact congrArg Quotient.mk'' h_trans
  have hStab_compl : IsComplement' N (MulAction.stabilizer G αK) :=
    isComplement'_stabilizer_of_coprime hN
  have h_card_K : Nat.card K = N.index := hK.symm.index_eq_card.symm
  have h_card_stab : Nat.card (MulAction.stabilizer G αK) = N.index :=
    hStab_compl.symm.index_eq_card.symm
  have h_eq : Nat.card (MulAction.stabilizer G αK) = Nat.card K := by
    rw [h_card_stab, ← h_card_K]
  exact (Subgroup.eq_of_le_of_card_ge hK_le h_eq.le).symm
omit [Finite G] in
private theorem abelian_sz_conjugacy
    {N : Subgroup G} [N.Normal] [Finite G] [IsMulCommutative N]
    (hN : Nat.Coprime (Nat.card N) N.index)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  let αK : N.QuotientDiff :=
    Quotient.mk'' (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
  let αK' : N.QuotientDiff :=
    Quotient.mk'' (⟨(K' : Set G), hK'.symm⟩ : N.LeftTransversal)
  have hαK : αK = (Quotient.mk'' (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
      : N.QuotientDiff) := rfl
  have hαK' : αK' = (Quotient.mk'' (⟨(K' : Set G), hK'.symm⟩ : N.LeftTransversal)
      : N.QuotientDiff) := rfl
  obtain ⟨⟨n, hn⟩, hsmul⟩ := Subgroup.exists_smul_eq hN αK αK'
  refine ⟨n, hn, ?_⟩
  have hsmul_G : (n : G) • αK = αK' := hsmul
  have hstab :
      MulAction.stabilizer G ((n : G) • αK)
        = (MulAction.stabilizer G αK).map (MulAut.conj n).toMonoidHom :=
    MulAction.stabilizer_smul_eq_stabilizer_map_conj n αK
  rw [hsmul_G] at hstab
  rw [stabilizer_quotientDiff_eq_self hN hK' αK' hαK',
      stabilizer_quotientDiff_eq_self hN hK αK hαK] at hstab
  exact hstab.symm
theorem exists_minimal_normal_le {N : Subgroup G} (hN_normal : N.Normal) (hN : N ≠ ⊥) :
    ∃ L : Subgroup G, L.Normal ∧ L ≤ N ∧ L ≠ ⊥ ∧
      ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L := by
  let S : Set (Subgroup G) := {L | L.Normal ∧ L ≤ N ∧ L ≠ ⊥}
  have hS_fin : S.Finite := Set.toFinite S
  have hS_ne : S.Nonempty := ⟨N, hN_normal, le_refl N, hN⟩
  obtain ⟨L, hL_min⟩ := hS_fin.exists_minimal hS_ne
  obtain ⟨⟨hL_normal, hL_le, hL_ne⟩, hL_minimal⟩ := hL_min
  refine ⟨L, hL_normal, hL_le, hL_ne, ?_⟩
  intro L' hL'_normal hL'_le hL'_ne
  have hL'_mem : L' ∈ S := ⟨hL'_normal, hL'_le.trans hL_le, hL'_ne⟩
  exact le_antisymm hL'_le (hL_minimal hL'_mem hL'_le)
private theorem step_caseA
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hN_solv : Group.IsSolvable N)
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have := hK.sup_eq_top
      rwa [bot_sup_eq] at this
    have hK'_top : K' = ⊤ := by
      have := hK'.sup_eq_top
      rwa [bot_sup_eq] at this
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hK'_top]
    ext x
    simp
  have hN_normal_inst : N.Normal := inferInstance
  obtain ⟨L, hL_normal, hL_le, hL_ne_bot, hL_min⟩ :=
    exists_minimal_normal_le hN_normal_inst hN_bot
  have : L.Normal := hL_normal
  have hL_comm : IsMulCommutative L :=
    minimal_normal_isCommutative_of_solvable hL_le hL_ne_bot hL_min hN_solv
  obtain ⟨g_f, hg_f_N, h_factor⟩ :=
    step_factor h1 (Or.inl hN_solv) ih hK hK' hL_ne_bot
  have hK_g_compl : IsComplement' N (K.map (MulAut.conj g_f).toMonoidHom) := by
    apply isComplement'_of_disjoint_and_mul_eq_univ
    ·
      rw [disjoint_iff]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_bot, Subgroup.mem_map,
                 MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      refine ⟨fun ⟨hxN, k, hkK, hkx⟩ => ?_, fun h => ?_⟩
      ·
        have hk_eq : k = g_f⁻¹ * x * g_f := by rw [← hkx]; group
        have hkN : k ∈ N := by
          rw [hk_eq]
          exact N.mul_mem (N.mul_mem (N.inv_mem hg_f_N) hxN) hg_f_N
        have hk_inter : k ∈ N ⊓ K := ⟨hkN, hkK⟩
        rw [hK.disjoint.eq_bot, Subgroup.mem_bot] at hk_inter
        rw [hk_inter, mul_one, mul_inv_cancel] at hkx
        exact hkx.symm
      · subst h
        exact ⟨N.one_mem, 1, K.one_mem, by simp⟩
    ·
      rw [Set.eq_univ_iff_forall]
      intro x
      have h_conj_in_sup : g_f⁻¹ * x * g_f ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at h_conj_in_sup
      obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := h_conj_in_sup
      have hN_normal_inst' : N.Normal := inferInstance
      refine ⟨g_f * n' * g_f⁻¹, hN_normal_inst'.conj_mem n' hn'_N g_f,
              g_f * k' * g_f⁻¹, ?_, ?_⟩
      · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
      ·
        change g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = x
        have : g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = g_f * (n' * k') * g_f⁻¹ := by group
        rw [this, hnk']
        group
  by_cases hH_top : (K.map (MulAut.conj g_f).toMonoidHom) ⊔ L = ⊤
  ·
    have h_inter_bot : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L = ⊥ := by
      apply le_bot_iff.mp
      have h_KgN : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hK_g_compl.disjoint.eq_bot
      calc (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L
          ≤ (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N := inf_le_inf_left _ hL_le
        _ = ⊥ := h_KgN
    have hKgL_compl : IsComplement' (K.map (MulAut.conj g_f).toMonoidHom) L := by
      apply isComplement'_of_disjoint_and_mul_eq_univ
      · rw [disjoint_iff]; exact h_inter_bot
      ·
        rw [Set.eq_univ_iff_forall]
        intro x
        have hx_top : x ∈ (K.map (MulAut.conj g_f).toMonoidHom ⊔ L : Subgroup G) := by
          rw [hH_top]; trivial
        rw [mem_sup_of_normal_right] at hx_top
        obtain ⟨k, hk, l, hl, hkl⟩ := hx_top
        exact ⟨k, hk, l, hl, hkl⟩
    have h_card_L_eq_N : Nat.card ↥L = Nat.card N := by
      have h1' : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥L = Nat.card G :=
        hKgL_compl.card_mul_card
      have h2' : Nat.card ↥N * Nat.card (K.map (MulAut.conj g_f).toMonoidHom) = Nat.card G :=
        hK_g_compl.card_mul_card
      have h_swap : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥N = Nat.card G := by
        rw [mul_comm]; exact h2'
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1'.trans h_swap.symm)
    have hL_eq_N : L = N :=
      Subgroup.eq_of_le_of_card_ge hL_le h_card_L_eq_N.ge
    subst hL_eq_N
    exact abelian_sz_conjugacy h1 hK hK'
  ·
    have hKgU : K.map (MulAut.conj g_f).toMonoidHom ≤
                K.map (MulAut.conj g_f).toMonoidHom ⊔ L := le_sup_left
    have hK'U : K' ≤ K.map (MulAut.conj g_f).toMonoidHom ⊔ L := by
      rw [h_factor]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      step_restriction h1 (Or.inl hN_solv) ih hK_g_compl hK' hKgU hK'U hH_top
    refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
    rw [show (MulAut.conj (n' * g_f)).toMonoidHom =
          (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom from ?_,
        ← Subgroup.map_map]
    · exact h_conj
    · ext x
      change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
      group
omit [Finite G] in
theorem isComplement'_conj {N K : Subgroup G} [N.Normal]
    (hK : IsComplement' N K) (g : G) :
    IsComplement' N (K.map (MulAut.conj g).toMonoidHom) := by
  have hN_normal : N.Normal := inferInstance
  apply isComplement'_of_disjoint_and_mul_eq_univ
  ·
    rw [disjoint_iff]
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_bot, Subgroup.mem_map,
               MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨hxN, k, hkK, hkx⟩ => ?_, fun h => ?_⟩
    · have hk_eq : k = g⁻¹ * x * g := by rw [← hkx]; group
      have hkN : k ∈ N := by
        rw [hk_eq]
        have := hN_normal.conj_mem x hxN g⁻¹
        simpa [mul_assoc] using this
      have hk_inter : k ∈ N ⊓ K := ⟨hkN, hkK⟩
      rw [hK.disjoint.eq_bot, Subgroup.mem_bot] at hk_inter
      rw [hk_inter, mul_one, mul_inv_cancel] at hkx
      exact hkx.symm
    · subst h
      exact ⟨N.one_mem, 1, K.one_mem, by simp⟩
  ·
    rw [Set.eq_univ_iff_forall]
    intro x
    have h_conj_in_sup : g⁻¹ * x * g ∈ (N ⊔ K : Subgroup G) := by
      rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at h_conj_in_sup
    obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := h_conj_in_sup
    refine ⟨g * n' * g⁻¹, hN_normal.conj_mem n' hn'_N g,
            g * k' * g⁻¹, ?_, ?_⟩
    · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
    · change g * n' * g⁻¹ * (g * k' * g⁻¹) = x
      have hcalc : g * n' * g⁻¹ * (g * k' * g⁻¹) = g * (n' * k') * g⁻¹ := by group
      rw [hcalc, hnk']
      group
private theorem step_caseB
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hQN_solv : Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_top : N = ⊤
  · subst hN_top
    have hK_bot : K = ⊥ := by
      have h_inf : ⊤ ⊓ K = ⊥ := hK.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    have hK'_bot : K' = ⊥ := by
      have h_inf : ⊤ ⊓ K' = ⊥ := hK'.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    refine ⟨1, (⊤ : Subgroup G).one_mem, ?_⟩
    rw [hK_bot, hK'_bot]
    ext x
    simp [Subgroup.mem_bot]
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have hsup := hK.sup_eq_top
      rwa [bot_sup_eq] at hsup
    have hK'_top : K' = ⊤ := by
      have hsup := hK'.sup_eq_top
      rwa [bot_sup_eq] at hsup
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hK'_top]
    ext x
    simp
  have hGN_nontriv : Nontrivial (G ⧸ N) := by
    have h_idx : 1 < N.index := Subgroup.one_lt_index_of_ne_top hN_top
    have h_card : 1 < Nat.card (G ⧸ N) := h_idx
    exact Finite.one_lt_card_iff_nontrivial.mp h_card
  have h_top_ne_bot : (⊤ : Subgroup (G ⧸ N)) ≠ ⊥ := by
    intro h_eq
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G ⧸ N)
    have ha : a ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    have hb : b ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    rw [h_eq, Subgroup.mem_bot] at ha hb
    exact hab (ha.trans hb.symm)
  obtain ⟨M_bar, hM_bar_normal, _, hM_bar_ne_bot, hM_bar_min⟩ :=
    exists_minimal_normal_le (N := (⊤ : Subgroup (G ⧸ N))) inferInstance h_top_ne_bot
  have : M_bar.Normal := hM_bar_normal
  let M : Subgroup G := M_bar.comap (QuotientGroup.mk' N)
  have hM_normal : M.Normal := M_bar.normal_comap (QuotientGroup.mk' N)
  have hN_le_M : N ≤ M := by
    intro n hn
    change (QuotientGroup.mk n : G ⧸ N) ∈ M_bar
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact M_bar.one_mem
  have hM_ne_bot : M ≠ ⊥ := fun hbot => hN_bot (le_bot_iff.mp (hN_le_M.trans hbot.le))
  have : Group.IsSolvable M_bar := inferInstance
  obtain ⟨p, hp_prime, hp_pgroup⟩ :=
    minimal_normal_isPGroup_of_solvable (L := M_bar) hM_bar_ne_bot hM_bar_min
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨g_f, hg_f_N, h_factor⟩ :=
    step_factor h1 (Or.inr hQN_solv) ih hK hK' hM_ne_bot
  set H := K.map (MulAut.conj g_f).toMonoidHom with hH_def
  have hH_compl : IsComplement' N H := isComplement'_conj hK g_f
  by_cases hHM_top : H ⊔ M = ⊤
  ·
    have h_M_le_NH : M ≤ N ⊔ H := by
      rw [hH_compl.sup_eq_top]; exact le_top
    have h_M_eq : M = N ⊔ (M ⊓ H) := by
      exact Subgroup.eq_sup_inf_of_le_sup_of_normal_of_le hN_le_M h_M_le_NH
    have h_MH_inf_N : (M ⊓ H : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ H : Subgroup G) ⊓ N ≤ H ⊓ N := by
        intro x ⟨⟨_, hxH⟩, hxN⟩
        exact ⟨hxH, hxN⟩
      have h_HN_bot : (H : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hH_compl.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans h_HN_bot.le)
    have h_MH_sup_N : (M ⊓ H : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact h_M_eq.symm
    have h_MH_card : Nat.card (M ⊓ H : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := card_HK_mul_card_inf_eq_card_mul_card (M ⊓ H : Subgroup G) N
      rw [h_MH_inf_N, Subgroup.card_bot, mul_one] at h_card
      have h_set_eq : (↑(M ⊓ H : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, h_MH_sup_N]
      rw [h_set_eq] at h_card
      exact h_card.symm
    have h_M_card : Nat.card N * Nat.card M_bar = Nat.card M := by
      have h_M_idx_eq : M.index = M_bar.index :=
        M_bar.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      have h_M_lagrange : Nat.card ↥M * M.index = Nat.card G := M.card_mul_index
      have h_M_bar_lagrange : Nat.card ↥M_bar * M_bar.index = N.index := by
        rw [show N.index = Nat.card (G ⧸ N) from rfl]
        exact M_bar.card_mul_index
      have h_N_lagrange : Nat.card ↥N * N.index = Nat.card G := N.card_mul_index
      have h_M_idx_pos : 0 < M.index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      apply Nat.eq_of_mul_eq_mul_right h_M_idx_pos
      calc Nat.card N * Nat.card M_bar * M.index
          = Nat.card N * (Nat.card M_bar * M_bar.index) := by rw [h_M_idx_eq]; ring
        _ = Nat.card N * N.index := by rw [h_M_bar_lagrange]
        _ = Nat.card G := h_N_lagrange
        _ = Nat.card M * M.index := h_M_lagrange.symm
    have h_MH_card_eq_M_bar : Nat.card (M ⊓ H : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [h_MH_card, mul_comm, h_M_card]
    obtain ⟨k, hk_eq⟩ := hp_pgroup.exists_card_eq
    have h_MH_card_eq_pk : Nat.card ↥(M ⊓ H : Subgroup G) = p ^ k := by
      rw [h_MH_card_eq_M_bar, hk_eq]
    have hk_pos : 1 ≤ k := by
      by_contra h
      push Not at h
      interval_cases k
      rw [pow_zero] at hk_eq
      have hM_bar_nontriv : Nontrivial M_bar :=
        (Subgroup.bot_or_nontrivial _).resolve_left hM_bar_ne_bot
      have : 1 < Nat.card M_bar := Finite.one_lt_card
      omega
    have hp_dvd_M_bar : p ∣ Nat.card M_bar := by
      rw [hk_eq]
      exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk_pos)
    have hp_dvd_idx : p ∣ N.index := by
      have h_dvd : Nat.card M_bar ∣ N.index := by
        have := Subgroup.card_subgroup_dvd_card M_bar
        rwa [show Nat.card (G ⧸ N) = N.index from rfl] at this
      exact hp_dvd_M_bar.trans h_dvd
    have hp_not_dvd_N : ¬ p ∣ Nat.card N := by
      intro h_dvd_N
      have h_dvd_gcd : p ∣ Nat.gcd (Nat.card N) N.index := Nat.dvd_gcd h_dvd_N hp_dvd_idx
      rw [h1] at h_dvd_gcd
      exact hp_prime.one_lt.ne' (Nat.dvd_one.mp h_dvd_gcd)
    have h_N_card_ne_zero : Nat.card ↥N ≠ 0 := Nat.card_pos.ne'
    have h_M_bar_card_ne_zero : Nat.card ↥M_bar ≠ 0 := Nat.card_pos.ne'
    have h_M_factorization : (Nat.card ↥M).factorization p = k := by
      rw [← h_M_card]
      rw [Nat.factorization_mul h_N_card_ne_zero h_M_bar_card_ne_zero]
      rw [Finsupp.add_apply]
      rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_N, zero_add]
      rw [hk_eq, hp_prime.factorization_pow, Finsupp.single_apply, if_pos rfl]
    have h_MH_subgroupOf_card_eq :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = Nat.card ↥(M ⊓ H : Subgroup G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)).toEquiv
    have h_MH_subgroupOf_card :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [h_MH_subgroupOf_card_eq, h_MH_card_eq_pk, h_M_factorization]
    have : Fact p.Prime := ⟨hp_prime⟩
    let P_H : Sylow p ↥M := Sylow.ofCard ((M ⊓ H : Subgroup G).subgroupOf M) h_MH_subgroupOf_card
    have hK'M_top : K' ⊔ M = ⊤ := by rw [← h_factor]; exact hHM_top
    have h_M_le_NK' : M ≤ N ⊔ K' := by rw [hK'.sup_eq_top]; exact le_top
    have h_M_eq_K' : M = N ⊔ (M ⊓ K') :=
      Subgroup.eq_sup_inf_of_le_sup_of_normal_of_le hN_le_M h_M_le_NK'
    have h_MK'_inf_N : (M ⊓ K' : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ K' : Subgroup G) ⊓ N ≤ K' ⊓ N := by
        intro x ⟨⟨_, hxK'⟩, hxN⟩
        exact ⟨hxK', hxN⟩
      have h_K'N_bot : (K' : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hK'.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans h_K'N_bot.le)
    have h_MK'_sup_N : (M ⊓ K' : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact h_M_eq_K'.symm
    have h_MK'_card : Nat.card (M ⊓ K' : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := card_HK_mul_card_inf_eq_card_mul_card (M ⊓ K' : Subgroup G) N
      rw [h_MK'_inf_N, Subgroup.card_bot, mul_one] at h_card
      have h_set_eq : (↑(M ⊓ K' : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, h_MK'_sup_N]
      rw [h_set_eq] at h_card
      exact h_card.symm
    have h_MK'_card_eq_M_bar : Nat.card (M ⊓ K' : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [h_MK'_card, mul_comm, h_M_card]
    have h_MK'_card_eq_pk : Nat.card ↥(M ⊓ K' : Subgroup G) = p ^ k := by
      rw [h_MK'_card_eq_M_bar, hk_eq]
    have h_MK'_subgroupOf_card_eq :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) =
          Nat.card ↥(M ⊓ K' : Subgroup G) :=
      Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)).toEquiv
    have h_MK'_subgroupOf_card :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [h_MK'_subgroupOf_card_eq, h_MK'_card_eq_pk, h_M_factorization]
    let P_K' : Sylow p ↥M := Sylow.ofCard ((M ⊓ K' : Subgroup G).subgroupOf M) h_MK'_subgroupOf_card
    obtain ⟨m_M, h_mM_smul⟩ : ∃ m_M : ↥M, m_M • P_K' = P_H :=
      MulAction.exists_smul_eq ↥M P_K' P_H
    let m : G := m_M.val
    have hm_M : m ∈ M := m_M.2
    have h_conj_in_M :
        ((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom =
          (M ⊓ H : Subgroup G).subgroupOf M := by
      have h := congr_arg (Sylow.toSubgroup) h_mM_smul
      rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
      exact h
    have h_push : (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom = M ⊓ H := by
      have h_rhs : ((M ⊓ H : Subgroup G).subgroupOf M).map M.subtype = M ⊓ H :=
        subgroupOf_map_subtype_eq (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)
      have h_lhs_eq :
          (((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom).map M.subtype =
            (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom :=
        map_subtype_conj_subgroupOf m_M (M ⊓ K' : Subgroup G)
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)
      rw [← h_rhs, ← h_conj_in_M, h_lhs_eq]
    set K'm : Subgroup G := K'.map (MulAut.conj m).toMonoidHom with hK'm_def
    have h_M_inter_K'm : M ⊓ K'm = M ⊓ H := by
      rw [← h_push]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have : M.Normal := inferInstance
      constructor
      · rintro ⟨hxM, y, hyK', rfl⟩
        refine ⟨y, ⟨?_, hyK'⟩, rfl⟩
        have : m⁻¹ * (m * y * m⁻¹) * m ∈ M :=
          M.mul_mem (M.mul_mem (M.inv_mem hm_M) hxM) hm_M
        simpa [mul_assoc] using this
      · rintro ⟨y, ⟨hyM, hyK'⟩, rfl⟩
        refine ⟨?_, y, hyK', rfl⟩
        exact (inferInstance : M.Normal).conj_mem _ hyM _
    set L : Subgroup G := M ⊓ H with hL_def
    have hL_eq : L = M ⊓ K'm := h_M_inter_K'm.symm
    have hL_le_H : L ≤ H := inf_le_right
    have hL_le_K'm : L ≤ K'm := hL_eq ▸ inf_le_right
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have h_card : Nat.card ↥L = 1 := by rw [hbot]; exact Subgroup.card_bot
      have : Nat.card ↥L = p ^ k := h_MH_card_eq_pk
      rw [h_card] at this
      have : p ^ k = 1 := this.symm
      have hk_pos' := Nat.one_le_iff_ne_zero.mp hk_pos
      have hp_gt_one : 1 < p := hp_prime.one_lt
      exact absurd this (Nat.ne_of_gt (Nat.one_lt_pow hk_pos' hp_gt_one))
    have hH_le_NL : H ≤ normalizer (L : Set G) := by
      intro h hHmem
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have : M.Normal := inferInstance
      constructor
      · rintro ⟨hxM, hxH⟩
        refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
        exact H.mul_mem (H.mul_mem hHmem hxH) (H.inv_mem hHmem)
      · rintro ⟨hcM, hcH⟩
        refine ⟨?_, ?_⟩
        · have : h⁻¹ * (h * x * h⁻¹) * h ∈ M := by
            have hin := (inferInstance : M.Normal).conj_mem (h * x * h⁻¹) hcM h⁻¹
            simpa [mul_assoc] using hin
          simpa [mul_assoc] using this
        · have : h⁻¹ * (h * x * h⁻¹) * h ∈ H :=
            H.mul_mem (H.mul_mem (H.inv_mem hHmem) hcH) hHmem
          simpa [mul_assoc] using this
    have hK'm_le_NL : K'm ≤ normalizer (L : Set G) := by
      intro k hKmem
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have : M.Normal := inferInstance
      constructor
      · intro hxL
        have hxL' : x ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hxL
        obtain ⟨hxM, hxK'm⟩ := hxL'
        have hL_form : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hL_form]
        refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
        exact K'm.mul_mem (K'm.mul_mem hKmem hxK'm) (K'm.inv_mem hKmem)
      · intro hL
        have hL' : k * x * k⁻¹ ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hL
        obtain ⟨hcM, hcKm⟩ := hL'
        have hL_form : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hL_form]
        refine ⟨?_, ?_⟩
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ M := by
            have hin := (inferInstance : M.Normal).conj_mem (k * x * k⁻¹) hcM k⁻¹
            simpa [mul_assoc] using hin
          simpa [mul_assoc] using this
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ K'm :=
            K'm.mul_mem (K'm.mul_mem (K'm.inv_mem hKmem) hcKm) hKmem
          simpa [mul_assoc] using this
    have hK'm_compl : IsComplement' N K'm := isComplement'_conj hK' m
    by_cases hNL_top : normalizer (L : Set G) = ⊤
    ·
      have hL_normal : L.Normal := by
        refine ⟨fun n hn g => ?_⟩
        have hg_mem : g ∈ normalizer (L : Set G) := by rw [hNL_top]; trivial
        exact (Subgroup.mem_normalizer_iff.mp hg_mem n).mp hn
      obtain ⟨g', hg'_N, h_factor_L⟩ :=
        step_factor h1 (Or.inr hQN_solv) ih hH_compl hK' hL_ne_bot
      have hL_le_Hg : L ≤ H.map (MulAut.conj g').toMonoidHom := by
        intro x hxL
        rw [Subgroup.mem_map]
        refine ⟨g'⁻¹ * x * g', ?_, ?_⟩
        ·
          have h_in_L : g'⁻¹ * x * g' ∈ L := by
            have := hL_normal.conj_mem x hxL g'⁻¹
            simpa [mul_assoc] using this
          exact hL_le_H h_in_L
        · change g' * (g'⁻¹ * x * g') * g'⁻¹ = x; group
      have hHg_sup : (H.map (MulAut.conj g').toMonoidHom) ⊔ L =
          H.map (MulAut.conj g').toMonoidHom :=
        sup_eq_left.mpr hL_le_Hg
      have hHg_eq_K'L : H.map (MulAut.conj g').toMonoidHom = K' ⊔ L := by
        rw [← hHg_sup, h_factor_L]
      have hK'_le_Hg : K' ≤ H.map (MulAut.conj g').toMonoidHom := by
        rw [hHg_eq_K'L]; exact le_sup_left
      have hHg_compl : IsComplement' N (H.map (MulAut.conj g').toMonoidHom) :=
        isComplement'_conj hH_compl g'
      have h_K'_card_eq_Hg : Nat.card ↥K' = Nat.card ↥(H.map (MulAut.conj g').toMonoidHom) :=
        hK'.symm.index_eq_card.symm.trans hHg_compl.symm.index_eq_card
      have hK'_eq_Hg : K' = H.map (MulAut.conj g').toMonoidHom :=
        Subgroup.eq_of_le_of_card_ge hK'_le_Hg h_K'_card_eq_Hg.symm.le
      refine ⟨g' * g_f, N.mul_mem hg'_N hg_f_N, ?_⟩
      have hcomp : (MulAut.conj (g' * g_f)).toMonoidHom =
            (MulAut.conj g').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
        ext x
        change g' * g_f * x * (g' * g_f)⁻¹ = g' * (g_f * x * g_f⁻¹) * g'⁻¹
        group
      rw [hcomp, ← Subgroup.map_map]
      exact hK'_eq_Hg.symm
    ·
      obtain ⟨n', hn'_N, h_conj⟩ :=
        step_restriction h1 (Or.inr hQN_solv) ih hH_compl hK'm_compl hH_le_NL hK'm_le_NL hNL_top
      have h_chain : K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom = K' := by
        have h1 : K.map (MulAut.conj g_f).toMonoidHom = H := rfl
        have h2 : H.map (MulAut.conj n').toMonoidHom = K'm := h_conj
        have h3 : K'm.map (MulAut.conj m⁻¹).toMonoidHom = K' := by
          rw [hK'm_def, Subgroup.map_map]
          have h_inv_comp : (MulAut.conj m⁻¹).toMonoidHom.comp (MulAut.conj m).toMonoidHom =
              MonoidHom.id G := by
            ext x
            change m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x
            group
          rw [h_inv_comp]
          ext; simp
        have hcomp : (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom =
              (MulAut.conj m⁻¹).toMonoidHom.comp
                ((MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom) := by
          ext x
          change m⁻¹ * n' * g_f * x * (m⁻¹ * n' * g_f)⁻¹ =
            m⁻¹ * (n' * (g_f * x * g_f⁻¹) * n'⁻¹) * m⁻¹⁻¹
          group
        rw [hcomp, ← Subgroup.map_map, ← Subgroup.map_map, h1, h2, h3]
      have h_g_in_sup : (m⁻¹ * n' * g_f) ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at h_g_in_sup
      obtain ⟨n_N, hn_N_N, k_K, hk_K_K, hg_decomp⟩ := h_g_in_sup
      refine ⟨n_N, hn_N_N, ?_⟩
      have hcomp_NK : (MulAut.conj (n_N * k_K)).toMonoidHom =
            (MulAut.conj n_N).toMonoidHom.comp (MulAut.conj k_K).toMonoidHom := by
        ext x
        change n_N * k_K * x * (n_N * k_K)⁻¹ = n_N * (k_K * x * k_K⁻¹) * n_N⁻¹
        group
      have h_K_conj_kK : K.map (MulAut.conj k_K).toMonoidHom = K := by
        ext y
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨z, hzK, rfl⟩
          exact K.mul_mem (K.mul_mem hk_K_K hzK) (K.inv_mem hk_K_K)
        · intro hyK
          refine ⟨k_K⁻¹ * y * k_K, ?_, ?_⟩
          · exact K.mul_mem (K.mul_mem (K.inv_mem hk_K_K) hyK) hk_K_K
          · group
      calc K.map (MulAut.conj n_N).toMonoidHom
          = (K.map (MulAut.conj k_K).toMonoidHom).map (MulAut.conj n_N).toMonoidHom := by
              rw [h_K_conj_kK]
        _ = K.map (MulAut.conj (n_N * k_K)).toMonoidHom := by
              rw [hcomp_NK, ← Subgroup.map_map]
        _ = K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom := by rw [hg_decomp]
        _ = K' := h_chain
  ·
    have hHU : H ≤ H ⊔ M := le_sup_left
    have hK'U : K' ≤ H ⊔ M := by rw [h_factor]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      step_restriction h1 (Or.inr hQN_solv) ih hH_compl hK' hHU hK'U hHM_top
    refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
    have hcomp : (MulAut.conj (n' * g_f)).toMonoidHom =
          (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
      ext x
      change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
      group
    rw [hcomp, ← Subgroup.map_map]
    exact h_conj
private theorem main_aux {n : ℕ} :
    ∀ {G : Type u} [Group G] [Finite G] (_hG : Nat.card G = n)
      {N : Subgroup G} [N.Normal]
      (_h1 : Nat.Coprime (Nat.card N) N.index)
      (_hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
      {K K' : Subgroup G} (_hK : IsComplement' N K) (_hK' : IsComplement' N K'),
      ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hG N _ h1 hSolv K K' hK hK'
    have ih_G : IH G := by
      intro G' _ _ hcard_G' N' _ h1' hSolv' K1 K2 hK1 hK2
      exact ih (Nat.card G') (hG ▸ hcard_G') rfl h1' hSolv' hK1 hK2
    rcases hSolv with hN | hGN
    · exact step_caseA h1 hN ih_G hK hK'
    · exact step_caseB h1 hGN ih_G hK hK'
end SchurZassenhausConj
theorem IsComplement'.exists_conj_of_coprime {G : Type u} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal]
    (hN : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' :=
  SchurZassenhausConj.main_aux rfl hN hSolv hK hK'
end Subgroup
end
section
namespace OddOrder.Isaacs.Ch01
open scoped IsMulCommutative
section
open scoped Pointwise
variable {G : Type*} [Group G]
theorem IsPGroup.normal_inf_center_nontrivial {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    {N : Subgroup P} [N.Normal] (hN : Nontrivial N) :
    Nontrivial ((N ⊓ Subgroup.center P : Subgroup P)) := by
  have hCA : IsPGroup p (ConjAct P) := hP.of_equiv ConjAct.toConjAct
  have hpN : p ∣ Nat.card N := by
    obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp hN
    exact hn.symm ▸ dvd_pow_self _ hn0.ne'
  have h1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N := by
    intro g
    apply Subtype.ext
    change (g : ConjAct P) • ((1 : N) : P) = ((1 : N) : P)
    rw [ConjAct.smul_def]
    simp
  obtain ⟨g, hgFix, hg1⟩ :=
    hCA.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := N) hpN h1
  have hg_center : (g : P) ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro h
    have heq : ConjAct.toConjAct h • g = g := hgFix _
    have hcoe : (((ConjAct.toConjAct h) • g : N) : P) = (g : P) := by rw [heq]
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul_eq_mulAut_conj,
      MulAut.conj_apply] at hcoe
    rw [mul_inv_eq_iff_eq_mul] at hcoe
    exact hcoe
  refine ⟨⟨1, ⟨((g : N) : P), Subgroup.mem_inf.mpr ⟨g.2, hg_center⟩⟩, ?_⟩⟩
  intro heq
  apply hg1
  apply Subtype.ext
  have := congrArg (fun x : (N ⊓ Subgroup.center P : Subgroup P) => (x : P)) heq
  simpa using this
end
end OddOrder.Isaacs.Ch01
end
section
open scoped commutatorElement Pointwise
namespace OddOrder.Isaacs.Ch04
variable {G : Type*} [Group G]
def iterCommutator (E F : Subgroup G) : ℕ → Subgroup G
  | 0 => E
  | n + 1 => ⁅iterCommutator E F n, F⁆
@[simp]
theorem iterCommutator_zero (E F : Subgroup G) :
    iterCommutator E F 0 = E := rfl
@[simp]
theorem iterCommutator_succ (E F : Subgroup G) (n : ℕ) :
    iterCommutator E F (n + 1) = ⁅iterCommutator E F n, F⁆ := rfl
theorem iterCommutator_le_lowerCentralSeries (E F : Subgroup G) (n : ℕ) :
    iterCommutator E F n ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero =>
    simp only [iterCommutator_zero, Subgroup.lowerCentralSeries_zero]
    exact le_top
  | succ n ih =>
    rw [iterCommutator_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mono ih le_top
theorem iterCommutator_eq_bot_of_isNilpotent_ambient
    [Group.IsNilpotent G] (E F : Subgroup G) :
    ∃ n, iterCommutator E F n = ⊥ := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹_›
  refine ⟨n, le_antisymm ?_ bot_le⟩
  exact (iterCommutator_le_lowerCentralSeries E F n).trans (le_of_eq hn)
theorem commutator_lt_self_of_isNilpotent_ambient
    [Group.IsNilpotent G] {E F : Subgroup G} [E.Normal] (hE : E ≠ ⊥) :
    ⁅E, F⁆ < E := by
  refine lt_of_le_of_ne (Subgroup.commutator_le_left E F) ?_
  intro heq
  have hconst : ∀ n, iterCommutator E F n = E := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterCommutator_succ, ih]
      exact heq
  obtain ⟨n, hn⟩ := iterCommutator_eq_bot_of_isNilpotent_ambient E F
  rw [hconst n] at hn
  exact hE hn
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
instance inl_range_normal : ((inl : N →* N ⋊[φ] H)).range.Normal := by
  rw [range_inl_eq_ker_rightHom]
  infer_instance
theorem inl_range_isComplement_inr_range :
    ((inl : N →* N ⋊[φ] H).range).IsComplement' ((inr : H →* N ⋊[φ] H).range) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, n₁, rfl⟩, ⟨_, h₁, rfl⟩⟩ ⟨⟨_, n₂, rfl⟩, ⟨_, h₂, rfl⟩⟩ heq
    have hL : (inl n₁ * inr h₁ : N ⋊[φ] H).left  = (inl n₂ * inr h₂ : N ⋊[φ] H).left  :=
      congrArg left heq
    have hR : (inl n₁ * inr h₁ : N ⋊[φ] H).right = (inl n₂ * inr h₂ : N ⋊[φ] H).right :=
      congrArg right heq
    simp only [mul_left, mul_right, left_inl, right_inl, left_inr, right_inr,
               map_one, mul_one, one_mul] at hL hR
    subst hL; subst hR; rfl
  · intro g
    exact ⟨(⟨inl g.left, g.left, rfl⟩, ⟨inr g.right, g.right, rfl⟩), inl_left_mul_inr_right g⟩
end
end OddOrder.Isaacs.Ch03
end
section
instance SemidirectProduct.finite {N G : Type*} [Group N] [Group G] [Finite N] [Finite G]
    {φ : G →* MulAut N} : Finite (N ⋊[φ] G) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm
theorem SemidirectProduct.inl_range_sup_inr_range_eq_top
    {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} :
    (SemidirectProduct.inl : N →* N ⋊[φ] G).range ⊔
      (SemidirectProduct.inr : G →* N ⋊[φ] G).range = ⊤ := by
  refine top_le_iff.mp fun x _ => ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem_sup ⟨x.left, rfl⟩ ⟨x.right, rfl⟩
open scoped commutatorElement in
theorem SemidirectProduct.commutator_inl_inr
    {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} (n : N) (g : G) :
    ⁅(SemidirectProduct.inl n : N ⋊[φ] G), (SemidirectProduct.inr g : N ⋊[φ] G)⁆ =
      SemidirectProduct.inl (n * (φ g) n⁻¹) := by
  rw [commutatorElement_def]
  ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
                SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc]
end
section
namespace OddOrder.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type*} [Group G]
def IsAInvariant {A : Type*} [Group A] (φ : A →* MulAut G) (H : Subgroup G) : Prop :=
  ∀ a : A, (φ a : MulAut G) • H = H
theorem IsAInvariant.smul_mem {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a) g ∈ H := by
  have : (φ a) g ∈ (φ a) • H := ⟨g, hg, rfl⟩
  rwa [hH a] at this
theorem isAInvariant_iff_smul_mem {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G} :
    IsAInvariant φ H ↔ ∀ a : A, ∀ g, g ∈ H → (φ a) g ∈ H := by
  refine ⟨fun hH a g hg => hH.smul_mem a hg, fun h a => ?_⟩
  apply le_antisymm
  ·
    rintro _ ⟨g, hg, rfl⟩
    exact h a g hg
  ·
    intro g hg
    refine ⟨(φ a)⁻¹ g, ?_, MulAut.apply_inv_self G (φ a) g⟩
    have hg' : (φ a⁻¹) g ∈ H := h a⁻¹ g hg
    rw [φ.map_inv] at hg'
    exact hg'
theorem IsAInvariant.inv_smul_mem {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a)⁻¹ g ∈ H := by
  have hHinv : (φ a⁻¹) • H = H := hH a⁻¹
  rw [φ.map_inv] at hHinv
  have : (φ a)⁻¹ g ∈ (φ a)⁻¹ • H := ⟨g, hg, rfl⟩
  rwa [hHinv] at this
theorem IsAInvariant.sup {A : Type*} [Group A] {φ : A →* MulAut G} {H K : Subgroup G}
    (hH : IsAInvariant φ H) (hK : IsAInvariant φ K) : IsAInvariant φ (H ⊔ K) := fun a => by
  rw [Subgroup.smul_sup, hH a, hK a]
theorem IsAInvariant.of_characteristic {A : Type*} [Group A] (φ : A →* MulAut G)
    {H : Subgroup G} [hH : H.Characteristic] : IsAInvariant φ H := fun a => by
  change H.map (φ a).toMonoidHom = H
  exact (Subgroup.characteristic_iff_map_eq.mp hH) (φ a)
theorem IsAInvariant.derivedSeries {A : Type*} [Group A] (φ : A →* MulAut G) (n : ℕ) :
    IsAInvariant φ (derivedSeries G n) :=
  IsAInvariant.of_characteristic φ
theorem IsAInvariant.center {A : Type*} [Group A] (φ : A →* MulAut G) :
    IsAInvariant φ (Subgroup.center G) :=
  IsAInvariant.of_characteristic φ
theorem IsAInvariant.commutator_self {A : Type*} [Group A] (φ : A →* MulAut G) :
    IsAInvariant φ (commutator G) := by
  rw [← derivedSeries_one]
  exact IsAInvariant.derivedSeries φ 1
theorem IsAInvariant.frattini {A : Type*} [Group A] (φ : A →* MulAut G) :
    IsAInvariant φ (_root_.frattini G) :=
  IsAInvariant.of_characteristic φ
theorem IsAInvariant.closure_of_invariant_set {A : Type*} [Group A] {φ : A →* MulAut G}
    {S : Set G} (hS : ∀ a : A, (φ a) '' S = S) :
    IsAInvariant φ (Subgroup.closure S) := fun a => by
  change (Subgroup.closure S).map (φ a).toMonoidHom = Subgroup.closure S
  rw [MonoidHom.map_closure]
  congr 1
  exact hS a
def IsAInvariant.restrict {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : A →* MulAut ↥H where
  toFun a := {
    toFun := fun h => ⟨(φ a) h.val, hH.smul_mem a h.property⟩
    invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.inv_smul_mem a h.property⟩
    left_inv := fun h => Subtype.ext (MulAut.inv_apply_self G (φ a) h.val)
    right_inv := fun h => Subtype.ext (MulAut.apply_inv_self G (φ a) h.val)
    map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.val y.val)
  }
  map_one' := by
    apply MulEquiv.ext
    intro ⟨g, hg⟩
    apply Subtype.ext
    change (φ 1) g = g
    rw [φ.map_one]
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro ⟨g, hg⟩
    apply Subtype.ext
    change (φ (a * b)) g = (φ a) ((φ b) g)
    rw [φ.map_mul]
    rfl
@[simp]
theorem IsAInvariant.restrict_apply_val {A : Type*} [Group A] {φ : A →* MulAut G}
    {H : Subgroup G} (hH : IsAInvariant φ H) (a : A) (h : ↥H) :
    ((hH.restrict a) h).val = (φ a) h.val := rfl
end
end OddOrder.Isaacs.Ch03
end
section
namespace OddOrder.Isaacs.Ch04
open scoped Pointwise
open OddOrder.Isaacs.Ch03 (IsAInvariant)
open Subgroup
variable {G : Type*} [Group G]
section CompatibleAction
variable {A : Type*} [Group A] (φ : A →* MulAut G) (Ω : Type*)
def IsCompatibleMulAction [MulAction G Ω] [MulAction A Ω] : Prop :=
  ∀ (a : A) (g : G) (ω : Ω), a • (g • ω) = (φ a g) • (a • ω)
variable {φ Ω}
noncomputable def IsCompatibleMulAction.toPermHom
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) :
    SemidirectProduct G A φ →* Equiv.Perm Ω :=
  SemidirectProduct.lift (MulAction.toPermHom G Ω) (MulAction.toPermHom A Ω) (fun a => by
    ext g ω
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAction.toPermHom_apply, MulAction.toPerm_apply, MulAut.conj_apply,
      Equiv.Perm.mul_apply]
    have heq := h a g (a⁻¹ • ω)
    rw [smul_smul, mul_inv_cancel, one_smul] at heq
    exact heq.symm)
noncomputable def IsCompatibleMulAction.toMulAction
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) :
    MulAction (SemidirectProduct G A φ) Ω :=
  MulAction.compHom Ω h.toPermHom
@[simp] lemma IsCompatibleMulAction.toMulAction_inl_smul
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (g : G) (ω : Ω) :
    letI := h.toMulAction
    (SemidirectProduct.inl g : SemidirectProduct G A φ) • ω = g • ω := by
  let := h.toMulAction
  change h.toPermHom (SemidirectProduct.inl g) ω = g • ω
  simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inl]
@[simp] lemma IsCompatibleMulAction.toMulAction_inr_smul
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (a : A) (ω : Ω) :
    letI := h.toMulAction
    (SemidirectProduct.inr a : SemidirectProduct G A φ) • ω = a • ω := by
  let := h.toMulAction
  change h.toPermHom (SemidirectProduct.inr a) ω = a • ω
  simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inr]
end CompatibleAction
section Glauberman
variable {A : Type*} [Group A] [Finite A] [Finite G]
omit [Finite A] in
omit [Finite G] in
private lemma isSolvable_inlRange_of_isSolvable {φ : A →* MulAut G} [Group.IsSolvable G] :
    Group.IsSolvable (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
  Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective
    (SemidirectProduct.inl : G →* SemidirectProduct G A φ))
omit [Finite A] in
omit [Finite G] in
private lemma isSolvable_quotient_inlRange_of_isSolvable
    {φ : A →* MulAut G} [Group.IsSolvable A] :
    Group.IsSolvable (SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range) := by
  have h_ker_eq : (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range =
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have h_iso1 : SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range ≃*
      SemidirectProduct G A φ ⧸
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    QuotientGroup.quotientMulEquivOfEq h_ker_eq
  have h_iso2 :
      SemidirectProduct G A φ ⧸
        (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker ≃* A :=
    QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective
  let h_iso : A ≃* SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
    (h_iso1.trans h_iso2).symm
  exact Group.isSolvable_of_surjective (f := h_iso.toMonoidHom) h_iso.surjective
omit [Finite A] in
private lemma inlRange_index_eq_card_A {φ : A →* MulAut G} :
    (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range.index = Nat.card A := by
  have h_card_Gamma : Nat.card (SemidirectProduct G A φ) = Nat.card G * Nat.card A :=
    SemidirectProduct.card
  have h_card_inlG : Nat.card
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range = Nat.card G :=
    Nat.card_range_of_injective SemidirectProduct.inl_injective
  have key := Subgroup.card_mul_index
    (H := (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range)
  rw [h_card_inlG, h_card_Gamma] at key
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos key
theorem glauberman_fixed_point_exists
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {Ω : Type*} [MulAction G Ω] [MulAction A Ω] [Nonempty Ω]
    (h : IsCompatibleMulAction φ Ω) (hG_trans : MulAction.IsPretransitive G Ω) :
    ∃ α : Ω, ∀ a : A, a • α = α := by
  let := h.toMulAction
  set α₀ : Ω := Classical.arbitrary Ω with hα₀_def
  set Γ := SemidirectProduct G A φ with hΓ_def
  set inlG : Subgroup Γ := (SemidirectProduct.inl : G →* Γ).range with hinlG_def
  set inrA : Subgroup Γ := (SemidirectProduct.inr : A →* Γ).range with hinrA_def
  set U : Subgroup Γ := MulAction.stabilizer Γ α₀ with hU_def
  have hinlG_normal : inlG.Normal := by
    rw [hinlG_def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have h_index_A : inlG.index = Nat.card A := inlRange_index_eq_card_A
  have h_card_inlG : Nat.card inlG = Nat.card G := by
    rw [hinlG_def]; exact Nat.card_range_of_injective SemidirectProduct.inl_injective
  have h_coprime_inlG : Nat.Coprime (Nat.card inlG) inlG.index := by
    rw [h_card_inlG, h_index_A]; exact hCop.symm
  have hSolv_inlG : Group.IsSolvable inlG ∨ Group.IsSolvable (Γ ⧸ inlG) := by
    rcases hSolv with hA | hG
    · exact Or.inr (isSolvable_quotient_inlRange_of_isSolvable (φ := φ))
    · exact Or.inl (isSolvable_inlRange_of_isSolvable (φ := φ))
  have h_UG_top : U ⊔ inlG = ⊤ := by
    rw [eq_top_iff]; intro γ _
    obtain ⟨g, hg⟩ := hG_trans.exists_smul_eq α₀ (γ • α₀)
    have h_eq : (SemidirectProduct.inl g : Γ) • α₀ = γ • α₀ := by
      rw [show ((SemidirectProduct.inl g : Γ) • α₀ : Ω) = g • α₀ from
        IsCompatibleMulAction.toMulAction_inl_smul h g α₀]
      exact hg
    have h_in_U : (SemidirectProduct.inl g : Γ)⁻¹ * γ ∈ U := by
      rw [hU_def, MulAction.mem_stabilizer_iff, mul_smul]
      rw [show (γ • α₀ : Ω) = (SemidirectProduct.inl g : Γ) • α₀ from h_eq.symm]
      rw [← mul_smul, inv_mul_cancel, one_smul]
    have h_in_inlG : (SemidirectProduct.inl g : Γ) ∈ inlG := ⟨g, rfl⟩
    have h_decomp : γ = (SemidirectProduct.inl g : Γ) * ((SemidirectProduct.inl g : Γ)⁻¹ * γ) := by
      group
    rw [h_decomp, sup_comm]
    exact Subgroup.mul_mem_sup h_in_inlG h_in_U
  have h_relIndex : inlG.relIndex U = Nat.card A := by
    rw [← Subgroup.relIndex_sup_right (H := U) (K := inlG), h_UG_top,
        Subgroup.relIndex_top_right, h_index_A]
  have h_card_subof_dvd_G : Nat.card (inlG.subgroupOf U) ∣ Nat.card G := by
    have h_iso : (inlG.subgroupOf U : Subgroup U) ≃* ((U ⊓ inlG).subgroupOf U) := by
      rw [Subgroup.inf_subgroupOf_left]
    have h_card_eq : Nat.card (inlG.subgroupOf U) = Nat.card (U ⊓ inlG : Subgroup Γ) := by
      rw [Nat.card_congr h_iso.toEquiv]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [h_card_eq, ← h_card_inlG]
    exact Subgroup.card_dvd_of_le inf_le_right
  have h_subof_index : (inlG.subgroupOf U).index = Nat.card A := by
    change inlG.relIndex U = Nat.card A
    exact h_relIndex
  have h_coprime_subof : Nat.Coprime (Nat.card (inlG.subgroupOf U)) (inlG.subgroupOf U).index := by
    rw [h_subof_index]
    exact hCop.symm.coprime_dvd_left h_card_subof_dvd_G
  have hU_finite : Finite U := Subtype.finite
  obtain ⟨H_in_U, hH_compl_in_U⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := inlG.subgroupOf U) h_coprime_subof
  set H : Subgroup Γ := H_in_U.map U.subtype with hH_def
  have h_card_H : Nat.card H = Nat.card A := by
    rw [hH_def, Subgroup.card_subtype]
    exact hH_compl_in_U.symm.index_eq_card.symm.trans h_subof_index
  have h_H_le_U : H ≤ U := by rintro x ⟨y, _, rfl⟩; exact y.property
  have hH_compl_inlG : inlG.IsComplement' H := by
    rw [Subgroup.isComplement'_iff_card_mul_and_disjoint]
    refine ⟨?_, ?_⟩
    ·
      rw [h_card_inlG, h_card_H, hΓ_def, SemidirectProduct.card]
    ·
      rw [disjoint_iff]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      refine ⟨?_, fun hx => by rw [hx]; exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩⟩
      rintro ⟨hx_inlG, ⟨y, hy_in, rfl⟩⟩
      have hy_in_subof : y ∈ inlG.subgroupOf U := hx_inlG
      have h_disj_in_U : Disjoint (inlG.subgroupOf U) H_in_U := hH_compl_in_U.disjoint
      rw [disjoint_iff] at h_disj_in_U
      have : y ∈ (inlG.subgroupOf U) ⊓ H_in_U := ⟨hy_in_subof, hy_in⟩
      rw [h_disj_in_U, Subgroup.mem_bot] at this
      rw [this]; rfl
  have h_inrA_compl : inlG.IsComplement' inrA := by
    rw [hinlG_def, hinrA_def]
    exact OddOrder.Isaacs.Ch03.inl_range_isComplement_inr_range φ
  have hΓ_finite : Finite Γ := by rw [hΓ_def]; infer_instance
  obtain ⟨n, hn_in_inlG, hn_conj⟩ :=
    Subgroup.IsComplement'.exists_conj_of_coprime h_coprime_inlG hSolv_inlG
      h_inrA_compl hH_compl_inlG
  obtain ⟨g, rfl⟩ := hn_in_inlG
  refine ⟨g⁻¹ • α₀, ?_⟩
  intro a
  have h_a_smul : (a • (g⁻¹ • α₀) : Ω) = ((SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ := by
    rw [mul_smul, ← map_inv,
        IsCompatibleMulAction.toMulAction_inl_smul h g⁻¹ α₀,
        IsCompatibleMulAction.toMulAction_inr_smul h a (g⁻¹ • α₀)]
  rw [h_a_smul]
  have h_rewrite : (SemidirectProduct.inr a : Γ) * (SemidirectProduct.inl g : Γ)⁻¹ =
      (SemidirectProduct.inl g : Γ)⁻¹ *
        ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
          (SemidirectProduct.inl g : Γ)⁻¹) := by group
  rw [h_rewrite, mul_smul]
  have h_h_in_H : (SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹ ∈ H := by
    rw [← hn_conj]
    exact ⟨SemidirectProduct.inr a, ⟨a, rfl⟩, rfl⟩
  have h_fixes : ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ = α₀ :=
    h_H_le_U h_h_in_H
  rw [h_fixes]
  rw [← map_inv, IsCompatibleMulAction.toMulAction_inl_smul h g⁻¹ α₀]
end Glauberman
section AInvariantSylow
variable {A : Type*} [Group A] [Finite A] [Finite G]
theorem exists_aInvariant_sylow
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) (p : ℕ) [Fact p.Prime] :
    ∃ P : Sylow p G, IsAInvariant φ (P : Subgroup G) := by
  let mdma : MulDistribMulAction A G := MulDistribMulAction.compHom G φ
  have hcompat : IsCompatibleMulAction φ (Sylow p G) := by
    intro a g P
    apply Sylow.ext
    show (a • (g • P) : Sylow p G).toSubgroup = ((φ a g) • (a • P)).toSubgroup
    rw [Sylow.pointwise_smul_def, Sylow.coe_subgroup_smul,
        Sylow.coe_subgroup_smul, Sylow.pointwise_smul_def]
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(φ a) z, ⟨z, hz, rfl⟩, ?_⟩
      change MulAut.conj (φ a g) ((φ a) z) = (φ a) ((MulAut.conj g) z)
      simp [MulAut.conj_apply, map_mul, map_inv]
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(MulAut.conj g) z, ⟨z, hz, rfl⟩, ?_⟩
      change (φ a) ((MulAut.conj g) z) = MulAut.conj (φ a g) ((φ a) z)
      simp [MulAut.conj_apply, map_mul, map_inv]
  have hSyl_nonempty : Nonempty (Sylow p G) := inferInstance
  have hSyl_finite : Finite (Sylow p G) := inferInstance
  have hG_trans : MulAction.IsPretransitive G (Sylow p G) := Sylow.isPretransitive_of_finite
  obtain ⟨P, hP_fix⟩ :=
    glauberman_fixed_point_exists (G := G) (A := A) (φ := φ) hCop hSolv (Ω := Sylow p G)
      hcompat hG_trans
  refine ⟨P, ?_⟩
  intro a
  have h_pt : a • P = P := hP_fix a
  have h_coe : ((a • P : Sylow p G) : Subgroup G) = ((P : Sylow p G) : Subgroup G) := by
    rw [h_pt]
  rw [Sylow.pointwise_smul_def] at h_coe
  change (φ a : MulAut G) • (P : Subgroup G) = (P : Subgroup G)
  exact h_coe
end AInvariantSylow
section CosetFixed
variable {A : Type*} [Group A] [Finite A] [Finite G]
theorem aInvariant_coset_mem_centralizer_of_coprime_subgroup
    {φ : A →* MulAut G} {N : Subgroup G}
    (hCop : Nat.Coprime (Nat.card A) (Nat.card ↥N))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable ↥N)
    (hN_inv : IsAInvariant φ N) {g : G}
    (hgN_inv : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
    ∃ c : G, (∃ n ∈ N, c = g * n) ∧ ∀ a : A, (φ a) c = c := by
  let Ω := { x : G // ∃ n ∈ N, x = g * n }
  have hΩ_nonempty : Nonempty Ω := ⟨⟨g, 1, N.one_mem, (mul_one g).symm⟩⟩
  let mulN : MulAction ↥N Ω := {
    smul := fun n ω => ⟨ω.val * n.val⁻¹, by
      obtain ⟨m, hm, hω_eq⟩ := ω.property
      refine ⟨m * n.val⁻¹, N.mul_mem hm (N.inv_mem n.property), ?_⟩
      rw [hω_eq, mul_assoc]⟩
    one_smul := fun ω => Subtype.ext (by
      change ω.val * (1 : ↥N).val⁻¹ = ω.val
      simp)
    mul_smul := fun m n ω => Subtype.ext (by
      change ω.val * (m * n).val⁻¹ = ω.val * n.val⁻¹ * m.val⁻¹
      rw [Subgroup.coe_mul, mul_inv_rev, mul_assoc])
  }
  let mulA : MulAction A Ω := {
    smul := fun a ω => ⟨φ a ω.val, by
      obtain ⟨n, hn, hω_eq⟩ := ω.property
      obtain ⟨m, hm, hg_eq⟩ := hgN_inv a
      refine ⟨m * (φ a n), N.mul_mem hm (hN_inv.smul_mem a hn), ?_⟩
      rw [hω_eq, map_mul, hg_eq, mul_assoc]⟩
    one_smul := fun ω => Subtype.ext (by
      change (φ 1) ω.val = ω.val
      rw [map_one]; rfl)
    mul_smul := fun a b ω => Subtype.ext (by
      change (φ (a * b)) ω.val = (φ a) ((φ b) ω.val)
      rw [map_mul]; rfl)
  }
  have hcompat : IsCompatibleMulAction (hN_inv.restrict) Ω := by
    intro a n ω
    apply Subtype.ext
    change (φ a) (ω.val * n.val⁻¹) = (φ a) ω.val * ((hN_inv.restrict a) n).val⁻¹
    rw [map_mul, map_inv]
    rfl
  have hN_trans : MulAction.IsPretransitive ↥N Ω := by
    constructor
    intro ω₁ ω₂
    obtain ⟨n₁, hn₁, hω₁_eq⟩ := ω₁.property
    obtain ⟨n₂, hn₂, hω₂_eq⟩ := ω₂.property
    refine ⟨⟨n₂⁻¹ * n₁, N.mul_mem (N.inv_mem hn₂) hn₁⟩, ?_⟩
    apply Subtype.ext
    change ω₁.val * (n₂⁻¹ * n₁)⁻¹ = ω₂.val
    rw [hω₁_eq, hω₂_eq, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc n₁, mul_inv_cancel, one_mul]
  have hN_finite : Finite ↥N := Subtype.finite
  obtain ⟨ω₀, hω₀_fix⟩ :=
    glauberman_fixed_point_exists (G := ↥N) (A := A) (φ := hN_inv.restrict)
      hCop hSolv (Ω := Ω) hcompat hN_trans
  refine ⟨ω₀.val, ω₀.property, ?_⟩
  intro a
  have := hω₀_fix a
  have h_eq : ((a • ω₀ : Ω) : G) = (φ a) ω₀.val := rfl
  rw [← h_eq, this]
theorem coprime_fixedPoints_quotient_of_coprime_normal
    {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hCop : Nat.Coprime (Nat.card A) (Nat.card ↥N))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable ↥N)
    (hN_inv : IsAInvariant φ N) {g : G}
    (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
    ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
  obtain ⟨c, hc_coset, hc_fixed⟩ :=
    aInvariant_coset_mem_centralizer_of_coprime_subgroup hCop hSolv hN_inv hg_fix
  exact ⟨c, hc_fixed, hc_coset⟩
theorem coprime_fixedPoints_quotient
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {N : Subgroup G} [N.Normal] (hN_inv : IsAInvariant φ N) {g : G}
    (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
    ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
  have hCopN : Nat.Coprime (Nat.card A) (Nat.card ↥N) :=
    hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card N)
  have hSolvN : Group.IsSolvable A ∨ Group.IsSolvable ↥N := by
    rcases hSolv with hA | hG
    · exact Or.inl hA
    · have := hG
      exact Or.inr inferInstance
  exact coprime_fixedPoints_quotient_of_coprime_normal
    hCopN hSolvN hN_inv hg_fix
end CosetFixed
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
private lemma conj_commutator_split (g a b : G) :
    g * ⁅a, b⁆ * g⁻¹ = ⁅g * a, b⁆ * ⁅b, g⁆ := by
  simp only [commutatorElement_def]
  group
theorem subgroup_le_normalizer_commutator_self (H K : Subgroup G) :
    H ≤ Subgroup.normalizer (⁅H, K⁆ : Subgroup G) := by
  have key : ∀ h ∈ H, ∀ x ∈ (⁅H, K⁆ : Subgroup G),
      h * x * h⁻¹ ∈ (⁅H, K⁆ : Subgroup G) := by
    intro h hh x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨h', hh', k, hk, rfl⟩
      rw [conj_commutator_split]
      refine Subgroup.mul_mem _ ?_ ?_
      · exact Subgroup.commutator_mem_commutator (H.mul_mem hh hh') hk
      ·
        have hKH : ⁅k, h⁆ ∈ (⁅K, H⁆ : Subgroup G) :=
          Subgroup.commutator_mem_commutator hk hh
        rwa [Subgroup.commutator_comm] at hKH
    | one => simp
    | mul x y _ _ ihx ihy =>
      have eq : h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) := by group
      rw [eq]
      exact Subgroup.mul_mem _ ihx ihy
    | inv x _ ihx =>
      have eq : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
      rw [eq]
      exact Subgroup.inv_mem _ ihx
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key h hh x, fun hx => ?_⟩
  have hh_inv : h⁻¹ ∈ H := H.inv_mem hh
  have := key h⁻¹ hh_inv (h * x * h⁻¹) hx
  have eq : h⁻¹ * (h * x * h⁻¹) * h⁻¹⁻¹ = x := by group
  rwa [eq] at this
theorem subgroup_le_normalizer_commutator_self_right (H K : Subgroup G) :
    K ≤ Subgroup.normalizer (⁅H, K⁆ : Subgroup G) := by
  rw [Subgroup.commutator_comm]
  exact subgroup_le_normalizer_commutator_self K H
theorem commutator_normal_of_sup_eq_top {H K : Subgroup G} (hsup : H ⊔ K = ⊤) :
    (⁅H, K⁆ : Subgroup G).Normal := by
  refine Subgroup.normalizer_eq_top_iff.mp ?_
  rw [← top_le_iff, ← hsup]
  exact sup_le (subgroup_le_normalizer_commutator_self H K)
    (subgroup_le_normalizer_commutator_self_right H K)
private lemma index_eq_prime_of_isCoatom_of_pgroup
    {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P) {M : Subgroup P} (hMax : IsCoatom M) : M.index = p := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hMnormal : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M
      (Group.normalizerCondition_of_isNilpotent (G := P)) hMax
  have := hMnormal
  have hPQuot : IsPGroup p (P ⧸ M) := hP.to_quotient M
  obtain ⟨k, hk⟩ := hPQuot.exists_card_eq
  have h_idx : M.index = Nat.card (P ⧸ M) := Subgroup.index_eq_card _
  have hM_ne_top : M ≠ ⊤ := hMax.1
  have hk_pos : 1 ≤ k := by
    by_contra h
    push Not at h
    interval_cases k
    rw [pow_zero] at hk
    have hsub : Subsingleton (P ⧸ M) := Nat.card_eq_one_iff_unique.mp hk |>.1
    apply hM_ne_top
    rw [Subgroup.eq_top_iff']
    intro x
    have h1 : (QuotientGroup.mk x : P ⧸ M) = 1 := Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff x).mp h1
  by_contra h_idx_ne
  have hk_ne_1 : k ≠ 1 := fun h_eq => h_idx_ne (by rw [h_idx, hk, h_eq, pow_one])
  have hk_ge_2 : 2 ≤ k := Nat.lt_of_le_of_ne hk_pos (Ne.symm hk_ne_1)
  have hp_dvd : p ∣ Nat.card (P ⧸ M) := by
    rw [hk]; exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk_pos)
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
  let H : Subgroup (P ⧸ M) := Subgroup.zpowers g
  have hH_card : Nat.card H = p := by rw [Nat.card_zpowers, hg_ord]
  have hp_lt : p < Nat.card (P ⧸ M) := by
    rw [hk]
    calc p = p^1 := (pow_one p).symm
      _ < p^k := by apply pow_lt_pow_right₀ hp.out.one_lt; omega
  have hH_ne_top : H ≠ ⊤ := by
    intro hH_top
    have hcard_eq : Nat.card H = Nat.card (P ⧸ M) := by
      rw [hH_top]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hH_card] at hcard_eq
    omega
  have hH_ne_bot : H ≠ ⊥ := by
    intro hH_bot
    have : Nat.card H = 1 := Subgroup.card_eq_one.mpr hH_bot
    rw [hH_card] at this
    exact hp.out.one_lt.ne this.symm
  let H' : Subgroup P := H.comap (QuotientGroup.mk' M)
  have h_M_le_H' : M ≤ H' := by
    intro x hx
    change (QuotientGroup.mk' M) x ∈ H
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact Subgroup.one_mem H
  have h_H'_lt_top : H' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h_H'_top
    apply hH_ne_top
    rw [Subgroup.eq_top_iff']
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hxH' : x ∈ H' := h_H'_top ▸ Subgroup.mem_top x
    exact hxH'
  have h_M_lt_H' : M < H' := by
    rw [lt_iff_le_and_ne]
    refine ⟨h_M_le_H', ?_⟩
    intro h_eq
    apply hH_ne_bot
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx_H
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    have hy_H' : y ∈ H' := hx_H
    rw [← h_eq] at hy_H'
    exact (QuotientGroup.eq_one_iff y).mpr hy_H'
  exact h_H'_lt_top.ne (hMax.2 H' h_M_lt_H')
private lemma commutator_le_of_isCoatom_of_pgroup
    {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P) {M : Subgroup P} (hMax : IsCoatom M) :
    _root_.commutator P ≤ M := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have hMnormal : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M
      (Group.normalizerCondition_of_isNilpotent (G := P)) hMax
  have := hMnormal
  have h_idx : M.index = p := index_eq_prime_of_isCoatom_of_pgroup hP hMax
  have h_card_quot : Nat.card (P ⧸ M) = p := by
    rw [← Subgroup.index_eq_card]; exact h_idx
  have : Fact (Nat.card (P ⧸ M)).Prime := ⟨h_card_quot ▸ hp.out⟩
  have : IsCyclic (P ⧸ M) := isCyclic_of_prime_card h_card_quot
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  let := IsCyclic.commGroup (α := P ⧸ M)
  exact ⟨⟨mul_comm⟩⟩
theorem commutator_le_frattini_of_pgroup
    {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) :
    _root_.commutator P ≤ frattini P := by
  refine le_iInf fun M => ?_
  refine le_iInf fun hM => ?_
  exact commutator_le_of_isCoatom_of_pgroup hP hM
end
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem commutator_commutator_le_of_rotate {H₁ H₂ H₃ N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) :
    ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  set π : G →* G ⧸ N := QuotientGroup.mk' N with hπ
  have to_quot : ∀ {K : Subgroup G}, K ≤ N ↔ K.map π = ⊥ := by
    intro K
    rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]
    constructor
    · intro h x hx
      rw [Subgroup.mem_comap, hπ, Subgroup.mem_bot, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
      exact h hx
    · intro h x hx
      have := h hx
      rw [Subgroup.mem_comap, hπ, Subgroup.mem_bot, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff] at this
      exact this
  rw [to_quot]
  rw [to_quot] at h1 h2
  simp only [Subgroup.map_commutator] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
end
section
def actionCommutator {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) : Subgroup G :=
  Subgroup.closure {x : G | ∃ g : G, ∃ a : A, x = g * (φ a) g⁻¹}
theorem _root_.OddOrder.Isaacs.Ch03.IsAInvariant.actionCommutator
    {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    OddOrder.Isaacs.Ch03.IsAInvariant φ (actionCommutator φ) := by
  apply OddOrder.Isaacs.Ch03.IsAInvariant.closure_of_invariant_set
  intro b
  have key : ∀ g : G, ∀ a : A,
      (φ b) (g * (φ a) g⁻¹) = (φ b) g * (φ (b * a * b⁻¹)) ((φ b) g)⁻¹ := by
    intro g a
    rw [map_mul (φ b)]
    congr 1
    rw [show ((φ b) g)⁻¹ = (φ b) g⁻¹ from (map_inv (φ b) g).symm,
        show φ (b * a * b⁻¹) = (φ b) * (φ a) * (φ b)⁻¹ from by rw [map_mul, map_mul, map_inv],
        MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
  ext x
  refine ⟨?_, ?_⟩
  ·
    rintro ⟨_, ⟨g, a, rfl⟩, rfl⟩
    exact ⟨(φ b) g, b * a * b⁻¹, key g a⟩
  ·
    rintro ⟨g, a, rfl⟩
    refine ⟨(φ b)⁻¹ g * (φ (b⁻¹ * a * b)) ((φ b)⁻¹ g)⁻¹,
      ⟨(φ b)⁻¹ g, b⁻¹ * a * b, rfl⟩, ?_⟩
    rw [map_mul (φ b)]
    congr 1
    · exact MulAut.apply_inv_self (M := G) (φ b) g
    rw [show ((φ b)⁻¹ g)⁻¹ = (φ b)⁻¹ g⁻¹ from (map_inv ((φ b)⁻¹) g).symm,
        show φ (b⁻¹ * a * b) = (φ b)⁻¹ * (φ a) * (φ b) from by rw [map_mul, map_mul, map_inv],
        MulAut.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self, MulAut.apply_inv_self]
theorem actionCommutator_map_inl
    {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    (actionCommutator φ).map (SemidirectProduct.inl : G →* G ⋊[φ] A) =
      ⁅(SemidirectProduct.inl : G →* G ⋊[φ] A).range,
        (SemidirectProduct.inr : A →* G ⋊[φ] A).range⁆ := by
  rw [actionCommutator, MonoidHom.map_closure, Subgroup.commutator_def]
  congr 1
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, a, rfl⟩, rfl⟩
    refine ⟨SemidirectProduct.inl g, ⟨g, rfl⟩, SemidirectProduct.inr a, ⟨a, rfl⟩, ?_⟩
    exact SemidirectProduct.commutator_inl_inr (φ := φ) g a
  · rintro ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    refine ⟨g * (φ a) g⁻¹, ⟨g, a, rfl⟩, ?_⟩
    exact (SemidirectProduct.commutator_inl_inr (φ := φ) g a).symm
theorem actionCommutator_map_inl_comp
    {A B G : Type*} [Group A] [Group B] [Group G]
    (φ : A →* MulAut G) (i : B →* A) :
    (actionCommutator (φ.comp i)).map (SemidirectProduct.inl : G →* G ⋊[φ] A) =
      ⁅(SemidirectProduct.inl : G →* G ⋊[φ] A).range,
        ((SemidirectProduct.inr : A →* G ⋊[φ] A).comp i).range⁆ := by
  rw [actionCommutator, MonoidHom.map_closure, Subgroup.commutator_def]
  congr 1
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, b, rfl⟩, rfl⟩
    refine ⟨SemidirectProduct.inl g, ⟨g, rfl⟩,
      SemidirectProduct.inr (i b), ⟨b, rfl⟩, ?_⟩
    exact SemidirectProduct.commutator_inl_inr (φ := φ) g (i b)
  · rintro ⟨_, ⟨g, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨g * (φ (i b)) g⁻¹, ⟨g, b, rfl⟩, ?_⟩
    exact (SemidirectProduct.commutator_inl_inr (φ := φ) g (i b)).symm
instance actionCommutator.normal {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    (actionCommutator φ).Normal := by
  refine Subgroup.Normal.of_map_injective
    (φ := (SemidirectProduct.inl : G →* G ⋊[φ] A)) SemidirectProduct.inl_injective ?_
  rw [actionCommutator_map_inl]
  exact commutator_normal_of_sup_eq_top SemidirectProduct.inl_range_sup_inr_range_eq_top
theorem actionCommutator_le_iff {A G : Type*} [Group A] [Group G]
    (φ : A →* MulAut G) (N : Subgroup G) :
    actionCommutator φ ≤ N ↔ ∀ a : A, ∀ g : G, (φ a) g * g⁻¹ ∈ N := by
  constructor
  · intro h a g
    have h_gen : g * (φ a) g⁻¹ ∈ actionCommutator φ :=
      Subgroup.subset_closure ⟨g, a, rfl⟩
    have h_inv : (φ a) g * g⁻¹ = (g * (φ a) g⁻¹)⁻¹ := by
      rw [show (φ a) g⁻¹ = ((φ a) g)⁻¹ from map_inv (φ a) g]
      group
    rw [h_inv]
    exact Subgroup.inv_mem _ (h h_gen)
  · intro h
    rw [actionCommutator, Subgroup.closure_le]
    rintro _ ⟨g, a, rfl⟩
    have h_form : g * (φ a) g⁻¹ = ((φ a) g * g⁻¹)⁻¹ := by
      rw [show (φ a) g⁻¹ = ((φ a) g)⁻¹ from map_inv (φ a) g]
      group
    rw [h_form]
    exact Subgroup.inv_mem _ (h a g)
theorem actionCommutator_le_iff_left {A G : Type*} [Group A] [Group G]
    (φ : A →* MulAut G) (N : Subgroup G) :
    actionCommutator φ ≤ N ↔ ∀ a : A, ∀ g : G, g⁻¹ * (φ a) g ∈ N := by
  rw [actionCommutator_le_iff]
  constructor
  · intro h a x
    have h' := h a x⁻¹
    rw [show (φ a) x⁻¹ = ((φ a) x)⁻¹ from map_inv (φ a) x] at h'
    have h_eq : ((φ a) x)⁻¹ * x⁻¹⁻¹ = (x⁻¹ * (φ a) x)⁻¹ := by group
    rw [h_eq] at h'
    simpa using Subgroup.inv_mem _ h'
  · intro h a x
    have h' := h a x⁻¹
    rw [show (φ a) x⁻¹ = ((φ a) x)⁻¹ from map_inv (φ a) x] at h'
    have h_eq : x⁻¹⁻¹ * ((φ a) x)⁻¹ = ((φ a) x * x⁻¹)⁻¹ := by group
    rw [h_eq] at h'
    simpa using Subgroup.inv_mem _ h'
theorem actionCommutator_eq_bot_iff_acts_trivially {A G : Type*} [Group A] [Group G]
    (φ : A →* MulAut G) :
    actionCommutator φ = ⊥ ↔ ∀ a : A, ∀ g : G, (φ a) g = g := by
  rw [eq_bot_iff, actionCommutator_le_iff_left]
  refine ⟨fun h a g => ?_, fun h a g => ?_⟩
  · have hg := h a g
    rw [Subgroup.mem_bot, inv_mul_eq_one] at hg
    exact hg.symm
  · rw [Subgroup.mem_bot, h a g, inv_mul_cancel]
def _root_.OddOrder.Isaacs.Ch03.IsAInvariant.toMulAutHom {A G : Type*} [Group A] [Group G]
    {φ : A →* MulAut G} {H : Subgroup G}
    (hH : OddOrder.Isaacs.Ch03.IsAInvariant φ H) : A →* MulAut H where
  toFun a := {
    toFun := fun h => ⟨(φ a) h.val, hH.smul_mem a h.property⟩
    invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.inv_smul_mem a h.property⟩
    left_inv := fun h => Subtype.ext (by
      change (φ a)⁻¹ ((φ a) h.val) = h.val
      simp)
    right_inv := fun h => Subtype.ext (by
      change (φ a) ((φ a)⁻¹ h.val) = h.val
      simp)
    map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.val y.val)
  }
  map_one' := by
    ext h
    change ((φ 1 : MulAut G) h.val) = h.val
    simp
  map_mul' a b := by
    ext h
    change ((φ (a * b) : MulAut G) h.val) = ((φ a) ((φ b) h.val))
    rw [map_mul]; rfl
noncomputable def _root_.OddOrder.Isaacs.Ch03.IsAInvariant.quotientMulAutHom
    {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hN : OddOrder.Isaacs.Ch03.IsAInvariant φ N) : A →* MulAut (G ⧸ N) where
  toFun a := QuotientGroup.congr N N (φ a) (by
    change N.map (φ a).toMonoidHom = N
    exact hN a)
  map_one' := by
    ext q
    refine QuotientGroup.induction_on q ?_
    intro g
    simp
  map_mul' a b := by
    ext q
    refine QuotientGroup.induction_on q ?_
    intro g
    simp [map_mul]
@[simp] lemma _root_.OddOrder.Isaacs.Ch03.IsAInvariant.quotientMulAutHom_apply_mk'
    {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hN : OddOrder.Isaacs.Ch03.IsAInvariant φ N) (a : A) (g : G) :
    (_root_.OddOrder.Isaacs.Ch03.IsAInvariant.quotientMulAutHom hN a)
        (QuotientGroup.mk' N g) =
      QuotientGroup.mk' N ((φ a) g) := rfl
@[simp] lemma _root_.OddOrder.Isaacs.Ch03.IsAInvariant.quotientMulAutHom_apply
    {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hN : OddOrder.Isaacs.Ch03.IsAInvariant φ N) (a : A) (g : G) :
    (_root_.OddOrder.Isaacs.Ch03.IsAInvariant.quotientMulAutHom hN a) (g : G ⧸ N) =
      ((φ a) g : G ⧸ N) := rfl
end
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem fixedPoints_sup_actionCommutator_eq_top
    {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) :
    Subgroup.fixedPointsOfMulAut φ ⊔ actionCommutator φ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hN_inv : OddOrder.Isaacs.Ch03.IsAInvariant φ (actionCommutator φ) :=
    OddOrder.Isaacs.Ch03.IsAInvariant.actionCommutator φ
  have hg_fix : ∀ a : A, ∃ n ∈ actionCommutator φ, (φ a) g = g * n := by
    intro a
    refine ⟨g⁻¹ * (φ a) g, ?_, ?_⟩
    · exact (actionCommutator_le_iff_left φ (actionCommutator φ)).mp le_rfl a g
    · group
  obtain ⟨c, hc_fix, ⟨n, hn_mem, hc_eq⟩⟩ :=
    coprime_fixedPoints_quotient hCop hSolv hN_inv hg_fix
  have hc_mem : c ∈ Subgroup.fixedPointsOfMulAut φ := hc_fix
  have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
  rw [hg_eq]
  exact Subgroup.mul_mem_sup hc_mem ((actionCommutator φ).inv_mem hn_mem)
theorem iterCommutator_inl_inr_two_eq_one
    {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]
    {φ : A →* MulAut G}
    (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) :
    iterCommutator (SemidirectProduct.inl : G →* G ⋊[φ] A).range
                   (SemidirectProduct.inr : A →* G ⋊[φ] A).range 2 =
    iterCommutator (SemidirectProduct.inl : G →* G ⋊[φ] A).range
                   (SemidirectProduct.inr : A →* G ⋊[φ] A).range 1 := by
  set XG : Subgroup (G ⋊[φ] A) := (SemidirectProduct.inl : G →* G ⋊[φ] A).range
  set YA : Subgroup (G ⋊[φ] A) := (SemidirectProduct.inr : A →* G ⋊[φ] A).range
  have hI1_normal : (⁅XG, YA⁆).Normal :=
    commutator_normal_of_sup_eq_top SemidirectProduct.inl_range_sup_inr_range_eq_top
  refine le_antisymm ?_ ?_
  ·
    show iterCommutator XG YA 2 ≤ iterCommutator XG YA 1
    change ⁅iterCommutator XG YA 1, YA⁆ ≤ iterCommutator XG YA 1
    rw [show iterCommutator XG YA 1 = ⁅XG, YA⁆ from rfl]
    exact Subgroup.commutator_le_left _ _
  ·
    show iterCommutator XG YA 1 ≤ iterCommutator XG YA 2
    change ⁅XG, YA⁆ ≤ ⁅iterCommutator XG YA 1, YA⁆
    rw [Subgroup.commutator_le]
    rintro _ ⟨g_0, rfl⟩ _ ⟨a, rfl⟩
    have h_top : g_0 ∈ Subgroup.fixedPointsOfMulAut φ ⊔ actionCommutator φ := by
      rw [fixedPoints_sup_actionCommutator_eq_top hCop hSolv]
      exact Subgroup.mem_top _
    rw [Subgroup.mem_sup_of_normal_right] at h_top
    obtain ⟨c, hc_fix, x, hx_ac, h_eq⟩ := h_top
    have h_fix : (φ a) c = c := hc_fix a
    have h_commute_ca : Commute (SemidirectProduct.inl c : G ⋊[φ] A)
        (SemidirectProduct.inr a) := by
      change (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a =
          SemidirectProduct.inr a * SemidirectProduct.inl c
      have h_aut := SemidirectProduct.inl_aut (φ := φ) a c
      rw [h_fix] at h_aut
      have h_inv_eq : (SemidirectProduct.inr a⁻¹ : G ⋊[φ] A) =
          (SemidirectProduct.inr a)⁻¹ := map_inv SemidirectProduct.inr a
      rw [h_inv_eq] at h_aut
      rw [show (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a =
            (SemidirectProduct.inr a * SemidirectProduct.inl c * (SemidirectProduct.inr a)⁻¹) *
              SemidirectProduct.inr a from by rw [← h_aut]]
      group
    have h_comm_ca_eq_one : ⁅(SemidirectProduct.inl c : G ⋊[φ] A),
        SemidirectProduct.inr a⁆ = 1 :=
      commutatorElement_eq_one_iff_commute.mpr h_commute_ca
    rw [← h_eq, map_mul SemidirectProduct.inl]
    have h_id : ⁅(SemidirectProduct.inl c * SemidirectProduct.inl x : G ⋊[φ] A),
        (SemidirectProduct.inr a : G ⋊[φ] A)⁆ =
        (SemidirectProduct.inl c : G ⋊[φ] A) *
          ⁅(SemidirectProduct.inl x : G ⋊[φ] A), SemidirectProduct.inr a⁆ *
          (SemidirectProduct.inl c)⁻¹ *
          ⁅(SemidirectProduct.inl c : G ⋊[φ] A), SemidirectProduct.inr a⁆ := by
      simp only [commutatorElement_def]
      group
    rw [h_id, h_comm_ca_eq_one, mul_one]
    rw [conjugate_commutatorElement]
    have h_conj_ca : (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a *
        (SemidirectProduct.inl c)⁻¹ = SemidirectProduct.inr a := by
      rw [show (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a =
          SemidirectProduct.inr a * SemidirectProduct.inl c from h_commute_ca]
      group
    rw [h_conj_ca]
    have h_lift : (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inl x *
        (SemidirectProduct.inl c)⁻¹ = SemidirectProduct.inl (c * x * c⁻¹) := by
      have h_inv : ((SemidirectProduct.inl c : G ⋊[φ] A))⁻¹ = SemidirectProduct.inl c⁻¹ :=
        (map_inv SemidirectProduct.inl c).symm
      rw [h_inv, ← map_mul, ← map_mul]
    rw [h_lift]
    have : (actionCommutator φ).Normal := actionCommutator.normal φ
    have h_cxc_ac : c * x * c⁻¹ ∈ actionCommutator φ :=
      ‹(actionCommutator φ).Normal›.conj_mem _ hx_ac c
    have h_in_I1 : (SemidirectProduct.inl (c * x * c⁻¹) : G ⋊[φ] A) ∈ ⁅XG, YA⁆ := by
      have := actionCommutator_map_inl (φ := φ)
      rw [← this]
      exact ⟨c * x * c⁻¹, h_cxc_ac, rfl⟩
    exact Subgroup.commutator_mem_commutator h_in_I1 ⟨a, rfl⟩
noncomputable def fittingProductHom {A G : Type*} [CommGroup G] [Group A] [Fintype A]
    (φ : A →* MulAut G) : G →* G where
  toFun g := ∏ a : A, (φ a) g
  map_one' := by simp
  map_mul' x y := by
    simp_rw [map_mul]
    exact Finset.prod_mul_distrib
lemma fittingProductHom_apply_of_fixed {A G : Type*} [CommGroup G] [Group A] [Fintype A]
    {φ : A →* MulAut G} {c : G} (hc : ∀ a : A, (φ a) c = c) :
    fittingProductHom φ c = c ^ Nat.card A := by
  change ∏ a : A, (φ a) c = c ^ Nat.card A
  have h_eq : ∏ a : A, (φ a) c = ∏ _a : A, c :=
    Finset.prod_congr rfl (fun a _ => hc a)
  rw [h_eq, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
lemma fittingProductHom_apply_of_smul {A G : Type*} [CommGroup G] [Group A] [Fintype A]
    {φ : A →* MulAut G} (g : G) (a : A) :
    fittingProductHom φ ((φ a) g) = fittingProductHom φ g := by
  change ∏ b : A, (φ b) ((φ a) g) = ∏ b : A, (φ b) g
  have h_compose : ∀ b : A, (φ b) ((φ a) g) = (φ (b * a)) g := fun b => by
    rw [← MulAut.mul_apply, ← map_mul]
  rw [Finset.prod_congr (rfl : (Finset.univ : Finset A) = Finset.univ)
        (fun b _ => h_compose b)]
  exact Finset.prod_bijective (fun b => b * a) (Group.mulRight_bijective a)
    (fun b => by simp) (fun _ _ => rfl)
lemma actionCommutator_le_ker_fittingProductHom
    {A G : Type*} [CommGroup G] [Group A] [Fintype A] (φ : A →* MulAut G) :
    actionCommutator φ ≤ (fittingProductHom φ).ker := by
  rw [actionCommutator, Subgroup.closure_le]
  rintro _ ⟨g, a, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  have h_inv_eq : (φ a) g⁻¹ = ((φ a) g)⁻¹ := map_inv (φ a) g
  rw [h_inv_eq, map_mul, map_inv, fittingProductHom_apply_of_smul]
  exact mul_inv_cancel _
theorem fixedPoints_inf_actionCommutator_eq_bot_of_abelian
    {A G : Type*} [CommGroup G] [Group A] [Finite A] [Finite G]
    (φ : A →* MulAut G) (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) :
    Subgroup.fixedPointsOfMulAut φ ⊓ actionCommutator φ = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Subgroup.mem_bot]
  obtain ⟨hc_fix, hc_ac⟩ := Subgroup.mem_inf.mp hc
  have hc_fixed : ∀ a : A, (φ a) c = c := hc_fix
  have : Fintype A := Fintype.ofFinite A
  have hc_ker : fittingProductHom φ c = 1 :=
    actionCommutator_le_ker_fittingProductHom φ hc_ac
  have hc_pow_A : c ^ Nat.card A = 1 := by
    rw [← fittingProductHom_apply_of_fixed hc_fixed]; exact hc_ker
  have hc_pow_G : c ^ Nat.card G = 1 := pow_card_eq_one'
  have h_one : c = 1 := by
    have h_gcd : Nat.gcd (Nat.card A) (Nat.card G) = 1 := hCop
    have h_ord_A : orderOf c ∣ Nat.card A := orderOf_dvd_of_pow_eq_one hc_pow_A
    have h_ord_G : orderOf c ∣ Nat.card G := orderOf_dvd_of_pow_eq_one hc_pow_G
    have h_ord_gcd : orderOf c ∣ Nat.gcd (Nat.card A) (Nat.card G) :=
      Nat.dvd_gcd h_ord_A h_ord_G
    rw [h_gcd] at h_ord_gcd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h_ord_gcd)
  exact h_one
end
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch06
section
open scoped Pointwise
variable {G : Type*} [Group G]
def notConjugateSet (A : Subgroup G) : Set G :=
  { x : G | ∀ a ∈ A, a ≠ 1 → ¬ IsConj a x }
private lemma normalizer_eq_self_of_TI
    {A : Subgroup G} (hA_ne : A ≠ ⊥)
    (h_TI : ∀ g : G, g ∉ A → A ⊓ (MulAut.conj g • A) = ⊥) :
    Subgroup.normalizer A = A := by
  refine le_antisymm ?_ A.le_normalizer
  intro g hg
  by_contra hgA
  have hconj : MulAut.conj g • A = A := by
    have hgN : g ∈ Subgroup.normalizer A := hg
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change (MulAut.conj g).symm x ∈ A ↔ x ∈ A
    rw [MulAut.conj_symm_apply]
    exact ((Subgroup.mem_normalizer_iff''.mp hgN) x).symm
  have h_eq : A ⊓ (MulAut.conj g • A) = A := by rw [hconj]; exact inf_idem A
  have h_bot : A ⊓ (MulAut.conj g • A) = ⊥ := h_TI g hgA
  exact hA_ne (h_eq.symm.trans h_bot)
lemma TI_conjugate
    {A : Subgroup G}
    (h_TI : ∀ g : G, g ∉ A → A ⊓ (MulAut.conj g • A) = ⊥)
    (h k : G) (hhk : (MulAut.conj h • A : Subgroup G) ≠ MulAut.conj k • A) :
    (MulAut.conj h • A : Subgroup G) ⊓ (MulAut.conj k • A) = ⊥ := by
  set g : G := h⁻¹ * k with hg_def
  have hg_notmem : g ∉ A := by
    intro hgA
    apply hhk
    have hk_eq : k = h * g := by simp [hg_def]
    have hconjg : MulAut.conj g • A = A :=
      Subgroup.conj_smul_eq_self_of_mem hgA
    calc (MulAut.conj h • A : Subgroup G)
        = MulAut.conj h • (MulAut.conj g • A) := by rw [hconjg]
      _ = MulAut.conj (h * g) • A := by rw [← mul_smul, ← map_mul]
      _ = MulAut.conj k • A := by rw [← hk_eq]
  have h_TI_g : A ⊓ (MulAut.conj g • A) = ⊥ := h_TI g hg_notmem
  have hsmul : MulAut.conj h • (A ⊓ (MulAut.conj g • A) : Subgroup G)
      = (MulAut.conj h • A) ⊓ (MulAut.conj h • (MulAut.conj g • A)) :=
    Subgroup.smul_inf _ _ _
  have hsmul_bot : MulAut.conj h • (⊥ : Subgroup G) = (⊥ : Subgroup G) := Subgroup.smul_bot _
  have hk_smul : MulAut.conj h • (MulAut.conj g • A) = MulAut.conj k • A := by
    rw [← mul_smul]
    congr 1
    rw [← map_mul]
    congr 1
    simp [hg_def]
  rw [h_TI_g, hsmul_bot] at hsmul
  rw [← hk_smul]
  exact hsmul.symm
theorem ncard_conjugates_eq_index_of_TI [Finite G]
    {A : Subgroup G} (hA_ne : A ≠ ⊥)
    (h_TI : ∀ g : G, g ∉ A → A ⊓ (MulAut.conj g • A) = ⊥) :
    (Set.range (fun g : G => MulAut.conj g • A)).ncard = A.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hNGA : Subgroup.normalizer A = A := normalizer_eq_self_of_TI hA_ne h_TI
  set conjs : Set (Subgroup G) := Set.range (fun g : G => MulAut.conj g • A) with hconjs_def
  let f : G → conjs := fun g => ⟨MulAut.conj g • A, ⟨g, rfl⟩⟩
  have hf_lift : ∀ g₁ g₂ : G, (QuotientGroup.leftRel A) g₁ g₂ → f g₁ = f g₂ := by
    intro g₁ g₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    have h_in_N : g₁⁻¹ * g₂ ∈ Subgroup.normalizer A := by rw [hNGA]; exact hrel
    have h_conj : MulAut.conj (g₁⁻¹ * g₂) • A = A :=
      Subgroup.conj_smul_eq_self_of_mem (by rw [hNGA] at h_in_N; exact h_in_N)
    ext1
    simp only [f]
    have heq : MulAut.conj g₂ = MulAut.conj g₁ * MulAut.conj (g₁⁻¹ * g₂) := by
      rw [← map_mul]; congr 1; group
    calc (MulAut.conj g₁ • A : Subgroup G)
        = MulAut.conj g₁ • (MulAut.conj (g₁⁻¹ * g₂) • A) := by rw [h_conj]
      _ = (MulAut.conj g₁ * MulAut.conj (g₁⁻¹ * g₂)) • A := by rw [mul_smul]
      _ = MulAut.conj g₂ • A := by rw [← heq]
  let f' : G ⧸ A → conjs := Quotient.lift f (fun a b => hf_lift a b)
  have hf_surj : Function.Surjective f' := by
    rintro ⟨B, g, rfl⟩
    exact ⟨⟦g⟧, rfl⟩
  have hf_inj : Function.Injective f' := by
    rintro ⟨g₁⟩ ⟨g₂⟩ hfeq
    change f g₁ = f g₂ at hfeq
    have hsub : (MulAut.conj g₁ • A : Subgroup G) = MulAut.conj g₂ • A := by
      exact Subtype.ext_iff.mp hfeq
    have h_step : (MulAut.conj (g₂⁻¹ * g₁) • A : Subgroup G) = A := by
      have heq : MulAut.conj (g₂⁻¹ * g₁) = MulAut.conj g₂⁻¹ * MulAut.conj g₁ := by
        rw [← map_mul]
      rw [heq, mul_smul, hsub, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    have h_mem : g₂⁻¹ * g₁ ∈ Subgroup.normalizer A := by
      rw [Subgroup.mem_normalizer_iff'']
      intro y
      have hmem : y ∈ MulAut.conj (g₂⁻¹ * g₁) • A ↔ y ∈ A := by rw [h_step]
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
      have hcalc : (MulAut.conj (g₂⁻¹ * g₁))⁻¹ • y = (g₂⁻¹ * g₁)⁻¹ * y * (g₂⁻¹ * g₁) := by
        change (MulAut.conj (g₂⁻¹ * g₁)).symm y = _
        rw [MulAut.conj_symm_apply]
      rw [hcalc] at hmem
      exact hmem.symm
    rw [hNGA] at h_mem
    apply Quotient.sound
    change (QuotientGroup.leftRel A) g₁ g₂
    rw [QuotientGroup.leftRel_apply]
    have : (g₂⁻¹ * g₁)⁻¹ ∈ A := A.inv_mem h_mem
    simpa [mul_inv_rev] using this
  have hbij : Function.Bijective f' := ⟨hf_inj, hf_surj⟩
  have h_card_eq : Nat.card conjs = Nat.card (G ⧸ A) :=
    (Nat.card_congr (Equiv.ofBijective f' hbij)).symm
  have h_card_conjs : conjs.ncard = A.index := by
    rw [← Nat.card_coe_set_eq, h_card_eq, ← Subgroup.index]
  simpa [hconjs_def] using h_card_conjs
theorem card_notConjugateSet_eq_index [Finite G]
    (A : Subgroup G)
    (h_TI : ∀ g : G, g ∉ A → A ⊓ (MulAut.conj g • A) = ⊥) :
    (notConjugateSet A).ncard = A.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rcases eq_or_ne A ⊥ with rfl | hA_ne
  ·
    have h_univ : notConjugateSet (⊥ : Subgroup G) = Set.univ := by
      ext x
      simp only [notConjugateSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro a ha h_ne
      rw [Subgroup.mem_bot] at ha
      exact absurd ha h_ne
    rw [h_univ, Set.ncard_univ, Subgroup.index_bot]
  ·
    set conjs : Set (Subgroup G) := Set.range (fun g : G => MulAut.conj g • A) with hconjs_def
    have h_compl :
        (notConjugateSet A)ᶜ = ⋃ B ∈ conjs, ((B : Set G) \ {1}) := by
      ext x
      constructor
      ·
        intro hx
        rw [Set.mem_compl_iff, notConjugateSet, Set.mem_ofPred_eq] at hx
        push Not at hx
        obtain ⟨a, haA, ha_ne, hIsConj⟩ := hx
        rcases (isConj_iff (a := a) (b := x)).1 hIsConj with ⟨c, hcax⟩
        rw [Set.mem_iUnion]
        refine ⟨MulAut.conj c • A, ?_⟩
        rw [Set.mem_iUnion]
        refine ⟨⟨c, rfl⟩, ?_, ?_⟩
        ·
          rw [← hcax]
          have hca : c * a * c⁻¹ = MulAut.conj c a := by simp [MulAut.conj_apply]
          rw [hca, Subgroup.coe_pointwise_smul]
          exact Set.smul_mem_smul_set haA
        ·
          rw [Set.mem_singleton_iff]
          rw [← hcax]
          intro hcax_one
          apply ha_ne
          have heq : c⁻¹ * (c * a * c⁻¹) * c = a := by group
          rw [hcax_one] at heq
          group at heq
          exact heq.symm
      ·
        intro hx
        rw [Set.mem_iUnion] at hx
        obtain ⟨B, hB⟩ := hx
        rw [Set.mem_iUnion] at hB
        obtain ⟨hBconj, hxB_diff⟩ := hB
        rw [hconjs_def, Set.mem_range] at hBconj
        obtain ⟨c, rfl⟩ := hBconj
        obtain ⟨hxB, hx_ne⟩ := hxB_diff
        rw [Set.mem_singleton_iff] at hx_ne
        rw [Subgroup.coe_pointwise_smul] at hxB
        rcases hxB with ⟨a, haA, hax⟩
        rw [Set.mem_compl_iff]
        intro h_all
        apply h_all a haA
        ·
          intro ha_one
          apply hx_ne
          rw [← hax, ha_one]; simp
        ·
          refine (isConj_iff (a := a) (b := x)).2 ⟨c, ?_⟩
          rw [← hax]; simp [MulAut.conj_apply]
    have h_conjs_fin : conjs.Finite := by
      rw [hconjs_def]; exact Set.finite_range _
    have h_disj : conjs.PairwiseDisjoint (fun B : Subgroup G => (B : Set G) \ {1}) := by
      intro B hB B' hB' hBB'
      simp only [hconjs_def, Set.mem_range] at hB hB'
      obtain ⟨h, rfl⟩ := hB
      obtain ⟨k, rfl⟩ := hB'
      have h_inter_bot : (MulAut.conj h • A : Subgroup G) ⊓ (MulAut.conj k • A) = ⊥ :=
        TI_conjugate h_TI h k hBB'
      rw [Function.onFun, Set.disjoint_left]
      intro x hxB hxB'
      have hx_inter : x ∈ ((MulAut.conj h • A : Subgroup G) ⊓ (MulAut.conj k • A) :
          Subgroup G) := by
        rw [Subgroup.mem_inf]
        exact ⟨hxB.1, hxB'.1⟩
      rw [h_inter_bot, Subgroup.mem_bot] at hx_inter
      exact hxB.2 hx_inter
    have h_card_each : ∀ B ∈ conjs, ((B : Set G) \ {1}).ncard = Nat.card A - 1 := by
      intro B hB
      simp only [hconjs_def, Set.mem_range] at hB
      obtain ⟨g, rfl⟩ := hB
      have h_card_B : ((MulAut.conj g • A : Subgroup G) : Set G).ncard = Nat.card A := by
        rw [← Nat.card_coe_set_eq]
        exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) A).toEquiv).symm
      have h1_mem : (1 : G) ∈ ((MulAut.conj g • A : Subgroup G) : Set G) :=
        Subgroup.one_mem _
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h1_mem) (Set.finite_singleton _),
          Set.ncard_singleton, h_card_B]
    have h_card_conjs : conjs.ncard = A.index := by
      simpa [hconjs_def] using ncard_conjugates_eq_index_of_TI hA_ne h_TI
    have h_card_union :
        (⋃ B ∈ conjs, ((B : Set G) \ {1})).ncard = ∑ᶠ B ∈ conjs, ((B : Set G) \ {1}).ncard :=
      Set.Finite.ncard_biUnion h_conjs_fin (fun _ _ => Set.toFinite _) h_disj
    have h_finsum :
        ∑ᶠ B ∈ conjs, ((B : Set G) \ {1}).ncard = conjs.ncard * (Nat.card A - 1) := by
      rw [finsum_mem_eq_finite_toFinset_sum _ h_conjs_fin]
      rw [Finset.sum_congr rfl (fun B hB => h_card_each B
            ((Set.Finite.mem_toFinset h_conjs_fin).mp hB))]
      rw [Finset.sum_const, smul_eq_mul]
      congr 1
      rw [Set.ncard_eq_toFinset_card _ h_conjs_fin]
    have hX_fin : (notConjugateSet A).Finite := Set.toFinite _
    have hXc_fin : (notConjugateSet A)ᶜ.Finite := Set.toFinite _
    have h_total : (notConjugateSet A).ncard + ((notConjugateSet A)ᶜ).ncard = Nat.card G :=
      Set.ncard_add_ncard_compl _ hX_fin hXc_fin
    rw [h_compl, h_card_union, h_finsum, h_card_conjs] at h_total
    have h_lagrange : A.index * Nat.card A = Nat.card G := by
      rw [mul_comm]; exact Subgroup.card_mul_index A
    have hA_pos : 0 < Nat.card A := Nat.card_pos
    have h_expand : A.index * (Nat.card A - 1) = A.index * Nat.card A - A.index := by
      rw [Nat.mul_sub_one]
    rw [h_expand, h_lagrange] at h_total
    have hA_index_le : A.index ≤ Nat.card G := by
      have := h_lagrange
      nlinarith
    omega
end
section
structure SubgroupPartition (G : Type*) [Group G] where
  parts : Finset (Subgroup G)
  nontrivial : ∀ X, X ∈ parts → X ≠ ⊥
  proper : ∀ X, X ∈ parts → X ≠ ⊤
  cover : ∀ g : G, ∃ X, X ∈ parts ∧ g ∈ X
  inf_eq_bot_of_ne : ∀ {X Y}, X ∈ parts → Y ∈ parts → X ≠ Y → X ⊓ Y = ⊥
namespace SubgroupPartition
variable {G : Type*} [Group G] (partn : SubgroupPartition G)
theorem eq_of_mem_ne_one {X Y : Subgroup G}
    (hX : X ∈ partn.parts) (hY : Y ∈ partn.parts)
    {g : G} (hgX : g ∈ X) (hgY : g ∈ Y) (hg : g ≠ 1) :
    X = Y := by
  by_contra hXY
  have hInf : X ⊓ Y = ⊥ := partn.inf_eq_bot_of_ne hX hY hXY
  have hgInf : g ∈ X ⊓ Y := ⟨hgX, hgY⟩
  have hg_one : g = 1 := by
    simpa [hInf] using hgInf
  exact hg hg_one
theorem existsUnique_part_of_ne_one {g : G} (hg : g ≠ 1) :
    ∃! X : Subgroup G, X ∈ partn.parts ∧ g ∈ X := by
  obtain ⟨X, hX, hgX⟩ := partn.cover g
  refine ⟨X, ⟨hX, hgX⟩, ?_⟩
  intro Y hY
  exact partn.eq_of_mem_ne_one hY.1 hX hY.2 hgX hg
noncomputable def partOfNeOne (g : {g : G // g ≠ 1}) :
    {X : Subgroup G // X ∈ partn.parts} :=
  ⟨(partn.existsUnique_part_of_ne_one g.2).choose,
    (partn.existsUnique_part_of_ne_one g.2).choose_spec.1.1⟩
theorem mem_partOfNeOne (g : {g : G // g ≠ 1}) :
    (g : G) ∈ (partn.partOfNeOne g).1 :=
  (partn.existsUnique_part_of_ne_one g.2).choose_spec.1.2
def nonidentitySigmaTo
    (p : Σ X : {X : Subgroup G // X ∈ partn.parts}, {x : X.1 // x ≠ 1}) :
    {g : G // g ≠ 1} :=
  ⟨(p.2.1 : G), fun hg => p.2.2 (Subtype.ext hg)⟩
theorem nonidentitySigmaTo_injective :
    Function.Injective partn.nonidentitySigmaTo := by
  intro p q hpq
  rcases p with ⟨X, x⟩
  rcases q with ⟨Y, y⟩
  have hxyA : ((x.1 : X.1) : G) = ((y.1 : Y.1) : G) :=
    congrArg Subtype.val hpq
  have hx_ne : ((x.1 : X.1) : G) ≠ 1 := fun hx => x.2 (Subtype.ext hx)
  have hY_mem_x : ((x.1 : X.1) : G) ∈ Y.1 := by
    simp [hxyA]
  have hXY : X = Y := by
    apply Subtype.ext
    exact partn.eq_of_mem_ne_one X.2 Y.2 x.1.2 hY_mem_x hx_ne
  cases hXY
  have hxy : x = y := by
    apply Subtype.ext
    apply Subtype.ext
    exact hxyA
  cases hxy
  rfl
theorem nonidentitySigmaTo_surjective :
    Function.Surjective partn.nonidentitySigmaTo := by
  intro g
  refine ⟨⟨partn.partOfNeOne g,
    ⟨⟨g.1, partn.mem_partOfNeOne g⟩, ?_⟩⟩, ?_⟩
  · intro h
    exact g.2 (congrArg Subtype.val h)
  · ext
    rfl
end SubgroupPartition
end
end OddOrder.Isaacs.Ch06
end
section
namespace OddOrder.Isaacs.Ch06
open scoped IsMulCommutative
section
structure IsFrobeniusGroup (G : Type*) [Group G] (N A : Subgroup G) : Prop where
  isNormal : N.Normal
  isComplement : Subgroup.IsComplement' N A
  ne_bot_kernel : N ≠ ⊥
  ne_bot_complement : A ≠ ⊥
  conj_frobenius : ∀ a ∈ A, a ≠ 1 → ∀ n ∈ N, n ≠ 1 → a * n * a⁻¹ ≠ n
namespace IsFrobeniusGroup
variable {G : Type*} [Group G] {N A : Subgroup G}
private theorem _root_.Subgroup.IsComplement'.factor
    (hC : Subgroup.IsComplement' N A) (g : G) :
    ∃ (n : G) (a : G), n ∈ N ∧ a ∈ A ∧ n * a = g := by
  obtain ⟨⟨n, a⟩, hna⟩ := (hC.existsUnique g).exists
  exact ⟨n, a, n.2, a.2, hna⟩
theorem trivialIntersection (h : IsFrobeniusGroup G N A) :
    ∀ g : G, g ∉ A → A ⊓ Subgroup.map (MulAut.conj g).toMonoidHom A = ⊥ := by
  intro g hg
  by_contra h_ne
  apply hg
  obtain ⟨n, a, hnN, haA, hna⟩ := h.isComplement.factor g
  have h_ne_bot : A ⊓ Subgroup.map (MulAut.conj g).toMonoidHom A ≠ ⊥ := h_ne
  obtain ⟨x, hxAg, hx_ne⟩ : ∃ x ∈ A ⊓ Subgroup.map (MulAut.conj g).toMonoidHom A, x ≠ 1 := by
    by_contra h_all
    apply h_ne_bot
    rw [eq_bot_iff]
    intro y hy
    rw [Subgroup.mem_bot]
    by_contra hy_ne
    exact h_all ⟨y, hy, hy_ne⟩
  rw [Subgroup.mem_inf] at hxAg
  obtain ⟨hxA, hxAg⟩ := hxAg
  rw [Subgroup.mem_map] at hxAg
  obtain ⟨b, hbA, hxeq⟩ := hxAg
  simp only [MulAut.conj_apply, MulEquiv.coe_toMonoidHom] at hxeq
  have hxeq' : x = n * (a * b * a⁻¹) * n⁻¹ := by
    rw [← hxeq, ← hna]
    group
  set b' := a * b * a⁻¹ with hb'_def
  have hb'_mem : b' ∈ A := by
    rw [hb'_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ haA hbA) (Subgroup.inv_mem _ haA)
  have hx_eq2 : x = n * b' * n⁻¹ := hxeq'
  have h_comm_elem : b'⁻¹ * (n * b' * n⁻¹) ∈ A := by
    apply Subgroup.mul_mem
    · exact Subgroup.inv_mem _ hb'_mem
    · rw [← hx_eq2]; exact hxA
  have h_comm_elem' : b'⁻¹ * (n * b' * n⁻¹) ∈ N := by
    have h_eq : b'⁻¹ * (n * b' * n⁻¹) = (b'⁻¹ * n * b') * n⁻¹ := by group
    rw [h_eq]
    apply Subgroup.mul_mem _ _ (Subgroup.inv_mem _ hnN)
    have := h.isNormal.conj_mem' n hnN b'
    exact this
  have hdisj : Disjoint N A := h.isComplement.disjoint
  have h_one : b'⁻¹ * (n * b' * n⁻¹) = 1 := Subgroup.disjoint_def.mp hdisj h_comm_elem' h_comm_elem
  have h_conj_b' : n * b' * n⁻¹ = b' := by
    have := h_one
    have h_mul := congrArg (b' * ·) this
    simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at h_mul
    exact h_mul
  have h_conj_n : b' * n * b'⁻¹ = n := by
    have h_nb' : n * b' = b' * n := by
      have := congrArg (· * n) h_conj_b'
      simpa using this
    rw [← h_nb', mul_inv_cancel_right]
  by_cases h_n_one : n = 1
  ·
    rw [← hna, h_n_one, one_mul]
    exact haA
  ·
    by_cases h_b'_one : b' = 1
    · exfalso
      have : x = 1 := by rw [hx_eq2, h_b'_one, mul_one, mul_inv_cancel]
      exact hx_ne this
    · exfalso
      exact h.conj_frobenius b' hb'_mem h_b'_one n hnN h_n_one h_conj_n
theorem kernel_eq_notConjugateSet [Finite G] (h : IsFrobeniusGroup G N A) :
    (N : Set G) = notConjugateSet A := by
  classical
  have h_subset : (N : Set G) ⊆ notConjugateSet A := by
    intro n hnN a haA ha_ne h_conj
    rw [SetLike.mem_coe] at hnN
    rw [isConj_iff] at h_conj
    obtain ⟨g, hg⟩ := h_conj
    have hag : a = g⁻¹ * n * g := by rw [← hg]; group
    have h_gng_in_N : g⁻¹ * n * g ∈ N := by
      have := h.isNormal.conj_mem n hnN g⁻¹
      simpa using this
    have ha_in_N : a ∈ N := hag ▸ h_gng_in_N
    have hdisj : Disjoint N A := h.isComplement.disjoint
    exact ha_ne (Subgroup.disjoint_def.mp hdisj ha_in_N haA)
  have h_ncard_N : (N : Set G).ncard = A.index := h.isComplement.ncard_left
  have h_ncard_X : (notConjugateSet A).ncard = A.index :=
    card_notConjugateSet_eq_index A fun g hg => h.trivialIntersection g hg
  have h_finite : (notConjugateSet A).Finite := Set.toFinite _
  exact Set.eq_of_subset_of_ncard_le h_subset (h_ncard_X.trans h_ncard_N.symm).le h_finite
open scoped Pointwise
theorem disjoint_kernel_conjugate_complement (h : IsFrobeniusGroup G N A) (g : G) :
    Disjoint N (MulAut.conj g • A : Subgroup G) := by
  rw [Subgroup.disjoint_def]
  intro x hxN hxAconj
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxAconj
  have haN : (MulAut.conj g)⁻¹ x ∈ N := by
    have hx_conj_N := h.isNormal.conj_mem x hxN g⁻¹
    change (MulAut.conj g).symm x ∈ N
    simpa [MulAut.conj_symm_apply] using hx_conj_N
  have hdisj : Disjoint N A := h.isComplement.disjoint
  have ha_one : (MulAut.conj g)⁻¹ x = 1 :=
    Subgroup.disjoint_def.mp hdisj haN hxAconj
  have hx_one : x = 1 := by
    have hraw : g⁻¹ * x * g = 1 := by
      simpa [MulAut.conj_symm_apply] using ha_one
    calc
      x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      _ = 1 := by
        rw [hraw]
        group
  exact hx_one
end IsFrobeniusGroup
namespace SubgroupPartition
open scoped Pointwise
variable {G : Type*} [Group G]
private theorem exists_ne_one_mem_of_ne_bot {H : Subgroup G} (hH : H ≠ ⊥) :
    ∃ x : G, x ∈ H ∧ x ≠ 1 := by
  by_contra hnone
  push Not at hnone
  apply hH
  exact (Subgroup.eq_bot_iff_forall H).mpr fun x hx => hnone x hx
private noncomputable def conjugatesFinset [Finite G] (A : Subgroup G) :
    Finset (Subgroup G) := by
  classical
  exact (Set.finite_range (fun g : G => MulAut.conj g • A)).toFinset
private theorem mem_conjugatesFinset [Finite G] {A B : Subgroup G} :
    B ∈ conjugatesFinset A ↔ ∃ g : G, B = MulAut.conj g • A := by
  classical
  unfold conjugatesFinset
  rw [Set.Finite.mem_toFinset, Set.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
private theorem conjugatesFinset_card_eq_index [Finite G] {A : Subgroup G}
    (hA_ne : A ≠ ⊥)
    (hTI : ∀ g : G, g ∉ A → A ⊓ (MulAut.conj g • A) = ⊥) :
    (conjugatesFinset A).card = A.index := by
  classical
  have hcard :=
    Set.ncard_eq_toFinset_card
      (Set.range (fun g : G => MulAut.conj g • A)) (Set.finite_range _)
  rw [conjugatesFinset, ← hcard]
  exact ncard_conjugates_eq_index_of_TI hA_ne hTI
noncomputable def frobeniusGroup [Finite G] {N A : Subgroup G}
    (h : IsFrobeniusGroup G N A) :
    SubgroupPartition G where
  parts := by
    classical
    exact insert N (conjugatesFinset A)
  nontrivial := by
    classical
    intro X hX hX_bot
    rcases Finset.mem_insert.mp hX with hXN | hX
    · apply h.ne_bot_kernel
      rw [← hXN]
      exact hX_bot
    · obtain ⟨g, rfl⟩ := mem_conjugatesFinset.mp hX
      obtain ⟨a, haA, ha_ne⟩ := exists_ne_one_mem_of_ne_bot h.ne_bot_complement
      apply ha_ne
      have hmem_conj : MulAut.conj g a ∈ (MulAut.conj g • A : Subgroup G) := by
        simpa using Subgroup.smul_mem_pointwise_smul a (MulAut.conj g) A haA
      have hmem : MulAut.conj g a ∈ (⊥ : Subgroup G) := by
        simpa [hX_bot] using hmem_conj
      rw [Subgroup.mem_bot] at hmem
      have ha_one : a = 1 := by
        have hraw : g⁻¹ * (g * a * g⁻¹) * g = 1 := by
          simpa [MulAut.conj_apply, MulAut.conj_symm_apply] using
            congrArg (MulAut.conj g).symm hmem
        calc
          a = g⁻¹ * (g * a * g⁻¹) * g := by group
          _ = 1 := hraw
      exact ha_one
  proper := by
    classical
    intro X hX hX_top
    rcases Finset.mem_insert.mp hX with hXN | hX
    · apply h.ne_bot_complement
      exact (Subgroup.eq_bot_iff_forall A).mpr fun a haA => by
        have haN : a ∈ N := by
          rw [← hXN, hX_top]
          exact Subgroup.mem_top a
        exact Subgroup.disjoint_def.mp h.isComplement.disjoint haN haA
    · obtain ⟨g, rfl⟩ := mem_conjugatesFinset.mp hX
      apply h.ne_bot_kernel
      exact (Subgroup.eq_bot_iff_forall N).mpr fun n hnN => by
        have hnAconj : n ∈ (MulAut.conj g • A : Subgroup G) := by
          rw [hX_top]
          exact Subgroup.mem_top n
        exact Subgroup.disjoint_def.mp (h.disjoint_kernel_conjugate_complement g) hnN hnAconj
  cover := by
    classical
    intro x
    by_cases hxN : x ∈ N
    · exact ⟨N, Finset.mem_insert_self _ _, hxN⟩
    · have hkernel := h.kernel_eq_notConjugateSet
      have hx_not : x ∉ notConjugateSet A := by
        intro hx
        have hxN' : x ∈ (N : Set G) := by
          rw [hkernel]
          exact hx
        exact hxN hxN'
      simp only [notConjugateSet, Set.mem_ofPred_eq, not_forall, not_not] at hx_not
      obtain ⟨a, haA, ha_ne, hconj⟩ := hx_not
      rw [isConj_iff] at hconj
      obtain ⟨g, hgax⟩ := hconj
      refine ⟨MulAut.conj g • A, ?_, ?_⟩
      · exact Finset.mem_insert.mpr (Or.inr (mem_conjugatesFinset.mpr ⟨g, rfl⟩))
      · rw [← hgax]
        simpa using Subgroup.smul_mem_pointwise_smul a (MulAut.conj g) A haA
  inf_eq_bot_of_ne := by
    classical
    intro X Y hX hY hXY
    rcases Finset.mem_insert.mp hX with hXN | hX
    · rcases Finset.mem_insert.mp hY with hYN | hY
      · exact False.elim (hXY (hXN.trans hYN.symm))
      · obtain ⟨g, rfl⟩ := mem_conjugatesFinset.mp hY
        rw [eq_bot_iff]
        intro x hx
        rw [Subgroup.mem_inf] at hx
        have hxN : x ∈ N := by
          rw [← hXN]
          exact hx.1
        exact Subgroup.disjoint_def.mp (h.disjoint_kernel_conjugate_complement g) hxN hx.2
    · obtain ⟨g, rfl⟩ := mem_conjugatesFinset.mp hX
      rcases Finset.mem_insert.mp hY with hYN | hY
      · rw [eq_bot_iff]
        intro x hx
        rw [Subgroup.mem_inf] at hx
        have hxN : x ∈ N := by
          rw [← hYN]
          exact hx.2
        exact Subgroup.disjoint_def.mp (h.disjoint_kernel_conjugate_complement g) hxN hx.1
      · obtain ⟨k, rfl⟩ := mem_conjugatesFinset.mp hY
        have hTI : ∀ g : G, g ∉ A → A ⊓ (MulAut.conj g • A) = ⊥ := by
          intro g hg
          exact h.trivialIntersection g hg
        exact TI_conjugate hTI g k hXY
theorem frobeniusGroup_parts_card [Finite G] {N A : Subgroup G}
    (h : IsFrobeniusGroup G N A) :
    (frobeniusGroup h).parts.card = Nat.card N + 1 := by
  classical
  have hTI : ∀ g : G, g ∉ A → A ⊓ (MulAut.conj g • A) = ⊥ := by
    intro g hg
    exact h.trivialIntersection g hg
  have hN_not_mem : N ∉ conjugatesFinset A := by
    intro hNmem
    obtain ⟨g, hNg⟩ := mem_conjugatesFinset.mp hNmem
    apply h.ne_bot_kernel
    exact (Subgroup.eq_bot_iff_forall N).mpr fun n hnN => by
      have hnAconj : n ∈ (MulAut.conj g • A : Subgroup G) := by
        rw [← hNg]
        exact hnN
      exact Subgroup.disjoint_def.mp (h.disjoint_kernel_conjugate_complement g) hnN hnAconj
  have hindex : A.index = Nat.card N := by
    have hn : Nat.card N = (N : Set G).ncard := by
      simpa using (Nat.card_coe_set_eq (N : Set G))
    rw [hn, h.isComplement.ncard_left]
  rw [frobeniusGroup, Finset.card_insert_of_notMem hN_not_mem,
    conjugatesFinset_card_eq_index h.ne_bot_complement hTI, hindex]
theorem mem_frobeniusGroup_parts [Finite G] {N A : Subgroup G}
    (h : IsFrobeniusGroup G N A) {C : Subgroup G} :
    C ∈ (frobeniusGroup h).parts ↔ C = N ∨ ∃ g : G, C = MulAut.conj g • A := by
  classical
  rw [frobeniusGroup, Finset.mem_insert, mem_conjugatesFinset]
end SubgroupPartition
universe uA uN
end
end OddOrder.Isaacs.Ch06
end
section
namespace OddOrder.GroupTheory
variable (G : Type*) [Group G]
def Omega (p n : ℕ) : Subgroup G :=
  Subgroup.closure {g : G | g ^ (p ^ n) = 1}
variable {G}
namespace Omega
variable {p n : ℕ}
theorem mem_of_pow_eq_one {g : G} (hg : g ^ (p ^ n) = 1) : g ∈ Omega G p n :=
  Subgroup.subset_closure hg
instance characteristic : (Omega G p n).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [Omega, MonoidHom.map_closure]
  congr 1
  ext h
  simp only [Set.mem_image, Set.mem_ofPred_eq, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [← map_pow, hg, map_one]
  · intro hh
    exact ⟨φ.symm h, by rw [← map_pow, hh, map_one], φ.apply_symm_apply h⟩
end Omega
open scoped commutatorElement
variable {p : ℕ}
end OddOrder.GroupTheory
end
section
namespace OddOrder.BG.Ch1.S01
open OddOrder.Isaacs.Ch01
open Pointwise
theorem coprime_actsTrivially_of_normal_and_quotient
    {G : Type*} [Group G] [Finite G]
    {A : Type*} [Group A] [Finite A]
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {N : Subgroup G} [N.Normal]
    (hN_inv : OddOrder.Isaacs.Ch03.IsAInvariant φ N)
    (h_triv_N : ∀ a : A, ∀ n ∈ N, (φ a) n = n)
    (h_triv_quot : ∀ a : A, ∀ g : G, ∃ x ∈ N, (φ a) g = g * x) :
    ∀ a : A, ∀ g : G, (φ a) g = g := by
  intro a g
  obtain ⟨c, hc_fix, hc_coset⟩ :=
    OddOrder.Isaacs.Ch04.coprime_fixedPoints_quotient hCop hSolv hN_inv
      (fun a' => h_triv_quot a' g)
  obtain ⟨n, hn_in, hc_eq⟩ := hc_coset
  have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
  rw [hg_eq, map_mul, hc_fix a, map_inv, h_triv_N a n hn_in]
end OddOrder.BG.Ch1.S01
end
section
namespace OddOrder.BG.Ch1.S03b
open OddOrder.Isaacs.Ch06
open scoped Pointwise
variable {F : Type*} [Field F] {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module F V]
noncomputable def groupSumMap (ρ : Representation F G V) (H : Subgroup G) [Fintype H] :
    V →ₗ[F] V :=
  ∑ h : H, ρ (h : G)
theorem fixed_apply_groupSumMap (ρ : Representation F G V) (H : Subgroup G) [Fintype H]
    {h₀ : G} (hh₀ : h₀ ∈ H) (v : V) :
    ρ h₀ (groupSumMap ρ H v) = groupSumMap ρ H v := by
  simp only [groupSumMap, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  have hreindex : ∀ h : H, ρ h₀ (ρ (h : G) v)
      = ρ ((⟨h₀, hh₀⟩ * h : H) : G) v := by
    intro h
    rw [Subgroup.coe_mul, map_mul]
    rfl
  rw [Finset.sum_congr rfl (fun h _ => hreindex h)]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨h₀, hh₀⟩ : H)) (fun h => ρ ((h : H) : G) v)
theorem trivial_of_groupSumMap_eq_card_smul (ρ : Representation F G V) (K : Subgroup G)
    [Fintype K] (hchar : (Nat.card K : F) ≠ 0)
    (h : groupSumMap ρ K = (Nat.card K : F) • LinearMap.id) :
    ∀ k : K, ρ (k : G) = 1 := by
  intro k
  ext v
  have hfix : ρ (k : G) (groupSumMap ρ K v) = groupSumMap ρ K v :=
    fixed_apply_groupSumMap ρ K k.2 v
  rw [h] at hfix
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_smul] at hfix
  have := smul_right_injective V hchar hfix
  simpa using this
private theorem mulAut_smul_eq_map (φ : MulAut G) (H : Subgroup G) :
    φ • H = H.map (φ : G →* G) := by
  rw [Subgroup.pointwise_smul_def]; rfl
private theorem rep_apply_apply (ρ : Representation F G V) (a b : G) (w : V) :
    ρ a (ρ b w) = ρ (a * b) w := by
  rw [map_mul]; rfl
theorem groupSumMap_conjugate_eq_zero (ρ : Representation F G V)
    {R : Subgroup G} (x : G) [Fintype (MulAut.conj x • R : Subgroup G)]
    (hCR : ∀ w : V, (∀ r : R, ρ (r : G) w = w) → w = 0) (v : V) :
    groupSumMap ρ (MulAut.conj x • R) v = 0 := by
  set w := groupSumMap ρ (MulAut.conj x • R) v with hw
  have hRfix : ∀ r : R, ρ (r : G) (ρ x⁻¹ w) = ρ x⁻¹ w := by
    intro r
    have hmem : (x * (r : G) * x⁻¹) ∈ (MulAut.conj x • R : Subgroup G) := by
      rw [mulAut_smul_eq_map]
      exact ⟨(r : G), r.2, by simp [MulAut.conj_apply]⟩
    have hfix : ρ (x * (r : G) * x⁻¹) w = w := fixed_apply_groupSumMap ρ _ hmem v
    have e1 : ρ (r : G) (ρ x⁻¹ w) = ρ ((r : G) * x⁻¹) w := rep_apply_apply ρ _ _ w
    have e2 : ρ x⁻¹ w = ρ ((r : G) * x⁻¹) w := by
      have hcalc : ρ ((r : G) * x⁻¹) w = ρ x⁻¹ (ρ (x * (r : G) * x⁻¹) w) := by
        rw [rep_apply_apply]; congr 1; group
      rw [hcalc, hfix]
    rw [e1, ← e2]
  have hzero : ρ x⁻¹ w = 0 := hCR _ hRfix
  have hxx : ρ x (ρ x⁻¹ w) = w := by rw [rep_apply_apply]; simp
  rw [hzero, map_zero] at hxx
  exact hxx.symm
theorem centralizer_ne_bot_of_nontrivial_kernel [Finite G] {K R : Subgroup G}
    (hFrob : IsFrobeniusGroup G K R) (ρ : Representation F G V)
    (hchar : (Nat.card K : F) ≠ 0)
    (hKnt : ∃ k : K, ρ (k : G) ≠ 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ r : R, ρ (r : G) v = v := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_contra hCon
  push Not at hCon
  have hCR : ∀ w : V, (∀ r : R, ρ (r : G) w = w) → w = 0 := fun w hw => by
    by_contra hw0; obtain ⟨r, hr⟩ := hCon w hw0; exact hr (hw r)
  have hsplit : ∀ (H : Subgroup G) (w : V),
      (∑ x : {x : H // x ≠ 1}, ρ ((x : H) : G) w) = groupSumMap ρ H w - w := by
    intro H w
    have h1 : groupSumMap ρ H w = ∑ h : H, ρ (h : G) w := by
      rw [groupSumMap, LinearMap.sum_apply]
    rw [h1, ← Finset.add_sum_erase Finset.univ (fun h : H => ρ (h : G) w) (Finset.mem_univ 1)]
    simp only [Subgroup.coe_one, map_one, Module.End.one_apply, add_sub_cancel_left]
    exact (Finset.sum_subtype (Finset.univ.erase 1) (p := fun h : H => h ≠ 1)
      (fun h => by simp [Finset.mem_erase]) (fun h : H => ρ (h : G) w)).symm
  have hKtriv : ∀ k : K, ρ (k : G) = 1 := by
    apply trivial_of_groupSumMap_eq_card_smul ρ K hchar
    ext v
    rw [LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    have hS0 : (∑ g : G, ρ g v) = 0 := by
      refine hCR _ (fun r => ?_)
      rw [map_sum, Finset.sum_congr rfl (fun g _ => rep_apply_apply ρ (r : G) g v)]
      exact Equiv.sum_comp (Equiv.mulLeft (r : G)) (fun g => ρ g v)
    set partn := SubgroupPartition.frobeniusGroup hFrob with hpartn
    have hbij : Function.Bijective partn.nonidentitySigmaTo :=
      ⟨partn.nonidentitySigmaTo_injective, partn.nonidentitySigmaTo_surjective⟩
    have hreindex :
        (∑ y : {g : G // g ≠ 1}, ρ (y : G) v)
          = ∑ X : {X : Subgroup G // X ∈ partn.parts},
              ∑ x : {x : X.1 // x ≠ 1}, ρ ((x : X.1) : G) v := by
      rw [← Fintype.sum_bijective partn.nonidentitySigmaTo hbij
            (fun p => ρ ((p.2.1 : p.1.1) : G) v) (fun y => ρ (y : G) v) (fun _ => rfl)]
      rw [Fintype.sum_sigma]
    have hGsum : (∑ g : G, ρ g v) = v + ∑ y : {g : G // g ≠ 1}, ρ (y : G) v := by
      rw [← Finset.add_sum_erase Finset.univ (fun g : G => ρ g v) (Finset.mem_univ 1)]
      congr 1
      · simp
      · exact Finset.sum_subtype (Finset.univ.erase 1) (p := fun g : G => g ≠ 1)
          (fun g => by simp [Finset.mem_erase]) (fun g : G => ρ g v)
    have hmem_parts : ∀ X : Subgroup G,
        X ∈ partn.parts ↔ X = K ∨ ∃ g : G, X = MulAut.conj g • R := by
      rw [hpartn]; exact fun X => SubgroupPartition.mem_frobeniusGroup_parts hFrob
    have hKmem : K ∈ partn.parts := (hmem_parts K).mpr (Or.inl rfl)
    have hcard : partn.parts.card = Nat.card K + 1 := by
      rw [hpartn]; exact SubgroupPartition.frobeniusGroup_parts_card hFrob
    have hconj_term : ∀ X ∈ partn.parts.erase K, groupSumMap ρ X v - v = -v := by
      intro X hX
      rw [Finset.mem_erase] at hX
      obtain ⟨hXne, hXp⟩ := hX
      obtain hXK | ⟨g, rfl⟩ := (hmem_parts X).mp hXp
      · exact absurd hXK hXne
      · rw [groupSumMap_conjugate_eq_zero ρ g hCR v, zero_sub]
    have hpart_sum :
        (∑ X : {X : Subgroup G // X ∈ partn.parts},
            ∑ x : {x : X.1 // x ≠ 1}, ρ ((x : X.1) : G) v)
          = groupSumMap ρ K v - v - (Nat.card K) • v :=
      calc (∑ X : {X : Subgroup G // X ∈ partn.parts},
              ∑ x : {x : X.1 // x ≠ 1}, ρ ((x : X.1) : G) v)
          = ∑ X : {X : Subgroup G // X ∈ partn.parts}, (groupSumMap ρ X.1 v - v) :=
            Finset.sum_congr rfl (fun X _ => hsplit X.1 v)
        _ = ∑ X ∈ partn.parts, (groupSumMap ρ X v - v) :=
            Finset.sum_coe_sort partn.parts (fun X => groupSumMap ρ X v - v)
        _ = (groupSumMap ρ K v - v) + ∑ X ∈ partn.parts.erase K, (groupSumMap ρ X v - v) :=
            (Finset.add_sum_erase partn.parts (fun X => groupSumMap ρ X v - v) hKmem).symm
        _ = (groupSumMap ρ K v - v) + ∑ _X ∈ partn.parts.erase K, (-v) := by
            rw [Finset.sum_congr rfl hconj_term]
        _ = (groupSumMap ρ K v - v) + (partn.parts.erase K).card • (-v) := by
            rw [Finset.sum_const]
        _ = (groupSumMap ρ K v - v) + (Nat.card K) • (-v) := by
            rw [Finset.card_erase_of_mem hKmem, hcard, Nat.add_sub_cancel]
        _ = groupSumMap ρ K v - v - (Nat.card K) • v := by rw [smul_neg]; abel
    have hcombine : groupSumMap ρ K v - (Nat.card K) • v = 0 := by
      rw [← hS0, hGsum, hreindex, hpart_sum]; abel
    rw [sub_eq_zero] at hcombine
    rw [hcombine, Nat.cast_smul_eq_nsmul]
  obtain ⟨k, hk⟩ := hKnt
  exact hk (hKtriv k)
end OddOrder.BG.Ch1.S03b
end
section
open scoped IsMulCommutative
namespace OddOrder.BG.Ch1_Preliminary
open OddOrder.GroupTheory OddOrder.Isaacs.Ch03 OddOrder.Isaacs.Ch04
variable {p : ℕ}
theorem pow_eq_one_of_mem_omega_one_of_comm {Q : Type*} [Group Q]
    (hQ : ∀ x y : Q, x * y = y * x) {g : Q} (hg : g ∈ Omega Q p 1) : g ^ p = 1 := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => simpa only [Set.mem_ofPred_eq, pow_one] using hx
  | one => exact one_pow p
  | mul a b _ _ ha hb =>
      have hab : Commute a b := hQ a b
      rw [hab.mul_pow, ha, hb, mul_one]
  | inv a _ ha => rw [inv_pow, ha, inv_one]
theorem isElementaryAbelian_omega_one_of_comm {Q : Type*} [Group Q]
    (hQ : ∀ x y : Q, x * y = y * x) :
    IsElementaryAbelian p ↥(Omega Q p 1) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · exact Subtype.ext (hQ x.val y.val)
  · refine Subtype.ext ?_
    rw [Subgroup.coe_pow, OneMemClass.coe_one]
    exact pow_eq_one_of_mem_omega_one_of_comm hQ x.property
theorem neZero_natCast_zmod_of_coprime {p nA nR : ℕ} [Fact p.Prime]
    (hcop : Nat.Coprime nA nR) (hpR : p ∣ nR) : NeZero ((nA : ZMod p)) := by
  refine ⟨?_⟩
  rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
  intro hpA
  have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpA hpR
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hp1)
variable {R : Type*} [Group R] {A : Type*} [Group A] {φ : A →* MulAut R}
open OddOrder.Isaacs.Ch03.IsAInvariant
  (quotientMulAutHom quotientMulAutHom_apply_mk') in
theorem isAInvariant_map_mk' {S : Subgroup R} [S.Normal] (hS : IsAInvariant φ S)
    {H : Subgroup R} (hH : IsAInvariant φ H) :
    IsAInvariant (quotientMulAutHom hS) (H.map (QuotientGroup.mk' S)) := by
  rw [isAInvariant_iff_smul_mem]
  intro a q hq
  rw [Subgroup.mem_map] at hq ⊢
  obtain ⟨g, hg, rfl⟩ := hq
  exact ⟨(φ a) g, hH.smul_mem a hg, by rw [quotientMulAutHom_apply_mk']⟩
open OddOrder.Isaacs.Ch03.IsAInvariant
  (quotientMulAutHom quotientMulAutHom_apply_mk') in
theorem isAInvariant_comap_mk' {S : Subgroup R} [S.Normal] (hS : IsAInvariant φ S)
    {Y : Subgroup (R ⧸ S)} (hY : IsAInvariant (quotientMulAutHom hS) Y) :
    IsAInvariant φ (Y.comap (QuotientGroup.mk' S)) := by
  rw [isAInvariant_iff_smul_mem]
  intro a r hr
  rw [Subgroup.mem_comap] at hr ⊢
  rw [← quotientMulAutHom_apply_mk']
  exact hY.smul_mem a hr
theorem isAInvariant_subgroupOf_restrict {K : Subgroup R} (hK : IsAInvariant φ K)
    {H : Subgroup R} (hH : IsAInvariant φ H) :
    IsAInvariant hK.restrict (H.subgroupOf K) := by
  rw [isAInvariant_iff_smul_mem]
  intro a h hh
  rw [Subgroup.mem_subgroupOf] at hh ⊢
  rw [IsAInvariant.restrict_apply_val]
  exact hH.smul_mem a hh
theorem isAInvariant_map_subtype_of_restrict {K : Subgroup R} (hK : IsAInvariant φ K)
    {H : Subgroup ↥K} (hH : IsAInvariant hK.restrict H) :
    IsAInvariant φ (H.map K.subtype) := by
  rw [isAInvariant_iff_smul_mem]
  intro a q hq
  rw [Subgroup.mem_map] at hq ⊢
  obtain ⟨h, hh, rfl⟩ := hq
  exact ⟨(hK.restrict a) h, hH.smul_mem a hh, IsAInvariant.restrict_apply_val hK a h⟩
noncomputable def mulAutToEnd (W : Type*) [Group W] [IsMulCommutative W] (p : ℕ)
    [Module (ZMod p) (Additive W)] :
    MulAut W →* Module.End (ZMod p) (Additive W) where
  toFun φ := ((MulEquiv.toAdditive φ).toLinearEquiv
      (fun c x => ZMod.map_smul (MulEquiv.toAdditive φ).toAddMonoidHom c x)).toLinearMap
  map_one' := by ext x; rfl
  map_mul' φ ψ := by ext x; rfl
open OddOrder.Isaacs.Ch03.IsAInvariant (quotientMulAutHom) in
theorem exists_aInvariant_complement_in_omega1_quotient
    {R : Type*} [Group R] [Finite R] {p : ℕ} [Fact p.Prime] (hpR : p ∣ Nat.card R)
    {A : Type*} [Group A] [Finite A] {φ : A →* MulAut R}
    (hcop : Nat.Coprime (Nat.card A) (Nat.card R))
    {S : Subgroup R} [S.Normal] (hS : IsAInvariant φ S)
    (hQab : ∀ x y : R ⧸ S, x * y = y * x)
    {W₀ : Subgroup R} (hWinv : IsAInvariant φ W₀)
    (hWΩ : W₀.map (QuotientGroup.mk' S) ≤ Omega (R ⧸ S) p 1) :
    ∃ X : Subgroup R, S ≤ X ∧ IsAInvariant φ X ∧
      X.map (QuotientGroup.mk' S) ≤ Omega (R ⧸ S) p 1 ∧
      X.map (QuotientGroup.mk' S) ⊓ W₀.map (QuotientGroup.mk' S) = ⊥ ∧
      X.map (QuotientGroup.mk' S) ⊔ W₀.map (QuotientGroup.mk' S) = Omega (R ⧸ S) p 1 := by
  classical
  have hEea : IsElementaryAbelian p ↥(Omega (R ⧸ S) p 1) :=
    isElementaryAbelian_omega_one_of_comm hQab
  have hEcomm : IsMulCommutative ↥(Omega (R ⧸ S) p 1) := ⟨⟨fun a b => hEea.comm a b⟩⟩
  have hpsmul : ∀ x : Additive ↥(Omega (R ⧸ S) p 1), (p : ℕ) • x = 0 := by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hEea.pow_eq_one x.toMul
  have : Module (ZMod p) (Additive ↥(Omega (R ⧸ S) p 1)) := AddCommGroup.zmodModule hpsmul
  have : NeZero ((Nat.card A : ZMod p)) := neZero_natCast_zmod_of_coprime hcop hpR
  have hEinv : IsAInvariant (quotientMulAutHom hS) (Omega (R ⧸ S) p 1) :=
    IsAInvariant.of_characteristic _
  set ρ : Representation (ZMod p) A (Additive ↥(Omega (R ⧸ S) p 1)) :=
    (mulAutToEnd ↥(Omega (R ⧸ S) p 1) p).comp hEinv.restrict with hρ_def
  have key_rho : ∀ (a : A) (v : Additive ↥(Omega (R ⧸ S) p 1)),
      Additive.toMul (ρ a v) = (hEinv.restrict a) (Additive.toMul v) := fun _ _ => rfl
  set W' := W₀.map (QuotientGroup.mk' S) with hW'_def
  have hW'inv : IsAInvariant (quotientMulAutHom hS) W' := isAInvariant_map_mk' hS hWinv
  set pWg : Subgroup ↥(Omega (R ⧸ S) p 1) := W'.subgroupOf (Omega (R ⧸ S) p 1) with hpWg_def
  have hpWg : IsAInvariant hEinv.restrict pWg := isAInvariant_subgroupOf_restrict hEinv hW'inv
  set pW := AddSubgroup.toZModSubmodule (n := p) (Subgroup.toAddSubgroup pWg) with hpW_def
  have hmem_pW : ∀ v : Additive ↥(Omega (R ⧸ S) p 1), v ∈ pW ↔ Additive.toMul v ∈ pWg := by
    intro v
    simp only [hpW_def, AddSubgroup.mem_toZModSubmodule, Additive.mem_toAddSubgroup]
  have hpW_invt : pW ∈ ρ.invtSubmodule := by
    rw [ρ.mem_invtSubmodule]; intro a
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro v hv
    rw [hmem_pW] at hv ⊢
    rw [key_rho]
    exact hpWg.smul_mem a hv
  have hpW_sub : ∀ (a : A) ⦃v : Additive ↥(Omega (R ⧸ S) p 1)⦄, v ∈ pW → ρ a v ∈ pW := by
    intro a v hv
    have hmem := ρ.mem_invtSubmodule.mp hpW_invt a
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hmem
    exact hmem v hv
  obtain ⟨qcSub, hcompl⟩ :=
    ComplementedLattice.exists_isCompl (⟨pW, hpW_sub⟩ : Subrepresentation ρ)
  set qc : Submodule (ZMod p) (Additive ↥(Omega (R ⧸ S) p 1)) := qcSub.toSubmodule with hqc_def
  have hqc_invt : qc ∈ ρ.invtSubmodule := by
    rw [ρ.mem_invtSubmodule]; intro a
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    exact fun v hv => qcSub.apply_mem_toSubmodule a hv
  have hinf : pW ⊓ qc = ⊥ :=
    congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
  have hsup : pW ⊔ qc = ⊤ :=
    congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  let Φ : Submodule (ZMod p) (Additive ↥(Omega (R ⧸ S) p 1)) ≃o Subgroup ↥(Omega (R ⧸ S) p 1) :=
    (AddSubgroup.toZModSubmodule (n := p)).symm.trans AddSubgroup.toSubgroup'
  set Hc : Subgroup ↥(Omega (R ⧸ S) p 1) := Φ qc with hHc_def
  have hΦpW : Φ pW = pWg := by
    have h1 : (AddSubgroup.toZModSubmodule (n := p)).symm pW = Subgroup.toAddSubgroup pWg := by
      rw [hpW_def, OrderIso.symm_apply_apply]
    simp only [Φ, OrderIso.trans_apply, h1]
    exact Subgroup.toAddSubgroup.symm_apply_apply pWg
  have hmem_Hc : ∀ h : ↥(Omega (R ⧸ S) p 1), h ∈ Hc ↔ (Additive.ofMul h) ∈ qc := by
    intro h
    rw [hHc_def]
    simp only [Φ, OrderIso.trans_apply, AddSubgroup.mem_toSubgroup',
      AddSubgroup.toZModSubmodule_symm, Submodule.mem_toAddSubgroup]
  have hHc_inv : IsAInvariant hEinv.restrict Hc := by
    rw [isAInvariant_iff_smul_mem]
    intro a h hh
    rw [hmem_Hc] at hh ⊢
    have hmem := ρ.mem_invtSubmodule.mp hqc_invt a
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hmem
    exact hmem _ hh
  have hinf_g : pWg ⊓ Hc = ⊥ := by
    have h := congrArg Φ hinf; rwa [Φ.map_inf, Φ.map_bot, hΦpW, ← hHc_def] at h
  have hsup_g : pWg ⊔ Hc = ⊤ := by
    have h := congrArg Φ hsup; rwa [Φ.map_sup, Φ.map_top, hΦpW, ← hHc_def] at h
  set Y : Subgroup (R ⧸ S) := Hc.map (Omega (R ⧸ S) p 1).subtype with hY_def
  have hY_le : Y ≤ Omega (R ⧸ S) p 1 := by rw [hY_def]; exact Subgroup.map_subtype_le _
  have hYinv : IsAInvariant (quotientMulAutHom hS) Y :=
    isAInvariant_map_subtype_of_restrict hEinv hHc_inv
  have hpWg_map : pWg.map (Omega (R ⧸ S) p 1).subtype = W' := by
    rw [hpWg_def, Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype,
      inf_eq_right.mpr hWΩ]
  have hYW_inf : Y ⊓ W' = ⊥ := by
    rw [hY_def, ← hpWg_map,
      ← Subgroup.map_inf _ _ _ (Omega (R ⧸ S) p 1).subtype_injective,
      inf_comm, hinf_g, Subgroup.map_bot]
  have hYW_sup : Y ⊔ W' = Omega (R ⧸ S) p 1 := by
    rw [hY_def, ← hpWg_map, ← Subgroup.map_sup, sup_comm, hsup_g, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  refine ⟨Y.comap (QuotientGroup.mk' S), ?_, isAInvariant_comap_mk' hS hYinv, ?_, ?_, ?_⟩
  · intro s hs
    rw [Subgroup.mem_comap, QuotientGroup.coe_mk', (QuotientGroup.eq_one_iff s).mpr hs]
    exact Y.one_mem
  · rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective S)]; exact hY_le
  · rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective S)]; exact hYW_inf
  · rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective S)]; exact hYW_sup
end OddOrder.BG.Ch1_Preliminary
end
section
open scoped Pointwise commutatorElement
namespace OddOrder.BG.Ch1.OperatorQuotientAction
open OddOrder.Isaacs.Ch03 (IsAInvariant)
open OddOrder.Isaacs.Ch04
section RestrictSelf
theorem actionCommutator_toMulAutHom_map_subtype_map_inl
    {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {H : Subgroup G} (hH : IsAInvariant φ H) :
    ((actionCommutator hH.toMulAutHom).map H.subtype).map
        (SemidirectProduct.inl : G →* G ⋊[φ] A) =
      ⁅((SemidirectProduct.inl : G →* G ⋊[φ] A).comp H.subtype).range,
        (SemidirectProduct.inr : A →* G ⋊[φ] A).range⁆ := by
  set ψ : A →* MulAut H := hH.toMulAutHom with hψ
  let F : H ⋊[ψ] A →* G ⋊[φ] A :=
    SemidirectProduct.map H.subtype (MonoidHom.id A) (fun a => by
      ext h
      rfl)
  have hcomp : (SemidirectProduct.inl : G →* G ⋊[φ] A).comp H.subtype
      = F.comp (SemidirectProduct.inl : H →* H ⋊[ψ] A) :=
    (SemidirectProduct.map_comp_inl H.subtype (MonoidHom.id A) _).symm
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map]
  rw [actionCommutator_map_inl ψ]
  rw [Subgroup.map_commutator]
  congr 1
  ·
    ext x
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨h, by simp [F, SemidirectProduct.map_inl]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨(SemidirectProduct.inl : H →* H ⋊[ψ] A) h, ⟨h, rfl⟩, by
        simp [F, SemidirectProduct.map_inl]⟩
  ·
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, by simp [F, SemidirectProduct.map_inr]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(SemidirectProduct.inr : A →* H ⋊[ψ] A) a, ⟨a, rfl⟩, by
        simp [F, SemidirectProduct.map_inr]⟩
theorem actionCommutator_restrict_self_map_subtype_eq
    {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]
    {φ : A →* MulAut G}
    (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) :
    (actionCommutator (IsAInvariant.actionCommutator φ).toMulAutHom).map
        (actionCommutator φ).subtype = actionCommutator φ := by
  set N : Subgroup G := actionCommutator φ with hN_def
  have hN_inv : IsAInvariant φ N := IsAInvariant.actionCommutator φ
  apply Subgroup.map_injective (f := (SemidirectProduct.inl : G →* G ⋊[φ] A))
    SemidirectProduct.inl_injective
  rw [actionCommutator_toMulAutHom_map_subtype_map_inl hN_inv]
  have hN_inl : ((SemidirectProduct.inl : G →* G ⋊[φ] A).comp N.subtype).range
      = ⁅(SemidirectProduct.inl : G →* G ⋊[φ] A).range,
          (SemidirectProduct.inr : A →* G ⋊[φ] A).range⁆ := by
    rw [MonoidHom.range_comp, N.range_subtype, hN_def]
    exact actionCommutator_map_inl φ
  rw [hN_inl]
  rw [actionCommutator_map_inl φ]
  have h16b := iterCommutator_inl_inr_two_eq_one (φ := φ) hCop hSolv
  simpa only [iterCommutator_succ, iterCommutator_zero] using h16b
end RestrictSelf
end OddOrder.BG.Ch1.OperatorQuotientAction
end
section
namespace OddOrder.GroupTheory
open OddOrder.Isaacs.Ch04
variable {A G : Type*} [Group A]
theorem actionCommutator_eq_bot_of_omega1_le_fixedPoints
    [CommGroup G] [Finite A] [Finite G] {p : ℕ} [Fact p.Prime]
    (φ : A →* MulAut G) (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hG : IsPGroup p G)
    (htriv : Omega G p 1 ≤ Subgroup.fixedPointsOfMulAut φ) :
    actionCommutator φ = ⊥ := by
  classical
  have hinf : Subgroup.fixedPointsOfMulAut φ ⊓ actionCommutator φ = ⊥ :=
    fixedPoints_inf_actionCommutator_eq_bot_of_abelian φ hCop
  by_contra hH
  have hHne : Nontrivial (actionCommutator φ) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr hH
  have hHp : IsPGroup p (actionCommutator φ) := hG.to_subgroup _
  have : Fintype (actionCommutator φ) := Fintype.ofFinite _
  have hpH : p ∣ Nat.card (actionCommutator φ) := by
    rcases hHp.card_eq_or_dvd with h1 | hd
    · exact absurd h1 (by simpa using (Finite.one_lt_card (α := actionCommutator φ)).ne')
    · exact hd
  have hpH' : p ∣ Fintype.card (actionCommutator φ) := by rwa [Nat.card_eq_fintype_card] at hpH
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := actionCommutator φ) p hpH'
  have hxp : (x : G) ^ p = 1 := by
    have hxp1 : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
    exact_mod_cast hxp1
  have hx_ne : (x : G) ≠ 1 := by
    rw [Ne, OneMemClass.coe_eq_one]
    intro h; rw [h, orderOf_one] at hx; exact (Fact.out : p.Prime).ne_one hx.symm
  have hx_omega : (x : G) ∈ Omega G p 1 :=
    Omega.mem_of_pow_eq_one (by rw [pow_one]; exact hxp)
  have hx_inf : (x : G) ∈ Subgroup.fixedPointsOfMulAut φ ⊓ actionCommutator φ :=
    Subgroup.mem_inf.mpr ⟨htriv hx_omega, x.2⟩
  rw [hinf, Subgroup.mem_bot] at hx_inf
  exact hx_ne hx_inf
end OddOrder.GroupTheory
end
section
open scoped commutatorElement
namespace OddOrder.GroupTheory
structure IsExtraspecial (p : ℕ) (G : Type*) [Group G] : Prop where
  isPGroup : IsPGroup p G
  commutator_eq_center : commutator G = Subgroup.center G
  frattini_eq_center : frattini G = Subgroup.center G
  center_card : Nat.card (Subgroup.center G) = p
def IsSpecial (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsPGroup p G ∧
    (IsElementaryAbelian p G ∨
      (commutator G = Subgroup.center G ∧ frattini G = Subgroup.center G ∧
        (Subgroup.center G).IsElementaryAbelian p))
namespace IsExtraspecial
variable {p : ℕ} {G : Type*} [Group G]
theorem of_isSpecial_of_isCyclic_center [Finite G] [Fact p.Prime]
    (hsp : IsSpecial p G) (hnonab : ¬ IsElementaryAbelian p G)
    (hcyc : IsCyclic (Subgroup.center G)) :
    IsExtraspecial p G := by
  obtain ⟨hpg, hdisj⟩ := hsp
  rcases hdisj with helem | ⟨hcomm, hfrat, hZelem⟩
  · exact absurd helem hnonab
  have : Nontrivial G := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    exact hnonab ⟨fun x y => Subsingleton.elim _ _, fun x => Subsingleton.elim _ _⟩
  have hZnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have : IsCyclic (Subgroup.center G) := hcyc
  refine ⟨hpg, hcomm, hfrat, ?_⟩
  have hZea : IsElementaryAbelian p (Subgroup.center G) := hZelem
  have hdvd : Nat.card (Subgroup.center G) ∣ p := by
    rw [← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    exact hZea.pow_eq_one
  have hgt : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h1 | hp
  · omega
  · exact hp
end IsExtraspecial
end OddOrder.GroupTheory
end
section
open scoped BigOperators
namespace OddOrder
namespace RepresentationTheory
namespace EigenspaceUnderCyclicAction
open Polynomial
open scoped Function
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
private abbrev glInvEnd (g : LinearMap.GeneralLinearGroup F V) :
    Module.End F V :=
  g.toLinearEquiv.symm
abbrev cyclicEigenspace (epsilon : F) (g : Module.End F V) (i : ℕ) :
    Submodule F V :=
  g.eigenspace (epsilon ^ i)
noncomputable abbrev cyclicEigenspaceDim (epsilon : F) (g : Module.End F V)
    (i : ℕ) : ℕ :=
  Module.finrank F (cyclicEigenspace epsilon g i)
abbrev cyclicEigenspaceFin (epsilon : F) (g : Module.End F V) {h : ℕ}
    (i : Fin h) : Submodule F V :=
  cyclicEigenspace epsilon g i.1
abbrev cyclicEigenspaceFinFamily (epsilon : F) (g : Module.End F V) (h : ℕ) :
    Fin h → Submodule F V :=
  fun i => cyclicEigenspaceFin epsilon g i
noncomputable abbrev cyclicEigenspaceFinDim (epsilon : F) (g : Module.End F V)
    {h : ℕ} (i : Fin h) : ℕ :=
  cyclicEigenspaceDim epsilon g i.1
@[simp]
theorem mem_cyclicEigenspace_iff {epsilon : F} {g : Module.End F V}
    {i : ℕ} {v : V} :
    v ∈ cyclicEigenspace epsilon g i ↔ g v = (epsilon ^ i) • v := by
  simp [cyclicEigenspace]
@[simp]
theorem mem_cyclicEigenspaceFin_iff {epsilon : F} {g : Module.End F V}
    {h : ℕ} {i : Fin h} {v : V} :
    v ∈ cyclicEigenspaceFin epsilon g i ↔ g v = (epsilon ^ i.1) • v := by
  simp [cyclicEigenspaceFin]
theorem cyclicEigenspaceFin_iSupIndep {epsilon : F} {g : Module.End F V}
    {h : ℕ} (hepsilon : IsPrimitiveRoot epsilon h) :
    iSupIndep fun i : Fin h => cyclicEigenspaceFin epsilon g i := by
  have hinj : Function.Injective fun i : Fin h => epsilon ^ i.1 := by
    intro i j hij
    exact Fin.ext (hepsilon.pow_inj i.2 j.2 hij)
  simpa [cyclicEigenspaceFin, cyclicEigenspace, Function.comp_def] using
    (g.eigenspaces_iSupIndep.comp hinj)
def cyclicEndConj (g : LinearMap.GeneralLinearGroup F V) :
    Module.End F (Module.End F V) where
  toFun e := (g : Module.End F V) * e * glInvEnd g
  map_add' e f := by
    ext v
    simp [Module.End.mul_apply, map_add]
  map_smul' a e := by
    ext v
    simp [Module.End.mul_apply]
@[simp]
theorem cyclicEndConj_apply (g : LinearMap.GeneralLinearGroup F V)
    (e : Module.End F V) (v : V) :
    cyclicEndConj g e v = (g : Module.End F V) (e (glInvEnd g v)) := by
  rfl
abbrev cyclicEndConjEigenspace (epsilon : F)
    (g : LinearMap.GeneralLinearGroup F V) (i : ℕ) :
    Submodule F (Module.End F V) :=
  cyclicEigenspace epsilon (cyclicEndConj g) i
abbrev cyclicEndConjEigenspaceFin (epsilon : F)
    (g : LinearMap.GeneralLinearGroup F V) {h : ℕ} (i : Fin h) :
    Submodule F (Module.End F V) :=
  cyclicEndConjEigenspace epsilon g i.1
def cyclicEigenspaceFinUnion (epsilon : F) (g : Module.End F V) (h : ℕ) :
    Set V :=
  {v | ∃ i : Fin h, v ∈ cyclicEigenspaceFin epsilon g i}
theorem span_cyclicEigenspaceFinUnion_eq_iSup (epsilon : F) (g : Module.End F V)
    (h : ℕ) :
    Submodule.span F (cyclicEigenspaceFinUnion epsilon g h) =
      ⨆ i : Fin h, cyclicEigenspaceFin epsilon g i := by
  rw [Submodule.iSup_eq_span]
  congr 1
  ext v
  simp [cyclicEigenspaceFinUnion]
private theorem finset_sup_ker_aeval_eq_ker_aeval_prod_of_pairwise_coprime
    {ι : Type*} (s : Finset ι) (p : ι → Polynomial F)
    (g : Module.End F V)
    (hcop : (s : Set ι).Pairwise (IsCoprime on p)) :
    s.sup (fun i => LinearMap.ker (aeval g (p i))) =
      LinearMap.ker (aeval g (∏ i ∈ s, p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sup_empty, Finset.prod_empty, map_one]
      exact (LinearMap.ker_eq_bot.mpr (by intro x y h; simpa using h)).symm
  | insert a s ha ih =>
      have hcop_s : (s : Set ι).Pairwise (IsCoprime on p) := by
        exact hcop.mono (by intro i hi; exact Finset.mem_insert_of_mem hi)
      have hcop_prod : IsCoprime (p a) (∏ i ∈ s, p i) := by
        exact IsCoprime.prod_right (fun i hi => hcop (Finset.mem_insert_self a s)
          (Finset.mem_insert_of_mem hi) (by intro hai; exact ha (hai ▸ hi)))
      rw [Finset.sup_insert, Finset.prod_insert ha, ih hcop_s]
      exact Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime g hcop_prod
private theorem ker_sub_algebraMap_pow_eq_cyclicEigenspace {epsilon : F}
    {g : Module.End F V} {i : ℕ} :
    LinearMap.ker (g - (algebraMap F (Module.End F V)) epsilon ^ i) =
      cyclicEigenspace epsilon g i := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    mem_cyclicEigenspace_iff]
  have hpow : (((algebraMap F (Module.End F V)) epsilon) ^ i) v =
      (epsilon ^ i) • v := by
    rw [← map_pow, Module.algebraMap_end_apply]
  rw [hpow]
private theorem ker_aeval_X_sub_C_eq_cyclicEigenspace {epsilon : F}
    {g : Module.End F V} {i : ℕ} :
    LinearMap.ker (aeval g (Polynomial.X - Polynomial.C (epsilon ^ i))) =
      cyclicEigenspace epsilon g i := by
  simpa [map_sub, aeval_X, aeval_C] using
    (ker_sub_algebraMap_pow_eq_cyclicEigenspace (epsilon := epsilon) (g := g) (i := i))
private theorem finset_sup_ker_X_sub_C_powers_eq_ker_X_pow_sub_one
    {epsilon : F} {g : Module.End F V} {h : ℕ} [NeZero h]
    (hepsilon : IsPrimitiveRoot epsilon h) :
    (Finset.univ : Finset (Fin h)).sup
        (fun i => LinearMap.ker (aeval g (Polynomial.X - Polynomial.C (epsilon ^ i.1)))) =
      LinearMap.ker (aeval g (Polynomial.X ^ h - Polynomial.C (1 : F))) := by
  classical
  have hinj : Function.Injective fun i : Fin h => epsilon ^ i.1 := by
    intro i j hij
    exact Fin.ext (hepsilon.pow_inj i.2 j.2 hij)
  have hcop : ((Finset.univ : Finset (Fin h)) : Set (Fin h)).Pairwise
      (IsCoprime on fun i : Fin h => Polynomial.X - Polynomial.C (epsilon ^ i.1 : F)) := by
    exact Polynomial.pairwise_coprime_X_sub_C hinj |>.set_pairwise _
  have hsup := finset_sup_ker_aeval_eq_ker_aeval_prod_of_pairwise_coprime
    (F := F) (V := V) (Finset.univ : Finset (Fin h))
    (fun i : Fin h => Polynomial.X - Polynomial.C (epsilon ^ i.1 : F)) g hcop
  have hprod :
      (∏ i : Fin h, (Polynomial.X - Polynomial.C (epsilon ^ i.1 : F))) =
        Polynomial.X ^ h - Polynomial.C (1 : F) := by
    calc
      (∏ i : Fin h, (Polynomial.X - Polynomial.C (epsilon ^ i.1 : F)))
          = ∏ i ∈ Finset.range h, (Polynomial.X - Polynomial.C (epsilon ^ i : F)) := by
            simpa using (Fin.prod_univ_eq_prod_range
              (fun i => Polynomial.X - Polynomial.C (epsilon ^ i : F)) h)
      _ = Polynomial.X ^ h - Polynomial.C (1 : F) := by
            simpa using (X_pow_sub_C_eq_prod hepsilon (NeZero.pos h) (one_pow h)).symm
  rw [hprod] at hsup
  simpa using hsup
theorem cyclicEigenspaceFin_iSup_eq_top_of_pow_eq_one
    {epsilon : F} {g : Module.End F V} {h : ℕ} [NeZero h]
    (hepsilon : IsPrimitiveRoot epsilon h) (hgpow : g ^ h = 1) :
    (⨆ i : Fin h, cyclicEigenspaceFin epsilon g i) = ⊤ := by
  classical
  have hsup := finset_sup_ker_X_sub_C_powers_eq_ker_X_pow_sub_one
    (F := F) (V := V) (epsilon := epsilon) (g := g) (h := h) hepsilon
  rw [Finset.sup_univ_eq_iSup] at hsup
  have hker : LinearMap.ker (aeval g (Polynomial.X ^ h - Polynomial.C (1 : F))) = ⊤ := by
    have hae : aeval g (Polynomial.X ^ h - Polynomial.C (1 : F)) = 0 := by
      simp [hgpow]
    rw [hae, LinearMap.ker_zero]
  rw [hker] at hsup
  simpa [cyclicEigenspaceFin, ker_aeval_X_sub_C_eq_cyclicEigenspace,
    ker_sub_algebraMap_pow_eq_cyclicEigenspace] using hsup
theorem cyclicEigenspaceFin_isInternal_of_pow_eq_one
    {epsilon : F} {g : Module.End F V} {h : ℕ} [NeZero h]
    (hepsilon : IsPrimitiveRoot epsilon h) (hgpow : g ^ h = 1) :
    DirectSum.IsInternal fun i : Fin h => cyclicEigenspaceFin epsilon g i := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (cyclicEigenspaceFin_iSupIndep (F := F) (V := V) (g := g) hepsilon)
    (cyclicEigenspaceFin_iSup_eq_top_of_pow_eq_one (F := F) (V := V) hepsilon hgpow)
def cyclicHomBlockFin (epsilon : F) (g : Module.End F V) {h : ℕ}
    (i t : Fin h) : Submodule F (Module.End F V) where
  carrier :=
    {e | (∀ v : V, v ∈ cyclicEigenspaceFin epsilon g i →
          e v ∈ cyclicEigenspaceFin epsilon g t) ∧
      ∀ j : Fin h, j ≠ i → ∀ v : V,
        v ∈ cyclicEigenspaceFin epsilon g j → e v = 0}
  zero_mem' := by
    constructor
    · intro v hv
      simp
    · intro j hj v hv
      simp
  add_mem' := by
    intro e f he hf
    constructor
    · intro v hv
      exact (cyclicEigenspaceFin epsilon g t).add_mem (he.1 v hv) (hf.1 v hv)
    · intro j hj v hv
      rw [LinearMap.add_apply, he.2 j hj v hv, hf.2 j hj v hv, add_zero]
  smul_mem' := by
    intro a e he
    constructor
    · intro v hv
      exact (cyclicEigenspaceFin epsilon g t).smul_mem a (he.1 v hv)
    · intro j hj v hv
      rw [LinearMap.smul_apply, he.2 j hj v hv, smul_zero]
@[simp]
theorem mem_cyclicHomBlockFin_iff {epsilon : F} {g : Module.End F V}
    {h : ℕ} {i t : Fin h} {e : Module.End F V} :
    e ∈ cyclicHomBlockFin epsilon g i t ↔
      (∀ v : V, v ∈ cyclicEigenspaceFin epsilon g i →
        e v ∈ cyclicEigenspaceFin epsilon g t) ∧
      ∀ j : Fin h, j ≠ i → ∀ v : V,
        v ∈ cyclicEigenspaceFin epsilon g j → e v = 0 := by
  rfl
noncomputable def cyclicEigenspaceFinDecomposition
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h)) :
    V ≃ₗ[F] DirectSum (Fin h) (fun i => cyclicEigenspaceFinFamily epsilon g h i) :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (cyclicEigenspaceFinFamily epsilon g h)) hV).symm
noncomputable def cyclicHomBlockFinOfHom
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (i t : Fin h) :
    (cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t) →ₗ[F]
      Module.End F V where
  toFun φ :=
    (cyclicEigenspaceFin epsilon g t).subtype.comp <|
      φ.comp <|
        (DirectSum.component F (Fin h)
          (fun i => cyclicEigenspaceFinFamily epsilon g h i) i).comp
          (cyclicEigenspaceFinDecomposition hV).toLinearMap
  map_add' φ ψ := by
    ext v
    simp [LinearMap.add_apply]
  map_smul' a φ := by
    ext v
    simp [LinearMap.smul_apply]
@[simp]
theorem cyclicHomBlockFinOfHom_apply_of_mem_same
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    {i t : Fin h}
    (φ : cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t)
    {v : V} (hv : v ∈ cyclicEigenspaceFin epsilon g i) :
    cyclicHomBlockFinOfHom hV i t φ v = φ ⟨v, hv⟩ := by
  change
    ((φ ((cyclicEigenspaceFinDecomposition hV v) i) :
        cyclicEigenspaceFin epsilon g t) : V) = φ ⟨v, hv⟩
  rw [cyclicEigenspaceFinDecomposition]
  simp [DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem hV hv]
theorem cyclicHomBlockFinOfHom_apply_of_mem_ne
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    {i j t : Fin h} (hji : j ≠ i)
    (φ : cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t)
    {v : V} (hv : v ∈ cyclicEigenspaceFin epsilon g j) :
    cyclicHomBlockFinOfHom hV i t φ v = 0 := by
  change
    ((φ ((cyclicEigenspaceFinDecomposition hV v) i) :
        cyclicEigenspaceFin epsilon g t) : V) = 0
  rw [cyclicEigenspaceFinDecomposition]
  rw [DirectSum.IsInternal.ofBijective_coeLinearMap_of_mem_ne hV hji hv]
  simp
theorem cyclicHomBlockFinOfHom_mem
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    {i t : Fin h}
    (φ : cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t) :
    cyclicHomBlockFinOfHom hV i t φ ∈ cyclicHomBlockFin epsilon g i t := by
  rw [mem_cyclicHomBlockFin_iff]
  constructor
  · intro v hv
    rw [cyclicHomBlockFinOfHom_apply_of_mem_same hV φ hv]
    exact (φ ⟨v, hv⟩).2
  · intro j hji v hv
    exact cyclicHomBlockFinOfHom_apply_of_mem_ne hV hji φ hv
def cyclicHomBlockFinToHom
    {epsilon : F} {g : Module.End F V} {h : ℕ} (i t : Fin h) :
    cyclicHomBlockFin epsilon g i t →ₗ[F]
      (cyclicEigenspaceFin epsilon g i →ₗ[F]
        cyclicEigenspaceFin epsilon g t) where
  toFun e :=
    { toFun := fun v =>
        ⟨(e : Module.End F V) v, (mem_cyclicHomBlockFin_iff.mp e.2).1 v v.2⟩
      map_add' := by
        intro v w
        ext
        exact (e : Module.End F V).map_add v w
      map_smul' := by
        intro a v
        ext
        exact (e : Module.End F V).map_smul a v }
  map_add' e f := by
    ext v
    simp [LinearMap.add_apply]
  map_smul' a e := by
    ext v
    simp [LinearMap.smul_apply]
noncomputable def cyclicHomBlockFinOfHomLinear
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (i t : Fin h) :
    (cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t) →ₗ[F]
      cyclicHomBlockFin epsilon g i t :=
  (cyclicHomBlockFinOfHom hV i t).codRestrict
    (cyclicHomBlockFin epsilon g i t)
    (fun φ => cyclicHomBlockFinOfHom_mem hV φ)
@[simp]
theorem cyclicHomBlockFinToHom_ofHomLinear
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    {i t : Fin h}
    (φ : cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t) :
    cyclicHomBlockFinToHom i t (cyclicHomBlockFinOfHomLinear hV i t φ) = φ := by
  ext v
  change cyclicHomBlockFinOfHom hV i t φ (v : V) = (φ v : V)
  exact cyclicHomBlockFinOfHom_apply_of_mem_same hV φ v.2
theorem span_cyclicEigenspaceFinUnion_eq_top_of_isInternal
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h)) :
    Submodule.span F (cyclicEigenspaceFinUnion epsilon g h) = ⊤ := by
  rw [span_cyclicEigenspaceFinUnion_eq_iSup]
  simpa [cyclicEigenspaceFinFamily] using hV.submodule_iSup_eq_top
@[simp]
theorem cyclicHomBlockFinOfHomLinear_toHom
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    {i t : Fin h}
    (e : cyclicHomBlockFin epsilon g i t) :
    cyclicHomBlockFinOfHomLinear hV i t (cyclicHomBlockFinToHom i t e) = e := by
  apply Subtype.ext
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _
    (span_cyclicEigenspaceFinUnion_eq_top_of_isInternal hV)]
  intro v
  rcases v.2 with ⟨j, hvj⟩
  by_cases hji : j = i
  · subst hji
    change
      cyclicHomBlockFinOfHom hV j t (cyclicHomBlockFinToHom j t e) (v : V) =
        (e : Module.End F V) v
    rw [cyclicHomBlockFinOfHom_apply_of_mem_same hV
      (cyclicHomBlockFinToHom j t e) hvj]
    rfl
  · have hleft :
        ((cyclicHomBlockFinOfHomLinear hV i t
          (cyclicHomBlockFinToHom i t e) : Module.End F V) v) = 0 := by
      simpa [cyclicHomBlockFinOfHomLinear] using
        cyclicHomBlockFinOfHom_apply_of_mem_ne hV hji
          (cyclicHomBlockFinToHom i t e) hvj
    have hright : (e : Module.End F V) v = 0 :=
      (mem_cyclicHomBlockFin_iff.mp e.2).2 j hji v hvj
    rw [hleft, hright]
noncomputable def cyclicHomBlockFinLinearEquiv
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (i t : Fin h) :
    (cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t) ≃ₗ[F]
      cyclicHomBlockFin epsilon g i t :=
  { cyclicHomBlockFinOfHomLinear hV i t with
    invFun := cyclicHomBlockFinToHom i t
    left_inv := cyclicHomBlockFinToHom_ofHomLinear hV
    right_inv := cyclicHomBlockFinOfHomLinear_toHom hV }
theorem finrank_cyclicHomBlockFin
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    [FiniteDimensional F V]
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (i t : Fin h) :
    Module.finrank F (cyclicHomBlockFin epsilon g i t) =
      cyclicEigenspaceFinDim epsilon g i * cyclicEigenspaceFinDim epsilon g t := by
  rw [← (cyclicHomBlockFinLinearEquiv hV i t).finrank_eq]
  simpa [cyclicEigenspaceFinDim] using
    (Module.finrank_linearMap
      (R := F) (S := F)
      (M := cyclicEigenspaceFin epsilon g i)
      (N := cyclicEigenspaceFin epsilon g t))
noncomputable def cyclicHomBlockFinProjectionHom
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (i t : Fin h) :
    Module.End F V →ₗ[F]
      (cyclicEigenspaceFin epsilon g i →ₗ[F] cyclicEigenspaceFin epsilon g t) where
  toFun e :=
    (DirectSum.component F (Fin h)
      (fun i => cyclicEigenspaceFinFamily epsilon g h i) t).comp <|
      (cyclicEigenspaceFinDecomposition hV).toLinearMap.comp <|
        e.comp (cyclicEigenspaceFin epsilon g i).subtype
  map_add' e f := by
    ext v
    simp [LinearMap.add_apply]
  map_smul' a e := by
    ext v
    simp [LinearMap.smul_apply]
noncomputable def cyclicHomBlockFinProjection
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (i t : Fin h) :
    Module.End F V →ₗ[F] cyclicHomBlockFin epsilon g i t :=
  (cyclicHomBlockFinOfHomLinear hV i t).comp
    (cyclicHomBlockFinProjectionHom hV i t)
@[simp]
theorem cyclicHomBlockFinProjection_apply_of_mem_same
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    {i t : Fin h} (e : Module.End F V)
    {v : V} (hv : v ∈ cyclicEigenspaceFin epsilon g i) :
    (cyclicHomBlockFinProjection hV i t e : Module.End F V) v =
      ((cyclicEigenspaceFinDecomposition hV (e v)) t :
        cyclicEigenspaceFin epsilon g t) := by
  exact cyclicHomBlockFinOfHom_apply_of_mem_same hV
    (cyclicHomBlockFinProjectionHom hV i t e) hv
theorem cyclicHomBlockFinProjection_apply_of_mem_ne
    {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    {i j t : Fin h} (hji : j ≠ i) (e : Module.End F V)
    {v : V} (hv : v ∈ cyclicEigenspaceFin epsilon g j) :
    (cyclicHomBlockFinProjection hV i t e : Module.End F V) v = 0 :=
  cyclicHomBlockFinOfHom_apply_of_mem_ne hV hji
    (cyclicHomBlockFinProjectionHom hV i t e) hv
private theorem inv_mem_cyclicEigenspaceFin {epsilon : F}
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} {i : Fin h} {v : V}
    (hv : v ∈ cyclicEigenspaceFin epsilon (g : Module.End F V) i) :
    glInvEnd g v ∈
      cyclicEigenspaceFin epsilon (g : Module.End F V) i := by
  rw [mem_cyclicEigenspaceFin_iff] at hv ⊢
  have hleft :
      (g : Module.End F V) (glInvEnd g v) = v := by
    change g.toLinearEquiv (g.toLinearEquiv.symm v) = v
    exact g.toLinearEquiv.apply_symm_apply v
  have hright :
      glInvEnd g ((g : Module.End F V) v) = v := by
    change g.toLinearEquiv.symm (g.toLinearEquiv v) = v
    exact g.toLinearEquiv.symm_apply_apply v
  have hv_apply :
      glInvEnd g ((g : Module.End F V) v) =
          (epsilon ^ i.1) • glInvEnd g v := by
    rw [hv]
    simp [glInvEnd]
  calc
    (g : Module.End F V) (glInvEnd g v) = v := by
      exact hleft
    _ = (epsilon ^ i.1) • glInvEnd g v := by
      exact hright.symm.trans hv_apply
private theorem smul_inv_mem_eq_of_mem_cyclicEigenspaceFin {epsilon : F}
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} {i : Fin h} {v : V}
    (hv : v ∈ cyclicEigenspaceFin epsilon (g : Module.End F V) i) :
    (epsilon ^ i.1) • glInvEnd g v = v := by
  rw [mem_cyclicEigenspaceFin_iff] at hv
  have hright :
      glInvEnd g ((g : Module.End F V) v) = v := by
    change g.toLinearEquiv.symm (g.toLinearEquiv v) = v
    exact g.toLinearEquiv.symm_apply_apply v
  have hv_apply :
      glInvEnd g ((g : Module.End F V) v) = (epsilon ^ i.1) • glInvEnd g v := by
    rw [hv]
    simp [glInvEnd]
  calc
    (epsilon ^ i.1) • glInvEnd g v
        = glInvEnd g ((g : Module.End F V) v) := by
          exact hv_apply.symm
    _ = v := by
      exact hright
theorem cyclicEndConj_mem_cyclicHomBlockFin {epsilon : F}
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} {i t : Fin h}
    {e : Module.End F V}
    (he : e ∈ cyclicHomBlockFin epsilon (g : Module.End F V) i t) :
    cyclicEndConj g e ∈ cyclicHomBlockFin epsilon (g : Module.End F V) i t := by
  rw [mem_cyclicHomBlockFin_iff] at he ⊢
  constructor
  · intro v hv
    have hv_mem := hv
    rw [mem_cyclicEigenspaceFin_iff] at hv
    have hinv :
        glInvEnd g v ∈
          cyclicEigenspaceFin epsilon (g : Module.End F V) i :=
      inv_mem_cyclicEigenspaceFin hv_mem
    have himage := he.1 (glInvEnd g v) hinv
    have himage_eq := mem_cyclicEigenspaceFin_iff.mp himage
    rw [cyclicEndConj_apply, himage_eq]
    exact (cyclicEigenspaceFin epsilon (g : Module.End F V) t).smul_mem _ himage
  · intro j hj v hv
    have hinv :
        glInvEnd g v ∈
          cyclicEigenspaceFin epsilon (g : Module.End F V) j :=
      inv_mem_cyclicEigenspaceFin hv
    rw [cyclicEndConj_apply,
      he.2 j hj (glInvEnd g v) hinv,
      map_zero]
theorem smul_cyclicEndConj_apply_of_mem_cyclicHomBlockFin
    {epsilon : F} {g : LinearMap.GeneralLinearGroup F V} {h : ℕ}
    {i t : Fin h} {e : Module.End F V}
    (he : e ∈ cyclicHomBlockFin epsilon (g : Module.End F V) i t)
    {v : V} (hv : v ∈ cyclicEigenspaceFin epsilon (g : Module.End F V) i) :
    (epsilon ^ i.1) • cyclicEndConj g e v = (epsilon ^ t.1) • e v := by
  rw [mem_cyclicHomBlockFin_iff] at he
  have hinv :
      glInvEnd g v ∈
        cyclicEigenspaceFin epsilon (g : Module.End F V) i :=
    inv_mem_cyclicEigenspaceFin hv
  have hsource :
      (epsilon ^ i.1) • glInvEnd g v = v :=
    smul_inv_mem_eq_of_mem_cyclicEigenspaceFin hv
  have htarget := he.1 (glInvEnd g v) hinv
  rw [mem_cyclicEigenspaceFin_iff] at htarget
  have htarget_v := he.1 v hv
  rw [mem_cyclicEigenspaceFin_iff] at htarget_v
  calc
    (epsilon ^ i.1) • cyclicEndConj g e v
        = (g : Module.End F V)
            ((epsilon ^ i.1) •
              e (glInvEnd g v)) := by
          simp [cyclicEndConj_apply]
    _ = (g : Module.End F V) (e v) := by
          rw [← map_smul, hsource]
    _ = (epsilon ^ t.1) • e v := htarget_v
theorem smul_cyclicEndConj_eq_of_mem_cyclicHomBlockFin_of_span
    {epsilon : F} {g : LinearMap.GeneralLinearGroup F V} {h : ℕ}
    {i t : Fin h} {e : Module.End F V}
    (hspan : Submodule.span F
      (cyclicEigenspaceFinUnion epsilon (g : Module.End F V) h) = ⊤)
    (he : e ∈ cyclicHomBlockFin epsilon (g : Module.End F V) i t) :
    (epsilon ^ i.1) • cyclicEndConj g e = (epsilon ^ t.1) • e := by
  rw [Submodule.linearMap_eq_iff_of_span_eq_top _ _ hspan]
  intro v
  rcases v.2 with ⟨j, hvj⟩
  by_cases hji : j = i
  · subst hji
    exact smul_cyclicEndConj_apply_of_mem_cyclicHomBlockFin he hvj
  · rw [mem_cyclicHomBlockFin_iff] at he
    have hconj := (mem_cyclicHomBlockFin_iff.mp
      (cyclicEndConj_mem_cyclicHomBlockFin he)).2 j hji v hvj
    have hezero := he.2 j hji v hvj
    simp [hconj, hezero]
theorem cyclicEndConj_eq_smul_ratio_of_mem_cyclicHomBlockFin_of_span
    {epsilon : F} (hepsilon_ne_zero : epsilon ≠ 0)
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ}
    {i t : Fin h} {e : Module.End F V}
    (hspan : Submodule.span F
      (cyclicEigenspaceFinUnion epsilon (g : Module.End F V) h) = ⊤)
    (he : e ∈ cyclicHomBlockFin epsilon (g : Module.End F V) i t) :
    cyclicEndConj g e = ((epsilon ^ t.1) / (epsilon ^ i.1)) • e := by
  have hscalar :=
    smul_cyclicEndConj_eq_of_mem_cyclicHomBlockFin_of_span
      (g := g) (i := i) (t := t) hspan he
  have hi : epsilon ^ i.1 ≠ 0 := pow_ne_zero _ hepsilon_ne_zero
  calc
    cyclicEndConj g e
        = (epsilon ^ i.1)⁻¹ • ((epsilon ^ i.1) • cyclicEndConj g e) := by
          rw [smul_smul, inv_mul_cancel₀ hi, one_smul]
    _ = (epsilon ^ i.1)⁻¹ • ((epsilon ^ t.1) • e) := by
          rw [hscalar]
    _ = ((epsilon ^ t.1) / (epsilon ^ i.1)) • e := by
          rw [smul_smul, div_eq_mul_inv, mul_comm]
theorem cyclicHomBlockFin_le_cyclicEndConjEigenspace_of_ratio
    {epsilon : F} (hepsilon_ne_zero : epsilon ≠ 0)
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} {i t : Fin h} {m : ℕ}
    (hspan : Submodule.span F
      (cyclicEigenspaceFinUnion epsilon (g : Module.End F V) h) = ⊤)
    (hratio : (epsilon ^ t.1) / (epsilon ^ i.1) = epsilon ^ m) :
    cyclicHomBlockFin epsilon (g : Module.End F V) i t ≤
      cyclicEndConjEigenspace epsilon g m := by
  intro e he
  rw [mem_cyclicEigenspace_iff]
  rw [cyclicEndConj_eq_smul_ratio_of_mem_cyclicHomBlockFin_of_span
    hepsilon_ne_zero hspan he, hratio]
theorem cyclicHomBlockFin_le_cyclicEndConjEigenspace_of_modEq
    {epsilon : F} (hepsilon_ne_zero : epsilon ≠ 0)
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} {i t : Fin h} {m : ℕ}
    (hspan : Submodule.span F
      (cyclicEigenspaceFinUnion epsilon (g : Module.End F V) h) = ⊤)
    (hperiod : epsilon ^ h = 1) (hmod : i.1 + m ≡ t.1 [MOD h]) :
    cyclicHomBlockFin epsilon (g : Module.End F V) i t ≤
      cyclicEndConjEigenspace epsilon g m := by
  refine cyclicHomBlockFin_le_cyclicEndConjEigenspace_of_ratio
    hepsilon_ne_zero hspan ?_
  have hi : epsilon ^ i.1 ≠ 0 := pow_ne_zero _ hepsilon_ne_zero
  have hpow : epsilon ^ (i.1 + m) = epsilon ^ t.1 :=
    pow_eq_pow_of_modEq hmod hperiod
  have hmul : epsilon ^ i.1 * epsilon ^ m = epsilon ^ t.1 := by
    simpa [pow_add] using hpow
  calc
    (epsilon ^ t.1) / (epsilon ^ i.1)
        = (epsilon ^ i.1 * epsilon ^ m) * (epsilon ^ i.1)⁻¹ := by
          rw [hmul, div_eq_mul_inv]
    _ = epsilon ^ m := by
          rw [mul_assoc, mul_comm (epsilon ^ m) ((epsilon ^ i.1)⁻¹), ← mul_assoc,
            mul_inv_cancel₀ hi, one_mul]
end EigenspaceUnderCyclicAction
end RepresentationTheory
end OddOrder
end
section
open scoped TensorProduct
namespace OddOrder.RepresentationTheory
universe uFrobeniusL uFrobeniusV uFrobeniusW
noncomputable def baseChangeRepresentation
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K]
    (ρ : Representation F G V) :
    Representation K G (TensorProduct F K V) where
  toFun g := TensorProduct.AlgebraTensorModule.map (R := F) (A := K)
    (M := K) (N := V) (P := K) (Q := V)
    (LinearMap.id : K →ₗ[K] K) (ρ g)
  map_one' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp
  map_mul' g h := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp [map_mul]
@[simp]
theorem baseChangeRepresentation_apply_tmul
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K]
    (ρ : Representation F G V) (g : G) (a : K) (v : V) :
    baseChangeRepresentation K ρ g (a ⊗ₜ[F] v) = a ⊗ₜ[F] ρ g v := by
  simp [baseChangeRepresentation]
private noncomputable def invariantsObstruction
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] (ρ : Representation F G V) :
    V →ₗ[F] (G → V) :=
  LinearMap.pi (fun g => ρ g - LinearMap.id)
private theorem ker_invariantsObstruction
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V] (ρ : Representation F G V) :
    LinearMap.ker (invariantsObstruction ρ) = Representation.invariants ρ := by
  ext v
  rw [LinearMap.mem_ker, Representation.mem_invariants, funext_iff]
  refine forall_congr' (fun g => ?_)
  simp [invariantsObstruction, LinearMap.pi_apply, LinearMap.sub_apply, sub_eq_zero]
theorem invariants_baseChangeRepresentation_eq_bot
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K]
    (ρ : Representation F G V) (h : Representation.invariants ρ = ⊥) :
    Representation.invariants (baseChangeRepresentation K ρ) = ⊥ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set ρ' := baseChangeRepresentation K ρ with hρ'
  have hinj : Function.Injective (invariantsObstruction ρ) := by
    rw [← LinearMap.ker_eq_bot, ker_invariantsObstruction, h]
  have hlt : Function.Injective (LinearMap.lTensor K (invariantsObstruction ρ)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hinj
  have hcompat : ∀ x : TensorProduct F K V,
      invariantsObstruction ρ' x
        = TensorProduct.piRight F K K (fun _ : G => V)
            (LinearMap.lTensor K (invariantsObstruction ρ) x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
        funext g
        simp [invariantsObstruction, hρ', LinearMap.pi_apply, LinearMap.sub_apply,
          baseChangeRepresentation_apply_tmul, LinearMap.lTensor_tmul,
          TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, TensorProduct.tmul_sub]
    | add x y hx hy => simp [map_add, hx, hy]
  have hinj' : Function.Injective (invariantsObstruction ρ') := by
    have hfun : (invariantsObstruction ρ' : TensorProduct F K V → (G → TensorProduct F K V))
        = (TensorProduct.piRight F K K (fun _ : G => V)) ∘
            (LinearMap.lTensor K (invariantsObstruction ρ)) := funext hcompat
    rw [show ⇑(invariantsObstruction ρ') = _ from hfun]
    exact (TensorProduct.piRight F K K (fun _ : G => V)).injective.comp hlt
  rw [← ker_invariantsObstruction ρ', LinearMap.ker_eq_bot.mpr hinj']
@[simp]
theorem baseChangeRepresentation_comp
    {F : Type*} [Field F] {G H : Type*} [Group G] [Group H]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K]
    (ρ : Representation F G V) (φ : H →* G) :
    baseChangeRepresentation K (ρ.comp φ) = (baseChangeRepresentation K ρ).comp φ := rfl
universe uBaseChangeF uBaseChangeK uBaseChangeC uBaseChangeV uBaseChangeW
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.BG.Ch1.S04
open OddOrder.BG.Ch1.S02
section CommutatorPowerIdentities
open scoped commutatorElement
variable {K : Type*} [Group K]
private theorem conj_pow_eq_commutator_pow_mul_of_central {x y : K}
    (hz : ⁅x, y⁆ ∈ Subgroup.center K) (n : ℕ) :
    x ^ n * y * (x⁻¹) ^ n = ⁅x, y⁆ ^ n * y := by
  have hbase : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
  have hcomm_x : Commute x ⁅x, y⁆ := Subgroup.mem_center_iff.mp hz x
  set z := ⁅x, y⁆ with hz_def
  induction n with
  | zero => simp
  | succ k ih =>
    have hxk : x * z ^ k = z ^ k * x := (hcomm_x.pow_right k).eq
    calc x ^ (k + 1) * y * (x⁻¹) ^ (k + 1)
        = x * (x ^ k * y * (x⁻¹) ^ k) * x⁻¹ := by
          rw [pow_succ', pow_succ]; simp only [mul_assoc]
      _ = x * (z ^ k * y) * x⁻¹ := by rw [ih]
      _ = (x * z ^ k) * (y * x⁻¹) := by rw [mul_assoc, mul_assoc, mul_assoc]
      _ = (z ^ k * x) * (y * x⁻¹) := by rw [hxk]
      _ = z ^ k * (x * y * x⁻¹) := by rw [mul_assoc, mul_assoc]
      _ = z ^ k * (z * y) := by rw [hbase]
      _ = z ^ (k + 1) * y := by rw [pow_succ]; rw [mul_assoc]
theorem commutatorElement_pow_left_of_central {x y : K}
    (hz : ⁅x, y⁆ ∈ Subgroup.center K) (n : ℕ) :
    ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  rw [commutatorElement_def, ← inv_pow, mul_assoc (x ^ n) y,
    show x ^ n * (y * (x⁻¹) ^ n) = x ^ n * y * (x⁻¹) ^ n by group,
    conj_pow_eq_commutator_pow_mul_of_central hz n]
  group
theorem commutatorElement_pow_right_of_central {x y : K}
    (hz : ⁅x, y⁆ ∈ Subgroup.center K) (n : ℕ) :
    ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  have hz' : ⁅y, x⁆ ∈ Subgroup.center K := by
    rw [← commutatorElement_inv]; exact (Subgroup.center K).inv_mem hz
  have h := commutatorElement_pow_left_of_central hz' n
  rw [← commutatorElement_inv, h, ← commutatorElement_inv, inv_pow, inv_inv]
end CommutatorPowerIdentities
end OddOrder.BG.Ch1.S04
end
section
open scoped Pointwise commutatorElement
namespace OddOrder.BG.Ch1.S04
open OddOrder.Isaacs.Ch03 (IsAInvariant)
open OddOrder.Isaacs.Ch04
open OddOrder.GroupTheory
open OddOrder.Isaacs.Ch03.IsAInvariant
  (quotientMulAutHom quotientMulAutHom_apply_mk' quotientMulAutHom_apply)
open OddOrder.BG.Ch1.S01 (coprime_actsTrivially_of_normal_and_quotient)
open OddOrder.BG.Ch1.OperatorQuotientAction (actionCommutator_restrict_self_map_subtype_eq)
open OddOrder.BG.Ch1_Preliminary (isAInvariant_comap_mk' isAInvariant_map_mk'
  pow_eq_one_of_mem_omega_one_of_comm exists_aInvariant_complement_in_omega1_quotient
  isAInvariant_map_subtype_of_restrict)
variable {A P : Type*} [Group A] [Group P] [Finite A] [Finite P] {p : ℕ} [Fact p.Prime]
private def fixerSubgroup (φ : A →* MulAut P) {N : Subgroup P} (hN : IsAInvariant φ N) :
    Subgroup A where
  carrier := {a : A | ∀ n ∈ N, (φ a) n = n}
  one_mem' := fun n _ => by rw [map_one]; rfl
  mul_mem' := fun {a b} ha hb n hn => by
    rw [map_mul, MulAut.mul_apply, hb n hn]; exact ha n hn
  inv_mem' := fun {a} ha n hn => by
    have h := ha ((φ a)⁻¹ n) (hN.inv_smul_mem a hn)
    rw [MulAut.apply_inv_self] at h
    rw [map_inv]; exact h.symm
omit [Finite A] [Finite P] in
private theorem fixerSubgroup_normal (φ : A →* MulAut P) {N : Subgroup P}
    (hN : IsAInvariant φ N) : (fixerSubgroup φ hN).Normal where
  conj_mem := by
    intro x hx c n hn
    rw [map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply,
      hx ((φ c)⁻¹ n) (hN.inv_smul_mem c hn), MulAut.apply_inv_self]
omit [Finite A] [Finite P] in
private theorem isAInvariant_actionCommutator_comp (φ : A →* MulAut P) {B : Subgroup A}
    [hBN : B.Normal] : IsAInvariant φ (actionCommutator (φ.comp B.subtype)) := by
  apply IsAInvariant.closure_of_invariant_set
  have key : ∀ (a : A) (g : P) (β : B), (φ a) (g * ((φ.comp B.subtype) β) g⁻¹) =
      (φ a) g * ((φ.comp B.subtype) (⟨a * ↑β * a⁻¹, hBN.conj_mem β β.2 a⟩ : B)) ((φ a) g)⁻¹ := by
    intro a g β
    change (φ a) (g * (φ ↑β) g⁻¹) = (φ a) g * (φ (a * ↑β * a⁻¹)) ((φ a) g)⁻¹
    rw [map_mul (φ a)]
    congr 1
    rw [show ((φ a) g)⁻¹ = (φ a) g⁻¹ from (map_inv (φ a) g).symm,
      show (φ (a * ↑β * a⁻¹)) = (φ a) * (φ ↑β) * (φ a)⁻¹ from by rw [map_mul, map_mul, map_inv],
      MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
  have hsub : ∀ a : A,
      (φ a) '' {x : P | ∃ g : P, ∃ β : B, x = g * ((φ.comp B.subtype) β) g⁻¹} ⊆
        {x : P | ∃ g : P, ∃ β : B, x = g * ((φ.comp B.subtype) β) g⁻¹} := by
    rintro a _ ⟨_, ⟨g, β, rfl⟩, rfl⟩
    exact ⟨(φ a) g, ⟨a * ↑β * a⁻¹, hBN.conj_mem β β.2 a⟩, key a g β⟩
  intro a
  refine Set.Subset.antisymm (hsub a) (fun s hs => ⟨(φ a⁻¹) s, hsub a⁻¹ ⟨s, hs, rfl⟩, ?_⟩)
  rw [show (φ a⁻¹) = (φ a)⁻¹ from map_inv φ a, MulAut.apply_inv_self]
theorem acts_trivially_of_trivial_on_normal_quotient
    (φ : A →* MulAut P) (hP : IsPGroup p P) (hCop : Nat.Coprime (Nat.card A) (Nat.card P))
    {ψ : A} {N : Subgroup P} [N.Normal] (hN : IsAInvariant φ N)
    (hfix : ∀ n ∈ N, (φ ψ) n = n) (hquot : ∀ g : P, (φ ψ) g * g⁻¹ ∈ N) :
    ∀ g : P, (φ ψ) g = g := by
  have : Group.IsNilpotent P := hP.isNilpotent
  have : Group.IsSolvable P := inferInstance
  set C : Subgroup A := Subgroup.zpowers ψ with hC_def
  set φC : C →* MulAut P := φ.comp C.subtype with hφC_def
  have hψC : ψ ∈ C := Subgroup.mem_zpowers ψ
  have hN_C : IsAInvariant φC N := fun c => hN (c : A)
  have hCcop : Nat.Coprime (Nat.card C) (Nat.card P) :=
    hCop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card C)
  have hC_fix : C ≤ fixerSubgroup φ hN := by
    rw [hC_def, Subgroup.zpowers_le]; exact hfix
  have hψ_ker : ψ ∈ (quotientMulAutHom hN).ker := by
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro q
    refine QuotientGroup.induction_on q ?_
    intro g
    rw [MulAut.one_apply, quotientMulAutHom_apply, QuotientGroup.eq_iff_div_mem,
      div_eq_mul_inv]
    exact hquot g
  have hC_ker : C ≤ (quotientMulAutHom hN).ker := by
    rw [hC_def, Subgroup.zpowers_le]; exact hψ_ker
  have hconc : ∀ c : C, ∀ g : P, (φC c) g = g :=
    coprime_actsTrivially_of_normal_and_quotient hCcop (Or.inr ‹Group.IsSolvable P›) hN_C
      (fun c n hn => hC_fix c.2 n hn)
      (fun c g => by
        have hck := hC_ker c.2
        rw [MonoidHom.mem_ker] at hck
        have happ := congrArg (fun (f : MulAut (P ⧸ N)) => f (g : P ⧸ N)) hck
        simp only [quotientMulAutHom_apply, MulAut.one_apply] at happ
        refine ⟨g⁻¹ * (φ (c : A)) g, ?_, by change (φ (c : A)) g = g * (g⁻¹ * (φ (c : A)) g); group⟩
        rw [← QuotientGroup.eq]
        exact happ.symm)
  exact fun g => hconc ⟨ψ, hψC⟩ g
theorem isSpecial_of_pprimeAction_trivialOnProper
    (φ : A →* MulAut P) (hP : IsPGroup p P)
    (hCop : Nat.Coprime (Nat.card A) (Nat.card P))
    {ψ : A}
    (hψ_ntriv : ¬ ∀ g : P, (φ ψ) g = g)
    (hψ_proper : ∀ N : Subgroup P, N.Normal → IsAInvariant φ N → N ≠ ⊤ →
        ∀ n ∈ N, (φ ψ) n = n) :
    commutator P ≤ Subgroup.center P ∧
    IsElementaryAbelian p (P ⧸ commutator P) ∧
    (∀ N : Subgroup P, IsAInvariant φ N → commutator P ≤ N →
        N = commutator P ∨ N = ⊤) ∧
    (∃ g : P, (φ ψ) g * g⁻¹ ∉ commutator P) ∧
    IsSpecial p P := by
  classical
  have : Group.IsNilpotent P := hP.isNilpotent
  have hPntriv : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hψ_ntriv fun g => Subsingleton.elim _ _
  have hP'_inv : IsAInvariant φ (commutator P) := IsAInvariant.commutator_self φ
  have hP'_ne_top : commutator P ≠ ⊤ :=
    (commutator_lt_self_of_isNilpotent_ambient (E := ⊤) (F := ⊤) bot_lt_top.ne').ne
  have hψP' : ∀ n ∈ commutator P, (φ ψ) n = n :=
    hψ_proper (commutator P) inferInstance hP'_inv hP'_ne_top
  have hψ_ntriv_bar : ∃ g : P, (φ ψ) g * g⁻¹ ∉ commutator P := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hψ_ntriv (acts_trivially_of_trivial_on_normal_quotient φ hP hCop hP'_inv hψP' h)
  have hP'_normal : (commutator P).Normal := inferInstance
  have hPbar_comm : ∀ x y : P ⧸ commutator P, x * y = y * x :=
    isMulCommutative_iff.mp
      ((Subgroup.Normal.quotient_commutative_iff_commutator_le
        (N := commutator P)).mpr le_rfl)
  let hPbar_cg : CommGroup (P ⧸ commutator P) :=
    { (inferInstance : Group (P ⧸ commutator P)) with mul_comm := hPbar_comm }
  have hPbar_pgroup : IsPGroup p (P ⧸ commutator P) := hP.to_quotient _
  set φbar : A →* MulAut (P ⧸ commutator P) := quotientMulAutHom hP'_inv with hφbar_def
  have hψbar_ntriv : ¬ ∀ q : P ⧸ commutator P, (φbar ψ) q = q := by
    intro h
    obtain ⟨g, hg⟩ := hψ_ntriv_bar
    refine hg ?_
    have hgq := h (g : P ⧸ commutator P)
    rw [hφbar_def, quotientMulAutHom_apply] at hgq
    rwa [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv] at hgq
  have hψ_triv_proper_bar : ∀ Y : Subgroup (P ⧸ commutator P), IsAInvariant φbar Y → Y ≠ ⊤ →
      ∀ q ∈ Y, (φbar ψ) q = q := by
    intro Y hY hYne q hq
    set Q := Y.comap (QuotientGroup.mk' (commutator P)) with hQ_def
    have hQinv : IsAInvariant φ Q := isAInvariant_comap_mk' hP'_inv hY
    have : Y.Normal := inferInstance
    have : Q.Normal := inferInstance
    have hsurj := QuotientGroup.mk'_surjective (commutator P)
    have hQne : Q ≠ ⊤ := by
      intro hQtop
      exact hYne (Subgroup.comap_injective hsurj (hQtop.trans (Subgroup.comap_top _).symm))
    have hψQ := hψ_proper Q ‹Q.Normal› hQinv hQne
    obtain ⟨g, rfl⟩ := hsurj q
    have hgQ : g ∈ Q := by rw [hQ_def, Subgroup.mem_comap]; exact hq
    rw [hφbar_def, quotientMulAutHom_apply_mk', hψQ g hgQ]
  have : Group.IsSolvable P := inferInstance
  have hPbar_elemab : IsElementaryAbelian p (P ⧸ commutator P) := by
    have hOmega_top : Omega (P ⧸ commutator P) p 1 = ⊤ := by
      by_contra hne
      have hOmega_inv : IsAInvariant φbar (Omega (P ⧸ commutator P) p 1) :=
        IsAInvariant.of_characteristic φbar
      have hψ_triv_omega : ∀ q ∈ Omega (P ⧸ commutator P) p 1, (φbar ψ) q = q :=
        hψ_triv_proper_bar _ hOmega_inv hne
      set C : Subgroup A := Subgroup.zpowers ψ with hC_def
      set φbarC : C →* MulAut (P ⧸ commutator P) := φbar.comp C.subtype with hφbarC_def
      have hCcop : Nat.Coprime (Nat.card C) (Nat.card (P ⧸ commutator P)) :=
        (hCop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card C)).coprime_dvd_right
          (Subgroup.card_quotient_dvd_card _)
      have htriv : Omega (P ⧸ commutator P) p 1 ≤ Subgroup.fixedPointsOfMulAut φbarC := by
        have hC_fix : C ≤ fixerSubgroup φbar hOmega_inv := by
          rw [hC_def, Subgroup.zpowers_le]; exact hψ_triv_omega
        intro q hq
        rw [Subgroup.mem_fixedPointsOfMulAut]
        exact fun c => hC_fix c.2 q hq
      have hbot : actionCommutator φbarC = ⊥ :=
        actionCommutator_eq_bot_of_omega1_le_fixedPoints φbarC hCcop hPbar_pgroup htriv
      rw [actionCommutator_eq_bot_iff_acts_trivially] at hbot
      exact hψbar_ntriv fun q => hbot ⟨ψ, Subgroup.mem_zpowers ψ⟩ q
    refine ⟨hPbar_comm, fun x => ?_⟩
    apply pow_eq_one_of_mem_omega_one_of_comm hPbar_comm
    rw [hOmega_top]; exact Subgroup.mem_top x
  have hOmega_top : Omega (P ⧸ commutator P) p 1 = ⊤ := by
    rw [eq_top_iff]
    intro q _
    exact Omega.mem_of_pow_eq_one (by simpa using hPbar_elemab.pow_eq_one q)
  have h_indecomp : ∀ W₁ W₂ : Subgroup (P ⧸ commutator P),
      IsAInvariant φbar W₁ → IsAInvariant φbar W₂ →
      W₁ ⊓ W₂ = ⊥ → W₁ ⊔ W₂ = ⊤ → W₁ = ⊥ ∨ W₂ = ⊥ := by
    intro W₁ W₂ h1 h2 hinf hsup
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hW1, hW2⟩ := hcon
    have hW1ne : W₁ ≠ ⊤ := fun ht => hW2 (by rw [ht, top_inf_eq] at hinf; exact hinf)
    have hW2ne : W₂ ≠ ⊤ := fun ht => hW1 (by rw [ht, inf_top_eq] at hinf; exact hinf)
    have ht1 := hψ_triv_proper_bar W₁ h1 hW1ne
    have ht2 := hψ_triv_proper_bar W₂ h2 hW2ne
    apply hψbar_ntriv
    intro q
    have hq : q ∈ W₁ ⊔ W₂ := hsup ▸ Subgroup.mem_top q
    rw [Subgroup.sup_eq_closure] at hq
    induction hq using Subgroup.closure_induction with
    | mem w hw => rcases hw with hw | hw
                  · exact ht1 w hw
                  · exact ht2 w hw
    | one => exact map_one (φbar ψ)
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    | inv a _ ha => rw [map_inv, ha]
  have h_irred : ∀ N : Subgroup P, IsAInvariant φ N → commutator P ≤ N →
      N = commutator P ∨ N = ⊤ := by
    intro N hN_inv hP'_le_N
    have hpP : p ∣ Nat.card P := by
      rcases hP.card_eq_or_dvd with h1 | hd
      · exact absurd h1 (by simpa using (Finite.one_lt_card (α := P)).ne')
      · exact hd
    set Nbar := N.map (QuotientGroup.mk' (commutator P)) with hNbar_def
    have hNbar_inv : IsAInvariant φbar Nbar := isAInvariant_map_mk' hP'_inv hN_inv
    have hNΩ : Nbar ≤ Omega (P ⧸ commutator P) p 1 := by rw [hOmega_top]; exact le_top
    obtain ⟨X, _hP'X, hXinv, _hXΩ, hXinf, hXsup⟩ :=
      exists_aInvariant_complement_in_omega1_quotient hpP hCop hP'_inv hPbar_comm hN_inv hNΩ
    set Xbar := X.map (QuotientGroup.mk' (commutator P)) with hXbar_def
    have hXbar_inv : IsAInvariant φbar Xbar := isAInvariant_map_mk' hP'_inv hXinv
    have hinf : Nbar ⊓ Xbar = ⊥ := by rw [inf_comm]; exact hXinf
    have hsup : Nbar ⊔ Xbar = ⊤ := by rw [sup_comm, hXsup, hOmega_top]
    rcases h_indecomp Nbar Xbar hNbar_inv hXbar_inv hinf hsup with hNbot | hXbot
    ·
      left
      have hle : N ≤ commutator P := by
        rw [← QuotientGroup.ker_mk' (commutator P)]
        intro n hn
        rw [MonoidHom.mem_ker]
        have hmem : (QuotientGroup.mk' (commutator P)) n ∈ Nbar :=
          Subgroup.mem_map_of_mem _ hn
        rw [hNbot, Subgroup.mem_bot] at hmem
        exact hmem
      exact le_antisymm hle hP'_le_N
    ·
      right
      have hNbar_top : Nbar = ⊤ := by rw [← hsup, hXbot, sup_bot_eq]
      rw [eq_top_iff]
      intro g _
      have hg : (g : P ⧸ commutator P) ∈ Nbar := hNbar_top ▸ Subgroup.mem_top _
      obtain ⟨n, hnN, hn⟩ := hg
      have hng : n⁻¹ * g ∈ commutator P := by
        rw [← QuotientGroup.eq]; exact hn
      have hgeq : g = n * (n⁻¹ * g) := by group
      rw [hgeq]
      exact N.mul_mem hnN (hP'_le_N hng)
  have h_i : commutator P ≤ Subgroup.center P := by
    set B : Subgroup A := fixerSubgroup φ hP'_inv with hB_def
    have hB_normal : B.Normal := fixerSubgroup_normal φ hP'_inv
    have hψB : ψ ∈ B := hψP'
    set φB : B →* MulAut P := φ.comp B.subtype with hφB_def
    have hPB_top : actionCommutator φB = ⊤ := by
      have hH_inv : IsAInvariant φ (actionCommutator φB) := isAInvariant_actionCommutator_comp φ
      have hH_normal : (actionCommutator φB).Normal := actionCommutator.normal φB
      by_contra hHne
      by_cases hHP' : actionCommutator φB ≤ commutator P
      ·
        have hBcop : Nat.Coprime (Nat.card B) (Nat.card P) :=
          hCop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card B)
        have hInner_bot :
            actionCommutator (IsAInvariant.actionCommutator φB).toMulAutHom = ⊥ := by
          rw [actionCommutator_eq_bot_iff_acts_trivially]
          intro b h
          apply Subtype.ext
          change (φ ↑b) (h : P) = (h : P)
          exact b.2 (h : P) (hHP' h.2)
        have hHbot : actionCommutator φB = ⊥ := by
          have h36 := actionCommutator_restrict_self_map_subtype_eq (φ := φB) hBcop
            (Or.inr ‹Group.IsSolvable P›)
          rw [hInner_bot, Subgroup.map_bot] at h36
          exact h36.symm
        rw [actionCommutator_eq_bot_iff_acts_trivially] at hHbot
        exact hψ_ntriv fun g => hHbot ⟨ψ, hψB⟩ g
      ·
        set N := actionCommutator φB ⊔ commutator P with hN_def
        have hN_inv : IsAInvariant φ N := hH_inv.sup hP'_inv
        rcases h_irred N hN_inv le_sup_right with hNP' | hNtop
        · exact hHP' (le_trans le_sup_left hNP'.le)
        · have hψH : ∀ n ∈ actionCommutator φB, (φ ψ) n = n :=
            hψ_proper _ hH_normal hH_inv hHne
          apply hψ_ntriv
          intro g
          have hgN : g ∈ N := hNtop ▸ Subgroup.mem_top g
          rw [hN_def, Subgroup.sup_eq_closure] at hgN
          induction hgN using Subgroup.closure_induction with
          | mem w hw => rcases hw with hw | hw
                        · exact hψH w hw
                        · exact hψP' w hw
          | one => exact map_one (φ ψ)
          | mul a b _ _ ha hb => rw [map_mul, ha, hb]
          | inv a _ ha => rw [map_inv, ha]
    set H₁ : Subgroup (P ⋊[φ] A) := (SemidirectProduct.inl : P →* P ⋊[φ] A).range with hH₁_def
    set H₂ : Subgroup (P ⋊[φ] A) := B.map (SemidirectProduct.inr : A →* P ⋊[φ] A) with hH₂_def
    set H₃ : Subgroup (P ⋊[φ] A) :=
      (commutator P).map (SemidirectProduct.inl : P →* P ⋊[φ] A) with hH₃_def
    have hbot23 : ⁅H₂, H₃⁆ ≤ ⊥ := by
      rw [Subgroup.commutator_le]
      rintro x hx y hy
      rw [hH₂_def, Subgroup.mem_map] at hx
      rw [hH₃_def, Subgroup.mem_map] at hy
      obtain ⟨a, haB, rfl⟩ := hx
      obtain ⟨z, hzP', rfl⟩ := hy
      rw [Subgroup.mem_bot]
      have hfix : (φ a) z⁻¹ = z⁻¹ := haB z⁻¹ ((commutator P).inv_mem hzP')
      have hcomm : ⁅(SemidirectProduct.inl z : P ⋊[φ] A), (SemidirectProduct.inr a : P ⋊[φ] A)⁆
          = 1 := by
        rw [SemidirectProduct.commutator_inl_inr, hfix, mul_inv_cancel, map_one]
      rw [← commutatorElement_inv, hcomm, inv_one]
    have hP'_comm_top : ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ commutator P := by
      rw [Subgroup.commutator_le]
      intro x hx y _
      have : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
      rw [this]
      exact (commutator P).mul_mem hx
        (hP'_normal.conj_mem x⁻¹ ((commutator P).inv_mem hx) y)
    have h31_le : ⁅H₃, H₁⁆ ≤ H₃ := by
      rw [hH₃_def, hH₁_def, MonoidHom.range_eq_map, ← Subgroup.map_commutator]
      exact Subgroup.map_mono hP'_comm_top
    have hH1H2 : ⁅H₁, H₂⁆ = H₁ := by
      have h := actionCommutator_map_inl_comp φ B.subtype
      rw [hPB_top, ← MonoidHom.range_eq_map] at h
      rw [hH₁_def, hH₂_def, ← B.range_subtype, ← MonoidHom.range_comp]
      exact h.symm
    have h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ ⊥ :=
      le_trans (Subgroup.commutator_mono hbot23 le_rfl) (Subgroup.commutator_bot_left H₁).le
    have h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ ⊥ := by
      refine le_trans (Subgroup.commutator_mono h31_le le_rfl) ?_
      rw [Subgroup.commutator_comm]; exact hbot23
    have hrot := commutator_commutator_le_of_rotate (N := (⊥ : Subgroup (P ⋊[φ] A))) h1 h2
    rw [hH1H2] at hrot
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    have hmem : (⁅(SemidirectProduct.inl g : P ⋊[φ] A), SemidirectProduct.inl z⁆) ∈ ⁅H₁, H₃⁆ :=
      Subgroup.commutator_mem_commutator ⟨g, rfl⟩ (Subgroup.mem_map_of_mem _ hz)
    have hone : (⁅(SemidirectProduct.inl g : P ⋊[φ] A),
        (SemidirectProduct.inl z : P ⋊[φ] A)⁆) = 1 := by
      have h := hrot hmem; rwa [Subgroup.mem_bot] at h
    rw [← map_commutatorElement] at hone
    have hgz : ⁅g, z⁆ = 1 := SemidirectProduct.inl_injective (by rw [map_one]; exact hone)
    exact (commutatorElement_eq_one_iff_commute.mp hgz).eq
  have h_special : IsSpecial p P := by
    refine ⟨hP, ?_⟩
    by_cases hPea : IsElementaryAbelian p P
    · exact Or.inl hPea
    · right
      have ha : commutator P = Subgroup.center P := by
        refine le_antisymm h_i ?_
        rcases h_irred (Subgroup.center P ⊔ commutator P)
            ((IsAInvariant.center φ).sup hP'_inv) le_sup_right with hN | hN
        · exact le_trans le_sup_left hN.le
        · exfalso
          apply hPea
          have hctop : Subgroup.center P = ⊤ := by rw [← hN, sup_eq_left.mpr h_i]
          have hcomm_P : ∀ x y : P, x * y = y * x := fun x y =>
            (Subgroup.mem_center_iff.mp (hctop ▸ Subgroup.mem_top x) y).symm
          refine ⟨hcomm_P, fun x => ?_⟩
          have hcomm_bot : commutator P = ⊥ := by
            rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
            intro u _ v _
            rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
            exact hcomm_P u v
          have h := hPbar_elemab.pow_eq_one (QuotientGroup.mk' (commutator P) x)
          rw [← map_pow] at h
          have hxmem : x ^ p ∈ commutator P := (QuotientGroup.eq_one_iff _).mp h
          rw [hcomm_bot, Subgroup.mem_bot] at hxmem
          exact hxmem
      have hkey : ∀ u v : P, ⁅u, v⁆ ^ p = 1 := by
        intro u v
        have hcen : ⁅u, v⁆ ∈ Subgroup.center P :=
          h_i (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
        have hvp : v ^ p ∈ commutator P := by
          have h := hPbar_elemab.pow_eq_one (QuotientGroup.mk' (commutator P) v)
          rw [← map_pow] at h
          exact (QuotientGroup.eq_one_iff _).mp h
        have h1 : ⁅u, v ^ p⁆ = 1 := by
          rw [commutatorElement_eq_one_iff_commute]
          exact Subgroup.mem_center_iff.mp (h_i hvp) u
        rw [← commutatorElement_pow_right_of_central hcen p]; exact h1
      have hcomm_pow : ∀ z ∈ commutator P, z ^ p = 1 := by
        let S : Subgroup P :=
          { carrier := {w | w ∈ commutator P ∧ w ^ p = 1}
            one_mem' := ⟨one_mem _, one_pow p⟩
            mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
              have hcx : Commute x y := (Subgroup.mem_center_iff.mp (h_i hx.1) y).symm
              rw [hcx.mul_pow, hx.2, hy.2, mul_one]⟩
            inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
        have hsub : commutator P ≤ S := by
          rw [commutator_def, Subgroup.commutator_le]
          intro u _ v _
          exact ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v),
            hkey u v⟩
        exact fun z hz => (hsub hz).2
      have hb : frattini P = Subgroup.center P := by
        have hfrat_ne_top : frattini P ≠ ⊤ := by
          obtain ⟨M, hM, _⟩ :=
            (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup P)).resolve_left bot_lt_top.ne
          exact fun htop => hM.1 (le_antisymm le_top (htop ▸ frattini_le_coatom hM))
        rcases h_irred (frattini P) (IsAInvariant.frattini φ)
            (commutator_le_frattini_of_pgroup hP) with hf | hf
        · rw [hf]; exact ha
        · exact absurd hf hfrat_ne_top
      have hc : (Subgroup.center P).IsElementaryAbelian p := by
        rw [← ha]
        refine ⟨fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (h_i x.2) y.1).symm,
          fun x => Subtype.ext ?_⟩
        rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        exact hcomm_pow x.1 x.2
      exact ⟨ha, hb, hc⟩
  exact ⟨h_i, hPbar_elemab, h_irred, hψ_ntriv_bar, h_special⟩
end OddOrder.BG.Ch1.S04
end
section
namespace OddOrder.RepresentationTheory
open Representation
open scoped MonoidAlgebra
variable {G : Type*} [Group G]
noncomputable def conjNormalMulAut (H : Subgroup G) [H.Normal] (g : G) : H ≃* H :=
  (MulEquiv.subgroupMap (MulAut.conj g) H).trans
    (MulEquiv.subgroupCongr (Subgroup.Normal.conj_smul_eq_self g H))
@[simp]
theorem conjNormalMulAut_apply_coe (H : Subgroup G) [H.Normal] (g : G) (h : H) :
    (conjNormalMulAut H g h : G) = g * (h : G) * g⁻¹ := rfl
variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]
section ConjBySimple
variable (ρ : Representation k G V) (H : Subgroup G) [hH : H.Normal]
abbrev resRep : Representation k ↥H V := ρ.comp H.subtype
omit hH in
@[simp] theorem resRep_apply (h : ↥H) : resRep ρ H h = ρ (h : G) := rfl
variable {H}
noncomputable def conjMonoidAlgRingHom (g : G) : k[↥H] →+* k[↥H] :=
  MonoidAlgebra.mapDomainRingHom k (conjNormalMulAut H g).toMonoidHom
theorem conjMonoidAlgRingHom_single (g : G) (h : ↥H) (c : k) :
    conjMonoidAlgRingHom (k := k) (H := H) g (MonoidAlgebra.single h c) =
      MonoidAlgebra.single (conjNormalMulAut H g h) c := by
  simp [conjMonoidAlgRingHom]
theorem conjMonoidAlgRingHom_surjective (g : G) :
    Function.Surjective (conjMonoidAlgRingHom (k := k) (H := H) g) :=
  (MonoidAlgebra.mapDomainRingEquiv k (conjNormalMulAut H g)).surjective
instance conjMonoidAlgRingHom_isSurjective (g : G) :
    RingHomSurjective (conjMonoidAlgRingHom (k := k) (H := H) g) :=
  ⟨conjMonoidAlgRingHom_surjective (k := k) (H := H) g⟩
noncomputable def conjSemilinearEnd (g : G) :
    (resRep ρ H).asModule →ₛₗ[conjMonoidAlgRingHom (k := k) (H := H) g]
      (resRep ρ H).asModule where
  toFun v := (show (resRep ρ H).asModule from ρ g v)
  map_add' v w := (ρ g).map_add v w
  map_smul' s v := by
    induction s using MonoidAlgebra.induction_linear with
    | zero =>
        refine ((congrArg (ρ g) (zero_smul k[↥H] v)).trans (map_zero (ρ g))).trans ?_
        rw [map_zero]
        exact (zero_smul k[↥H] (show (resRep ρ H).asModule from ρ g v)).symm
    | add x y hx hy =>
        refine (congrArg (ρ g) (add_smul x y v)).trans (((ρ g).map_add _ _).trans ?_)
        rw [map_add]
        refine Eq.trans ?_ (add_smul _ _ (show (resRep ρ H).asModule from ρ g v)).symm
        exact congrArg₂ (· + ·) hx hy
    | single h c =>
        have hHh : (conjNormalMulAut H g h : G) = g * (h : G) * g⁻¹ := rfl
        rw [conjMonoidAlgRingHom_single]
        change ρ g (MonoidAlgebra.single h c • v) =
          MonoidAlgebra.single (conjNormalMulAut H g h) c •
            (show (resRep ρ H).asModule from ρ g v)
        rw [Representation.single_smul, Representation.single_smul, resRep_apply,
          resRep_apply, map_smul]
        congr 1
        change ρ g (ρ (h : G) v) = ρ ((conjNormalMulAut H g h : G)) (ρ g v)
        rw [hHh]
        refine (LinearMap.congr_fun (map_mul ρ g (h : G)) v).symm.trans
          (Eq.trans ?_ (LinearMap.congr_fun (map_mul ρ (g * (h : G) * g⁻¹) g) v))
        rw [show g * (h : G) * g⁻¹ * g = g * (h : G) by group]
@[simp] theorem conjSemilinearEnd_apply (g : G) (v : (resRep ρ H).asModule) :
    conjSemilinearEnd (H := H) ρ g v = (show (resRep ρ H).asModule from ρ g v) :=
  rfl
theorem conjSemilinearEnd_bijective (g : G) :
    Function.Bijective (conjSemilinearEnd (H := H) ρ g) :=
  ρ.apply_bijective g
theorem mem_map_conjSemilinearEnd (g : G)
    (N : Submodule k[↥H] (resRep ρ H).asModule) (w : (resRep ρ H).asModule) :
    w ∈ N.map (conjSemilinearEnd (H := H) ρ g) ↔
      ∃ v ∈ N, (show (resRep ρ H).asModule from ρ g v) = w := by
  simp only [Submodule.mem_map, conjSemilinearEnd_apply]
theorem isSimpleModule_map_conjSemilinearEnd
    (g : G) (N : Submodule k[↥H] (resRep ρ H).asModule)
    [IsSimpleModule k[↥H] N] :
    IsSimpleModule k[↥H]
      (N.map (conjSemilinearEnd (H := H) ρ g) :
        Submodule k[↥H] (resRep ρ H).asModule) := by
  have hatomN : IsAtom N := IsSimpleModule.isAtom
  have hmap : (Submodule.orderIsoMapComapOfBijective
      (conjSemilinearEnd (H := H) ρ g)
      (conjSemilinearEnd_bijective (H := H) ρ g)) N =
      N.map (conjSemilinearEnd (H := H) ρ g) := rfl
  rw [isSimpleModule_iff_isAtom, ← hmap]
  exact (OrderIso.isAtom_iff _ N).mpr hatomN
theorem eq_top_of_forall_map_conjSemilinearEnd_le
    [ρ.IsIrreducible] (W : Submodule k[↥H] (resRep ρ H).asModule) (hW : W ≠ ⊥)
    (hinv : ∀ g : G, W.map (conjSemilinearEnd (H := H) ρ g) ≤ W) :
    W = ⊤ := by
  let Wρ : Subrepresentation ρ :=
    { toSubmodule := W.restrictScalars k
      apply_mem_toSubmodule := fun g v hv => by
        have hv' : v ∈ W := hv
        have : (show (resRep ρ H).asModule from ρ g v) ∈ W :=
          hinv g (Submodule.mem_map_of_mem hv')
        exact this }
  rcases IsSimpleOrder.eq_bot_or_eq_top Wρ with hbot | htop
  ·
    have h0 : W.restrictScalars k = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    refine absurd (eq_bot_iff.mpr fun v hv => ?_) hW
    have hv' : v ∈ W.restrictScalars k := hv
    rw [h0] at hv'
    simpa using hv'
  ·
    have h1 : W.restrictScalars k = ⊤ := congrArg Subrepresentation.toSubmodule htop
    refine eq_top_iff.mpr fun v _ => ?_
    have hv' : v ∈ W.restrictScalars k := h1 ▸ Submodule.mem_top
    exact hv'
theorem map_conjSemilinearEnd_one (W : Submodule k[↥H] (resRep ρ H).asModule) :
    W.map (conjSemilinearEnd (H := H) ρ 1) = W := by
  ext v
  rw [mem_map_conjSemilinearEnd]
  refine ⟨?_, fun hv => ⟨v, hv, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    have : (show (resRep ρ H).asModule from ρ (1 : G) w) = w := by rw [map_one]; rfl
    rwa [this]
  · show (show (resRep ρ H).asModule from ρ (1 : G) v) = v
    rw [map_one]; rfl
theorem map_map_conjSemilinearEnd (W : Submodule k[↥H] (resRep ρ H).asModule) (g₁ g₂ : G) :
    (W.map (conjSemilinearEnd (H := H) ρ g₂)).map (conjSemilinearEnd (H := H) ρ g₁)
      = W.map (conjSemilinearEnd (H := H) ρ (g₁ * g₂)) := by
  ext v
  simp only [mem_map_conjSemilinearEnd]
  constructor
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [map_mul]; rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(show (resRep ρ H).asModule from ρ g₂ w), ⟨w, hw, rfl⟩, by rw [map_mul]; rfl⟩
theorem iSup_map_conjSemilinearEnd_eq_top [ρ.IsIrreducible]
    (W : Submodule k[↥H] (resRep ρ H).asModule) (hW : W ≠ ⊥) :
    ⨆ g : G, W.map (conjSemilinearEnd (H := H) ρ g) = ⊤ := by
  refine eq_top_of_forall_map_conjSemilinearEnd_le ρ _ ?_ ?_
  ·
    intro h
    refine hW (le_bot_iff.mp ?_)
    calc W = W.map (conjSemilinearEnd (H := H) ρ 1) := (map_conjSemilinearEnd_one ρ W).symm
      _ ≤ ⨆ g : G, W.map (conjSemilinearEnd (H := H) ρ g) :=
          le_iSup (fun g : G => W.map (conjSemilinearEnd (H := H) ρ g)) 1
      _ = ⊥ := h
  ·
    intro g'
    rw [Submodule.map_iSup]
    refine iSup_le fun g => ?_
    rw [map_map_conjSemilinearEnd]
    exact le_iSup (fun g => W.map (conjSemilinearEnd (H := H) ρ g)) (g' * g)
theorem isIsotypicOfType_of_conjugates [ρ.IsIrreducible]
    (W : Submodule k[↥H] (resRep ρ H).asModule) (hW : W ≠ ⊥) [IsSimpleModule k[↥H] W]
    (hconj : ∀ g : G, Nonempty (W ≃ₗ[k[↥H]] (W.map (conjSemilinearEnd (H := H) ρ g)))) :
    IsIsotypicOfType k[↥H] (resRep ρ H).asModule W := by
  intro m _
  have : ∀ S : (Set.range fun g : G => W.map (conjSemilinearEnd (H := H) ρ g)),
      IsSimpleModule k[↥H] (S : Submodule k[↥H] (resRep ρ H).asModule) := by
    rintro ⟨_, g, rfl⟩
    exact isSimpleModule_map_conjSemilinearEnd ρ g W
  obtain ⟨S, hS, ⟨e⟩⟩ := Submodule.linearEquiv_of_sSup_eq_top m
    (Set.range fun g : G => W.map (conjSemilinearEnd (H := H) ρ g))
    (by rw [sSup_range]; exact iSup_map_conjSemilinearEnd_eq_top ρ W hW)
  obtain ⟨g, rfl⟩ := hS
  exact ⟨e.trans (hconj g).some.symm⟩
theorem isSemisimpleModule_resRep_of_isIrreducible [ρ.IsIrreducible] [Module.Finite k V]
    [Nontrivial V] :
    IsSemisimpleModule k[↥H] (resRep ρ H).asModule := by
  have : Nontrivial (resRep ρ H).asModule := ‹Nontrivial V›
  have : IsArtinian k (resRep ρ H).asModule := inferInstance
  have : IsArtinian k[↥H] (resRep ρ H).asModule := isArtinian_of_tower k inferInstance
  obtain ⟨W₀, hW₀atom, -⟩ :=
    (IsAtomic.eq_bot_or_exists_atom_le (⊤ : Submodule k[↥H] (resRep ρ H).asModule)).resolve_left
      (by simp)
  have : IsSimpleModule k[↥H] W₀ := isSimpleModule_iff_isAtom.mpr hW₀atom
  refine IsSemisimpleModule.of_sSup_simples_eq_top ?_
  rw [eq_top_iff, ← iSup_map_conjSemilinearEnd_eq_top ρ W₀ hW₀atom.1]
  exact iSup_le fun g => le_sSup (isSimpleModule_map_conjSemilinearEnd ρ g W₀)
end ConjBySimple
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Module
section SimpleArtinian
theorem nonempty_linearEquiv_of_isSimpleModule
    {E : Type*} [Ring E] [IsSimpleRing E] [IsArtinianRing E]
    {A B : Type*} [AddCommGroup A] [Module E A] [IsSimpleModule E A]
    [AddCommGroup B] [Module E B] [IsSimpleModule E B] :
    Nonempty (A ≃ₗ[E] B) := by
  obtain ⟨I, ⟨eA⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule E A
  obtain ⟨J, ⟨eB⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule E B
  have : IsSimpleModule E I := IsSimpleModule.congr eA.symm
  have : IsSimpleModule E J := IsSimpleModule.congr eB.symm
  obtain ⟨eIJ⟩ := IsSimpleRing.isIsotypic E E I J
  exact ⟨eA.trans (eIJ.symm.trans eB.symm)⟩
end SimpleArtinian
section Schur
theorem algebraMap_end_bijective_of_isSimpleModule
    {k : Type*} [Field k] [IsAlgClosed k] {R : Type*} [Ring R] [Algebra k R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [IsSimpleModule R M] [Module.Finite k M] :
    Function.Bijective (algebraMap k (Module.End R M)) := by
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  refine ⟨(algebraMap k (Module.End R M)).injective, fun f => ?_⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars k)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv_ne : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  refine ⟨c, ?_⟩
  have hfv : f v = c • v := hv.apply_eq_smul
  have hmem : v ∈ LinearMap.ker (f - algebraMap k (Module.End R M) c) := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, hfv, sub_self]
  rcases eq_bot_or_eq_top (LinearMap.ker (f - algebraMap k (Module.End R M) c)) with hbot | htop
  · rw [hbot, Submodule.mem_bot] at hmem; exact absurd hmem hv_ne
  · exact (sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)).symm
end Schur
section Twist
variable {k W₀ : Type*} [Field k] [AddCommGroup W₀] [Module k W₀]
def EndTwist (_θ : End k W₀ ≃ₐ[k] End k W₀) : Type _ := W₀
namespace EndTwist
instance (θ : End k W₀ ≃ₐ[k] End k W₀) : AddCommGroup (EndTwist θ) :=
  inferInstanceAs (AddCommGroup W₀)
noncomputable instance instModuleEnd (θ : End k W₀ ≃ₐ[k] End k W₀) :
    Module (End k W₀) (EndTwist θ) :=
  Module.compHom (M := W₀) θ.toRingEquiv.toRingHom
theorem smul_def (θ : End k W₀ ≃ₐ[k] End k W₀) (f : End k W₀) (x : EndTwist θ) :
    f • x = (θ f) (show W₀ from x) := rfl
theorem isSimpleModule (θ : End k W₀ ≃ₐ[k] End k W₀) [IsSimpleModule (End k W₀) W₀] :
    IsSimpleModule (End k W₀) (EndTwist θ) := by
  have : RingHomSurjective (θ.toRingEquiv.toRingHom) := ⟨θ.surjective⟩
  let g : EndTwist θ →ₛₗ[θ.toRingEquiv.toRingHom] W₀ :=
    { toFun := fun x => (show W₀ from x)
      map_add' := fun _ _ => rfl
      map_smul' := fun f x => by
        change (show W₀ from f • x) = (θ f) • (show W₀ from x)
        rw [EndTwist.smul_def]; rfl }
  exact (g.isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance
end EndTwist
end Twist
section SkolemNoether
variable {k W₀ : Type*} [Field k] [AddCommGroup W₀] [Module k W₀] [FiniteDimensional k W₀]
theorem finrank_le_one_of_aut_fixedScalar
    (θ : End k W₀ ≃ₐ[k] End k W₀)
    (hfix : ∀ f : End k W₀, θ f = f → ∃ c : k, algebraMap k (End k W₀) c = f) :
    Module.finrank k W₀ ≤ 1 := by
  rcases subsingleton_or_nontrivial W₀ with _ | hnt
  · exact Module.finrank_zero_of_subsingleton.trans_le (Nat.zero_le 1)
  ·
    have : NeZero (Module.finrank k W₀) := ⟨Module.finrank_pos.ne'⟩
    have : Nonempty (Fin (Module.finrank k W₀)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have : IsSimpleRing (End k W₀) :=
      IsSimpleRing.of_ringEquiv (algEquivMatrix (Module.finBasis k W₀)).symm.toRingEquiv
        inferInstance
    have : IsArtinianRing (End k W₀) := IsArtinianRing.of_finite k (End k W₀)
    have : IsSimpleModule (End k W₀) W₀ := inferInstance
    have : IsSimpleModule (End k W₀) (EndTwist θ) := EndTwist.isSimpleModule θ
    obtain ⟨e⟩ := nonempty_linearEquiv_of_isSimpleModule
      (E := End k W₀) (A := W₀) (B := EndTwist θ)
    have key : ∀ (f : End k W₀) (w : W₀), @Eq W₀ (e (f • w)) ((θ f) (e w : W₀)) := by
      intro f w
      have h := e.map_smul f w
      rw [EndTwist.smul_def] at h
      exact h
    set uMap : W₀ →ₗ[k] W₀ :=
      { toFun := fun w => (e w : W₀)
        map_add' := fun a b => map_add e a b
        map_smul' := fun c w => by
          have h := key (algebraMap k (End k W₀) c) w
          rw [θ.commutes] at h
          exact h } with huMap
    have hubij : Function.Bijective uMap := e.bijective
    set u : W₀ ≃ₗ[k] W₀ := LinearEquiv.ofBijective uMap hubij with hu
    have keyU : ∀ (f : End k W₀) (w : W₀), u (f w) = (θ f) (u w) := fun f w => key f w
    have hθ : θ = u.conjAlgEquiv k := by
      refine AlgEquiv.ext fun f => LinearMap.ext fun w => ?_
      rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      change (θ f) w = u (f (u.symm w))
      rw [keyU f (u.symm w), u.apply_symm_apply]
    have hu_fix : θ (u : W₀ →ₗ[k] W₀) = (u : W₀ →ₗ[k] W₀) := by
      rw [hθ, LinearEquiv.conjAlgEquiv_apply]
      refine LinearMap.ext fun w => ?_
      simp
    obtain ⟨c, hc⟩ := hfix (u : W₀ →ₗ[k] W₀) hu_fix
    have hcu : (u : W₀ →ₗ[k] W₀) = algebraMap k (End k W₀) c := hc.symm
    have h2 : ∀ v, u v = c • v := fun v => by
      have := congrArg (fun g : End k W₀ => g v) hcu
      simpa [Module.algebraMap_end_apply] using this
    have hc0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨w, hw⟩ := exists_ne (0 : W₀)
      exact hw (u.injective (by rw [map_zero, h2 w, zero_smul]))
    have hθid : ∀ f : End k W₀, θ f = f := by
      intro f
      rw [hθ, LinearEquiv.conjAlgEquiv_apply]
      refine LinearMap.ext fun w => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      change u (f (u.symm w)) = f w
      have h3 : u.symm w = c⁻¹ • w := by
        apply u.injective
        rw [u.apply_symm_apply, h2, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      rw [h3, map_smul, h2, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    have hsurj : Function.Surjective (Algebra.linearMap k (End k W₀)) := fun f =>
      hfix f (hθid f)
    have hle : Module.finrank k (End k W₀) ≤ 1 := by
      have := LinearMap.finrank_le_finrank_of_surjective hsurj
      simpa using this
    rw [Module.finrank_linearMap] at hle
    nlinarith [Module.finrank_pos (R := k) (M := W₀), hle]
theorem finrank_eq_one_of_aut_fixedScalar
    {k E : Type*} [Field k] [IsAlgClosed k] [Ring E] [Algebra k E]
    [IsSimpleRing E] [FiniteDimensional k E]
    (θ : E ≃ₐ[k] E)
    (hfix : ∀ f : E, θ f = f → ∃ c : k, algebraMap k E c = f) :
    Module.finrank k E = 1 := by
  obtain ⟨n, hn, ⟨Φ⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k E
  let Ψ : E ≃ₐ[k] Module.End k (Fin n → k) := Φ.trans algEquivMatrix'.symm
  let θ' : Module.End k (Fin n → k) ≃ₐ[k] Module.End k (Fin n → k) := Ψ.symm.trans (θ.trans Ψ)
  have hfix' : ∀ g : Module.End k (Fin n → k), θ' g = g →
      ∃ c : k, algebraMap k (Module.End k (Fin n → k)) c = g := by
    intro g hg
    have hg' : Ψ (θ (Ψ.symm g)) = g := hg
    have h1 : θ (Ψ.symm g) = Ψ.symm g := Ψ.injective (by rw [hg', Ψ.apply_symm_apply])
    obtain ⟨c, hc⟩ := hfix (Ψ.symm g) h1
    exact ⟨c, by rw [← Ψ.commutes c, hc, Ψ.apply_symm_apply]⟩
  have hle := finrank_le_one_of_aut_fixedScalar θ' hfix'
  have hW₀ : Module.finrank k (Fin n → k) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hn1 : n = 1 := le_antisymm (hW₀ ▸ hle) (Nat.one_le_iff_ne_zero.mpr hn.out)
  rw [Ψ.toLinearEquiv.finrank_eq, Module.finrank_linearMap, hW₀, hn1, mul_one]
end SkolemNoether
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation
open scoped MonoidAlgebra
variable {G : Type*} [Group G]
variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]
section MultOne
variable (ρ : Representation k G V) (H : Subgroup G) [hH : H.Normal]
theorem conjNormalMulAut_conjNormalMulAut_inv (x : G) (h : H) :
    conjNormalMulAut H x (conjNormalMulAut H x⁻¹ h) = h := by
  apply Subtype.ext
  simp only [conjNormalMulAut_apply_coe]
  group
theorem conjMonoidAlgRingHom_conj_inv (x : G) (r : k[↥H]) :
    conjMonoidAlgRingHom (k := k) (H := H) x (conjMonoidAlgRingHom (H := H) x⁻¹ r) = r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single h c =>
      rw [conjMonoidAlgRingHom_single, conjMonoidAlgRingHom_single,
        conjNormalMulAut_conjNormalMulAut_inv]
variable {H}
theorem conjSemilinearEnd_conj_inv (x : G) (v : (resRep ρ H).asModule) :
    conjSemilinearEnd (H := H) ρ x (conjSemilinearEnd (H := H) ρ x⁻¹ v) = v := by
  rw [conjSemilinearEnd_apply, conjSemilinearEnd_apply]
  exact (LinearMap.congr_fun (map_mul ρ x x⁻¹) v).symm.trans (by
    rw [mul_inv_cancel, map_one]; rfl)
theorem conjSemilinearEnd_one_apply (v : (resRep ρ H).asModule) :
    conjSemilinearEnd (H := H) ρ 1 v = v := by
  rw [conjSemilinearEnd_apply, map_one]; rfl
theorem conjSemilinearEnd_mul_apply (g₁ g₂ : G) (v : (resRep ρ H).asModule) :
    conjSemilinearEnd (H := H) ρ (g₁ * g₂) v
      = conjSemilinearEnd (H := H) ρ g₁ (conjSemilinearEnd (H := H) ρ g₂ v) := by
  rw [conjSemilinearEnd_apply, conjSemilinearEnd_apply, conjSemilinearEnd_apply]
  change (show (resRep ρ H).asModule from ρ (g₁ * g₂) v)
    = (show (resRep ρ H).asModule from ρ g₁ (ρ g₂ v))
  exact LinearMap.congr_fun (map_mul ρ g₁ g₂) v
noncomputable def cliffordConjMap (x : G)
    (f : Module.End k[↥H] (resRep ρ H).asModule) :
    Module.End k[↥H] (resRep ρ H).asModule where
  toFun v := conjSemilinearEnd (H := H) ρ x (f (conjSemilinearEnd (H := H) ρ x⁻¹ v))
  map_add' v w := by simp only [map_add]
  map_smul' r v := by
    change conjSemilinearEnd (H := H) ρ x (f (conjSemilinearEnd (H := H) ρ x⁻¹ (r • v)))
      = r • conjSemilinearEnd (H := H) ρ x (f (conjSemilinearEnd (H := H) ρ x⁻¹ v))
    rw [LinearMap.map_smulₛₗ (conjSemilinearEnd (H := H) ρ x⁻¹), LinearMap.map_smul f,
      LinearMap.map_smulₛₗ (conjSemilinearEnd (H := H) ρ x), conjMonoidAlgRingHom_conj_inv]
@[simp] theorem cliffordConjMap_apply (x : G) (f : Module.End k[↥H] (resRep ρ H).asModule)
    (v : (resRep ρ H).asModule) :
    cliffordConjMap ρ x f v
      = conjSemilinearEnd (H := H) ρ x (f (conjSemilinearEnd (H := H) ρ x⁻¹ v)) :=
  rfl
theorem conjSemilinearEnd_inv_conj (x : G) (v : (resRep ρ H).asModule) :
    conjSemilinearEnd (H := H) ρ x⁻¹ (conjSemilinearEnd (H := H) ρ x v) = v := by
  have := conjSemilinearEnd_conj_inv ρ x⁻¹ v
  rwa [inv_inv] at this
theorem cliffordConjMap_one (x : G) :
    cliffordConjMap ρ x (1 : Module.End k[↥H] (resRep ρ H).asModule) = 1 := by
  ext v
  simp only [cliffordConjMap_apply, Module.End.one_apply, conjSemilinearEnd_conj_inv]
theorem cliffordConjMap_mul (x : G) (f g : Module.End k[↥H] (resRep ρ H).asModule) :
    cliffordConjMap ρ x (f * g) = cliffordConjMap ρ x f * cliffordConjMap ρ x g := by
  ext v
  simp only [cliffordConjMap_apply, Module.End.mul_apply, conjSemilinearEnd_inv_conj]
theorem cliffordConjMap_cliffordConjMap_inv (x : G)
    (f : Module.End k[↥H] (resRep ρ H).asModule) :
    cliffordConjMap ρ x (cliffordConjMap ρ x⁻¹ f) = f := by
  ext v
  simp only [cliffordConjMap_apply, conjSemilinearEnd_inv_conj, conjSemilinearEnd_conj_inv]
theorem conjMonoidAlgRingHom_algebraMap (x : G) (c : k) :
    conjMonoidAlgRingHom (k := k) (H := H) x (algebraMap k k[↥H] c) = algebraMap k k[↥H] c := by
  have hc : (algebraMap k k[↥H] c) = MonoidAlgebra.single (1 : ↥H) c := by
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  rw [hc, conjMonoidAlgRingHom_single, map_one]
theorem conjSemilinearEnd_smul_k (x : G) (c : k) (v : (resRep ρ H).asModule) :
    conjSemilinearEnd (H := H) ρ x (c • v) = c • conjSemilinearEnd (H := H) ρ x v := by
  rw [← algebraMap_smul k[↥H] c v, LinearMap.map_smulₛₗ, conjMonoidAlgRingHom_algebraMap,
    algebraMap_smul]
theorem cliffordConjMap_smul (x : G) (c : k)
    (f : Module.End k[↥H] (resRep ρ H).asModule) :
    cliffordConjMap ρ x (c • f) = c • cliffordConjMap ρ x f := by
  ext v
  simp only [cliffordConjMap_apply, LinearMap.smul_apply, conjSemilinearEnd_smul_k]
noncomputable def cliffordConj (x : G) :
    Module.End k[↥H] (resRep ρ H).asModule ≃ₐ[k] Module.End k[↥H] (resRep ρ H).asModule where
  toFun := cliffordConjMap ρ x
  invFun := cliffordConjMap ρ x⁻¹
  left_inv f := by
    have := cliffordConjMap_cliffordConjMap_inv ρ x⁻¹ f
    rwa [inv_inv] at this
  right_inv f := cliffordConjMap_cliffordConjMap_inv ρ x f
  map_mul' := cliffordConjMap_mul ρ x
  map_add' f g := by ext v; simp only [cliffordConjMap_apply, LinearMap.add_apply, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, cliffordConjMap_smul, cliffordConjMap_one]
@[simp] theorem cliffordConj_apply (x : G) (f : Module.End k[↥H] (resRep ρ H).asModule) :
    cliffordConj ρ x f = cliffordConjMap ρ x f := rfl
theorem commute_conjSemilinearEnd_of_cliffordConj_fixed (x : G)
    (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    {f : Module.End k[↥H] (resRep ρ H).asModule} (hf : cliffordConj ρ x f = f) (g : G) :
    ∀ v, f (conjSemilinearEnd (H := H) ρ g v)
      = conjSemilinearEnd (H := H) ρ g (f v) := by
  have hmem : g ∈ Subgroup.closure ((H : Set G) ∪ {x}) := hgen ▸ Subgroup.mem_top g
  induction hmem using Subgroup.closure_induction with
  | mem s hs =>
      intro v
      rcases hs with hsH | hsx
      ·
        have hsmul : ∀ w : (resRep ρ H).asModule,
            conjSemilinearEnd (H := H) ρ s w
              = MonoidAlgebra.single (⟨s, hsH⟩ : ↥H) (1 : k) • w := fun w => by
          simp only [Representation.single_smul, one_smul, resRep_apply, conjSemilinearEnd_apply]
          rfl
        rw [hsmul v, hsmul (f v)]
        exact map_smul f (MonoidAlgebra.single (⟨s, hsH⟩ : ↥H) (1 : k)) v
      ·
        rw [Set.mem_singleton_iff] at hsx
        rw [hsx]
        have hfp := LinearMap.congr_fun ((cliffordConj_apply ρ x f).symm.trans hf)
          (conjSemilinearEnd (H := H) ρ x v)
        rw [cliffordConjMap_apply, conjSemilinearEnd_inv_conj] at hfp
        exact hfp.symm
  | one => intro v; rw [conjSemilinearEnd_one_apply, conjSemilinearEnd_one_apply]
  | mul a b _ _ ha hb =>
      intro v
      rw [conjSemilinearEnd_mul_apply, ha, hb, ← conjSemilinearEnd_mul_apply]
  | inv a _ ha =>
      intro v
      have key := ha (conjSemilinearEnd (H := H) ρ a⁻¹ v)
      rw [conjSemilinearEnd_conj_inv] at key
      rw [key, conjSemilinearEnd_inv_conj]
theorem cliffordConj_fixed_imp_scalar [ρ.IsIrreducible] [IsAlgClosed k] [Module.Finite k V]
    [Nontrivial V]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (f : Module.End k[↥H] (resRep ρ H).asModule) (hf : cliffordConj ρ x f = f) :
    ∃ c : k, algebraMap k (Module.End k[↥H] (resRep ρ H).asModule) c = f := by
  have hcomm := commute_conjSemilinearEnd_of_cliffordConj_fixed ρ x hgen hf
  let fk : Module.End k V := f.restrictScalars k
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue fk
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
  have hfkv : fk v = c • v := hv.apply_eq_smul
  have hfkcomm : ∀ (g : G) (w : V), fk (ρ g w) = ρ g (fk w) := fun g w => hcomm g w
  refine ⟨c, ?_⟩
  have hfkscalar : fk = c • (1 : Module.End k V) := by
    set g₀ : Module.End k V := fk - c • 1 with hg₀
    have hg₀comm : ∀ (y : G) (w : V), g₀ (ρ y w) = ρ y (g₀ w) := fun y w => by
      simp only [hg₀, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        hfkcomm y w, map_smul, map_sub]
    let W' : Subrepresentation ρ :=
      { toSubmodule := LinearMap.ker g₀
        apply_mem_toSubmodule := fun y w hw => by
          rw [LinearMap.mem_ker] at hw ⊢; rw [hg₀comm y w, hw, map_zero] }
    rcases IsSimpleOrder.eq_bot_or_eq_top W' with hbot | htop
    · refine absurd ?_ hv0
      have hker : LinearMap.ker g₀ = ⊥ := congrArg Subrepresentation.toSubmodule hbot
      have : v ∈ LinearMap.ker g₀ := by
        rw [LinearMap.mem_ker]
        simp only [hg₀, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hfkv,
          sub_self]
      rw [hker, Submodule.mem_bot] at this; exact this
    · have hker : LinearMap.ker g₀ = ⊤ := congrArg Subrepresentation.toSubmodule htop
      have : g₀ = 0 := LinearMap.ker_eq_top.mp hker
      rw [hg₀, sub_eq_zero] at this; exact this
  refine LinearMap.ext fun w => ?_
  have hfw : f w = c • w := LinearMap.congr_fun hfkscalar w
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
  exact hfw.symm
theorem restriction_isSimpleModule [ρ.IsIrreducible] [IsAlgClosed k] [Module.Finite k V]
    [Nontrivial V]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (W : Submodule k[↥H] (resRep ρ H).asModule) (hW : W ≠ ⊥) [IsSimpleModule k[↥H] W]
    (hconj : ∀ g : G, Nonempty (W ≃ₗ[k[↥H]] (W.map (conjSemilinearEnd (H := H) ρ g)))) :
    IsSimpleModule k[↥H] (resRep ρ H).asModule := by
  have hVnt : Nontrivial (resRep ρ H).asModule := ‹Nontrivial V›
  have hVfin : Module.Finite k (resRep ρ H).asModule := inferInstance
  have : IsNoetherian k (resRep ρ H).asModule := inferInstance
  have hHfin : Module.Finite k[↥H] (resRep ρ H).asModule :=
    Module.Finite.of_restrictScalars_finite k k[↥H] (resRep ρ H).asModule
  have hWfin : Module.Finite k ↥W :=
    Module.Finite.of_injective ((W.subtype).restrictScalars k) Subtype.val_injective
  have hss : IsSemisimpleModule k[↥H] (resRep ρ H).asModule :=
    isSemisimpleModule_resRep_of_isIrreducible ρ
  have hiso : IsIsotypicOfType k[↥H] (resRep ρ H).asModule ↥W :=
    isIsotypicOfType_of_conjugates ρ W hW hconj
  obtain ⟨n, ⟨e⟩⟩ := hiso.linearEquiv_fun
  have hbij : Function.Bijective (algebraMap k (Module.End k[↥H] ↥W)) :=
    algebraMap_end_bijective_of_isSimpleModule
  let schur : k ≃ₐ[k] Module.End k[↥H] ↥W := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : Subsingleton (resRep ρ H).asModule := e.toEquiv.subsingleton
    exact not_subsingleton _ this
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  let Ψ : Module.End k[↥H] (resRep ρ H).asModule ≃ₐ[k] Matrix (Fin n) (Fin n) k :=
    (e.conjAlgEquiv k).trans
      ((endVecAlgEquivMatrixEnd ..).trans schur.symm.mapMatrix)
  have : IsSimpleRing (Module.End k[↥H] (resRep ρ H).asModule) :=
    IsSimpleRing.of_ringEquiv Ψ.symm.toRingEquiv inferInstance
  have : FiniteDimensional k (Module.End k[↥H] (resRep ρ H).asModule) :=
    Module.Finite.equiv Ψ.symm.toLinearEquiv
  have hrank : Module.finrank k (Module.End k[↥H] (resRep ρ H).asModule) = 1 :=
    finrank_eq_one_of_aut_fixedScalar (cliffordConj ρ x)
      (fun f hf => cliffordConj_fixed_imp_scalar ρ x hgen f hf)
  have hn1 : n = 1 := by
    have h1 : Module.finrank k (Matrix (Fin n) (Fin n) k) = 1 := by
      rw [← Ψ.toLinearEquiv.finrank_eq]; exact hrank
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h1
    exact Nat.dvd_one.mp ⟨n, h1.symm⟩
  subst hn1
  have e1 : (resRep ρ H).asModule ≃ₗ[k[↥H]] ↥W :=
    e.trans (LinearEquiv.funUnique (Fin 1) k[↥H] ↥W)
  exact IsSimpleModule.congr e1
theorem restriction_isIrreducible [ρ.IsIrreducible] [IsAlgClosed k] [Module.Finite k V]
    [Nontrivial V]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (W : Submodule k[↥H] (resRep ρ H).asModule) (hW : W ≠ ⊥) [IsSimpleModule k[↥H] W]
    (hconj : ∀ g : G, Nonempty (W ≃ₗ[k[↥H]] (W.map (conjSemilinearEnd (H := H) ρ g)))) :
    (resRep ρ H).IsIrreducible :=
  (Representation.irreducible_iff_isSimpleModule_asModule (resRep ρ H)).mpr
    (restriction_isSimpleModule ρ x hgen W hW hconj)
end MultOne
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Module
section Burnside
variable {F : Type*} [Field F]
variable {A : Type*} [Ring A] [Algebra F A]
variable {M : Type*} [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
variable [IsSimpleModule A M] [FiniteDimensional F M]
theorem toModuleEnd_surjective_of_algebraMap_end_surjective
    (hSchur : Function.Surjective (algebraMap F (Module.End A M))) :
    Function.Surjective (Module.toModuleEnd F M (S := A)) := by
  classical
  have : SMulCommClass A F M := ⟨fun a c m => by
    rw [← IsScalarTower.algebraMap_smul A c m, ← IsScalarTower.algebraMap_smul A c (a • m),
        smul_smul, smul_smul, Algebra.commutes]⟩
  have : Module.Finite (Module.End A M) M :=
    Module.Finite.of_restrictScalars_finite F (Module.End A M) M
  have key : ∀ (c : F) (x : M), (algebraMap F (Module.End A M) c) • x = c • x := by
    intro c x
    rw [Module.End.smul_def, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply]
  intro g
  let g' : M →ₗ[Module.End A M] M :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro d m
        obtain ⟨c, hc⟩ := hSchur d
        simp only [RingHom.id_apply, ← hc, key c m, key c (g m), map_smul] }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := M) g'
  refine ⟨a, ?_⟩
  ext m
  have hm := LinearMap.congr_fun ha m
  simpa [g'] using hm
end Burnside
section Representation
open scoped MonoidAlgebra
variable {F : Type*} [Field F]
variable {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module F V]
theorem asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective
    (ρ : Representation F G V) [ρ.IsIrreducible] [FiniteDimensional F V]
    (hEnd : Function.Surjective (algebraMap F (Representation.IntertwiningMap ρ ρ))) :
    Function.Surjective ρ.asAlgebraHom := by
  have hSchur : Function.Surjective
      (algebraMap F (Module.End (MonoidAlgebra F G) ρ.asModule)) := by
    intro d
    obtain ⟨c, hc⟩ := hEnd ((Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)).symm d)
    refine ⟨c, ?_⟩
    have h := congrArg (Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)) hc
    rwa [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at h
  have hsurj := toModuleEnd_surjective_of_algebraMap_end_surjective (F := F)
    (A := MonoidAlgebra F G) (M := ρ.asModule) hSchur
  intro h
  obtain ⟨r, hr⟩ := hsurj h
  exact ⟨r, hr⟩
theorem asAlgebraHom_surjective_of_isAlgClosed [IsAlgClosed F] (ρ : Representation F G V)
    [ρ.IsIrreducible] [FiniteDimensional F V] :
    Function.Surjective ρ.asAlgebraHom :=
  asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective ρ
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2
theorem span_range_representation_eq_top_of_algebraMap_intertwiningMap_surjective
    (ρ : Representation F G V) [ρ.IsIrreducible] [FiniteDimensional F V]
    (hEnd : Function.Surjective (algebraMap F (Representation.IntertwiningMap ρ ρ))) :
    Submodule.span F (Set.range fun g : G => ρ g) = ⊤ := by
  rw [eq_top_iff]
  rintro e -
  obtain ⟨r, rfl⟩ := asAlgebraHom_surjective_of_algebraMap_intertwiningMap_surjective ρ hEnd e
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [Representation.asAlgebraHom_of]; exact Submodule.subset_span ⟨g, rfl⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
theorem span_range_representation_eq_top [IsAlgClosed F] (ρ : Representation F G V)
    [ρ.IsIrreducible] [FiniteDimensional F V] :
    Submodule.span F (Set.range fun g : G => ρ g) = ⊤ :=
  span_range_representation_eq_top_of_algebraMap_intertwiningMap_surjective ρ
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2
end Representation
section CentralCharacter
variable {F : Type*} [Field F] [IsAlgClosed F]
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module F V]
theorem center_isScalar (ρ : Representation F G V) [ρ.IsIrreducible] [FiniteDimensional F V]
    {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ c : F, ρ z = c • LinearMap.id := by
  have hcomm : ∀ (g : G) (v : V), (ρ z) ((ρ g) v) = (ρ g) ((ρ z) v) := fun g v => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      Subgroup.mem_center_iff.mp hz g]
  have hbij :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2
  obtain ⟨c, hc⟩ := hbij ((ρ z).intertwiningMap_of_isIntertwiningMap ρ ρ hcomm)
  refine ⟨c, ?_⟩
  ext v
  have hv : c • v = (ρ z) v := DFunLike.congr_fun hc v
  simpa using hv.symm
theorem isCyclic_center_of_faithful_irreducible [Finite G] [FiniteDimensional F V] [Nontrivial V]
    (ρ : Representation F G V) [ρ.IsIrreducible] (hf : Function.Injective ρ) :
    IsCyclic (Subgroup.center G) := by
  classical
  let c : ↥(Subgroup.center G) → F := fun z => Classical.choose (center_isScalar ρ z.property)
  have hc : ∀ z : ↥(Subgroup.center G), ρ (z : G) = c z • (1 : Module.End F V) := fun z =>
    Classical.choose_spec (center_isScalar ρ z.property)
  have huniq : ∀ {a b : F}, a • (1 : Module.End F V) = b • (1 : Module.End F V) → a = b := by
    intro a b hab
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hv2 : a • v = b • v := by simpa using DFunLike.congr_fun hab v
    rcases smul_eq_zero.mp (show (a - b) • v = 0 by rw [sub_smul, hv2, sub_self]) with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv
  let f : ↥(Subgroup.center G) →* F :=
    { toFun := c
      map_one' := by
        have h1 := hc 1
        rw [Subgroup.coe_one, map_one] at h1
        have h1' : (1 : F) • (1 : Module.End F V) = c 1 • 1 := by rw [one_smul]; exact h1
        exact (huniq h1').symm
      map_mul' := fun z₁ z₂ => by
        have h12 := hc (z₁ * z₂)
        rw [Subgroup.coe_mul, map_mul, hc z₁, hc z₂, smul_mul_smul_comm, mul_one] at h12
        exact (huniq h12).symm }
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ h
    have hcc : c z₁ = c z₂ := h
    exact Subtype.ext (hf (by rw [hc z₁, hc z₂, hcc]))
  exact isCyclic_of_injective_ringHom f hf_inj
end CentralCharacter
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation
open scoped commutatorElement
variable {F : Type*} [Field F] [IsAlgClosed F]
variable {P : Type*} [Group P] {V : Type*} [AddCommGroup V] [Module F V]
theorem character_eq_zero_of_notMem_center [FiniteDimensional F V]
    (ρ : Representation F P V) [ρ.IsIrreducible] (hf : Function.Injective ρ)
    (hcl : commutator P ≤ Subgroup.center P) {g : P} (hg : g ∉ Subgroup.center P) :
    ρ.character g = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : P, x * g ≠ g * x := by
    by_contra h
    exact hg (Subgroup.mem_center_iff.mpr fun y => not_not.mp fun hy => h ⟨y, hy⟩)
  have hz₀ne : ⁅x, g⁆ ≠ 1 := by rw [Ne, commutatorElement_eq_one_iff_mul_comm]; exact hx
  have hz₀mem : ⁅x, g⁆ ∈ Subgroup.center P := by
    apply hcl
    rw [commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top g)
  obtain ⟨c, hc⟩ := center_isScalar ρ hz₀mem
  have hcne : c ≠ 1 := by
    intro hc1
    apply hz₀ne
    apply hf
    rw [map_one, hc, hc1, one_smul, Module.End.one_eq_id]
  have hconj : x * g * x⁻¹ = ⁅x, g⁆ * g := by rw [commutatorElement_def]; group
  have key : ρ.character g = c * ρ.character g :=
    calc ρ.character g = ρ.character (x * g * x⁻¹) := (Representation.char_conj ρ g x).symm
      _ = ρ.character (⁅x, g⁆ * g) := by rw [hconj]
      _ = c * ρ.character g := by
          rw [Representation.character, Representation.character, map_mul, hc,
            ← Module.End.one_eq_id, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  have h1c : (1 : F) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcne)
  have hzero : (1 - c) * ρ.character g = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left h1c
theorem char_mul_char_inv_of_mem_center [FiniteDimensional F V]
    (ρ : Representation F P V) [ρ.IsIrreducible] {g : P} (hg : g ∈ Subgroup.center P) :
    ρ.character g * ρ.character g⁻¹ = (Module.finrank F V : F) ^ 2 := by
  obtain ⟨c, hc⟩ := center_isScalar ρ hg
  obtain ⟨c', hc'⟩ := center_isScalar ρ (Subgroup.inv_mem _ hg)
  rw [← Module.End.one_eq_id] at hc hc'
  have hchar : ρ.character g = c * (Module.finrank F V : F) := by
    change LinearMap.trace F V (ρ g) = _
    rw [hc, map_smul, LinearMap.trace_one, smul_eq_mul]
  have hchar' : ρ.character g⁻¹ = c' * (Module.finrank F V : F) := by
    change LinearMap.trace F V (ρ g⁻¹) = _
    rw [hc', map_smul, LinearMap.trace_one, smul_eq_mul]
  have hone : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hprod : (c * c') • (1 : Module.End F V) = 1 := by
    have hmul : (c • (1 : Module.End F V)) * (c' • 1) = (c * c') • 1 := by
      rw [smul_mul_smul_comm, one_mul]
    rw [← hmul, ← hc, ← hc']; exact hone
  have hcc : c * c' * (Module.finrank F V : F) = (Module.finrank F V : F) := by
    have h := congrArg (LinearMap.trace F V) hprod
    rwa [map_smul, LinearMap.trace_one, smul_eq_mul] at h
  rw [hchar, hchar']
  have hrearrange : c * (Module.finrank F V : F) * (c' * (Module.finrank F V : F))
      = c * c' * (Module.finrank F V : F) * (Module.finrank F V : F) := by ring
  rw [hrearrange, hcc, ← pow_two]
theorem sq_finrank_mul_card_center [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P) :
    (Module.finrank F V : F) ^ 2 * (Nat.card (Subgroup.center P) : F) = (Nat.card P : F) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have hne : (Nat.card P : F) ≠ 0 := (isUnit_of_invertible _).ne_zero
  have hortho := Representation.char_orthonormal ρ ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩] at hortho
  have hsum : ∑ g : P, ρ.character g * ρ.character g⁻¹ = (Nat.card P : F) := by
    have h := congrArg (fun x => (Nat.card P : F) * x) hortho
    simp only [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at h
    exact h
  have hterm : ∀ g : P, ρ.character g * ρ.character g⁻¹
      = if g ∈ Subgroup.center P then (Module.finrank F V : F) ^ 2 else 0 := by
    intro g
    by_cases hg : g ∈ Subgroup.center P
    · rw [if_pos hg, char_mul_char_inv_of_mem_center ρ hg]
    · rw [if_neg hg, character_eq_zero_of_notMem_center ρ hf hcl hg, zero_mul]
  have hcard : (Finset.univ.filter (· ∈ Subgroup.center P)).card
      = Nat.card (Subgroup.center P) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit : ∑ g : P, ρ.character g * ρ.character g⁻¹
      = (Nat.card (Subgroup.center P) : F) * (Module.finrank F V : F) ^ 2 :=
    calc ∑ g : P, ρ.character g * ρ.character g⁻¹
        = ∑ g : P, if g ∈ Subgroup.center P then (Module.finrank F V : F) ^ 2 else 0 :=
          Finset.sum_congr rfl (fun g _ => hterm g)
      _ = ∑ _g ∈ Finset.univ.filter (· ∈ Subgroup.center P), (Module.finrank F V : F) ^ 2 :=
          (Finset.sum_filter _ _).symm
      _ = (Finset.univ.filter (· ∈ Subgroup.center P)).card • (Module.finrank F V : F) ^ 2 :=
          Finset.sum_const _
      _ = (Nat.card (Subgroup.center P) : F) * (Module.finrank F V : F) ^ 2 := by
          rw [nsmul_eq_mul, hcard]
  rw [mul_comm, ← hsplit]
  exact hsum
theorem finrank_cast_ne_zero [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P) :
    (Module.finrank F V : F) ≠ 0 := by
  intro h
  apply (isUnit_of_invertible (Nat.card P : F)).ne_zero
  have hmass := sq_finrank_mul_card_center ρ hf hcl
  rw [h] at hmass
  rw [← hmass]; ring
theorem card_quotient_center_le_sq_finrank [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P) :
    Nat.card (P ⧸ Subgroup.center P) ≤ Module.finrank F V ^ 2 := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Fintype (P ⧸ Subgroup.center P) := Fintype.ofFinite _
  have hco : ∀ c : P ⧸ Subgroup.center P, (↑(Quotient.out c) : P ⧸ Subgroup.center P) = c :=
    fun c => Quotient.out_eq' c
  have hmem : ∀ c c' : P ⧸ Subgroup.center P,
      Quotient.out c * (Quotient.out c')⁻¹ ∈ Subgroup.center P ↔ c = c' := by
    intro c c'
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hco, hco]
    exact mul_inv_eq_one
  have hTval : ∀ c c' : P ⧸ Subgroup.center P,
      LinearMap.trace F V (ρ (Quotient.out c) * ρ ((Quotient.out c')⁻¹))
        = if c = c' then (Module.finrank F V : F) else 0 := by
    intro c c'
    rw [← map_mul]
    change ρ.character _ = _
    by_cases h : c = c'
    · subst h; rw [if_pos rfl, mul_inv_cancel, char_one]
    · rw [if_neg h]
      exact character_eq_zero_of_notMem_center ρ hf hcl ((hmem c c').not.mpr h)
  have hindep : LinearIndependent F (fun c : P ⧸ Subgroup.center P => ρ (Quotient.out c)) := by
    rw [Fintype.linearIndependent_iff]
    intro coef hcoef j
    have happ : LinearMap.trace F V
          ((∑ i, coef i • ρ (Quotient.out i)) * ρ ((Quotient.out j)⁻¹))
        = ∑ i, coef i • LinearMap.trace F V (ρ (Quotient.out i) * ρ ((Quotient.out j)⁻¹)) := by
      rw [Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul]
    rw [hcoef, zero_mul, map_zero] at happ
    simp only [hTval, smul_ite, smul_zero] at happ
    rw [Finset.sum_ite_eq' Finset.univ j] at happ
    simp only [Finset.mem_univ, if_true, smul_eq_mul] at happ
    exact (mul_eq_zero.mp happ.symm).resolve_right (finrank_cast_ne_zero ρ hf hcl)
  have h1 := hindep.fintype_card_le_finrank
  rwa [Module.finrank_linearMap, ← pow_two, ← Nat.card_eq_fintype_card] at h1
theorem sq_finrank_eq_card_quotient_center [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P) :
    Module.finrank F V ^ 2 = Nat.card (P ⧸ Subgroup.center P) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Fintype (P ⧸ Subgroup.center P) := Fintype.ofFinite _
  set v : (P ⧸ Subgroup.center P) → Module.End F V := fun c => ρ (Quotient.out c) with hv
  have hco : ∀ c : P ⧸ Subgroup.center P, (↑(Quotient.out c) : P ⧸ Subgroup.center P) = c :=
    fun c => Quotient.out_eq' c
  have hmem_span : ∀ g : P, ρ g ∈ Submodule.span F (Set.range v) := by
    intro g
    have hz : g * (Quotient.out (↑g : P ⧸ Subgroup.center P))⁻¹ ∈ Subgroup.center P := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hco]
      exact mul_inv_cancel _
    obtain ⟨s, hs⟩ := center_isScalar ρ hz
    have hgeq : g = g * (Quotient.out (↑g : P ⧸ Subgroup.center P))⁻¹
        * Quotient.out (↑g : P ⧸ Subgroup.center P) := by group
    rw [hgeq, map_mul, hs, ← Module.End.one_eq_id, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_range_self _))
  have hsub : ∀ r : MonoidAlgebra F P, ρ.asAlgebraHom r ∈ Submodule.span F (Set.range v) := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of g => rw [asAlgebraHom_of]; exact hmem_span g
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro A _
    obtain ⟨r, rfl⟩ := asAlgebraHom_surjective_of_isAlgClosed ρ A
    exact hsub r
  have hle : Module.finrank F V ^ 2 ≤ Nat.card (P ⧸ Subgroup.center P) := by
    have hfr : Module.finrank F (Module.End F V) ≤ Nat.card (P ⧸ Subgroup.center P) :=
      calc Module.finrank F (Module.End F V)
          = Module.finrank F ↥(Submodule.span F (Set.range v)) := by rw [hspan, finrank_top]
        _ ≤ (Set.range v).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (P ⧸ Subgroup.center P) := by
            rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq Finset.card_univ
        _ = Nat.card (P ⧸ Subgroup.center P) := Nat.card_eq_fintype_card.symm
    rwa [Module.finrank_linearMap, ← pow_two] at hfr
  exact le_antisymm hle (card_quotient_center_le_sq_finrank ρ hf hcl)
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation
open scoped MonoidAlgebra
variable {G : Type*} [Group G]
variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V)
noncomputable def repEquiv (g : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id])
@[simp] theorem repEquiv_apply (g : G) (v : V) : repEquiv ρ g v = ρ g v := rfl
theorem repEquiv_conj (g : G) (h : G) :
    (ρ h) ∘ₗ (repEquiv ρ g).toLinearMap
      = (repEquiv ρ g).toLinearMap ∘ₗ (ρ (g⁻¹ * h * g)) := by
  ext v
  simp only [LinearMap.comp_apply, repEquiv_apply, LinearEquiv.coe_coe]
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2
  group
theorem mulEquiv_mem_center_iff {Γ : Type*} [Group Γ] (e : Γ ≃* Γ) (h : Γ) :
    e h ∈ Subgroup.center Γ ↔ h ∈ Subgroup.center Γ := by
  simp only [Subgroup.mem_center_iff]
  refine ⟨fun H z => e.injective ?_, fun H y => ?_⟩
  · rw [map_mul, map_mul, H (e z)]
  · rw [← e.apply_symm_apply y, ← map_mul, ← map_mul, H (e.symm y)]
theorem conjNormalMulAut_center_eq_of_closure {P : Subgroup G} [P.Normal] (x : G)
    (hxZ : ∀ z : ↥P, z ∈ Subgroup.center ↥P → conjNormalMulAut P x z = z)
    (hgen : Subgroup.closure ((P : Set G) ∪ {x}) = ⊤)
    (g : G) {z : ↥P} (hz : z ∈ Subgroup.center ↥P) :
    conjNormalMulAut P g z = z := by
  apply Subtype.ext
  rw [conjNormalMulAut_apply_coe]
  have hle : Subgroup.closure ((P : Set G) ∪ {x}) ≤ Subgroup.centralizer {(z : G)} := by
    rw [Subgroup.closure_le]
    rintro s (hsP | hsx)
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      rintro y rfl
      have hc := Subgroup.mem_center_iff.mp hz ⟨s, hsP⟩
      exact congrArg (Subtype.val) hc.symm
    · rw [Set.mem_singleton_iff] at hsx; subst hsx
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      rintro y rfl
      have hx := congrArg (Subtype.val) (hxZ z hz)
      rw [conjNormalMulAut_apply_coe, mul_inv_eq_iff_eq_mul] at hx
      exact hx.symm
  have hmem := hle (hgen ▸ Subgroup.mem_top g)
  rw [Subgroup.mem_centralizer_iff] at hmem
  rw [show g * (z : G) = (z : G) * g from (hmem (z : G) rfl).symm, mul_assoc,
    mul_inv_cancel, mul_one]
section SubrepAsModule
variable {J : Type*} [Monoid J] {M : Type*} [AddCommGroup M] [Module k M]
variable (σ : Representation k J M)
theorem subRep_coe_smul (N : Submodule k[J] σ.asModule) (c : k[J])
    (v : (Subrepresentation.ofSubmodule' N).toRepresentation.asModule) :
    ((c • v).1 : σ.asModule) = c • (show σ.asModule from v.1) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero =>
    exact (congrArg Subtype.val (zero_smul k[J] v)).trans
      (zero_smul k[J] (show σ.asModule from v.1)).symm
  | add x y hx hy =>
    refine (congrArg Subtype.val (add_smul x y v)).trans
      (Eq.trans ?_ (add_smul x y (show σ.asModule from v.1)).symm)
    exact congrArg₂ (· + ·) hx hy
  | single g a => rw [Representation.single_smul, Representation.single_smul]; rfl
noncomputable def subRepAsModuleEquiv (N : Submodule k[J] σ.asModule) :
    (↥N) ≃ₗ[k[J]] (Subrepresentation.ofSubmodule' N).toRepresentation.asModule where
  toFun v := v
  invFun w := w
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    apply Subtype.ext
    rw [RingHom.id_apply, Submodule.coe_smul]
    exact (subRep_coe_smul σ N c v).symm
theorem subRep_isIrreducible (N : Submodule k[J] σ.asModule) [IsSimpleModule k[J] (↥N)] :
    Representation.IsIrreducible (Subrepresentation.ofSubmodule' N).toRepresentation := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact (subRepAsModuleEquiv σ N).isSimpleModule_iff.mp inferInstance
noncomputable def equivAsModule {N : Type*} [AddCommGroup N] [Module k N]
    {ρ₁ : Representation k J M} {ρ₂ : Representation k J N} (φ : ρ₁.Equiv ρ₂) :
    ρ₁.asModule ≃ₗ[k[J]] ρ₂.asModule :=
  LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ₁ ρ₂ φ.toIntertwiningMap)
    φ.toLinearEquiv.bijective
end SubrepAsModule
section ConjChar
variable {H : Subgroup G} [hH : H.Normal]
variable (W : Submodule k[↥H] (resRep ρ H).asModule)
theorem ofSubmodule'_map_toSubmodule (g : G) :
    (Subrepresentation.ofSubmodule' (W.map (conjSemilinearEnd (H := H) ρ g))).toSubmodule
      = (Subrepresentation.ofSubmodule' W).toSubmodule.map (repEquiv ρ g).toLinearMap := by
  apply Submodule.ext
  intro v
  simp only [Submodule.mem_map, repEquiv_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
noncomputable def conjSubEquiv (g : G) :
    (Subrepresentation.ofSubmodule' W).toSubmodule ≃ₗ[k]
      (Subrepresentation.ofSubmodule' (W.map (conjSemilinearEnd (H := H) ρ g))).toSubmodule :=
  (Submodule.equivMapOfInjective (repEquiv ρ g).toLinearMap (repEquiv ρ g).injective _).trans
    (LinearEquiv.ofEq _ _ (ofSubmodule'_map_toSubmodule ρ W g).symm)
@[simp] theorem conjSubEquiv_coe (g : G)
    (w : (Subrepresentation.ofSubmodule' W).toSubmodule) :
    (conjSubEquiv ρ W g w : V) = ρ g (w : V) := by
  simp only [conjSubEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply, LinearEquiv.coe_coe, repEquiv_apply]
omit hH in
theorem coe_toRepresentation_apply (σ : Subrepresentation (resRep ρ H)) (h : ↥H)
    (w : σ.toSubmodule) :
    ((σ.toRepresentation h) w : V) = ρ (h : G) (w : V) := rfl
theorem character_subRep_conj [FiniteDimensional k V] (g : G) (h : ↥H) :
    ((Subrepresentation.ofSubmodule'
        (W.map (conjSemilinearEnd (H := H) ρ g))).toRepresentation).character h
      = ((Subrepresentation.ofSubmodule' W).toRepresentation).character
          (conjNormalMulAut H g⁻¹ h) := by
  have hequiv : Representation.Equiv
      (((Subrepresentation.ofSubmodule' W).toRepresentation).comp
        (conjNormalMulAut H g⁻¹).toMonoidHom)
      ((Subrepresentation.ofSubmodule'
        (W.map (conjSemilinearEnd (H := H) ρ g))).toRepresentation) :=
    Representation.Equiv.mk (conjSubEquiv ρ W g) (by
      intro h'
      ext w
      have hconj := LinearMap.congr_fun (repEquiv_conj ρ g (h' : G)) (w : V)
      simp only [LinearMap.comp_apply, repEquiv_apply, LinearEquiv.coe_coe] at hconj
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, conjSubEquiv_coe,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coe_toRepresentation_apply,
        conjNormalMulAut_apply_coe, inv_inv]
      exact hconj.symm)
  exact (congrFun (Representation.char_iso hequiv) h).symm
theorem character_subRep_conj_eq [IsAlgClosed k] [FiniteDimensional k V] [IsSimpleModule k[↥H] ↥W]
    (hf : Function.Injective ((Subrepresentation.ofSubmodule' W).toRepresentation))
    (hcl : commutator ↥H ≤ Subgroup.center ↥H) (g : G)
    (hgc : ∀ z : ↥H, z ∈ Subgroup.center ↥H → conjNormalMulAut H g⁻¹ z = z) :
    ((Subrepresentation.ofSubmodule'
        (W.map (conjSemilinearEnd (H := H) ρ g))).toRepresentation).character
      = ((Subrepresentation.ofSubmodule' W).toRepresentation).character := by
  have := subRep_isIrreducible (resRep ρ H) W
  have : FiniteDimensional k ↥((Subrepresentation.ofSubmodule' W).toSubmodule) := inferInstance
  funext h
  rw [character_subRep_conj]
  by_cases hmem : h ∈ Subgroup.center ↥H
  · rw [hgc h hmem]
  · rw [character_eq_zero_of_notMem_center _ hf hcl
        (fun hc => hmem ((mulEquiv_mem_center_iff (conjNormalMulAut H g⁻¹) h).mp hc)),
      character_eq_zero_of_notMem_center _ hf hcl hmem]
theorem submodule_iso_of_character_eq [IsAlgClosed k] [FiniteDimensional k V] [Finite ↥H]
    [Invertible (Nat.card ↥H : k)] [IsSimpleModule k[↥H] ↥W] (g : G)
    (hchar : ((Subrepresentation.ofSubmodule'
          (W.map (conjSemilinearEnd (H := H) ρ g))).toRepresentation).character
        = ((Subrepresentation.ofSubmodule' W).toRepresentation).character) :
    Nonempty (↥W ≃ₗ[k[↥H]] ↥(W.map (conjSemilinearEnd (H := H) ρ g))) := by
  have : Fintype ↥H := Fintype.ofFinite _
  have : IsSimpleModule k[↥H] ↥(W.map (conjSemilinearEnd (H := H) ρ g)) :=
    isSimpleModule_map_conjSemilinearEnd ρ g W
  have := subRep_isIrreducible (resRep ρ H) W
  have := subRep_isIrreducible (resRep ρ H) (W.map (conjSemilinearEnd (H := H) ρ g))
  have h2 : (Nat.card ↥H : k)⁻¹ * ∑ h : ↥H,
      ((Subrepresentation.ofSubmodule' W).toRepresentation).character h
        * ((Subrepresentation.ofSubmodule' W).toRepresentation).character h⁻¹ = 1 := by
    rw [Representation.char_orthonormal, if_pos ⟨Representation.Equiv.refl _⟩]
  have key := Representation.char_orthonormal
    ((Subrepresentation.ofSubmodule' (W.map (conjSemilinearEnd (H := H) ρ g))).toRepresentation)
    ((Subrepresentation.ofSubmodule' W).toRepresentation)
  rw [hchar, h2] at key
  have hne : Nonempty (((Subrepresentation.ofSubmodule' W).toRepresentation).Equiv
      ((Subrepresentation.ofSubmodule'
        (W.map (conjSemilinearEnd (H := H) ρ g))).toRepresentation)) := by
    by_contra hc
    rw [if_neg hc] at key
    exact one_ne_zero key
  obtain ⟨φ⟩ := hne
  exact ⟨(subRepAsModuleEquiv (resRep ρ H) W).trans ((equivAsModule φ).trans
    (subRepAsModuleEquiv (resRep ρ H) (W.map (conjSemilinearEnd (H := H) ρ g))).symm)⟩
theorem conjugate_submodule_iso [IsAlgClosed k] [FiniteDimensional k V] [Finite ↥H]
    [Invertible (Nat.card ↥H : k)] [IsSimpleModule k[↥H] ↥W]
    (hf : Function.Injective ((Subrepresentation.ofSubmodule' W).toRepresentation))
    (hcl : commutator ↥H ≤ Subgroup.center ↥H) (g : G)
    (hgc : ∀ z : ↥H, z ∈ Subgroup.center ↥H → conjNormalMulAut H g⁻¹ z = z) :
    Nonempty (↥W ≃ₗ[k[↥H]] ↥(W.map (conjSemilinearEnd (H := H) ρ g))) :=
  submodule_iso_of_character_eq ρ W g (character_subRep_conj_eq ρ W hf hcl g hgc)
end ConjChar
section UniqueMinimalNormal
theorem extraspecial_center_le_of_normal_ne_bot {p : ℕ} [Fact p.Prime] {P : Type*} [Group P]
    [Finite P] (h : OddOrder.GroupTheory.IsExtraspecial p P) {N : Subgroup P} [N.Normal]
    (hN : N ≠ ⊥) : Subgroup.center P ≤ N := by
  have hNnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  have hinf : Nontrivial ↥(N ⊓ Subgroup.center P) :=
    OddOrder.Isaacs.Ch01.IsPGroup.normal_inf_center_nontrivial h.isPGroup hNnt
  have : Fact (Nat.card ↥(Subgroup.center P)).Prime := ⟨h.center_card.symm ▸ Fact.out⟩
  rcases (N.subgroupOf (Subgroup.center P)).eq_bot_or_eq_top_of_prime_card with hbot | htop
  · exfalso
    rw [Subgroup.subgroupOf_eq_bot, disjoint_iff] at hbot
    exact (Subgroup.nontrivial_iff_ne_bot _).mp hinf hbot
  · rwa [Subgroup.subgroupOf_eq_top] at htop
end UniqueMinimalNormal
section Materialize
variable {H : Subgroup G} [hH : H.Normal]
theorem extraspecial_constituent_faithful {p : ℕ} [Fact p.Prime] [ρ.IsIrreducible]
    (hρf : Function.Injective ρ) (hPe : OddOrder.GroupTheory.IsExtraspecial p ↥H) [Finite ↥H]
    (W : Submodule k[↥H] (resRep ρ H).asModule) (hWne : W ≠ ⊥) [IsSimpleModule k[↥H] ↥W] :
    Function.Injective ((Subrepresentation.ofSubmodule' W).toRepresentation) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_contra hne
  have hZker : Subgroup.center ↥H ≤ (Subrepresentation.ofSubmodule' W).toRepresentation.ker :=
    extraspecial_center_le_of_normal_ne_bot hPe hne
  have : Nontrivial ↥(Subgroup.center ↥H) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hPe.center_card]; exact (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ := exists_ne (1 : ↥(Subgroup.center ↥H))
  set z₀ : ↥H := (c : ↥H) with hz₀def
  have hz₀mem : z₀ ∈ Subgroup.center ↥H := c.2
  have hz₀ne : z₀ ≠ 1 := fun h => hc (Subtype.ext h)
  have hVtriv : ∀ v : (resRep ρ H).asModule, ρ ((z₀ : G)) v = v := by
    intro v
    have hv : v ∈ ⨆ g : G, W.map (conjSemilinearEnd (H := H) ρ g) := by
      rw [iSup_map_conjSemilinearEnd_eq_top ρ W hWne]; exact Submodule.mem_top
    refine Submodule.iSup_induction
      (motive := fun u => ρ ((z₀ : G)) u = u)
      (fun g : G => W.map (conjSemilinearEnd (H := H) ρ g)) hv ?_ ?_ ?_
    · intro g y hy
      rw [mem_map_conjSemilinearEnd] at hy
      obtain ⟨w, hwW, rfl⟩ := hy
      have hz''mem : conjNormalMulAut H g⁻¹ z₀ ∈ Subgroup.center ↥H :=
        (mulEquiv_mem_center_iff (conjNormalMulAut H g⁻¹) z₀).mpr hz₀mem
      have hz''W : ρ ((conjNormalMulAut H g⁻¹ z₀ : ↥H) : G) w = w := by
        have hker := MonoidHom.mem_ker.mp (hZker hz''mem)
        have hwmem : w ∈ (Subrepresentation.ofSubmodule' W).toSubmodule := hwW
        have h2 : (Subrepresentation.ofSubmodule' W).toRepresentation
            (conjNormalMulAut H g⁻¹ z₀) ⟨w, hwmem⟩ = ⟨w, hwmem⟩ := by rw [hker]; rfl
        simpa [coe_toRepresentation_apply] using Subtype.ext_iff.mp h2
      have hcoe : ((conjNormalMulAut H g⁻¹ z₀ : ↥H) : G) = g⁻¹ * (z₀ : G) * g := by
        rw [conjNormalMulAut_apply_coe, inv_inv]
      change ρ ((z₀ : G)) (ρ g w) = ρ g w
      have h5 : (z₀ : G) * g = g * ((conjNormalMulAut H g⁻¹ z₀ : ↥H) : G) := by rw [hcoe]; group
      have h6 : ρ ((z₀ : G) * g) (show V from w) =
          ρ (g * ((conjNormalMulAut H g⁻¹ z₀ : ↥H) : G)) (show V from w) := by rw [h5]
      exact (LinearMap.congr_fun (map_mul ρ (z₀ : G) g) (show V from w)).symm.trans (h6.trans
        ((LinearMap.congr_fun (map_mul ρ g _) (show V from w)).trans (congrArg (ρ g) hz''W)))
    · exact map_zero _
    · intro a b ha hb
      exact ((ρ (z₀ : G)).map_add a b).trans (congrArg₂ (· + ·) ha hb)
  have hVtriv' : ρ ((z₀ : G)) = 1 := by
    ext v; rw [Module.End.one_apply]; exact hVtriv v
  have hz1 : (z₀ : G) = 1 := hρf (show ρ ((z₀ : G)) = ρ 1 by rw [hVtriv', map_one])
  exact hz₀ne (OneMemClass.coe_eq_one.mp hz1)
theorem restriction_isIrreducible_of_faithful_constituents [ρ.IsIrreducible] [IsAlgClosed k]
    [Module.Finite k V] [Nontrivial V] [Finite ↥H] [Invertible (Nat.card ↥H : k)]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hcl : commutator ↥H ≤ Subgroup.center ↥H)
    (hxZ : ∀ z : ↥H, z ∈ Subgroup.center ↥H → conjNormalMulAut H x z = z)
    (hf : ∀ W : Submodule k[↥H] (resRep ρ H).asModule, W ≠ ⊥ → IsSimpleModule k[↥H] ↥W →
        Function.Injective ((Subrepresentation.ofSubmodule' W).toRepresentation)) :
    (resRep ρ H).IsIrreducible := by
  have : NeZero (Nat.card ↥H : k) := inferInstance
  have : Module.Finite k (resRep ρ H).asModule := inferInstance
  have : Module.Finite k[↥H] (resRep ρ H).asModule :=
    Module.Finite.of_restrictScalars_finite k k[↥H] (resRep ρ H).asModule
  have : IsSemisimpleModule k[↥H] (resRep ρ H).asModule := by
    rw [← isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]; infer_instance
  have : Nontrivial (resRep ρ H).asModule := ‹Nontrivial V›
  obtain ⟨W, hWs⟩ := IsSemisimpleModule.exists_simple_submodule k[↥H] (resRep ρ H).asModule
  have := hWs
  have hWne : W ≠ ⊥ := by
    rintro rfl
    have : Nontrivial ↥(⊥ : Submodule k[↥H] (resRep ρ H).asModule) :=
      IsSimpleModule.nontrivial k[↥H] _
    exact false_of_nontrivial_of_subsingleton ↥(⊥ : Submodule k[↥H] (resRep ρ H).asModule)
  exact restriction_isIrreducible ρ x hgen W hWne (fun g =>
    conjugate_submodule_iso ρ W (hf W hWne hWs) hcl g
      (fun z hz => conjNormalMulAut_center_eq_of_closure x hxZ hgen g⁻¹ hz))
theorem restriction_isIrreducible_of_extraspecial {p : ℕ} [Fact p.Prime] [ρ.IsIrreducible]
    [IsAlgClosed k] [Module.Finite k V] [Nontrivial V] [Finite ↥H] [Invertible (Nat.card ↥H : k)]
    (hρf : Function.Injective ρ) (hPe : OddOrder.GroupTheory.IsExtraspecial p ↥H)
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hxZ : ∀ z : ↥H, z ∈ Subgroup.center ↥H → conjNormalMulAut H x z = z) :
    (resRep ρ H).IsIrreducible :=
  restriction_isIrreducible_of_faithful_constituents ρ x hgen hPe.commutator_eq_center.le hxZ
    (fun W hWne hWs => by
      have := hWs; exact extraspecial_constituent_faithful ρ hρf hPe W hWne)
end Materialize
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation Module
variable {F : Type*} [Field F] [IsAlgClosed F]
variable {P : Type*} [Group P] {V : Type*} [AddCommGroup V] [Module F V]
theorem linearIndependent_representation_section [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P)
    (t : P ⧸ Subgroup.center P → P) (ht : ∀ c, (↑(t c) : P ⧸ Subgroup.center P) = c) :
    LinearIndependent F (fun c : P ⧸ Subgroup.center P => ρ (t c)) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Fintype (P ⧸ Subgroup.center P) := Fintype.ofFinite _
  have hmem : ∀ c c' : P ⧸ Subgroup.center P,
      t c * (t c')⁻¹ ∈ Subgroup.center P ↔ c = c' := by
    intro c c'
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ht, ht]
    exact mul_inv_eq_one
  have hTval : ∀ c c' : P ⧸ Subgroup.center P,
      LinearMap.trace F V (ρ (t c) * ρ ((t c')⁻¹))
        = if c = c' then (Module.finrank F V : F) else 0 := by
    intro c c'
    rw [← map_mul]
    change ρ.character _ = _
    by_cases h : c = c'
    · subst h; rw [if_pos rfl, mul_inv_cancel, char_one]
    · rw [if_neg h]
      exact character_eq_zero_of_notMem_center ρ hf hcl ((hmem c c').not.mpr h)
  rw [Fintype.linearIndependent_iff]
  intro coef hcoef j
  have happ : LinearMap.trace F V
        ((∑ i, coef i • ρ (t i)) * ρ ((t j)⁻¹))
      = ∑ i, coef i • LinearMap.trace F V (ρ (t i) * ρ ((t j)⁻¹)) := by
    rw [Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul]
  rw [hcoef, zero_mul, map_zero] at happ
  simp only [hTval, smul_ite, smul_zero] at happ
  rw [Finset.sum_ite_eq' Finset.univ j] at happ
  simp only [Finset.mem_univ, if_true, smul_eq_mul] at happ
  exact (mul_eq_zero.mp happ.symm).resolve_right (finrank_cast_ne_zero ρ hf hcl)
theorem span_range_section_eq_top [FiniteDimensional F V] (ρ : Representation F P V)
    [ρ.IsIrreducible] (t : P ⧸ Subgroup.center P → P)
    (ht : ∀ c, (↑(t c) : P ⧸ Subgroup.center P) = c) :
    Submodule.span F (Set.range fun c : P ⧸ Subgroup.center P => ρ (t c)) = ⊤ := by
  set v : (P ⧸ Subgroup.center P) → Module.End F V := fun c => ρ (t c) with hv
  have hmem_span : ∀ g : P, ρ g ∈ Submodule.span F (Set.range v) := by
    intro g
    have hz : g * (t (↑g : P ⧸ Subgroup.center P))⁻¹ ∈ Subgroup.center P := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ht]
      exact mul_inv_cancel _
    obtain ⟨s, hs⟩ := center_isScalar ρ hz
    have hgeq : g = g * (t (↑g : P ⧸ Subgroup.center P))⁻¹ * t (↑g : P ⧸ Subgroup.center P) := by
      group
    rw [hgeq, map_mul, hs, ← Module.End.one_eq_id, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_range_self _))
  have hsub : ∀ r : MonoidAlgebra F P, ρ.asAlgebraHom r ∈ Submodule.span F (Set.range v) := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of g => rw [asAlgebraHom_of]; exact hmem_span g
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff]
  intro A _
  obtain ⟨r, rfl⟩ := asAlgebraHom_surjective_of_isAlgClosed ρ A
  exact hsub r
noncomputable def burnsideBasisOfSection [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P)
    (t : P ⧸ Subgroup.center P → P) (ht : ∀ c, (↑(t c) : P ⧸ Subgroup.center P) = c) :
    Basis (P ⧸ Subgroup.center P) F (Module.End F V) :=
  Basis.mk (linearIndependent_representation_section ρ hf hcl t ht)
    (span_range_section_eq_top ρ t ht).ge
@[simp]
theorem burnsideBasisOfSection_apply [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P)
    (t : P ⧸ Subgroup.center P → P) (ht : ∀ c, (↑(t c) : P ⧸ Subgroup.center P) = c)
    (c : P ⧸ Subgroup.center P) :
    burnsideBasisOfSection ρ hf hcl t ht c = ρ (t c) :=
  Basis.mk_apply _ _ c
noncomputable def burnsideBasis [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P) :
    Basis (P ⧸ Subgroup.center P) F (Module.End F V) :=
  burnsideBasisOfSection ρ hf hcl Quotient.out (fun c => Quotient.out_eq' c)
@[simp]
theorem burnsideBasis_apply [FiniteDimensional F V] [Finite P]
    [Invertible (Nat.card P : F)] (ρ : Representation F P V) [ρ.IsIrreducible]
    (hf : Function.Injective ρ) (hcl : commutator P ≤ Subgroup.center P)
    (c : P ⧸ Subgroup.center P) :
    burnsideBasis ρ hf hcl c = ρ (Quotient.out c) :=
  burnsideBasisOfSection_apply ρ hf hcl Quotient.out _ c
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation Module EigenspaceUnderCyclicAction
variable {F : Type*} [Field F] [IsAlgClosed F]
variable {P : Type*} [Group P] {V : Type*} [AddCommGroup V] [Module F V]
theorem center_map_eq_of_mulEquiv (φ : P ≃* P) :
    (Subgroup.center P).map (φ : P →* P) = Subgroup.center P := by
  have hmem : ∀ (e : P ≃* P) (z : P), z ∈ Subgroup.center P → e z ∈ Subgroup.center P := by
    intro e z hz
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨g', rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g']
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact hmem φ z hz
  · intro y hy
    exact ⟨φ.symm y, hmem φ.symm y hy, by simp⟩
noncomputable def quotientCenterCongr (φ : P ≃* P) :
    (P ⧸ Subgroup.center P) ≃* (P ⧸ Subgroup.center P) :=
  QuotientGroup.congr (Subgroup.center P) (Subgroup.center P) φ (center_map_eq_of_mulEquiv φ)
@[simp]
theorem quotientCenterCongr_mk (φ : P ≃* P) (g : P) :
    quotientCenterCongr φ (g : P ⧸ Subgroup.center P) = (φ g : P ⧸ Subgroup.center P) :=
  rfl
theorem quotientCenterCongr_pow_mk (φ : P ≃* P) (k : ℕ) (g : P) :
    ((quotientCenterCongr φ) ^ k) (g : P ⧸ Subgroup.center P)
      = ((φ ^ k) g : P ⧸ Subgroup.center P) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih => rw [pow_succ, MulAut.mul_apply, quotientCenterCongr_mk, ih, pow_succ]; rfl
omit [IsAlgClosed F] in
private theorem gl_mul_invEnd_eq_one (T : LinearMap.GeneralLinearGroup F V) :
    (T : Module.End F V) * (T.toLinearEquiv.symm : Module.End F V) = 1 := by
  ext v
  rw [Module.End.mul_apply, Module.End.one_apply]
  change T.toLinearEquiv (T.toLinearEquiv.symm v) = v
  exact T.toLinearEquiv.apply_symm_apply v
omit [IsAlgClosed F] in
theorem cyclicEndConj_representation (ρ : Representation F P V) (φ : P ≃* P)
    (T : LinearMap.GeneralLinearGroup F V)
    (hint : ∀ p : P, (T : Module.End F V) * ρ p = ρ (φ p) * (T : Module.End F V)) (p : P) :
    cyclicEndConj T (ρ p) = ρ (φ p) := by
  change (T : Module.End F V) * ρ p * (T.toLinearEquiv.symm : Module.End F V) = ρ (φ p)
  rw [hint p, mul_assoc, gl_mul_invEnd_eq_one, mul_one]
omit [IsAlgClosed F] in
theorem cyclicEndConj_pow_representation (ρ : Representation F P V) (φ : P ≃* P)
    (T : LinearMap.GeneralLinearGroup F V)
    (hint : ∀ p : P, (T : Module.End F V) * ρ p = ρ (φ p) * (T : Module.End F V)) :
    ∀ (k : ℕ) (p : P), ((cyclicEndConj T) ^ k) (ρ p) = ρ ((φ ^ k) p) := by
  intro k
  induction k with
  | zero => intro p; simp
  | succ k ih =>
    intro p
    rw [pow_succ, Module.End.mul_apply, cyclicEndConj_representation ρ φ T hint p, ih (φ p)]
    congr 1
theorem cyclicEndConj_pow_eq_one [FiniteDimensional F V] (ρ : Representation F P V)
    [ρ.IsIrreducible] (φ : P ≃* P) (T : LinearMap.GeneralLinearGroup F V)
    (hint : ∀ p : P, (T : Module.End F V) * ρ p = ρ (φ p) * (T : Module.End F V))
    {h : ℕ} (hφh : φ ^ h = 1) :
    (cyclicEndConj T) ^ h = 1 := by
  refine LinearMap.ext_on (span_range_representation_eq_top ρ) ?_
  rintro _ ⟨g, rfl⟩
  rw [cyclicEndConj_pow_representation ρ φ T hint h g, hφh]
  simp
theorem cyclicEndConj_pow_burnsideBasisOfSection [Finite P] [Invertible (Nat.card P : F)]
    [FiniteDimensional F V] (ρ : Representation F P V) [ρ.IsIrreducible] (hf : Function.Injective ρ)
    (hcl : commutator P ≤ Subgroup.center P) (φ : P ≃* P) (T : LinearMap.GeneralLinearGroup F V)
    (hint : ∀ p : P, (T : Module.End F V) * ρ p = ρ (φ p) * (T : Module.End F V))
    (t : P ⧸ Subgroup.center P → P) (ht : ∀ c, (↑(t c) : P ⧸ Subgroup.center P) = c)
    (k : ℕ) (c : P ⧸ Subgroup.center P) :
    ∃ a : F, ((cyclicEndConj T) ^ k) (burnsideBasisOfSection ρ hf hcl t ht c)
      = a • burnsideBasisOfSection ρ hf hcl t ht (((quotientCenterCongr φ) ^ k) c) := by
  have hcoset : (φ ^ k) (t c) * (t (((quotientCenterCongr φ) ^ k) c))⁻¹ ∈ Subgroup.center P := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ht,
      ← quotientCenterCongr_pow_mk, ht]
    exact mul_inv_cancel _
  obtain ⟨a, ha⟩ := center_isScalar ρ hcoset
  refine ⟨a, ?_⟩
  rw [burnsideBasisOfSection_apply, burnsideBasisOfSection_apply,
    cyclicEndConj_pow_representation ρ φ T hint k (t c)]
  have hsplit : (φ ^ k) (t c)
      = ((φ ^ k) (t c) * (t (((quotientCenterCongr φ) ^ k) c))⁻¹)
        * t (((quotientCenterCongr φ) ^ k) c) := by group
  rw [hsplit, map_mul, ha, ← Module.End.one_eq_id, smul_mul_assoc, one_mul]
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Finset EigenspaceUnderCyclicAction
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
theorem sum_cyclicEigenspaceFinDecomposition_eq {epsilon : F} {g : Module.End F V} {h : ℕ}
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h)) (v : V) :
    ∑ i, ((cyclicEigenspaceFinDecomposition hV v i :
      cyclicEigenspaceFinFamily epsilon g h i) : V) = v := by
  classical
  have hcoe : DirectSum.coeLinearMap (cyclicEigenspaceFinFamily epsilon g h)
      (cyclicEigenspaceFinDecomposition hV v) = v :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (cyclicEigenspaceFinFamily epsilon g h))
      hV).apply_symm_apply v
  conv_rhs => rw [← hcoe, DirectSum.coeLinearMap_eq_dfinsuppSum]
  rw [DFinsupp.sum_eq_sum_fintype _ (fun _ => rfl)]
  simp
theorem sum_cyclicHomBlockFinProjection_eq {epsilon : F} {g : Module.End F V} {h : ℕ}
    [FiniteDimensional F V] (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (e : Module.End F V) :
    ∑ p : Fin h × Fin h, ((cyclicHomBlockFinProjection hV p.1 p.2 e : Module.End F V)) = e := by
  classical
  ext v
  have hv : v ∈ ⨆ j, cyclicEigenspaceFinFamily epsilon g h j := by
    rw [hV.submodule_iSup_eq_top]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem j w hw =>
    rw [LinearMap.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.sum_congr rfl
        (fun t _ => cyclicHomBlockFinProjection_apply_of_mem_same hV e hw)]
      exact sum_cyclicEigenspaceFinDecomposition_eq hV (e w)
    · intro i _ hi
      exact Finset.sum_eq_zero
        (fun t _ => cyclicHomBlockFinProjection_apply_of_mem_ne hV (Ne.symm hi) e hw)
    · intro hj; exact absurd (mem_univ j) hj
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
theorem iSup_cyclicHomBlockFin_eq_top {epsilon : F} {g : Module.End F V} {h : ℕ}
    [FiniteDimensional F V] (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h)) :
    ⨆ p : Fin h × Fin h, cyclicHomBlockFin epsilon g p.1 p.2 = ⊤ := by
  rw [eq_top_iff]
  intro e _
  rw [← sum_cyclicHomBlockFinProjection_eq hV e]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.mem_iSup_of_mem p (Submodule.coe_mem _)
open Module in
theorem isInternal_cyclicHomBlockFin {epsilon : F} {g : Module.End F V} {h : ℕ}
    [FiniteDimensional F V] (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h)) :
    DirectSum.IsInternal (fun p : Fin h × Fin h => cyclicHomBlockFin epsilon g p.1 p.2) := by
  classical
  have hsurj : Function.Surjective (DirectSum.coeLinearMap
      (fun p : Fin h × Fin h => cyclicHomBlockFin epsilon g p.1 p.2)) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, iSup_cyclicHomBlockFin_eq_top hV]
  have hsumV : ∑ i, cyclicEigenspaceFinDim epsilon g (i : Fin h) = finrank F V := by
    rw [← (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (cyclicEigenspaceFinFamily epsilon g h)) hV).finrank_eq,
      finrank_directSum]
  have hfin : finrank F (DirectSum (Fin h × Fin h)
      (fun p => cyclicHomBlockFin epsilon g p.1 p.2)) = finrank F (Module.End F V) := by
    rw [finrank_directSum]
    simp_rw [finrank_cyclicHomBlockFin hV]
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hsumV, Module.finrank_linearMap]
  have : ∀ p : Fin h × Fin h, FiniteDimensional F (cyclicHomBlockFin epsilon g p.1 p.2) :=
    fun _ => inferInstance
  have : FiniteDimensional F (DirectSum (Fin h × Fin h)
      (fun p => cyclicHomBlockFin epsilon g p.1 p.2)) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype F (Fin h × Fin h)
      (fun p => cyclicHomBlockFin epsilon g p.1 p.2)).symm
  refine ⟨?_, hsurj⟩
  intro x y hxy
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := F)
    (f := DirectSum.coeLinearMap (R := F)
      (fun p : Fin h × Fin h => cyclicHomBlockFin epsilon g p.1 p.2)) hfin).mpr hsurj
  simpa only [DirectSum.coeLinearMap_eq_dfinsuppSum,
    DirectSum.coeAddMonoidHom_eq_dfinsuppSum] using hxy
open Module in
open Module in
theorem finrank_iSup_of_iSupIndep {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {κ : Type*} [Fintype κ]
    (p : κ → Submodule F M) (hp : iSupIndep p) :
    finrank F ((⨆ k, p k : Submodule F M)) = ∑ k, finrank F (p k) := by
  classical
  have hinj : Function.Injective (DirectSum.coeLinearMap p) := hp.dfinsupp_lsum_injective
  have e := (LinearEquiv.ofInjective (DirectSum.coeLinearMap p) hinj).trans
      (LinearEquiv.ofEq _ _ (DirectSum.range_coeLinearMap (A := p)))
  rw [← e.finrank_eq, finrank_directSum]
open Module in
theorem finrank_iSup_cyclicHomBlockFin_diagonal {epsilon : F} {g : Module.End F V} {h : ℕ}
    [FiniteDimensional F V] (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon g h))
    (m : Fin h) :
    finrank F ((⨆ i, cyclicHomBlockFin epsilon g i (i + m) : Submodule F (Module.End F V)))
      = ∑ i : Fin h,
          cyclicEigenspaceFinDim epsilon g i * cyclicEigenspaceFinDim epsilon g (i + m) := by
  have hindep : iSupIndep (fun i : Fin h => cyclicHomBlockFin epsilon g i (i + m)) :=
    (isInternal_cyclicHomBlockFin hV).submodule_iSupIndep.comp
      (f := fun i : Fin h => (i, i + m)) (fun _ _ hab => congrArg Prod.fst hab)
  rw [finrank_iSup_of_iSupIndep _ hindep]
  exact Finset.sum_congr rfl fun i _ => finrank_cyclicHomBlockFin hV i (i + m)
theorem iSup_cyclicHomBlockFin_diagonal_le {epsilon : F} (hε : epsilon ≠ 0)
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ}
    (hspan : Submodule.span F (cyclicEigenspaceFinUnion epsilon (g : Module.End F V) h) = ⊤)
    (hperiod : epsilon ^ h = 1) (m : Fin h) :
    (⨆ i, cyclicHomBlockFin epsilon (g : Module.End F V) i (i + m))
      ≤ cyclicEndConjEigenspaceFin epsilon g m := by
  refine iSup_le fun i =>
    cyclicHomBlockFin_le_cyclicEndConjEigenspace_of_modEq hε hspan hperiod ?_
  show i.1 + m.1 ≡ ((i + m : Fin h) : ℕ) [MOD h]
  rw [Fin.val_add]
  exact (Nat.mod_modEq _ _).symm
open Module in
theorem finrank_cyclicEndConjEigenspaceFin {epsilon : F}
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} [NeZero h] [FiniteDimensional F V]
    (hprim : IsPrimitiveRoot epsilon h)
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon (g : Module.End F V) h))
    (m : Fin h) :
    finrank F (cyclicEndConjEigenspaceFin epsilon g m)
      = ∑ i, cyclicEigenspaceFinDim epsilon (g : Module.End F V) i
          * cyclicEigenspaceFinDim epsilon (g : Module.End F V) (i + m) := by
  set n : Fin h → ℕ := fun i => cyclicEigenspaceFinDim epsilon (g : Module.End F V) i with hn
  have hε : epsilon ≠ 0 := hprim.ne_zero (NeZero.ne h)
  have hperiod : epsilon ^ h = 1 := hprim.pow_eq_one
  have hspan := span_cyclicEigenspaceFinUnion_eq_top_of_isInternal hV
  have hge : ∀ m' : Fin h, (∑ i, n i * n (i + m'))
      ≤ finrank F (cyclicEndConjEigenspaceFin epsilon g m') := fun m' => by
    rw [← finrank_iSup_cyclicHomBlockFin_diagonal hV m']
    exact Submodule.finrank_mono (iSup_cyclicHomBlockFin_diagonal_le hε hspan hperiod m')
  have hindep : iSupIndep (fun m' : Fin h => cyclicEndConjEigenspaceFin epsilon g m') :=
    cyclicEigenspaceFin_iSupIndep (g := cyclicEndConj g) hprim
  have hle : (∑ m' : Fin h, finrank F (cyclicEndConjEigenspaceFin epsilon g m'))
      ≤ finrank F (Module.End F V) := by
    rw [← finrank_iSup_of_iSupIndep _ hindep]
    exact Submodule.finrank_le _
  have hsumV : ∑ i, n i = finrank F V := by
    rw [← (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (cyclicEigenspaceFinFamily epsilon (g : Module.End F V) h))
      hV).finrank_eq, finrank_directSum]
  have htotal : (∑ m' : Fin h, ∑ i, n i * n (i + m')) = finrank F (Module.End F V) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hreindex : ∀ i : Fin h, (∑ m', n (i + m')) = ∑ j, n j := fun i =>
      Equiv.sum_comp (Equiv.addLeft i) n
    simp_rw [hreindex]
    rw [← Finset.sum_mul, hsumV, Module.finrank_linearMap]
  have hsum_ab : (∑ m' : Fin h, ∑ i, n i * n (i + m'))
      = ∑ m' : Fin h, finrank F (cyclicEndConjEigenspaceFin epsilon g m') :=
    le_antisymm (Finset.sum_le_sum fun m' _ => hge m') (hle.trans_eq htotal.symm)
  exact ((Finset.sum_eq_sum_iff_of_le fun m' _ => hge m').mp hsum_ab m (mem_univ m)).symm
theorem sum_sub_sq_of_sum_sq_eq {ι : Type*} [Fintype ι] (a b : ι → ℤ)
    (hab : ∑ i, b i ^ 2 = ∑ i, a i ^ 2) :
    ∑ i, (a i - b i) ^ 2 = 2 * ∑ i, a i ^ 2 - 2 * ∑ i, a i * b i := by
  have hexp : ∑ i, (a i - b i) ^ 2
      = ∑ i, a i ^ 2 - 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hab]; ring
open Module in
theorem sum_sq_sub_finrank_cyclicEndConjEigenspaceFin {epsilon : F}
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} [NeZero h] [FiniteDimensional F V]
    (hprim : IsPrimitiveRoot epsilon h)
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon (g : Module.End F V) h))
    (m : Fin h) :
    (∑ i, ((cyclicEigenspaceFinDim epsilon (g : Module.End F V) i : ℤ)
        - (cyclicEigenspaceFinDim epsilon (g : Module.End F V) (i + m) : ℤ)) ^ 2)
      = 2 * ((finrank F (cyclicEndConjEigenspaceFin epsilon g (0 : Fin h)) : ℤ)
        - (finrank F (cyclicEndConjEigenspaceFin epsilon g m) : ℤ)) := by
  set a : Fin h → ℤ := fun i => (cyclicEigenspaceFinDim epsilon (g : Module.End F V) i : ℤ) with ha
  have hreindex : ∑ i, a (i + m) ^ 2 = ∑ i, a i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight m) (fun j => a j ^ 2)
  rw [sum_sub_sq_of_sum_sq_eq a (fun i => a (i + m)) hreindex,
    finrank_cyclicEndConjEigenspaceFin hprim hV (0 : Fin h),
    finrank_cyclicEndConjEigenspaceFin hprim hV m]
  push_cast
  simp_rw [add_zero]
  simp only [ha]
  ring
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Finset EigenspaceUnderCyclicAction Module
variable {F : Type*} [Field F]
variable {W : Type*} [AddCommGroup W] [Module F W]
theorem pow_eq_pow_of_modEq {M : Type*} [Monoid M] {ζ : M} {hh : ℕ} (hζ : ζ ^ hh = 1) {a c : ℕ}
    (hac : a ≡ c [MOD hh]) : ζ ^ a = ζ ^ c := by
  wlog hle : c ≤ a generalizing a c
  · exact (this hac.symm (not_le.mp hle).le).symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hac.symm
  rw [show a = c + hh * t by omega, pow_add, pow_mul, hζ, one_pow, mul_one]
theorem linearIndependent_of_triangular {ι κ : Type*} [Finite κ] (b : Basis ι F W) (g : κ → W)
    (coord : κ → ι) (hdiag : ∀ a, b.repr (g a) (coord a) ≠ 0)
    (hoff : ∀ a a', a ≠ a' → b.repr (g a) (coord a') = 0) :
    LinearIndependent F g := by
  classical
  have := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro c hc a₀
  have hb : (b.repr (∑ a, c a • g a)) (coord a₀) = 0 := by rw [hc]; simp
  rw [map_sum] at hb
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hb
  rw [Finset.sum_eq_single a₀] at hb
  · exact (mul_eq_zero.mp hb).resolve_right (hdiag a₀)
  · intro a _ ha; rw [hoff a a₀ ha, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
section CyclicShift
variable {h : ℕ} [NeZero h]
private theorem natCast_val_zmod (x : ZMod h) : ((x.val : ℕ) : ZMod h) = x :=
  ZMod.natCast_rightInverse x
theorem cyclicShift_hasEigenvector (T : Module.End F W) (b : ZMod h → W) {ε : F} (hε : ε ≠ 0)
    (hεpow : ε ^ h = 1) (hb : ∀ j, T (b j) = b (j + 1)) (i : ℕ) :
    T (∑ j : ZMod h, ((ε ^ i)⁻¹ ^ j.val) • b j)
      = (ε ^ i) • ∑ j : ZMod h, ((ε ^ i)⁻¹ ^ j.val) • b j := by
  set ζ : F := (ε ^ i)⁻¹ with hζdef
  have hζne : ζ ≠ 0 := inv_ne_zero (pow_ne_zero i hε)
  have hζpow : ζ ^ h = 1 := by
    rw [hζdef, inv_pow, ← pow_mul, mul_comm, pow_mul, hεpow, one_pow, inv_one]
  have hgeom : ∀ k : ZMod h, ζ ^ (k - 1).val = ε ^ i * ζ ^ k.val := by
    intro k
    have hmod : (k - 1).val + 1 ≡ k.val [MOD h] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [natCast_val_zmod (k - 1), natCast_val_zmod k]
      ring
    have hstepmul : ζ ^ (k - 1).val * ζ = ζ ^ k.val := by
      rw [← pow_succ]; exact pow_eq_pow_of_modEq hζpow hmod
    have hεi : ζ⁻¹ = ε ^ i := by rw [hζdef, inv_inv]
    have hstep : ζ ^ (k - 1).val = ζ ^ k.val * ζ⁻¹ := by
      rw [← hstepmul, mul_assoc, mul_inv_cancel₀ hζne, mul_one]
    rw [hstep, hεi, mul_comm]
  rw [map_sum]
  simp only [map_smul, hb]
  rw [Finset.smul_sum]
  have hLHS : (∑ j : ZMod h, ζ ^ j.val • b (j + 1))
      = ∑ k : ZMod h, ζ ^ (k - 1).val • b k := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod h)) (fun k => ζ ^ (k - 1).val • b k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [hLHS]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hgeom k, mul_smul]
theorem sum_pow_smul_mem_eigenspace (T : Module.End F W) {ε : F} (hε : ε ≠ 0) (hεpow : ε ^ h = 1)
    (hTh : T ^ h = 1) (w : W) (i : ℕ) :
    (∑ j : ZMod h, ((ε ^ i)⁻¹ ^ j.val) • (T ^ j.val) w) ∈ Module.End.eigenspace T (ε ^ i) := by
  rw [Module.End.mem_eigenspace_iff]
  have hb : ∀ j : ZMod h, T ((T ^ j.val) w) = (T ^ (j + 1).val) w := by
    intro j
    have hmod : j.val + 1 ≡ (j + 1).val [MOD h] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [natCast_val_zmod j, natCast_val_zmod (j + 1)]
    have hpow : T ^ (j.val + 1) = T ^ (j + 1).val := pow_eq_pow_of_modEq hTh hmod
    rw [← Module.End.mul_apply, ← pow_succ', hpow]
  exact cyclicShift_hasEigenvector T (fun j => (T ^ j.val) w) hε hεpow hb i
private theorem pow_apply_of_eigenvector {T : Module.End F W} {ε : F} {i : ℕ} {v : W}
    (hv : T v = (ε ^ i) • v) (n : ℕ) : (T ^ n) v = ((ε ^ i) ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, hv, map_smul, ih, smul_smul, ← pow_succ']
theorem range_sum_pow_eq_eigenspace (T : Module.End F W) {ε : F} (hε : ε ≠ 0) (hεpow : ε ^ h = 1)
    (hTh : T ^ h = 1) (hh : (h : F) ≠ 0) (i : ℕ) :
    LinearMap.range (∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • T ^ k.val)
      = Module.End.eigenspace T (ε ^ i) := by
  have happly : ∀ w : W, (∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • T ^ k.val) w
      = ∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • (T ^ k.val) w := by
    intro w; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [happly]
    exact sum_pow_smul_mem_eigenspace T hε hεpow hTh w i
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    refine ⟨(h : F)⁻¹ • v, ?_⟩
    rw [map_smul, happly]
    have hterm : ∀ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • (T ^ k.val) v = v := by
      intro k
      rw [pow_apply_of_eigenvector hv, smul_smul, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero i hε),
        one_pow, one_smul]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_const, Finset.card_univ, ZMod.card,
      ← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hh, one_smul]
theorem sum_pow_smul_pow_comm (T : Module.End F W) {ε : F} (hε : ε ≠ 0) (hεpow : ε ^ h = 1)
    (hTh : T ^ h = 1) (w : W) (i n : ℕ) :
    (∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • (T ^ k.val) ((T ^ n) w))
      = (ε ^ i) ^ n • ∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • (T ^ k.val) w := by
  have hsum : (∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • (T ^ k.val) w)
      ∈ Module.End.eigenspace T (ε ^ i) :=
    sum_pow_smul_mem_eigenspace T hε hεpow hTh w i
  rw [Module.End.mem_eigenspace_iff] at hsum
  have hcomm : (∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • (T ^ k.val) ((T ^ n) w))
      = (T ^ n) (∑ k : ZMod h, ((ε ^ i)⁻¹ ^ k.val) • (T ^ k.val) w) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 1
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]
  rw [hcomm, pow_apply_of_eigenvector hsum]
end CyclicShift
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Finset EigenspaceUnderCyclicAction Module
namespace CyclicPermEigen
variable {κ : Type*}
variable (σ : Equiv.Perm κ) {h : ℕ} [NeZero h]
theorem perm_pow_val_add (hσ : σ ^ h = 1) (a b : ZMod h) (c : κ) :
    (σ ^ a.val) ((σ ^ b.val) c) = (σ ^ (a + b).val) c := by
  rw [← Equiv.Perm.mul_apply, ← pow_add]
  have hmod : a.val + b.val ≡ (a + b).val [MOD h] := by
    rw [ZMod.val_add]; exact (Nat.mod_modEq _ _).symm
  rw [pow_eq_pow_of_modEq hσ hmod]
def orbitSetoid (hσ : σ ^ h = 1) : Setoid κ where
  r c c' := ∃ k : ZMod h, (σ ^ k.val) c = c'
  iseqv := by
    refine ⟨fun c => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro c c' ⟨k, hk⟩
      exact ⟨-k, by rw [← hk, perm_pow_val_add σ hσ (-k) k c]; simp⟩
    · rintro c c' c'' ⟨k, hk⟩ ⟨l, hl⟩
      exact ⟨l + k, by rw [← perm_pow_val_add σ hσ l k c, hk, hl]⟩
variable {F : Type*} [Field F]
theorem sum_pow_val_eq_zero {ζ : F} (hζh : ζ ^ h = 1) (hζ : ζ ≠ 1) :
    ∑ k : ZMod h, ζ ^ k.val = 0 := by
  have hstep : ∀ k : ZMod h, ζ ^ (k.val + 1) = ζ ^ (k + 1).val := by
    intro k
    refine pow_eq_pow_of_modEq hζh ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_)
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_rightInverse k, ZMod.natCast_rightInverse (k + 1)]
  have key : ζ * ∑ k : ZMod h, ζ ^ k.val = ∑ k : ZMod h, ζ ^ k.val := by
    rw [Finset.mul_sum]
    calc ∑ k : ZMod h, ζ * ζ ^ k.val
        = ∑ k : ZMod h, ζ ^ (k.val + 1) := by simp_rw [pow_succ']
      _ = ∑ k : ZMod h, ζ ^ (k + 1).val := Finset.sum_congr rfl fun k _ => hstep k
      _ = ∑ k : ZMod h, ζ ^ k.val :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod h)) fun k => ζ ^ k.val
  have hsub : (ζ - 1) * ∑ k : ZMod h, ζ ^ k.val = 0 := by rw [sub_mul, key, one_mul, sub_self]
  exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hζ)
theorem sum_one_eq_card : ∑ _k : ZMod h, (1 : F) = (h : F) := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
variable {W : Type*} [AddCommGroup W] [Module F W]
theorem pow_apply_fixed (T : Module.End F W) {v : W} (hv : T v = v) (n : ℕ) : (T ^ n) v = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, hv, ih]
theorem pow_injective (T : Module.End F W) (hTh : T ^ h = 1) (k : ℕ) :
    Function.Injective (T ^ k) := by
  have hinv : (T ^ (k * (h - 1))) * (T ^ k) = 1 := by
    rw [← pow_add,
      show k * (h - 1) + k = h * k by
        conv_rhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne h))]
        ring,
      pow_mul, hTh, one_pow]
  intro x y hxy
  have h2 := congrArg (T ^ (k * (h - 1))) hxy
  rwa [← Module.End.mul_apply, ← Module.End.mul_apply, hinv, Module.End.one_apply,
    Module.End.one_apply] at h2
variable {κ : Type*} (b : Basis κ F W) (T : Module.End F W) (σ : Equiv.Perm κ)
theorem repr_sum_fourier_orbit_zero
    (hmon : ∀ (k : ℕ) (c : κ), ∃ a : F, (T ^ k) (b c) = a • b ((σ ^ k) c))
    {ε : F} {m : ℕ} {c c' : κ} (hcc' : ∀ k : ZMod h, (σ ^ k.val) c ≠ c') :
    b.repr (∑ k : ZMod h, ((ε ^ m)⁻¹ ^ k.val) • (T ^ k.val) (b c)) c' = 0 := by
  classical
  rw [map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨a, ha⟩ := hmon k.val c
  rw [ha]
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul]
  rw [if_neg (hcc' k), mul_zero, mul_zero]
theorem repr_sum_fourier_self_free
    (hmon : ∀ (k : ℕ) (c : κ), ∃ a : F, (T ^ k) (b c) = a • b ((σ ^ k) c))
    {ε : F} {m : ℕ} {c : κ} (hfree : ∀ k : ZMod h, (σ ^ k.val) c = c → k = 0) :
    b.repr (∑ k : ZMod h, ((ε ^ m)⁻¹ ^ k.val) • (T ^ k.val) (b c)) c = 1 := by
  classical
  rw [map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single (0 : ZMod h)]
  · simp only [ZMod.val_zero, pow_zero, one_smul, Module.End.one_apply,
      Basis.repr_self, Finsupp.single_eq_same]
  · intro k _ hk
    obtain ⟨a, ha⟩ := hmon k.val c
    rw [ha]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    rw [if_neg (fun heq => hk (hfree k heq)), mul_zero, mul_zero]
  · intro hc0; exact absurd (Finset.mem_univ _) hc0
theorem sum_fourier_fixed_eq (T : Module.End F W)
    {c₀ : κ} (hc₀ : T (b c₀) = b c₀) {ε : F} (m : ℕ) :
    (∑ k : ZMod h, ((ε ^ m)⁻¹ ^ k.val) • (T ^ k.val) (b c₀))
      = (∑ k : ZMod h, ((ε ^ m)⁻¹ ^ k.val)) • b c₀ := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_apply_fixed T hc₀]
theorem eigenspace_eq_span_fourier (b : Basis κ F W) (T : Module.End F W)
    {ε : F} (hε : ε ≠ 0) (hεh : ε ^ h = 1) (hTh : T ^ h = 1) (hh : (h : F) ≠ 0) (m : ℕ) :
    Module.End.eigenspace T (ε ^ m)
      = Submodule.span F (Set.range fun c : κ =>
          ∑ k : ZMod h, ((ε ^ m)⁻¹ ^ k.val) • (T ^ k.val) (b c)) := by
  have hop : (fun c : κ => ∑ k : ZMod h, ((ε ^ m)⁻¹ ^ k.val) • (T ^ k.val) (b c))
      = fun c => (∑ k : ZMod h, ((ε ^ m)⁻¹ ^ k.val) • T ^ k.val) (b c) := by
    funext c; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hop, ← range_sum_pow_eq_eigenspace T hε hεh hTh hh m, LinearMap.range_eq_map,
    ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl
theorem fourier_mem_span_rep (b : Basis κ F W) (T : Module.End F W) (σ : Equiv.Perm κ)
    (hmon : ∀ (k : ℕ) (c : κ), ∃ a : F, (T ^ k) (b c) = a • b ((σ ^ k) c))
    (hTh : T ^ h = 1)
    {ε : F} (hε : ε ≠ 0) (hεh : ε ^ h = 1) (m : ℕ) {c c' : κ}
    (hcc' : ∃ k : ZMod h, (σ ^ k.val) c' = c) :
    (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b c))
      ∈ Submodule.span F {∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b c')} := by
  obtain ⟨k, hk⟩ := hcc'
  obtain ⟨a, ha⟩ := hmon k.val c'
  rw [hk] at ha
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ha
    exact b.ne_zero c' (pow_injective T hTh k.val (by rw [ha, map_zero]))
  have hbc : b c = a⁻¹ • (T ^ k.val) (b c') := by
    rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  have heq : (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b c))
      = a⁻¹ • ∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) ((T ^ k.val) (b c')) := by
    rw [hbc]
    simp only [map_smul]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _
  rw [heq, sum_pow_smul_pow_comm T hε hεh hTh (b c') m k.val]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
theorem finrank_eigenspace_eq_card (b : Basis κ F W) (T : Module.End F W) {ε : F} {m : ℕ}
    {I : Type*} [Fintype I] (rep : I → κ)
    (hspan : Module.End.eigenspace T (ε ^ m) = Submodule.span F (Set.range fun i =>
      ∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b (rep i))))
    (hdiag : ∀ i, b.repr (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b (rep i))) (rep i) ≠ 0)
    (hoff : ∀ i i', i ≠ i' →
      b.repr (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b (rep i))) (rep i') = 0) :
    Module.finrank F (Module.End.eigenspace T (ε ^ m)) = Fintype.card I := by
  have hli : LinearIndependent F
      (fun i => ∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b (rep i))) :=
    linearIndependent_of_triangular b _ rep hdiag hoff
  rw [hspan, finrank_span_eq_card hli]
theorem finrank_eigenspace_eq_card_contributing [Finite κ]
    (b : Basis κ F W) (T : Module.End F W) (σ : Equiv.Perm κ)
    (hmon : ∀ (k : ℕ) (c : κ), ∃ a : F, (T ^ k) (b c) = a • b ((σ ^ k) c))
    (hTh : T ^ h = 1)
    {ε : F} (hε : ε ≠ 0) (hεh : ε ^ h = 1) (hh : (h : F) ≠ 0) (m : ℕ)
    (S : Finset κ)
    (hcover : ∀ c : κ, (∃ s ∈ S, ∃ k : ZMod h, (σ ^ k.val) s = c) ∨
      (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b c)) = 0)
    (hdisj : ∀ s ∈ S, ∀ s' ∈ S, (∃ k : ZMod h, (σ ^ k.val) s = s') → s = s')
    (hdiag : ∀ s ∈ S,
      b.repr (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b s)) s ≠ 0) :
    Module.finrank F (Module.End.eigenspace T (ε ^ m)) = S.card := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hspan : Module.End.eigenspace T (ε ^ m) = Submodule.span F (Set.range fun i : ↥S =>
      ∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b (i : κ))) := by
    rw [eigenspace_eq_span_fourier b T hε hεh hTh hh m]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨c, rfl⟩
      rcases hcover c with ⟨s, hsS, hk⟩ | hzero
      · refine Submodule.span_mono ?_ (fourier_mem_span_rep b T σ hmon hTh hε hεh m hk)
        rw [Set.singleton_subset_iff]
        exact ⟨⟨s, hsS⟩, rfl⟩
      · change (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b c)) ∈ _
        rw [hzero]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, rfl⟩; exact ⟨(i : κ), rfl⟩
  have hoff : ∀ i i' : ↥S, i ≠ i' →
      b.repr (∑ l : ZMod h, ((ε ^ m)⁻¹ ^ l.val) • (T ^ l.val) (b (i : κ))) (i' : κ) = 0 := by
    rintro ⟨s, hsS⟩ ⟨s', hs'S⟩ hne
    refine repr_sum_fourier_orbit_zero b T σ hmon (fun k hk => ?_)
    exact (fun h => hne (Subtype.ext h)) (hdisj s hsS s' hs'S ⟨k, hk⟩)
  have hcard := finrank_eigenspace_eq_card b T (Subtype.val : ↥S → κ) hspan
    (fun i => hdiag (i : κ) i.2) hoff
  rw [hcard, Fintype.card_coe]
theorem finrank_eigenspace_fixed_succ [Finite κ]
    (b : Basis κ F W) (T : Module.End F W) (σ : Equiv.Perm κ)
    (hmon : ∀ (k : ℕ) (c : κ), ∃ a : F, (T ^ k) (b c) = a • b ((σ ^ k) c))
    (hσ : σ ^ h = 1) (hTh : T ^ h = 1)
    {ε : F} (hprim : IsPrimitiveRoot ε h) (hh : (h : F) ≠ 0)
    {c₀ : κ} (hc₀ : T (b c₀) = b c₀) (hfixσ : σ c₀ = c₀)
    (hfree : ∀ c : κ, c ≠ c₀ → ∀ k : ZMod h, (σ ^ k.val) c = c → k = 0)
    {m : ℕ} (hm : ε ^ m ≠ 1) :
    Module.finrank F (Module.End.eigenspace T (ε ^ 0))
      = Module.finrank F (Module.End.eigenspace T (ε ^ m)) + 1 := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  let inst : Setoid κ := orbitSetoid σ hσ
  have hε0 : ε ≠ 0 := hprim.ne_zero (NeZero.ne h)
  have hεh : ε ^ h = 1 := hprim.pow_eq_one
  set rep : κ → κ := fun c => (Quotient.mk inst c).out with hrepdef
  have hmk_rep : ∀ c, Quotient.mk inst (rep c) = Quotient.mk inst c := fun c => Quotient.out_eq _
  have hrep_equiv : ∀ c, ∃ k : ZMod h, (σ ^ k.val) (rep c) = c :=
    fun c => Quotient.exact (hmk_rep c)
  have hrep_idem : ∀ c, rep (rep c) = rep c := fun c => by
    change (Quotient.mk inst (rep c)).out = (Quotient.mk inst c).out
    rw [hmk_rep]
  have hc₀pow : ∀ n : ℕ, (σ ^ n) c₀ = c₀ := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, hfixσ, ih]
  have hrep_c₀ : rep c₀ = c₀ := by
    obtain ⟨k, hk⟩ := hrep_equiv c₀
    exact (σ ^ k.val).injective (by rw [hk, hc₀pow k.val])
  have honly_c₀ : ∀ c, rep c = c₀ → c = c₀ := by
    intro c hc
    obtain ⟨k, hk⟩ := hrep_equiv c
    rw [hc] at hk
    rw [← hk, hc₀pow k.val]
  have hdistinct : ∀ c c' : κ, rep c = c → rep c' = c' →
      (∃ k : ZMod h, (σ ^ k.val) c = c') → c = c' := by
    intro c c' hc hc' hcc'
    have : Quotient.mk inst c = Quotient.mk inst c' := Quotient.sound hcc'
    calc c = rep c := hc.symm
      _ = (Quotient.mk inst c).out := rfl
      _ = (Quotient.mk inst c').out := by rw [this]
      _ = rep c' := rfl
      _ = c' := hc'
  have hg_c₀_zero : ∀ m', ε ^ m' ≠ 1 →
      (∑ l : ZMod h, ((ε ^ m')⁻¹ ^ l.val) • (T ^ l.val) (b c₀)) = 0 := by
    intro m' hm'
    have hroot : ((ε ^ m')⁻¹) ^ h = 1 := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hεh, one_pow, inv_one]
    have hne1 : (ε ^ m')⁻¹ ≠ 1 := by rw [ne_eq, inv_eq_one]; exact hm'
    rw [sum_fourier_fixed_eq b T hc₀ m', sum_pow_val_eq_zero hroot hne1, zero_smul]
  have count : ∀ m' : ℕ, Module.finrank F (Module.End.eigenspace T (ε ^ m'))
      = (Finset.univ.filter (fun c => rep c = c ∧ (ε ^ m' = 1 ∨ c ≠ c₀))).card := by
    intro m'
    set S : Finset κ := Finset.univ.filter (fun c => rep c = c ∧ (ε ^ m' = 1 ∨ c ≠ c₀)) with hSdef
    have hSmem : ∀ c, c ∈ S ↔ rep c = c ∧ (ε ^ m' = 1 ∨ c ≠ c₀) := by
      intro c; rw [hSdef, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ c)
    refine finrank_eigenspace_eq_card_contributing b T σ hmon hTh hε0 hεh hh m' S ?_ ?_ ?_
    · intro c
      by_cases hm1 : ε ^ m' = 1
      · exact Or.inl ⟨rep c, (hSmem _).2 ⟨hrep_idem c, Or.inl hm1⟩, hrep_equiv c⟩
      · by_cases hc0 : rep c = c₀
        · exact Or.inr (by rw [honly_c₀ c hc0]; exact hg_c₀_zero m' hm1)
        · exact Or.inl ⟨rep c, (hSmem _).2 ⟨hrep_idem c, Or.inr hc0⟩, hrep_equiv c⟩
    · intro s hsS s' hs'S hss'
      exact hdistinct s s' ((hSmem s).mp hsS).1 ((hSmem s').mp hs'S).1 hss'
    · intro s hsS
      rw [hSmem] at hsS
      by_cases hc0 : s = c₀
      · subst hc0
        have hm1 : ε ^ m' = 1 := hsS.2.resolve_right (by simp)
        rw [sum_fourier_fixed_eq b T hc₀ m', hm1, inv_one]
        simp only [one_pow]
        rw [sum_one_eq_card]
        simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
        exact hh
      · rw [repr_sum_fourier_self_free b T σ hmon (hfree s hc0)]; exact one_ne_zero
  rw [count 0, count m]
  have hPeq : (Finset.univ.filter (fun c => rep c = c ∧ (ε ^ 0 = 1 ∨ c ≠ c₀)))
      = Finset.univ.filter (fun c => rep c = c) :=
    Finset.filter_congr fun c _ => by simp [pow_zero]
  have hQeq : (Finset.univ.filter (fun c => rep c = c ∧ (ε ^ m = 1 ∨ c ≠ c₀)))
      = Finset.univ.filter (fun c => rep c = c ∧ c ≠ c₀) :=
    Finset.filter_congr fun c _ => by simp only [hm, false_or]
  rw [hPeq, hQeq]
  have hins : Finset.univ.filter (fun c => rep c = c)
      = insert c₀ (Finset.univ.filter (fun c => rep c = c ∧ c ≠ c₀)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hc
      by_cases h : c = c₀
      · exact Or.inl h
      · exact Or.inr ⟨hc, h⟩
    · rintro (rfl | ⟨hc, _⟩)
      · exact hrep_c₀
      · exact hc
  have hnotmem : c₀ ∉ Finset.univ.filter (fun c => rep c = c ∧ c ≠ c₀) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun _ h => absurd rfl h
  rw [hins, Finset.card_insert_of_notMem hnotmem]
end CyclicPermEigen
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation Module EigenspaceUnderCyclicAction
theorem mulAut_toEquiv_pow_apply {M : Type*} [Group M] (e : MulAut M) (k : ℕ) (c : M) :
    ((e.toEquiv) ^ k) c = (e ^ k) c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, MulAut.mul_apply]
    rfl
variable {F : Type*} [Field F] [IsAlgClosed F]
variable {P : Type*} [Group P] {V : Type*} [AddCommGroup V] [Module F V]
theorem finrank_cyclicEndConjEigenspaceFin_succ
    [Finite P] [Invertible (Nat.card P : F)] [FiniteDimensional F V]
    (ρ : Representation F P V) [ρ.IsIrreducible] (hf : Function.Injective ρ)
    (hcl : commutator P ≤ Subgroup.center P)
    (φ : P ≃* P) (T : LinearMap.GeneralLinearGroup F V)
    (hint : ∀ p : P, (T : Module.End F V) * ρ p = ρ (φ p) * (T : Module.End F V))
    {h : ℕ} [NeZero h] (hφh : φ ^ h = 1)
    {ε : F} (hprim : IsPrimitiveRoot ε h) (hh : (h : F) ≠ 0)
    (hcent : ∀ k : ZMod h, k ≠ 0 → ∀ c : P ⧸ Subgroup.center P,
        ((quotientCenterCongr φ ^ k.val) c) = c → c = 1) :
    ∀ m : Fin h, m ≠ 0 →
      finrank F (cyclicEndConjEigenspaceFin ε T (0 : Fin h))
        = finrank F (cyclicEndConjEigenspaceFin ε T m) + 1 := by
  intro m hm
  set σ : Equiv.Perm (P ⧸ Subgroup.center P) := (quotientCenterCongr φ).toEquiv with hσdef
  have hbridge : ∀ (k : ℕ) (c : P ⧸ Subgroup.center P), (σ ^ k) c = (quotientCenterCongr φ ^ k) c :=
    fun k c => mulAut_toEquiv_pow_apply (quotientCenterCongr φ) k c
  have hmon : ∀ (k : ℕ) (c : P ⧸ Subgroup.center P),
      ∃ a : F, ((cyclicEndConj T) ^ k) (burnsideBasis ρ hf hcl c)
        = a • burnsideBasis ρ hf hcl ((σ ^ k) c) := by
    intro k c
    obtain ⟨a, ha⟩ := cyclicEndConj_pow_burnsideBasisOfSection ρ hf hcl φ T hint
      Quotient.out (fun c => Quotient.out_eq' c) k c
    exact ⟨a, by rw [hbridge]; exact ha⟩
  have hTh : (cyclicEndConj T) ^ h = 1 := cyclicEndConj_pow_eq_one ρ φ T hint hφh
  have hσh : σ ^ h = 1 := by
    ext c
    induction c using QuotientGroup.induction_on with
    | _ g => rw [hbridge, quotientCenterCongr_pow_mk, hφh]; rfl
  have hfixσ : σ (1 : P ⧸ Subgroup.center P) = 1 := by
    rw [hσdef]; exact map_one (quotientCenterCongr φ)
  have hc₀ : cyclicEndConj T (burnsideBasis ρ hf hcl 1) = burnsideBasis ρ hf hcl 1 := by
    have hmem : Quotient.out (1 : P ⧸ Subgroup.center P) ∈ Subgroup.center P := by
      have h1 : ((Quotient.out (1 : P ⧸ Subgroup.center P) : P) : P ⧸ Subgroup.center P) = 1 :=
        Quotient.out_eq' (1 : P ⧸ Subgroup.center P)
      rwa [QuotientGroup.eq_one_iff] at h1
    obtain ⟨s, hs⟩ := center_isScalar ρ hmem
    rw [burnsideBasis_apply, hs, map_smul]
    congr 1
    ext v
    rw [cyclicEndConj_apply]
    simp only [LinearMap.id_coe, id_eq]
    exact T.toLinearEquiv.apply_symm_apply v
  have hfree : ∀ c : P ⧸ Subgroup.center P, c ≠ 1 → ∀ k : ZMod h, (σ ^ k.val) c = c → k = 0 := by
    intro c hc k hk
    by_contra hk0
    exact hc (hcent k hk0 c (by rw [← hbridge k.val c]; exact hk))
  have hmne : ε ^ (m : ℕ) ≠ 1 := fun hone => by
    have hdvd : h ∣ (m : ℕ) := (hprim.pow_eq_one_iff_dvd _).mp hone
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h0 => hm (Fin.ext h0))) hdvd
    omega
  exact CyclicPermEigen.finrank_eigenspace_fixed_succ (burnsideBasis ρ hf hcl) (cyclicEndConj T) σ
    hmon hσh hTh hprim hh hc₀ hfixσ hfree hmne
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Finset
theorem exists_pos_neg_of_sum_sq_eq_two {α : Type*} [Fintype α]
    (d : α → ℤ) (hsum : ∑ i, d i = 0) (hsq : ∑ i, d i ^ 2 = 2) :
    ∃ i j : α, i ≠ j ∧ d i = 1 ∧ d j = -1 ∧ ∀ k, d k ≠ 0 → k = i ∨ k = j := by
  classical
  set S : Finset α := univ.filter (fun i => d i ≠ 0) with hS
  have hmemS : ∀ k, k ∈ S ↔ d k ≠ 0 := by
    intro k; simp [hS]
  have hsupp : ∑ i ∈ S, d i ^ 2 = 2 := by
    rw [hS, sum_filter, ← hsq]
    exact sum_congr rfl fun i _ => by by_cases h : d i = 0 <;> simp [h]
  have hsum' : ∑ i ∈ S, d i = 0 := by
    have heq : ∑ i ∈ S, d i = ∑ i, d i := by
      rw [hS, sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : d i = 0 <;> simp [h]
    rw [heq, hsum]
  have hge : ∀ i ∈ S, (1 : ℤ) ≤ d i ^ 2 := by
    intro i hi
    have hne : d i ≠ 0 := (hmemS i).mp hi
    have h0 : d i ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have h1 : (0 : ℤ) ≤ d i ^ 2 := sq_nonneg _
    omega
  have hcard : S.card = 2 := by
    have hle : (S.card : ℤ) ≤ 2 := by
      calc (S.card : ℤ) = ∑ _i ∈ S, (1 : ℤ) := by simp
        _ ≤ ∑ i ∈ S, d i ^ 2 := sum_le_sum hge
        _ = 2 := hsupp
    have hcard2 : S.card ≤ 2 := by exact_mod_cast hle
    have hne0 : S.card ≠ 0 := by
      intro h; rw [card_eq_zero] at h; rw [h, sum_empty] at hsupp; norm_num at hsupp
    have hne1 : S.card ≠ 1 := by
      intro h
      obtain ⟨a, ha⟩ := card_eq_one.mp h
      rw [ha, sum_singleton] at hsupp
      have hb1 : d a ≤ 2 := by nlinarith [sq_nonneg (d a - 2)]
      have hb2 : -2 ≤ d a := by nlinarith [sq_nonneg (d a + 2)]
      interval_cases (d a) <;> simp_all
    omega
  obtain ⟨i, j, hij, hSeq⟩ := card_eq_two.mp hcard
  have hinotj : i ∉ ({j} : Finset α) := by simp [hij]
  have hsupp' : d i ^ 2 + d j ^ 2 = 2 := by
    rw [hSeq, sum_insert hinotj, sum_singleton] at hsupp; exact hsupp
  have hsum'' : d i + d j = 0 := by
    rw [hSeq, sum_insert hinotj, sum_singleton] at hsum'; exact hsum'
  have hii : i ∈ S := hSeq ▸ mem_insert_self i {j}
  have hjj : j ∈ S := hSeq ▸ mem_insert_of_mem (mem_singleton_self j)
  have hi2 : d i ^ 2 = 1 := by have := hge i hii; have := hge j hjj; omega
  have hj2 : d j ^ 2 = 1 := by have := hge i hii; have := hge j hjj; omega
  have hisupp : ∀ k, d k ≠ 0 → k = i ∨ k = j := by
    intro k hk
    have : k ∈ S := (hmemS k).mpr hk
    rw [hSeq, mem_insert, mem_singleton] at this; exact this
  have hival : d i = 1 ∨ d i = -1 := by rw [← mul_self_eq_one_iff, ← sq]; exact hi2
  rcases hival with h | h
  · exact ⟨i, j, hij, h, by omega, hisupp⟩
  · exact ⟨j, i, hij.symm, by omega, h, fun k hk => (hisupp k hk).symm⟩
theorem card_filter_ne_shift_eq_two {h : ℕ} [NeZero h] (n : ZMod h → ℤ) {m : ZMod h}
    (hsq : ∑ i, (n i - n (i + m)) ^ 2 = 2) :
    (univ.filter (fun i => n i ≠ n (i + m))).card = 2 := by
  classical
  have hshift : ∑ x, n (x + m) = ∑ x, n x :=
    Fintype.sum_equiv (Equiv.addRight m) (fun x => n (x + m)) n (fun _ => rfl)
  have hsum : ∑ i, (n i - n (i + m)) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  obtain ⟨a, b, hab, ha, hb, hsupp⟩ :=
    exists_pos_neg_of_sum_sq_eq_two (fun i => n i - n (i + m)) hsum hsq
  have hfilter : (univ.filter (fun i => n i ≠ n (i + m))) = {a, b} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [← sub_ne_zero]
    constructor
    · exact hsupp i
    · rintro (rfl | rfl)
      · rw [ha]; norm_num
      · rw [hb]; norm_num
  rw [hfilter, Finset.card_pair hab]
theorem sum_ne_pairs_eq {h : ℕ} [NeZero h] (n : ZMod h → ℤ)
    (H : ∀ m : ZMod h, m ≠ 0 → ∑ i, (n i - n (i + m)) ^ 2 = 2) :
    ∑ i, ∑ j, (if n i ≠ n j then (1 : ℕ) else 0) = 2 * (h - 1) := by
  classical
  have step1 : (∑ i, ∑ j, (if n i ≠ n j then (1 : ℕ) else 0))
      = ∑ i, ∑ m, (if n i ≠ n (i + m) then (1 : ℕ) else 0) :=
    Finset.sum_congr rfl fun i _ =>
      (Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ => rfl).symm
  rw [step1, Finset.sum_comm]
  have step2 : ∀ m : ZMod h, (∑ i, (if n i ≠ n (i + m) then (1 : ℕ) else 0))
      = if m = 0 then 0 else 2 := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm, Finset.sum_boole]
      exact_mod_cast card_filter_ne_shift_eq_two n (H m hm)
  rw [Finset.sum_congr rfl fun m _ => step2 m, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, smul_eq_mul, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card]
  ring
theorem sum_mult_add_eq {h : ℕ} [NeZero h] (n : ZMod h → ℤ)
    (H : ∀ m : ZMod h, m ≠ 0 → ∑ i, (n i - n (i + m)) ^ 2 = 2) :
    (∑ i, (univ.filter (fun j => n j = n i)).card) + 2 * (h - 1) = h ^ 2 := by
  classical
  have hP2 : ∑ i, (univ.filter (fun j => n i ≠ n j)).card = 2 * (h - 1) := by
    rw [← sum_ne_pairs_eq n H]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_boole _ _).symm
  have hcompl : ∀ i, (univ.filter (fun j => n j = n i)).card
      + (univ.filter (fun j => n i ≠ n j)).card = h := by
    intro i
    have h1 : (univ.filter (fun j => n i ≠ n j)) = (univ.filter (fun j => ¬ n j = n i)) :=
      Finset.filter_congr fun j _ => ne_comm
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  calc (∑ i, (univ.filter (fun j => n j = n i)).card) + 2 * (h - 1)
      = (∑ i, (univ.filter (fun j => n j = n i)).card)
        + ∑ i, (univ.filter (fun j => n i ≠ n j)).card := by rw [hP2]
    _ = ∑ i, ((univ.filter (fun j => n j = n i)).card
        + (univ.filter (fun j => n i ≠ n j)).card) := by rw [← Finset.sum_add_distrib]
    _ = ∑ _i : ZMod h, h := Finset.sum_congr rfl fun i _ => hcompl i
    _ = h ^ 2 := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; ring
theorem exists_outlier {h : ℕ} [NeZero h] (hh : 2 ≤ h) (n : ZMod h → ℤ)
    (H : ∀ m : ZMod h, m ≠ 0 → ∑ i, (n i - n (i + m)) ^ 2 = 2) :
    ∃ (i₁ : ZMod h) (v₀ : ℤ), (∀ i, i ≠ i₁ → n i = v₀) ∧ n i₁ ≠ v₀ := by
  classical
  have : Fact (1 < h) := ⟨by omega⟩
  have hcu : (univ : Finset (ZMod h)).card = h := by rw [Finset.card_univ, ZMod.card]
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image (univ : Finset (ZMod h))
      (fun i => (univ.filter (fun j => n j = n i)).card) ⟨0, mem_univ 0⟩
  set C := (univ.filter (fun j => n j = n i₀)).card with hC
  have hbound : (∑ i, (univ.filter (fun j => n j = n i)).card) ≤ h * C :=
    calc (∑ i, (univ.filter (fun j => n j = n i)).card)
        ≤ ∑ _i : ZMod h, C := Finset.sum_le_sum fun i _ => hi₀ i (mem_univ i)
      _ = h * C := by rw [Finset.sum_const, hcu, smul_eq_mul]
  have hP3 := sum_mult_add_eq n H
  have hle : C ≤ h := hC ▸ le_trans (Finset.card_filter_le _ _) (le_of_eq hcu)
  have hcne : C ≠ h := by
    intro hc
    have huniv : univ.filter (fun j => n j = n i₀) = univ :=
      Finset.eq_univ_of_card _ (by rw [← hC, hc, ZMod.card])
    have hconst : ∀ j, n j = n i₀ := fun j => by
      have hj : j ∈ univ.filter (fun j => n j = n i₀) := by rw [huniv]; exact mem_univ j
      simpa using hj
    have := H 1 one_ne_zero
    rw [Finset.sum_eq_zero fun i _ => by rw [hconst i, hconst (i + 1)]; ring] at this
    exact two_ne_zero this.symm
  have hge : h - 1 ≤ C := by
    by_contra hlt
    rw [not_le] at hlt
    have hC2 : (C : ℤ) + 2 ≤ (h : ℤ) := by
      have : C + 2 ≤ h := by omega
      exact_mod_cast this
    have h1 : (1 : ℕ) ≤ h := by omega
    have hbz : (∑ i, ((univ.filter (fun j => n j = n i)).card : ℤ)) ≤ (h : ℤ) * C := by
      exact_mod_cast hbound
    have hpz : (∑ i, ((univ.filter (fun j => n j = n i)).card : ℤ)) + 2 * ((h : ℤ) - 1)
        = (h : ℤ) ^ 2 := by
      have hh3 := hP3; zify [h1] at hh3; linarith [hh3]
    have hmul : (h : ℤ) * C ≤ (h : ℤ) * ((h : ℤ) - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [hbz, hpz, hmul]
  have hCeq : C = h - 1 := by omega
  have hcompl : (univ.filter (fun j => n j ≠ n i₀)).card = 1 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod h)))
      (fun j => n j = n i₀)
    simp only [ne_eq] at hadd ⊢
    rw [hcu, ← hC] at hadd
    omega
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨i₁, n i₀, fun i hi => ?_, ?_⟩
  · by_contra hni
    have : i ∈ univ.filter (fun j => n j ≠ n i₀) := by simp [hni]
    rw [hi₁, mem_singleton] at this
    exact hi this
  · have : i₁ ∈ univ.filter (fun j => n j ≠ n i₀) := by rw [hi₁]; exact mem_singleton_self i₁
    simpa using this
theorem prop24j {h : ℕ} [NeZero h] (hh : 2 ≤ h) (n : ZMod h → ℤ)
    (H : ∀ m : ZMod h, m ≠ 0 → ∑ i, (n i - n (i + m)) ^ 2 = 2) :
    ∃ (i₁ : ZMod h) (v₀ δ : ℤ), (δ = 1 ∨ δ = -1) ∧ (∀ i, i ≠ i₁ → n i = v₀) ∧
      n i₁ = v₀ + δ ∧ (∑ i, n i) = (h : ℤ) * v₀ + δ := by
  classical
  have : Fact (1 < h) := ⟨by omega⟩
  have hcu : (univ : Finset (ZMod h)).card = h := by rw [Finset.card_univ, ZMod.card]
  obtain ⟨i₁, v₀, hconst, _hne⟩ := exists_outlier hh n H
  have hm : (1 : ZMod h) ≠ 0 := one_ne_zero
  have hi₁m : i₁ - 1 ≠ i₁ := fun hc => hm (sub_eq_self.mp hc)
  have hf0 : ∀ x ∈ (univ : Finset (ZMod h)), x ∉ ({i₁, i₁ - 1} : Finset (ZMod h)) →
      (n x - n (x + 1)) ^ 2 = 0 := by
    intro x _ hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    rw [hconst x hx.1, hconst (x + 1) (fun hc => hx.2 (eq_sub_of_add_eq hc)), sub_self]; ring
  have hsq1 : (n i₁ - v₀) ^ 2 = 1 := by
    have h2 := H 1 hm
    rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₁ - 1} : Finset (ZMod h))) hf0,
      Finset.sum_pair hi₁m.symm,
      hconst (i₁ + 1) (fun hc => hm (by simpa using sub_eq_zero.mpr hc)),
      hconst (i₁ - 1) hi₁m, sub_add_cancel] at h2
    nlinarith [h2]
  have hsumn : (∑ i, n i) = (h : ℤ) * v₀ + (n i₁ - v₀) := by
    rw [← Finset.add_sum_erase univ n (mem_univ i₁),
      Finset.sum_congr rfl (fun i hi => hconst i (Finset.ne_of_mem_erase hi)),
      Finset.sum_const, Finset.card_erase_of_mem (mem_univ i₁), hcu, nsmul_eq_mul]
    push_cast [Nat.cast_sub (show 1 ≤ h by omega)]
    ring
  refine ⟨i₁, v₀, n i₁ - v₀, ?_, hconst, by ring, hsumn⟩
  have hmul : (n i₁ - v₀) * (n i₁ - v₀) = 1 := by rw [← pow_two]; exact hsq1
  exact mul_self_eq_one_iff.mp hmul
theorem prop24k {h : ℕ} [NeZero h] (hh : 2 ≤ h) (n : ZMod h → ℤ) (hpos : ∀ i, 0 ≤ n i)
    (hq : 2 ≤ ∑ i, n i) (H : ∀ m : ZMod h, m ≠ 0 → ∑ i, (n i - n (i + m)) ^ 2 = 2)
    (h0 : n 0 = 0) : (∑ i, n i) = (h : ℤ) - 1 := by
  have : Fact (1 < h) := ⟨by omega⟩
  obtain ⟨i₁, v₀, δ, hδ, hconst, hi₁, hsum⟩ := prop24j hh n H
  by_cases hi0 : i₁ = 0
  · subst hi0
    have hv : v₀ + δ = 0 := hi₁.symm.trans h0
    have hv0 : (0 : ℤ) ≤ v₀ := by rw [← hconst 1 one_ne_zero]; exact hpos 1
    rcases hδ with hd | hd
    · exfalso; rw [hd] at hv; omega
    · have : v₀ = 1 := by rw [hd] at hv; omega
      rw [hsum, hd, this]; ring
  · exfalso
    have hv0 : v₀ = 0 := by rw [← hconst 0 (fun hc => hi0 hc.symm), h0]
    rw [hsum, hv0, mul_zero, zero_add] at hq
    rcases hδ with hd | hd <;> rw [hd] at hq <;> omega
theorem prop24k_fin {h : ℕ} [NeZero h] (hh : 2 ≤ h) (n : Fin h → ℤ) (hpos : ∀ i, 0 ≤ n i)
    (hq : 2 ≤ ∑ i, n i) (H : ∀ m : Fin h, m ≠ 0 → ∑ i, (n i - n (i + m)) ^ 2 = 2)
    (h0 : n 0 = 0) : (∑ i, n i) = (h : ℤ) - 1 := by
  classical
  let e : Fin h ≃+* ZMod h := ZMod.finEquiv h
  set n' : ZMod h → ℤ := fun z => n (e.symm z) with hn'
  have hsumeq : ∑ i, n i = ∑ i', n' i' :=
    Fintype.sum_equiv e.toEquiv _ _ fun i => by simp [hn']
  have H' : ∀ m' : ZMod h, m' ≠ 0 → ∑ i', (n' i' - n' (i' + m')) ^ 2 = 2 := by
    intro m' hm'
    have hm : e.symm m' ≠ 0 := fun hc => hm' (by rw [← e.apply_symm_apply m', hc, map_zero])
    rw [← H (e.symm m') hm]
    refine (Fintype.sum_equiv e.toEquiv _ _ fun i => ?_).symm
    simp [hn', map_add]
  have hpos' : ∀ i', 0 ≤ n' i' := fun i' => by rw [hn']; exact hpos _
  have h0' : n' 0 = 0 := by change n (e.symm (0 : ZMod h)) = 0; rw [map_zero]; exact h0
  rw [hsumeq]
  exact prop24k hh n' hpos' (hsumeq ▸ hq) H' h0'
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Finset EigenspaceUnderCyclicAction Module
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
theorem sum_eigenspaceFinDim_eq_sub_one_of_finrank_cyclicEndConjEigenspace {epsilon : F}
    {g : LinearMap.GeneralLinearGroup F V} {h : ℕ} [NeZero h] [FiniteDimensional F V]
    (hprim : IsPrimitiveRoot epsilon h)
    (hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily epsilon (g : Module.End F V) h))
    (hh : 2 ≤ h)
    (hEdim : ∀ m : Fin h, m ≠ 0 →
      finrank F (cyclicEndConjEigenspaceFin epsilon g (0 : Fin h))
        = finrank F (cyclicEndConjEigenspaceFin epsilon g m) + 1)
    (hq : 2 ≤ ∑ i : Fin h, (cyclicEigenspaceFinDim epsilon (g : Module.End F V) i : ℤ))
    (h0 : cyclicEigenspaceFinDim epsilon (g : Module.End F V) (0 : Fin h) = 0) :
    (∑ i : Fin h, (cyclicEigenspaceFinDim epsilon (g : Module.End F V) i : ℤ)) = (h : ℤ) - 1 := by
  have Hsum : ∀ m : Fin h, m ≠ 0 →
      ∑ i : Fin h, ((cyclicEigenspaceFinDim epsilon (g : Module.End F V) i : ℤ)
        - (cyclicEigenspaceFinDim epsilon (g : Module.End F V) (i + m) : ℤ)) ^ 2 = 2 := by
    intro m hm
    rw [sum_sq_sub_finrank_cyclicEndConjEigenspaceFin hprim hV m, hEdim m hm]
    push_cast; ring
  exact prop24k_fin hh (fun i => (cyclicEigenspaceFinDim epsilon (g : Module.End F V) i : ℤ))
    (fun i => Int.natCast_nonneg _) hq Hsum (by simpa using h0)
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation Module EigenspaceUnderCyclicAction
open OddOrder.Isaacs.Ch03 (IsAInvariant)
variable {G : Type*} [Group G]
noncomputable def conjAutOfNormal (P : Subgroup G) [P.Normal] (x : G) : P ≃* P :=
  (MulEquiv.subgroupMap (MulAut.conj x) P).trans
    (MulEquiv.subgroupCongr (Subgroup.Normal.conj_smul_eq_self x P))
@[simp]
theorem conjAutOfNormal_apply_coe (P : Subgroup G) [P.Normal] (x : G) (p : P) :
    (conjAutOfNormal P x p : G) = x * (p : G) * x⁻¹ := rfl
theorem conjAutOfNormal_pow_apply_coe (P : Subgroup G) [P.Normal] (x : G) (k : ℕ) (p : P) :
    (((conjAutOfNormal P x) ^ k) p : G) = x ^ k * (p : G) * (x ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, conjAutOfNormal_apply_coe, ih]
    group
theorem conjAutOfNormal_pow_eq_one (P : Subgroup G) [P.Normal] {x : G} {h : ℕ} (hx : x ^ h = 1) :
    (conjAutOfNormal P x) ^ h = 1 := by
  ext p
  rw [conjAutOfNormal_pow_apply_coe, hx]
  simp
theorem quotientCenter_fixedFree_of_centralizer_le_center
    [Finite G] (P : Subgroup G) [P.Normal]
    (x : G) {h : ℕ} (hxh : x ^ h = 1) (hcop : Nat.Coprime h (Nat.card P))
    (hCP : ∀ k : ZMod h, k ≠ 0 → ∀ p : P,
        (conjAutOfNormal P x ^ k.val) p = p → p ∈ Subgroup.center P) :
    ∀ k : ZMod h, k ≠ 0 → ∀ c : P ⧸ Subgroup.center P,
        ((quotientCenterCongr (conjAutOfNormal P x) ^ k.val) c) = c → c = 1 := by
  classical
  intro k hk c hfix
  set φ₀ : P ≃* P := conjAutOfNormal P x with hφ₀
  have hiter : ∀ (t : (P ⧸ Subgroup.center P) ≃* (P ⧸ Subgroup.center P)) (d) (m : ℕ),
      t d = d → (t ^ m) d = d := by
    intro t d m ht
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, MulAut.mul_apply, ht]; exact ih
  set g : P := Quotient.out c with hg
  have hgc : (g : P ⧸ Subgroup.center P) = c := by rw [hg]; exact Quotient.out_eq' c
  have hωh : (φ₀ ^ k.val) ^ h = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hφ₀, conjAutOfNormal_pow_eq_one P hxh, one_pow]
  have hAcard : Nat.card (Subgroup.zpowers (φ₀ ^ k.val)) ∣ h := by
    rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hωh
  have hCopN : Nat.Coprime (Nat.card (Subgroup.zpowers (φ₀ ^ k.val)))
      (Nat.card (Subgroup.center P)) :=
    (hcop.coprime_dvd_left hAcard).coprime_dvd_right (Subgroup.card_subgroup_dvd_card _)
  have hSolv : Group.IsSolvable ↥(Subgroup.zpowers (φ₀ ^ k.val)) ∨
      Group.IsSolvable ↥(Subgroup.center P) :=
    Or.inr (Group.isSolvable_of_comm fun a b => Subtype.ext
        (Subgroup.mem_center_iff.mp a.2 b.1).symm)
  have hN_inv : IsAInvariant (Subgroup.zpowers (φ₀ ^ k.val)).subtype (Subgroup.center P) :=
    IsAInvariant.center _
  have hg_fix : ∀ a : Subgroup.zpowers (φ₀ ^ k.val),
      ∃ n ∈ Subgroup.center P, (Subgroup.zpowers (φ₀ ^ k.val)).subtype a g = g * n := by
    intro a
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr a.2
    have key : (Subgroup.zpowers (φ₀ ^ k.val)).subtype a g = (φ₀ ^ (k.val * m)) g := by
      rw [show (Subgroup.zpowers (φ₀ ^ k.val)).subtype a = (φ₀ ^ k.val) ^ m from hm.symm,
        ← pow_mul]
    have hquot : ((Subgroup.zpowers (φ₀ ^ k.val)).subtype a g : P ⧸ Subgroup.center P) = c := by
      rw [key, ← quotientCenterCongr_pow_mk, hgc, pow_mul]
      exact hiter ((quotientCenterCongr φ₀) ^ k.val) c m hfix
    refine ⟨g⁻¹ * (Subgroup.zpowers (φ₀ ^ k.val)).subtype a g, ?_, by group⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hgc, hquot,
      inv_mul_cancel]
  obtain ⟨w, hw_fix, n, hn, hwn⟩ :=
    OddOrder.Isaacs.Ch04.coprime_fixedPoints_quotient_of_coprime_normal
      hCopN hSolv hN_inv hg_fix
  have hωw : (φ₀ ^ k.val) w = w := hw_fix ⟨φ₀ ^ k.val, Subgroup.mem_zpowers _⟩
  have hw_center : w ∈ Subgroup.center P := hCP k hk w hωw
  have hg_center : g ∈ Subgroup.center P := by
    have hgwn : g = w * n⁻¹ := by rw [hwn]; group
    rw [hgwn]; exact Subgroup.mul_mem _ hw_center (Subgroup.inv_mem _ hn)
  rw [← hgc, QuotientGroup.eq_one_iff]
  exact hg_center
private theorem cyclicEndConj_keystoneData_of_faithful_irreducible
    {F : Type*} [Field F] [IsAlgClosed F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Finite G]
    (P : Subgroup G) [P.Normal] [Invertible (Nat.card P : F)]
    (ρ : Representation F G V) (hf : Function.Injective ρ)
    (hcl : commutator P ≤ Subgroup.center P)
    (x : G) {h : ℕ} [NeZero h] (hxh : x ^ h = 1)
    {ε : F} (hprim : IsPrimitiveRoot ε h) (hh : (h : F) ≠ 0)
    (hVP : Representation.IsIrreducible (ρ.comp P.subtype))
    (hcent : ∀ k : ZMod h, k ≠ 0 → ∀ c : P ⧸ Subgroup.center P,
        ((quotientCenterCongr (conjAutOfNormal P x) ^ k.val) c) = c → c = 1) :
    DirectSum.IsInternal (cyclicEigenspaceFinFamily ε (ρ.asGroupHom x : Module.End F V) h) ∧
    (∀ m : Fin h, m ≠ 0 →
      Module.finrank F (cyclicEndConjEigenspaceFin ε (ρ.asGroupHom x) (0 : Fin h))
        = Module.finrank F (cyclicEndConjEigenspaceFin ε (ρ.asGroupHom x) m) + 1) ∧
    (∑ i : Fin h, cyclicEigenspaceFinDim ε (ρ.asGroupHom x : Module.End F V) i
        = Module.finrank F V) := by
  classical
  set ρP : Representation F P V := ρ.comp P.subtype with hρP
  have : Representation.IsIrreducible ρP := hVP
  set φ : P ≃* P := conjAutOfNormal P x with hφ
  set T : LinearMap.GeneralLinearGroup F V := ρ.asGroupHom x with hT
  have hTcoe : (T : Module.End F V) = ρ x := by rw [hT]; exact MonoidHom.coe_toHomUnits ρ x
  have hfP : Function.Injective ρP := fun a b hab => Subtype.ext (hf hab)
  have hint : ∀ p : P, (T : Module.End F V) * ρP p = ρP (φ p) * (T : Module.End F V) := by
    intro p
    rw [hTcoe]
    change ρ x * ρ (p : G) = ρ ((φ p : P) : G) * ρ x
    rw [conjAutOfNormal_apply_coe, ← map_mul, ← map_mul]
    congr 1
    group
  have hφh : φ ^ h = 1 := conjAutOfNormal_pow_eq_one P hxh
  have hTEnd_h : (T : Module.End F V) ^ h = 1 := by
    rw [hTcoe, ← map_pow, hxh, map_one]
  have hV : DirectSum.IsInternal (cyclicEigenspaceFinFamily ε (T : Module.End F V) h) :=
    cyclicEigenspaceFin_isInternal_of_pow_eq_one hprim hTEnd_h
  have hEdim := finrank_cyclicEndConjEigenspaceFin_succ ρP hfP hcl φ T hint hφh hprim hh hcent
  have hsumV : ∑ i : Fin h, cyclicEigenspaceFinDim ε (T : Module.End F V) i
      = Module.finrank F V := by
    rw [← (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (cyclicEigenspaceFinFamily ε (T : Module.End F V) h)) hV).finrank_eq,
      Module.finrank_directSum]
  exact ⟨hV, hEdim, hsumV⟩
theorem finrank_eq_sub_one_of_faithful_irreducible
    {F : Type*} [Field F] [IsAlgClosed F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Finite G]
    (P : Subgroup G) [P.Normal] [Invertible (Nat.card P : F)]
    (ρ : Representation F G V) (hf : Function.Injective ρ)
    (hcl : commutator P ≤ Subgroup.center P)
    (x : G) {h : ℕ} [NeZero h] (hxh : x ^ h = 1) (hh2 : 2 ≤ h)
    {ε : F} (hprim : IsPrimitiveRoot ε h) (hh : (h : F) ≠ 0)
    (hVP : Representation.IsIrreducible (ρ.comp P.subtype))
    (hcent : ∀ k : ZMod h, k ≠ 0 → ∀ c : P ⧸ Subgroup.center P,
        ((quotientCenterCongr (conjAutOfNormal P x) ^ k.val) c) = c → c = 1)
    (hV2 : 2 ≤ Module.finrank F V)
    (hCV : cyclicEigenspaceFinDim ε (ρ.asGroupHom x : Module.End F V) (0 : Fin h) = 0) :
    (Module.finrank F V : ℤ) = (h : ℤ) - 1 := by
  obtain ⟨hV, hEdim, hsumV⟩ :=
    cyclicEndConj_keystoneData_of_faithful_irreducible P ρ hf hcl x hxh hprim hh hVP hcent
  have hq : 2 ≤ ∑ i : Fin h,
      (cyclicEigenspaceFinDim ε (ρ.asGroupHom x : Module.End F V) i : ℤ) := by
    rw [← Nat.cast_sum, hsumV]; exact_mod_cast hV2
  have hsub := sum_eigenspaceFinDim_eq_sub_one_of_finrank_cyclicEndConjEigenspace
    hprim hV hh2 hEdim hq hCV
  rw [← hsub, ← Nat.cast_sum, hsumV]
theorem finrank_eq_sub_one_of_faithful_irreducible_of_centralizer
    {F : Type*} [Field F] [IsAlgClosed F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Finite G]
    (P : Subgroup G) [P.Normal] [Invertible (Nat.card P : F)]
    (ρ : Representation F G V) (hf : Function.Injective ρ)
    (hcl : commutator P ≤ Subgroup.center P)
    (x : G) {h : ℕ} [NeZero h] (hxh : x ^ h = 1) (hh2 : 2 ≤ h)
    {ε : F} (hprim : IsPrimitiveRoot ε h) (hh : (h : F) ≠ 0)
    (hcop : Nat.Coprime h (Nat.card P))
    (hVP : Representation.IsIrreducible (ρ.comp P.subtype))
    (hCP : ∀ k : ZMod h, k ≠ 0 → ∀ p : P,
        (conjAutOfNormal P x ^ k.val) p = p → p ∈ Subgroup.center P)
    (hV2 : 2 ≤ Module.finrank F V)
    (hCV : cyclicEigenspaceFinDim ε (ρ.asGroupHom x : Module.End F V) (0 : Fin h) = 0) :
    (Module.finrank F V : ℤ) = (h : ℤ) - 1 :=
  finrank_eq_sub_one_of_faithful_irreducible P ρ hf hcl x hxh hh2 hprim hh hVP
    (quotientCenter_fixedFree_of_centralizer_le_center P x hxh hcop hCP) hV2 hCV
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.RepresentationTheory
open Representation Module EigenspaceUnderCyclicAction
variable {G : Type*} [Group G]
theorem conjNormalMulAut_eq_conjAutOfNormal (P : Subgroup G) [P.Normal] (x : G) :
    conjNormalMulAut P x = conjAutOfNormal P x :=
  MulEquiv.ext fun p =>
    Subtype.ext (by rw [conjNormalMulAut_apply_coe, conjAutOfNormal_apply_coe])
theorem finrank_eq_sub_one_of_extraspecial
    {F : Type*} [Field F] [IsAlgClosed F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V] [Finite G]
    {p : ℕ} [Fact p.Prime]
    (P : Subgroup G) [P.Normal] [Invertible (Nat.card P : F)]
    (ρ : Representation F G V) [ρ.IsIrreducible] (hρf : Function.Injective ρ)
    (hPe : OddOrder.GroupTheory.IsExtraspecial p ↥P)
    (x : G) {h : ℕ} [NeZero h] (hxh : x ^ h = 1) (hh2 : 2 ≤ h)
    {ε : F} (hprim : IsPrimitiveRoot ε h) (hh : (h : F) ≠ 0)
    (hcop : Nat.Coprime h (Nat.card P))
    (hgen : Subgroup.closure ((P : Set G) ∪ {x}) = ⊤)
    (hxZ : ∀ z : ↥P, z ∈ Subgroup.center ↥P → conjAutOfNormal P x z = z)
    (hCP : ∀ k : ZMod h, k ≠ 0 → ∀ q : ↥P,
        (conjAutOfNormal P x ^ k.val) q = q → q ∈ Subgroup.center ↥P)
    (hV2 : 2 ≤ Module.finrank F V)
    (hCV : cyclicEigenspaceFinDim ε (ρ.asGroupHom x : Module.End F V) (0 : Fin h) = 0) :
    (Module.finrank F V : ℤ) = (h : ℤ) - 1 := by
  have hVP : Representation.IsIrreducible (ρ.comp P.subtype) :=
    restriction_isIrreducible_of_extraspecial ρ hρf hPe x hgen
      (fun z hz => by rw [conjNormalMulAut_eq_conjAutOfNormal]; exact hxZ z hz)
  exact finrank_eq_sub_one_of_faithful_irreducible_of_centralizer P ρ hρf
    hPe.commutator_eq_center.le x hxh hh2 hprim hh hcop hVP hCP hV2 hCV
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.BG.Ch1.S03d
open OddOrder.Isaacs.Ch03 OddOrder.Isaacs.Ch04 OddOrder.Isaacs.Ch06
open scoped Pointwise commutatorElement
private theorem thm34_frobenius_absurd {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V] [Module F V]
    {K R : Subgroup G} (ρ : Representation F G V)
    (hFrob : IsFrobeniusGroup G K R) (hchar : (Nat.card ↥K : F) ≠ 0)
    (hKnt : ∃ k : ↥K, ρ (k : G) ≠ 1)
    (hCV : ∀ v : V, (∀ r : ↥R, ρ (r : G) v = v) → v = 0) : False := by
  obtain ⟨v, hv0, hvfix⟩ :=
    OddOrder.BG.Ch1.S03b.centralizer_ne_bot_of_nontrivial_kernel hFrob ρ hchar hKnt
  exact hv0 (hCV v hvfix)
private theorem thm34_commutator_of_generated {F : Type*} [Field F]
    {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) {K R : Subgroup G}
    (hproper : ∀ H : Subgroup G, H < K → R ≤ Subgroup.normalizer H → ∀ g ∈ ⁅R, H⁆, ρ g = 1)
    {ι : Type*} (Hs : ι → Subgroup G) (hHlt : ∀ i, Hs i < K)
    (hHinv : ∀ i, R ≤ Subgroup.normalizer (Hs i)) (hgen : ⨆ i, Hs i = K) :
    ∀ g ∈ ⁅R, K⁆, ρ g = 1 := by
  refine (Subgroup.commutator_le (H₁ := R) (H₂ := K) (H₃ := MonoidHom.ker ρ)).mpr ?_
  intro r hr k hk
  let Cr : Subgroup G :=
    { carrier := {k | ⁅r, k⁆ ∈ MonoidHom.ker ρ}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, commutatorElement_one_right]; exact one_mem _
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        have hid : ⁅r, a * b⁆ = ⁅r, a⁆ * (a * ⁅r, b⁆ * a⁻¹) := by group
        rw [hid]
        exact mul_mem ha ((MonoidHom.normal_ker ρ).conj_mem _ hb a)
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        have hid : ⁅r, a⁻¹⁆ = a⁻¹ * ⁅r, a⁆⁻¹ * a := by group
        rw [hid]
        simpa only [inv_inv] using (MonoidHom.normal_ker ρ).conj_mem _ (inv_mem ha) a⁻¹ }
  have hKCr : (⨆ i, Hs i) ≤ Cr := by
    refine iSup_le fun i => ?_
    intro k' hk'
    change ⁅r, k'⁆ ∈ MonoidHom.ker ρ
    rw [MonoidHom.mem_ker]
    exact hproper (Hs i) (hHlt i) (hHinv i) _ (Subgroup.commutator_mem_commutator hr hk')
  rw [← hgen] at hk
  exact hKCr hk
private lemma sylow_choice_iSup_eq_top {M : Type*} [Group M] [Finite M]
    (P : ∀ p : (Nat.card M).primeFactors, Sylow p.val M) :
    (⨆ p, (P p : Subgroup M)) = ⊤ := by
  classical
  set sup := ⨆ p, (P p : Subgroup M) with hsup_def
  have h_sup_dvd : Nat.card sup ∣ Nat.card M := Subgroup.card_subgroup_dvd_card sup
  have h_pow_dvd : ∀ p ∈ (Nat.card M).primeFactors,
      p ^ (Nat.card M).factorization p ∣ Nat.card sup := by
    intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hP_le : ((P ⟨p, hp⟩ : Subgroup M)) ≤ sup :=
      le_iSup (fun q : (Nat.card M).primeFactors => (P q : Subgroup M)) ⟨p, hp⟩
    have h_dvd := Subgroup.card_dvd_of_le hP_le
    rwa [Sylow.card_eq_multiplicity] at h_dvd
  have h_le : ∀ p, (Nat.card M).factorization p ≤ (Nat.card sup).factorization p := by
    intro p
    rcases Nat.eq_zero_or_pos ((Nat.card M).factorization p) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · have hp_in : p ∈ (Nat.card M).primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr (by omega)
      exact ((Nat.prime_of_mem_primeFactors hp_in).pow_dvd_iff_le_factorization
        Nat.card_pos.ne').mp (h_pow_dvd p hp_in)
  have h_le' : ∀ p, (Nat.card sup).factorization p ≤ (Nat.card M).factorization p :=
    fun p => (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr h_sup_dvd p
  exact Subgroup.eq_top_of_card_eq sup
    (Nat.eq_of_factorization_eq Nat.card_pos.ne' Nat.card_pos.ne'
      (fun p => le_antisymm (h_le' p) (h_le p)))
private lemma exists_proper_aInvariant_iSup_eq_of_not_isPrimePow
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {K R : Subgroup G} [K.Normal]
    (hcop : Nat.Coprime (Nat.card ↥R) (Nat.card ↥K))
    (hnpp : ¬ IsPrimePow (Nat.card ↥K)) :
    ∃ Hs : (Nat.card ↥K).primeFactors → Subgroup G,
      (∀ i, Hs i < K) ∧ (∀ i, R ≤ Subgroup.normalizer (Hs i)) ∧ ⨆ i, Hs i = K := by
  classical
  set φ : ↥R →* MulAut ↥K := (MulAut.conjNormal (G := G) (H := K)).comp R.subtype with hφ
  have hval : ∀ (r : ↥R) (k : ↥K), (((φ r) k : ↥K) : G) = (r : G) * (k : G) * (r : G)⁻¹ := by
    intro r k
    simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
  have hvalinv : ∀ (r : ↥R) (k : ↥K), (((φ r)⁻¹ k : ↥K) : G) = (r : G)⁻¹ * (k : G) * (r : G) := by
    intro r k
    simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact MulAut.conjNormal_inv_apply (r : G) k
  have hchoose : ∀ p : (Nat.card ↥K).primeFactors,
      ∃ P : Sylow p.val ↥K, IsAInvariant φ (P : Subgroup ↥K) := by
    intro p
    have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact exists_aInvariant_sylow (φ := φ) hcop (Or.inl inferInstance) p.val
  choose P hP using hchoose
  refine ⟨fun p => (P p : Subgroup ↥K).map K.subtype, ?_, ?_, ?_⟩
  ·
    intro p
    refine lt_of_le_of_ne (Subgroup.map_subtype_le _) ?_
    intro heq
    apply hnpp
    have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have e1 : Nat.card ↥((P p : Subgroup ↥K).map K.subtype) = Nat.card ↥(P p : Subgroup ↥K) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ K.subtype_injective).symm.toEquiv
    have hcard : Nat.card ↥K = p.val ^ (Nat.card ↥K).factorization p.val := by
      conv_lhs => rw [← heq]
      rw [e1, (P p).card_eq_multiplicity]
    exact ⟨p.val, (Nat.card ↥K).factorization p.val, (Nat.prime_of_mem_primeFactors p.2).prime,
      (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd Nat.card_pos.ne'
        (Nat.dvd_of_mem_primeFactors p.2), hcard.symm⟩
  ·
    intro p r hr
    rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(φ ⟨r, hr⟩) k, (hP p).smul_mem ⟨r, hr⟩ hk, ?_⟩
      simp only [Subgroup.coe_subtype] at *
      rw [hval ⟨r, hr⟩ k]
    · rintro ⟨k, hk, hkn⟩
      refine ⟨(φ ⟨r, hr⟩)⁻¹ k, (hP p).inv_smul_mem ⟨r, hr⟩ hk, ?_⟩
      simp only [Subgroup.coe_subtype] at hkn ⊢
      rw [hvalinv ⟨r, hr⟩ k, hkn]
      group
  ·
    rw [← Subgroup.map_iSup, sylow_choice_iSup_eq_top P, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
private lemma thm34_isPrimePow_of_minimal {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) {K R : Subgroup G} [K.Normal]
    (hcop : Nat.Coprime (Nat.card ↥R) (Nat.card ↥K))
    (hproper : ∀ H : Subgroup G, H < K → R ≤ Subgroup.normalizer H → ∀ g ∈ ⁅R, H⁆, ρ g = 1)
    (hRK : ¬ ∀ g ∈ ⁅R, K⁆, ρ g = 1) :
    IsPrimePow (Nat.card ↥K) := by
  by_contra hnpp
  obtain ⟨Hs, hlt, hinv, hgen⟩ := exists_proper_aInvariant_iSup_eq_of_not_isPrimePow hcop hnpp
  exact hRK (thm34_commutator_of_generated ρ hproper Hs hlt hinv hgen)
open OddOrder.GroupTheory in
private lemma thm34_isExtraspecial_of_special {G : Type*} [Group G] [Finite G]
    {K R : Subgroup G} {p : ℕ} [Fact p.Prime]
    (hcompl : Subgroup.IsComplement' K R)
    (hZcyc : IsCyclic (Subgroup.center G))
    (hRcent : ∀ r ∈ R, ∀ k : ↥K, k ∈ Subgroup.center ↥K → r * (k : G) = (k : G) * r)
    (hsp : IsSpecial p ↥K) (hnonab : ¬ IsElementaryAbelian p ↥K) :
    IsExtraspecial p ↥K := by
  have hmem : ∀ z : ↥(Subgroup.center ↥K),
      (K.subtype.comp (Subgroup.center ↥K).subtype) z ∈ Subgroup.center G := by
    intro z
    change ((z : ↥K) : G) ∈ Subgroup.center G
    have hcent : Subgroup.centralizer ({((z : ↥K) : G)} : Set G) = ⊤ := by
      rw [eq_top_iff, ← hcompl.sup_eq_top]
      refine sup_le (fun a ha => ?_) (fun b hb => ?_)
      · rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh; subst hh
        have h2 := congrArg (K.subtype) (Subgroup.mem_center_iff.mp z.2 ⟨a, ha⟩)
        simp only [map_mul, Subgroup.coe_subtype] at h2
        exact h2.symm
      · rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh; subst hh
        exact (hRcent b hb (z : ↥K) z.2).symm
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.centralizer ({((z : ↥K) : G)} : Set G) := hcent ▸ Subgroup.mem_top g
    rw [Subgroup.mem_centralizer_iff] at hg
    exact (hg _ rfl).symm
  let f' : ↥(Subgroup.center ↥K) →* ↥(Subgroup.center G) :=
    (K.subtype.comp (Subgroup.center ↥K).subtype).codRestrict _ hmem
  have hinj : Function.Injective f' := by
    intro a b hab
    have h1 : ((a : ↥K) : G) = ((b : ↥K) : G) :=
      congrArg (Subtype.val : ↥(Subgroup.center G) → G) hab
    exact Subtype.ext (Subtype.ext h1)
  have : IsCyclic (Subgroup.center ↥K) := isCyclic_of_injective f' hinj
  exact IsExtraspecial.of_isSpecial_of_isCyclic_center hsp hnonab this
open OddOrder.RepresentationTheory in
theorem exists_irreducible_subrep_apply_ne
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [NeZero (Nat.card G : F)]
    (ρ : Representation F G V) {g₀ : G} (hg₀ : ρ g₀ ≠ 1) :
    ∃ W : Subrepresentation ρ, (W.toRepresentation).IsIrreducible ∧ W.toRepresentation g₀ ≠ 1 := by
  classical
  have : IsSemisimpleModule (MonoidAlgebra F G) ρ.asModule := by
    rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]; infer_instance
  have key : ∃ N : Submodule (MonoidAlgebra F G) ρ.asModule,
      IsSimpleModule (MonoidAlgebra F G) ↥N ∧
      ∃ w : ρ.asModule, w ∈ N ∧ MonoidAlgebra.single g₀ (1 : F) • w ≠ w := by
    by_contra hcon
    push Not at hcon
    apply hg₀
    have hall : ∀ w : ρ.asModule, MonoidAlgebra.single g₀ (1 : F) • w = w := by
      intro w
      have hv : w ∈
          ⨆ i : ↥{m : Submodule (MonoidAlgebra F G) ρ.asModule |
              IsSimpleModule (MonoidAlgebra F G) ↥m},
            (i : Submodule (MonoidAlgebra F G) ρ.asModule) := by
        rw [← sSup_eq_iSup', IsSemisimpleModule.sSup_simples_eq_top]; exact Submodule.mem_top
      refine Submodule.iSup_induction (motive := fun z => MonoidAlgebra.single g₀ (1 : F) • z = z)
        _ hv (fun i x hx => hcon i.1 i.2 x hx) (by simp)
        (fun a b ha hb => by rw [smul_add, ha, hb])
    ext v
    have hv := congrArg ρ.asModuleEquiv (hall (ρ.asModuleEquiv.symm v))
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one,
      LinearEquiv.apply_symm_apply] at hv
    simpa using hv
  obtain ⟨N, hNs, w, hwN, hwne⟩ := key
  have := hNs
  refine ⟨Subrepresentation.ofSubmodule' N, subRep_isIrreducible ρ N, ?_⟩
  intro hcontra
  apply hwne
  have hwW : w ∈ (Subrepresentation.ofSubmodule' N).toSubmodule :=
    (Subrepresentation.mem_ofSubmodule'_iff).mpr hwN
  have key2 : (Subrepresentation.ofSubmodule' N).toRepresentation g₀ ⟨w, hwW⟩ = ⟨w, hwW⟩ := by
    rw [hcontra]; rfl
  have happ : ρ g₀ w = w := congrArg Subtype.val key2
  refine ρ.asModuleEquiv.injective ?_
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]
  exact happ
private lemma normal_le_of_complement_prime_of_inf_eq_bot
    {G : Type*} [Group G] [Finite G] {K N R : Subgroup G} [K.Normal] [N.Normal]
    (hcompl : Subgroup.IsComplement' K R) (hp : (Nat.card ↥R).Prime)
    (hcop : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R)) (hNR : N ⊓ R = ⊥) :
    N ≤ K := by
  have : Fact (Nat.card ↥R).Prime := ⟨hp⟩
  have hpK : ¬ (Nat.card ↥R) ∣ Nat.card ↥K := (hp.coprime_iff_not_dvd).mp hcop.symm
  have hcard_mul : Nat.card ↥K * Nat.card ↥R = Nat.card G := hcompl.card_mul_card
  have hquot : Nat.card (G ⧸ K) = Nat.card ↥R := by
    have h1 : Nat.card G = Nat.card (G ⧸ K) * Nat.card ↥K :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have h2 : Nat.card (G ⧸ K) * Nat.card ↥K = Nat.card ↥R * Nat.card ↥K := by
      rw [← h1, ← hcard_mul, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h2
  have hfact : (Nat.card G).factorization (Nat.card ↥R) = 1 := by
    rw [← hcard_mul, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hpK,
      hp.factorization_self, zero_add]
  let Rsyl : Sylow (Nat.card ↥R) G := Sylow.ofCard R (by rw [hfact, pow_one])
  have hpN : ¬ (Nat.card ↥R) ∣ Nat.card ↥N := by
    intro hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥N) (Nat.card ↥R) hdvd
    have hxG : orderOf ((x : G)) = Nat.card ↥R := by
      rw [← hx]; exact orderOf_injective N.subtype N.subtype_injective x
    have hPgroup : IsPGroup (Nat.card ↥R) (Subgroup.zpowers ((x : G))) :=
      IsPGroup.of_card (((Nat.card_zpowers _).trans hxG).trans (pow_one _).symm)
    obtain ⟨Q, hQ⟩ := hPgroup.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q Rsyl
    have hxQ : (x : G) ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers _)
    have hcompute : (MulAut.conj g)⁻¹ • (g * (x : G) * g⁻¹) = (x : G) := by
      rw [← map_inv]; change (MulAut.conj g⁻¹) (g * (x : G) * g⁻¹) = (x : G)
      rw [MulAut.conj_apply]; group
    have hconjR : g * (x : G) * g⁻¹ ∈ R := by
      have hR : (Rsyl : Subgroup G) = R := Sylow.coe_ofCard _ _
      rw [← hR, ← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        hcompute]
      exact hxQ
    have hconjN : g * (x : G) * g⁻¹ ∈ N := ‹N.Normal›.conj_mem (x : G) x.2 g
    have hmem : g * (x : G) * g⁻¹ ∈ N ⊓ R := ⟨hconjN, hconjR⟩
    rw [hNR, Subgroup.mem_bot] at hmem
    have hx1 : (x : G) = 1 := by
      have hc : (MulAut.conj g) (x : G) = 1 := by rw [MulAut.conj_apply]; exact hmem
      exact (MulEquiv.map_eq_one_iff _).mp hc
    rw [hx1, orderOf_one] at hxG
    exact hp.one_lt.ne hxG
  have hdvd1 : Nat.card (N.map (QuotientGroup.mk' K)) ∣ Nat.card ↥N := Subgroup.card_map_dvd _ _
  have hdvd2 : Nat.card (N.map (QuotientGroup.mk' K)) ∣ Nat.card ↥R := by
    rw [← hquot]; exact Subgroup.card_subgroup_dvd_card _
  have hcop2 : Nat.Coprime (Nat.card ↥N) (Nat.card ↥R) := ((hp.coprime_iff_not_dvd).mpr hpN).symm
  have hone : Nat.card (N.map (QuotientGroup.mk' K)) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop2 hdvd1 hdvd2
  have hbot : N.map (QuotientGroup.mk' K) = ⊥ := Subgroup.card_eq_one.mp hone
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
  exact hbot
theorem zpowers_eq_of_prime_card {G : Type*} [Group G] [Finite G] {R : Subgroup G}
    (hp : (Nat.card ↥R).Prime) {r : G} (hr : r ∈ R) (hr1 : r ≠ 1) :
    Subgroup.zpowers r = R := by
  have hle : Subgroup.zpowers r ≤ R := (Subgroup.zpowers_le).mpr hr
  have hord : orderOf r = Nat.card ↥R := by
    rcases (Nat.dvd_prime hp).mp (R.orderOf_dvd_natCard hr) with h1 | h
    · exact absurd (orderOf_eq_one_iff.mp h1) hr1
    · exact h
  exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq (by rw [Nat.card_zpowers, hord]))
private lemma ker_subrep_inf_complement_prime_eq_bot
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (W : Subrepresentation ρ) (hWne : W ≠ ⊥)
    {R : Subgroup G} (hp : (Nat.card ↥R).Prime)
    (hCV : ∀ v : V, (∀ r : ↥R, ρ (r : G) v = v) → v = 0) :
    MonoidHom.ker (W.toRepresentation.asGroupHom) ⊓ R = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Subgroup.mem_inf] at hr
  obtain ⟨hrN, hrR⟩ := hr
  rw [Subgroup.mem_bot]
  by_contra hr1
  have hgen : Subgroup.zpowers r = R := zpowers_eq_of_prime_card hp hrR hr1
  have hRker : R ≤ MonoidHom.ker (W.toRepresentation.asGroupHom) := by
    rw [← hgen]; exact (Subgroup.zpowers_le).mpr hrN
  have hWsub : W.toSubmodule ≠ ⊥ := by
    intro h; exact hWne (Subrepresentation.toSubmodule_injective (by rw [h]; rfl))
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff _).mp hWsub
  have hfix : ∀ r' : ↥R, ρ ((r' : G)) w = w := by
    intro r'
    have hWr' : W.toRepresentation (r' : G) = 1 := by
      rw [← Representation.asGroupHom_apply, MonoidHom.mem_ker.mp (hRker r'.2), Units.val_one]
    have hval : W.toRepresentation (r' : G) ⟨w, hwW⟩ = ⟨w, hwW⟩ := by rw [hWr']; rfl
    exact congrArg Subtype.val hval
  exact hw0 (hCV w hfix)
private lemma isComplement'_map_mk' {G : Type*} [Group G] [Finite G] {K N R : Subgroup G}
    [K.Normal] [N.Normal] (hcompl : Subgroup.IsComplement' K R) (hNK : N ≤ K) :
    Subgroup.IsComplement' (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) := by
  have : (K.map (QuotientGroup.mk' N)).Normal :=
    (‹K.Normal›).map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff, eq_bot_iff]
    rintro y hy
    rw [Subgroup.mem_inf] at hy
    obtain ⟨⟨k, hkK, hk⟩, ⟨r, hrR, hr⟩⟩ := hy
    rw [Subgroup.mem_bot]
    have heq : (QuotientGroup.mk' N) k = (QuotientGroup.mk' N) r := hk.trans hr.symm
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at heq
    have hrK : r ∈ K := by
      have hmem : k * (k⁻¹ * r) ∈ K := mul_mem hkK (hNK heq)
      simpa using hmem
    have hrKR : r ∈ K ⊓ R := ⟨hrK, hrR⟩
    rw [disjoint_iff.mp hcompl.disjoint, Subgroup.mem_bot] at hrKR
    rw [← hr, hrKR, map_one]
  · have hsup : K.map (QuotientGroup.mk' N) ⊔ R.map (QuotientGroup.mk' N) = ⊤ := by
      rw [← Subgroup.map_sup, hcompl.sup_eq_top,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
    have hmul := Subgroup.normal_mul (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N))
    rw [hsup, Subgroup.coe_top] at hmul
    exact hmul.symm
lemma isFrobeniusGroup_of_prime_complement_fixedFree
    {G : Type*} [Group G] [Finite G] {K R : Subgroup G} [K.Normal]
    (hcompl : Subgroup.IsComplement' K R) (hp : (Nat.card ↥R).Prime) (hKne : K ≠ ⊥)
    (hFix : ∀ k ∈ K, (∀ r ∈ R, r * k * r⁻¹ = k) → k = 1) :
    IsFrobeniusGroup G K R where
  isNormal := ‹K.Normal›
  isComplement := hcompl
  ne_bot_kernel := hKne
  ne_bot_complement :=
    (Subgroup.nontrivial_iff_ne_bot R).mp (Finite.one_lt_card_iff_nontrivial.mp hp.one_lt)
  conj_frobenius := by
    intro a haR ha n hnK hn hconj
    apply hn
    refine hFix n hnK (fun r hrR => ?_)
    have hcomm : Commute a n := by
      have h := congrArg (· * a) hconj
      simpa [commute_iff_eq, mul_assoc] using h
    have hgen : Subgroup.zpowers a = R := zpowers_eq_of_prime_card hp haR ha
    rw [← hgen, Subgroup.mem_zpowers_iff] at hrR
    obtain ⟨j, rfl⟩ := hrR
    rw [(hcomm.zpow_left j).eq, mul_inv_cancel_right]
private lemma map_subtype_lt_of_ne_top {G : Type*} [Group G] {K : Subgroup G}
    {N : Subgroup ↥K} (hN : N ≠ ⊤) : N.map K.subtype < K := by
  refine lt_of_le_of_ne (Subgroup.map_subtype_le N) (fun heq => hN ?_)
  have hKeq : K = (⊤ : Subgroup ↥K).map K.subtype := by
    rw [← MonoidHom.range_eq_map, K.range_subtype]
  exact Subgroup.map_injective K.subtype_injective (heq.trans hKeq)
private lemma le_normalizer_map_subtype_of_isAInvariant {G : Type*} [Group G] {K R : Subgroup G}
    [K.Normal] {N : Subgroup ↥K}
    (hN : OddOrder.Isaacs.Ch03.IsAInvariant
        ((MulAut.conjNormal (G := G) (H := K)).comp R.subtype) N) :
    R ≤ Subgroup.normalizer (N.map K.subtype) := by
  set φ : ↥R →* MulAut ↥K := (MulAut.conjNormal (G := G) (H := K)).comp R.subtype with hφ
  have hval : ∀ (r : ↥R) (k : ↥K), (((φ r) k : ↥K) : G) = (r : G) * (k : G) * (r : G)⁻¹ := by
    intro r k
    simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
  have hvalinv : ∀ (r : ↥R) (k : ↥K), (((φ r)⁻¹ k : ↥K) : G) = (r : G)⁻¹ * (k : G) * (r : G) := by
    intro r k
    simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact MulAut.conjNormal_inv_apply (r : G) k
  intro r hr
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(φ ⟨r, hr⟩) k, hN.smul_mem ⟨r, hr⟩ hk, ?_⟩
    simp only [Subgroup.coe_subtype]
    rw [hval ⟨r, hr⟩ k]
  · rintro ⟨k, hk, hkn⟩
    refine ⟨(φ ⟨r, hr⟩)⁻¹ k, hN.inv_smul_mem ⟨r, hr⟩ hk, ?_⟩
    simp only [Subgroup.coe_subtype] at hkn ⊢
    rw [hvalinv ⟨r, hr⟩ k, hkn]
    group
open OddOrder.RepresentationTheory OddOrder.RepresentationTheory.EigenspaceUnderCyclicAction
  OddOrder.BG.Ch1.S04 OddOrder.GroupTheory in
private theorem thm34_aux : ∀ (n : ℕ)
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (K R : Subgroup G) [K.Normal],
    Subgroup.IsComplement' K R →
    Nat.Coprime (Nat.card ↥K) (Nat.card ↥R) →
    (∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p) →
    Odd (Nat.card G) →
    (Nat.card G : F) ≠ 0 →
    (∀ v : V, (∀ r : ↥R, ρ (r : G) v = v) → v = 0) →
    Nat.card G = n →
    ∀ g ∈ ⁅R, K⁆, ρ g = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro F _ _ G _ _ _ V _ _ _ ρ K R _ hcompl hHall hRp hodd hchar hCV hn
    have wiring_check : ∀ H : Subgroup G, H < K → R ≤ Subgroup.normalizer H →
        ∀ g ∈ ⁅R, H⁆, ρ g = 1 := by
      intro H hHltK hHRnorm
      have hHK : H ≤ K := hHltK.le
      have : Finite ↥(H ⊔ R) := inferInstance
      have : Group.IsSolvable ↥(H ⊔ R) := inferInstance
      have hHRle : (H ⊔ R) ≤ Subgroup.normalizer H := sup_le Subgroup.le_normalizer hHRnorm
      have hHnormHR : (H.subgroupOf (H ⊔ R)).Normal :=
        Subgroup.normal_subgroupOf_of_le_normalizer hHRle
      have hRcard : Nat.card ↥(R.subgroupOf (H ⊔ R)) = Nat.card ↥R :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right)).toEquiv
      have hHcard : Nat.card ↥(H.subgroupOf (H ⊔ R)) = Nat.card ↥H :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left)).toEquiv
      have hHRdvd : Nat.card ↥(H ⊔ R) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
      have hchar' : (Nat.card ↥(H ⊔ R) : F) ≠ 0 := by
        obtain ⟨m, hm⟩ := hHRdvd
        intro h0; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
      have hodd' : Odd (Nat.card ↥(H ⊔ R)) := by
        obtain ⟨m, hm⟩ := hHRdvd; rw [hm, Nat.odd_mul] at hodd; exact hodd.1
      have hRp' : ∃ p : ℕ, p.Prime ∧ Nat.card ↥(R.subgroupOf (H ⊔ R)) = p := by
        obtain ⟨p, hp, hpc⟩ := hRp; exact ⟨p, hp, hRcard.trans hpc⟩
      have hHall' : Nat.Coprime (Nat.card ↥(H.subgroupOf (H ⊔ R)))
          (Nat.card ↥(R.subgroupOf (H ⊔ R))) := by
        rw [hHcard, hRcard]; exact hHall.coprime_dvd_left (Subgroup.card_dvd_of_le hHK)
      have hCV' : ∀ v : V, (∀ r : ↥(R.subgroupOf (H ⊔ R)),
          (ρ.comp (H ⊔ R).subtype) (r : ↥(H ⊔ R)) v = v) → v = 0 := by
        intro v hv
        refine hCV v fun r => ?_
        have hrHR : (r : G) ∈ (H ⊔ R) := (le_sup_right : R ≤ H ⊔ R) r.2
        have hmem : (⟨(r : G), hrHR⟩ : ↥(H ⊔ R)) ∈ R.subgroupOf (H ⊔ R) := by
          rw [Subgroup.mem_subgroupOf]; exact r.2
        simpa using hv ⟨⟨(r : G), hrHR⟩, hmem⟩
      have hcompl' : Subgroup.IsComplement' (H.subgroupOf (H ⊔ R)) (R.subgroupOf (H ⊔ R)) := by
        refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
        · refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
          rw [Subgroup.mem_inf] at hx
          simp only [Subgroup.mem_subgroupOf] at hx
          have hmem : (x : G) ∈ H ⊓ R := ⟨hx.1, hx.2⟩
          have hdisjHR : Disjoint H R := hcompl.disjoint.mono_left hHK
          rw [hdisjHR.eq_bot, Subgroup.mem_bot] at hmem
          rw [Subgroup.mem_bot]; exact Subtype.ext (by simpa using hmem)
        · have hsup : (H.subgroupOf (H ⊔ R)) ⊔ (R.subgroupOf (H ⊔ R)) = ⊤ := by
            rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self]
          have hmul := Subgroup.normal_mul (H.subgroupOf (H ⊔ R)) (R.subgroupOf (H ⊔ R))
          rw [hsup, Subgroup.coe_top] at hmul
          exact hmul.symm
      have hcardHR : Nat.card ↥(H ⊔ R) < n := by
        have e1 : Nat.card ↥(H.subgroupOf (H ⊔ R)) * Nat.card ↥(R.subgroupOf (H ⊔ R))
            = Nat.card ↥(H ⊔ R) := hcompl'.card_mul_card
        have e2 : Nat.card ↥K * Nat.card ↥R = Nat.card G := hcompl.card_mul_card
        rw [hHcard, hRcard] at e1
        have hHlt : Nat.card ↥H < Nat.card ↥K := by
          have hdvd := Subgroup.card_dvd_of_le hHK
          refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd) (fun heq => ?_)
          exact (ne_of_lt hHltK) (Subgroup.eq_of_le_of_card_ge hHK heq.ge)
        rw [← hn, ← e2, ← e1]
        exact mul_lt_mul_of_pos_right hHlt Nat.card_pos
      have hIH := IH (Nat.card ↥(H ⊔ R)) hcardHR (ρ.comp (H ⊔ R).subtype)
        (H.subgroupOf (H ⊔ R)) (R.subgroupOf (H ⊔ R)) hcompl' hHall' hRp' hodd' hchar' hCV' rfl
      intro g hg
      have hmap : (⁅R, H⁆ : Subgroup G)
          = (⁅R.subgroupOf (H ⊔ R), H.subgroupOf (H ⊔ R)⁆).map (H ⊔ R).subtype := by
        rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
          Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr le_sup_right,
          inf_eq_left.mpr le_sup_left]
      rw [hmap, Subgroup.mem_map] at hg
      obtain ⟨g', hg'mem, hg'eq⟩ := hg
      rw [← hg'eq]
      exact hIH g' hg'mem
    obtain ⟨p, hp, hpcard⟩ := hRp
    have hRp' : (Nat.card ↥R).Prime := hpcard ▸ hp
    have : NeZero (Nat.card G : F) := ⟨hchar⟩
    by_contra hRK
    have hKpp : IsPrimePow (Nat.card ↥K) :=
      thm34_isPrimePow_of_minimal ρ hHall.symm wiring_check hRK
    push Not at hRK
    obtain ⟨g₀, hg₀mem, hg₀ne⟩ := hRK
    obtain ⟨W, hWirr, hWg₀⟩ := exists_irreducible_subrep_apply_ne ρ hg₀ne
    have hWnt : Nontrivial ↥W.toSubmodule := by
      by_contra hcon
      rw [not_nontrivial_iff_subsingleton] at hcon
      have := hcon
      exact hWg₀ (Subsingleton.elim _ _)
    have hWsub : W.toSubmodule ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hWnt
    have hWne : W ≠ ⊥ := fun h => hWsub (by rw [h]; rfl)
    have hWirr' : W.toRepresentation.IsIrreducible := hWirr
    have hNnorm : (MonoidHom.ker W.toRepresentation.asGroupHom).Normal := MonoidHom.normal_ker _
    have hNR : MonoidHom.ker W.toRepresentation.asGroupHom ⊓ R = ⊥ :=
      ker_subrep_inf_complement_prime_eq_bot ρ W hWne hRp' hCV
    have hNK : MonoidHom.ker W.toRepresentation.asGroupHom ≤ K :=
      normal_le_of_complement_prime_of_inf_eq_bot hcompl hRp' hHall hNR
    have hNbot : MonoidHom.ker W.toRepresentation.asGroupHom = ⊥ := by
      set N := MonoidHom.ker W.toRepresentation.asGroupHom with hNdef
      by_contra hNne
      have hIsTriv : Representation.IsTrivial (W.toRepresentation.comp N.subtype) := by
        constructor
        intro n
        change W.toRepresentation (n : G) = LinearMap.id
        have hnk : W.toRepresentation.asGroupHom (n : G) = 1 := MonoidHom.mem_ker.mp n.2
        rw [← Representation.asGroupHom_apply, hnk, Units.val_one]; rfl
      have : (K.map (QuotientGroup.mk' N)).Normal :=
        (‹K.Normal›).map (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      have hGcard : Nat.card G = Nat.card (G ⧸ N) * Nat.card ↥N :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup N
      have hGNdvd : Nat.card (G ⧸ N) ∣ Nat.card G := ⟨_, hGcard⟩
      have hNgt : 1 < Nat.card ↥N := by
        have : Nontrivial ↥N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
        exact Finite.one_lt_card_iff_nontrivial.mpr this
      have hlt : Nat.card (G ⧸ N) < n := by
        rw [← hn, hGcard]
        exact (Nat.lt_mul_iff_one_lt_right Nat.card_pos).mpr hNgt
      have hoddQ : Odd (Nat.card (G ⧸ N)) := (Nat.odd_mul.mp (hGcard ▸ hodd)).1
      have hcharQ : (Nat.card (G ⧸ N) : F) ≠ 0 := by
        obtain ⟨m, hm⟩ := hGNdvd
        intro h0; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
      have hRQcard : Nat.card ↥(R.map (QuotientGroup.mk' N)) = Nat.card ↥R := by
        rcases (Nat.dvd_prime hRp').mp (Subgroup.card_map_dvd R (QuotientGroup.mk' N)) with h1 | h
        · exfalso
          have hbot : R.map (QuotientGroup.mk' N) = ⊥ := Subgroup.card_eq_one.mp h1
          rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
          have hRbot : R = ⊥ := by
            rw [eq_bot_iff]; intro x hx
            have hxNR : x ∈ N ⊓ R := ⟨hbot hx, hx⟩
            rwa [hNR, Subgroup.mem_bot] at hxNR
          have hRcard1 : Nat.card ↥R = 1 := Subgroup.card_eq_one.mpr hRbot
          exact hp.ne_one (hpcard ▸ hRcard1)
        · exact h
      have hcomplQ : Subgroup.IsComplement' (K.map (QuotientGroup.mk' N))
          (R.map (QuotientGroup.mk' N)) := isComplement'_map_mk' hcompl hNK
      have hHallQ : Nat.Coprime (Nat.card ↥(K.map (QuotientGroup.mk' N)))
          (Nat.card ↥(R.map (QuotientGroup.mk' N))) := by
        rw [hRQcard]
        exact Nat.Coprime.coprime_dvd_left (Subgroup.card_map_dvd K (QuotientGroup.mk' N)) hHall
      have hRpQ : ∃ q : ℕ, q.Prime ∧ Nat.card ↥(R.map (QuotientGroup.mk' N)) = q :=
        ⟨p, hp, hRQcard.trans hpcard⟩
      have hCVQ : ∀ v : ↥W.toSubmodule, (∀ rQ : ↥(R.map (QuotientGroup.mk' N)),
          (Representation.ofQuotient W.toRepresentation N) (rQ : G ⧸ N) v = v) → v = 0 := by
        intro v hv
        have hv2 : ∀ r : ↥R, ρ ((r : G)) (v : V) = (v : V) := by
          intro r
          have hrQmem : (QuotientGroup.mk' N) (r : G) ∈ R.map (QuotientGroup.mk' N) :=
            Subgroup.mem_map_of_mem _ r.2
          have hfix := hv ⟨(QuotientGroup.mk' N) (r : G), hrQmem⟩
          have hkey : (Representation.ofQuotient W.toRepresentation N) ((r : G) : G ⧸ N) v = v :=
            hfix
          rw [Representation.ofQuotient_coe_apply] at hkey
          exact congrArg Subtype.val hkey
        exact Submodule.coe_eq_zero.mp (hCV (v : V) hv2)
      have hIHconcl := IH (Nat.card (G ⧸ N)) hlt (Representation.ofQuotient W.toRepresentation N)
        (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) hcomplQ hHallQ hRpQ hoddQ hcharQ
        hCVQ rfl
      have hg₀bar : (QuotientGroup.mk' N) g₀ ∈
          ⁅R.map (QuotientGroup.mk' N), K.map (QuotientGroup.mk' N)⁆ := by
        rw [← Subgroup.map_commutator]; exact Subgroup.mem_map_of_mem _ hg₀mem
      apply hWg₀
      ext x
      have h1 := hIHconcl _ hg₀bar
      have h2 : (Representation.ofQuotient W.toRepresentation N) ((g₀ : G) : G ⧸ N) x
          = (1 : Module.End F ↥W.toSubmodule) x := congrFun (congrArg DFunLike.coe h1) x
      rw [Representation.ofQuotient_coe_apply] at h2
      exact congrArg Subtype.val h2
    have hWf : Function.Injective W.toRepresentation := by
      have hinj : Function.Injective W.toRepresentation.asGroupHom :=
        (MonoidHom.ker_eq_bot_iff _).mp hNbot
      intro a b hab
      apply hinj
      rw [Units.ext_iff, W.toRepresentation.asGroupHom_apply, W.toRepresentation.asGroupHom_apply]
      exact hab
    have : FiniteDimensional F ↥W.toSubmodule := inferInstance
    have hZcyc : IsCyclic (Subgroup.center G) :=
      OddOrder.RepresentationTheory.isCyclic_center_of_faithful_irreducible W.toRepresentation hWf
    have hρf : ∀ g : G, ρ g = 1 → g = 1 := by
      intro g hg
      apply hWf
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change ρ g (x : V) = (W.toRepresentation (1 : G) x : V)
      rw [hg, map_one]; rfl
    have hg₀K : g₀ ∈ K := (Subgroup.commutator_le_right R K) hg₀mem
    have hKne : K ≠ ⊥ := by
      intro hKbot; apply hg₀ne
      rw [show g₀ = 1 by rw [hKbot, Subgroup.mem_bot] at hg₀K; exact hg₀K, map_one]
    obtain ⟨q, kk, hq, hkk_pos, hqk⟩ := hKpp
    have hqFact : Fact q.Prime := ⟨Nat.prime_iff.mpr hq⟩
    have hKpgroup : IsPGroup q ↥K := IsPGroup.of_card hqk.symm
    have hKnilp : Group.IsNilpotent ↥K := hKpgroup.isNilpotent
    have hKnt : Nontrivial ↥K := by
      have h1 : 1 < Nat.card ↥K := by
        rw [← hqk]; exact Nat.one_lt_pow hkk_pos.ne' (Nat.prime_iff.mpr hq).one_lt
      exact Finite.one_lt_card_iff_nontrivial.mp h1
    set φ : ↥R →* MulAut ↥K := (MulAut.conjNormal (G := G) (H := K)).comp R.subtype with hφ
    have hφval : ∀ (r : ↥R) (k : ↥K), ((φ r) k : G) = (r : G) * (k : G) * (r : G)⁻¹ := by
      intro r k
      simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
    have hRnt : Nontrivial ↥R := Finite.one_lt_card_iff_nontrivial.mp hRp'.one_lt
    obtain ⟨ψ, hψ1⟩ := exists_ne (1 : ↥R)
    have hψ1G : (ψ : G) ≠ 1 := fun h => hψ1 (Subtype.ext h)
    have hψgenR : Subgroup.zpowers (ψ : G) = R := zpowers_eq_of_prime_card hRp' ψ.2 hψ1G
    have hRcentProper : ∀ H : Subgroup G, H < K → R ≤ Subgroup.normalizer H →
        ∀ r ∈ R, ∀ h ∈ H, r * h * r⁻¹ = h := by
      intro H hHK hHnorm r hrR h hhH
      have hker := wiring_check H hHK hHnorm ⁅r, h⁆ (Subgroup.commutator_mem_commutator hrR hhH)
      have heq : r * h * r⁻¹ * h⁻¹ = 1 := by rw [← commutatorElement_def]; exact hρf _ hker
      exact mul_inv_eq_one.mp heq
    have hψntriv : ¬ ∀ k : ↥K, φ ψ k = k := by
      intro hψtriv
      apply hg₀ne
      have hRKbot : (⁅R, K⁆ : Subgroup G) = ⊥ := by
        rw [eq_bot_iff]
        refine (Subgroup.commutator_le (H₁ := R) (H₂ := K) (H₃ := ⊥)).mpr (fun r hrR k hkK => ?_)
        rw [Subgroup.mem_bot]
        have hψc : (ψ : G) * k * (ψ : G)⁻¹ = k := by
          have hk := congrArg Subtype.val (hψtriv ⟨k, hkK⟩)
          rwa [hφval ψ ⟨k, hkK⟩] at hk
        have hψcomm : Commute (ψ : G) k := mul_inv_eq_iff_eq_mul.mp hψc
        have hrz : (r : G) ∈ Subgroup.zpowers (ψ : G) := by rw [hψgenR]; exact hrR
        rw [Subgroup.mem_zpowers_iff] at hrz
        obtain ⟨j, hj⟩ := hrz
        rw [← hj]
        exact commutatorElement_eq_one_iff_commute.mpr (hψcomm.zpow_left j)
      rw [show g₀ = 1 by rw [hRKbot, Subgroup.mem_bot] at hg₀mem; exact hg₀mem, map_one]
    have hψ_proper : ∀ N : Subgroup ↥K, N.Normal → IsAInvariant φ N → N ≠ ⊤ →
        ∀ n ∈ N, φ ψ n = n := by
      intro N _ hNinv hNtop n hn
      have hcent := hRcentProper (N.map K.subtype) (map_subtype_lt_of_ne_top hNtop)
        (le_normalizer_map_subtype_of_isAInvariant hNinv) (ψ : G) ψ.2 (n : G)
        (Subgroup.mem_map_of_mem _ hn)
      exact Subtype.ext (by rw [hφval ψ n]; exact hcent)
    obtain ⟨hK'Z, -, hRirr, -, hKsp⟩ :=
      isSpecial_of_pprimeAction_trivialOnProper φ hKpgroup hHall.symm hψntriv hψ_proper
    let Fix : Subgroup ↥K :=
      { carrier := {k | ∀ r : ↥R, φ r k = k}
        one_mem' := fun r => by rw [map_one]
        mul_mem' := fun {a b} ha hb r => by rw [map_mul, ha r, hb r]
        inv_mem' := fun {a} ha r => by rw [map_inv, ha r] }
    have hmemFix : ∀ k : ↥K, k ∈ Fix ↔ ∀ r : ↥R, φ r k = k := fun k => Iff.rfl
    have hFixAinv : IsAInvariant φ Fix := by
      rw [OddOrder.Isaacs.Ch03.isAInvariant_iff_smul_mem]
      intro s g hg r
      rw [(hmemFix _).mp hg s]; exact (hmemFix _).mp hg r
    have hK'ne : commutator ↥K ≠ ⊤ :=
      (commutator_lt_self_of_isNilpotent_ambient (E := (⊤ : Subgroup ↥K)) (F := ⊤)
        bot_lt_top.ne').ne
    have hK'inv : IsAInvariant φ (commutator ↥K) := IsAInvariant.commutator_self φ
    have hK'Fix : commutator ↥K ≤ Fix := by
      intro k hk r
      have hcent := hRcentProper _ (map_subtype_lt_of_ne_top hK'ne)
        (le_normalizer_map_subtype_of_isAInvariant hK'inv) (r : G) r.2 (k : G)
        (Subgroup.mem_map_of_mem _ hk)
      exact Subtype.ext (by rw [hφval r k]; exact hcent)
    have hFixne : Fix ≠ ⊤ := fun hFixtop =>
      hψntriv (fun k => (hmemFix k).mp (hFixtop ▸ Subgroup.mem_top k) ψ)
    have hFixeq : Fix = commutator ↥K := (hRirr Fix hFixAinv hK'Fix).resolve_right hFixne
    have hpdvd : p ∣ Nat.card G :=
      ⟨Nat.card ↥K, by rw [← hcompl.card_mul_card, hpcard, mul_comm]⟩
    have hKdvd : Nat.card ↥K ∣ Nat.card G := ⟨Nat.card ↥R, hcompl.card_mul_card.symm⟩
    have hpF : (p : F) ≠ 0 := by
      obtain ⟨m, hm⟩ := hpdvd; intro h0; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
    have hKcardF : (Nat.card ↥K : F) ≠ 0 := by
      obtain ⟨m, hm⟩ := hKdvd; intro h0; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
    have hpodd : Odd p := Odd.of_dvd_nat hodd hpdvd
    by_cases hEA : IsElementaryAbelian q ↥K
    ·
      have hK'bot : commutator ↥K = ⊥ := by
        rw [eq_bot_iff]
        refine (Subgroup.commutator_le (H₁ := ⊤) (H₂ := ⊤) (H₃ := ⊥)).mpr (fun a _ b _ => ?_)
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
        exact hEA.comm a b
      have hFixbot : Fix = ⊥ := hFixeq.trans hK'bot
      have hFrob : IsFrobeniusGroup G K R :=
        isFrobeniusGroup_of_prime_complement_fixedFree hcompl hRp' hKne (fun k hk hfix => by
          have hkFix : (⟨k, hk⟩ : ↥K) ∈ Fix := fun r =>
            Subtype.ext (by rw [hφval r ⟨k, hk⟩]; exact hfix (r : G) r.2)
          rw [hFixbot, Subgroup.mem_bot] at hkFix
          exact congrArg Subtype.val hkFix)
      exact thm34_frobenius_absurd ρ hFrob hKcardF ⟨⟨g₀, hg₀K⟩, hg₀ne⟩ hCV
    ·
      have hZK_eq : Subgroup.center ↥K = commutator ↥K := by
        rcases hKsp.2 with hea | ⟨hc, _, _⟩
        · exact absurd hea hEA
        · exact hc.symm
      have hRcentZ : ∀ r ∈ R, ∀ k : ↥K, k ∈ Subgroup.center ↥K → r * (k : G) = (k : G) * r := by
        intro r hrR k hkZ
        have hkFix : k ∈ Fix := by rw [hFixeq, ← hZK_eq]; exact hkZ
        have hc : (r : G) * (k : G) * (r : G)⁻¹ = (k : G) := by
          have h := congrArg Subtype.val ((hmemFix k).mp hkFix ⟨r, hrR⟩)
          rwa [hφval ⟨r, hrR⟩ k] at h
        exact mul_inv_eq_iff_eq_mul.mp hc
      have hKe : IsExtraspecial q ↥K :=
        thm34_isExtraspecial_of_special hcompl hZcyc hRcentZ hKsp hEA
      have : NeZero p := ⟨hp.pos.ne'⟩
      have : NeZero (p : F) := ⟨hpF⟩
      let : Invertible (Nat.card ↥K : F) := invertibleOfNonzero hKcardF
      have hψp : ψ ^ p = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, ← hpcard]; exact orderOf_dvd_natCard ψ
      have hxp : (ψ : G) ^ p = 1 := by rw [← Subgroup.coe_pow, hψp, Subgroup.coe_one]
      obtain ⟨ε, hε⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F p
      have hgen : Subgroup.closure ((K : Set G) ∪ {(ψ : G)}) = ⊤ := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure, hψgenR]
        exact hcompl.sup_eq_top
      have hcop_pK : Nat.Coprime p (Nat.card ↥K) := by
        rw [Nat.coprime_comm, ← hpcard]; exact hHall
      have hord : orderOf (ψ : G) = p := by
        rcases (Nat.dvd_prime hp).mp (hpcard ▸ R.orderOf_dvd_natCard ψ.2) with h1 | h
        · exact absurd (orderOf_eq_one_iff.mp h1) hψ1G
        · exact h
      have hxZ : ∀ z : ↥K, z ∈ Subgroup.center ↥K → conjAutOfNormal K (ψ : G) z = z := by
        intro z hz
        have hzFix : z ∈ Fix := by rw [hFixeq, ← hZK_eq]; exact hz
        apply Subtype.ext
        rw [conjAutOfNormal_apply_coe]
        have h := congrArg Subtype.val ((hmemFix z).mp hzFix ψ)
        rwa [hφval ψ z] at h
      have hCP : ∀ k : ZMod p, k ≠ 0 → ∀ qq : ↥K,
          (conjAutOfNormal K (ψ : G) ^ k.val) qq = qq → qq ∈ Subgroup.center ↥K := by
        intro k hk qq hfix
        rw [hZK_eq, ← hFixeq]
        intro r
        have hcoe : (ψ : G) ^ k.val * (qq : G) * ((ψ : G) ^ k.val)⁻¹ = (qq : G) := by
          have h := congrArg Subtype.val hfix
          rwa [conjAutOfNormal_pow_apply_coe] at h
        have hψk_ne : (ψ : G) ^ k.val ≠ 1 := by
          intro h
          have hpd : p ∣ k.val := by
            have hpd0 : orderOf (ψ : G) ∣ k.val := orderOf_dvd_of_pow_eq_one h
            rwa [hord] at hpd0
          have hk_pos : 0 < k.val :=
            Nat.pos_of_ne_zero fun h0 => hk (by rw [← ZMod.natCast_zmod_val k, h0, Nat.cast_zero])
          exact absurd (Nat.le_of_dvd hk_pos hpd) (not_le.mpr (ZMod.val_lt k))
        have hgenk : Subgroup.zpowers ((ψ : G) ^ k.val) = R :=
          zpowers_eq_of_prime_card hRp' (pow_mem ψ.2 k.val) hψk_ne
        have hrz : (r : G) ∈ Subgroup.zpowers ((ψ : G) ^ k.val) := by rw [hgenk]; exact r.2
        rw [Subgroup.mem_zpowers_iff] at hrz
        obtain ⟨j, hj⟩ := hrz
        have hcomm : Commute ((ψ : G) ^ k.val) (qq : G) := mul_inv_eq_iff_eq_mul.mp hcoe
        exact Subtype.ext (by rw [hφval r qq, ← hj, (hcomm.zpow_left j).eq, mul_inv_cancel_right])
      have hKres_irr : Representation.IsIrreducible (W.toRepresentation.comp K.subtype) :=
        restriction_isIrreducible_of_extraspecial (ρ := W.toRepresentation) hWf hKe (ψ : G) hgen
          (fun z hz => by rw [conjNormalMulAut_eq_conjAutOfNormal]; exact hxZ z hz)
      have hKres_f : Function.Injective (W.toRepresentation.comp K.subtype) := by
        intro a b hab
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hab
        exact Subtype.ext (hWf hab)
      have hsq : Module.finrank F ↥W.toSubmodule ^ 2 = Nat.card (↥K ⧸ Subgroup.center ↥K) :=
        sq_finrank_eq_card_quotient_center (W.toRepresentation.comp K.subtype) hKres_f
          hKe.commutator_eq_center.le
      have hcenter_ne_top : Subgroup.center ↥K ≠ ⊤ := fun htop => hK'ne (hZK_eq ▸ htop)
      have hV2 : 2 ≤ Module.finrank F ↥W.toSubmodule := by
        rcases Nat.lt_or_ge (Module.finrank F ↥W.toSubmodule) 2 with hlt | hge
        · exfalso
          have hdim1 : Module.finrank F ↥W.toSubmodule = 1 := by
            have hpos : 0 < Module.finrank F ↥W.toSubmodule := Module.finrank_pos
            omega
          rw [hdim1, one_pow] at hsq
          exact hcenter_ne_top (Subgroup.index_eq_one.mp hsq.symm)
        · exact hge
      have heig_bot : cyclicEigenspace ε
          (W.toRepresentation.asGroupHom (ψ : G) : Module.End F ↥W.toSubmodule) 0 = ⊥ := by
        rw [eq_bot_iff]
        intro m hm
        rw [mem_cyclicEigenspace_iff, pow_zero, one_smul] at hm
        have hψfixV : ρ (ψ : G) (m : V) = (m : V) := by
          have h := congrArg Subtype.val hm
          rwa [W.toRepresentation.asGroupHom_apply] at h
        let Stab : Subgroup G :=
          { carrier := {g | ρ g (m : V) = (m : V)}
            one_mem' := by simp only [Set.mem_ofPred_eq, map_one, Module.End.one_apply]
            mul_mem' := fun {a b} ha hb => by
              simp only [Set.mem_ofPred_eq, map_mul] at *
              rw [Module.End.mul_apply, hb, ha]
            inv_mem' := fun {a} ha => by
              simp only [Set.mem_ofPred_eq] at *
              have h1 : ρ a⁻¹ (ρ a (m : V)) = (m : V) := by
                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                  Module.End.one_apply]
              rwa [ha] at h1 }
        have hRStab : R ≤ Stab := by rw [← hψgenR]; exact (Subgroup.zpowers_le).mpr hψfixV
        have hm0 : (m : V) = 0 := hCV (m : V) (fun r => hRStab r.2)
        exact Submodule.coe_eq_zero.mp hm0
      have hCVeig : cyclicEigenspaceFinDim ε
          (W.toRepresentation.asGroupHom (ψ : G) : Module.End F ↥W.toSubmodule)
          (0 : Fin p) = 0 := by
        change Module.finrank F ↥(cyclicEigenspace ε
          (W.toRepresentation.asGroupHom (ψ : G) : Module.End F ↥W.toSubmodule)
          ((0 : Fin p) : ℕ)) = 0
        rw [show ((0 : Fin p) : ℕ) = 0 from rfl, heig_bot, finrank_bot]
      have hdim : (Module.finrank F ↥W.toSubmodule : ℤ) = (p : ℤ) - 1 :=
        finrank_eq_sub_one_of_extraspecial K W.toRepresentation hWf hKe (ψ : G) hxp hp.two_le
          hε hpF hcop_pK hgen hxZ hCP hV2 hCVeig
      have hdimN : Module.finrank F ↥W.toSubmodule = p - 1 := by
        have hp2 : 2 ≤ p := hp.two_le; omega
      have hdim_even : Even (Module.finrank F ↥W.toSubmodule) := by
        rw [hdimN]; exact Nat.Odd.sub_odd hpodd odd_one
      have hquot_odd : Odd (Nat.card (↥K ⧸ Subgroup.center ↥K)) :=
        Odd.of_dvd_nat hodd (dvd_trans (show Nat.card (↥K ⧸ Subgroup.center ↥K) ∣ Nat.card ↥K from
          ⟨Nat.card (Subgroup.center ↥K),
            Subgroup.card_eq_card_quotient_mul_card_subgroup _⟩) hKdvd)
      have hdim_odd : Odd (Module.finrank F ↥W.toSubmodule) :=
        Odd.of_dvd_nat (hsq ▸ hquot_odd) (dvd_pow_self _ two_ne_zero)
      exact (Nat.not_even_iff_odd.mpr hdim_odd) hdim_even
theorem thm34_algClosed
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (K R : Subgroup G) [K.Normal]
    (hcompl : Subgroup.IsComplement' K R)
    (hHall : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R))
    (hRp : ∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p)
    (hodd : Odd (Nat.card G))
    (hchar : (Nat.card G : F) ≠ 0)
    (hCV : ∀ v : V, (∀ r : ↥R, ρ (r : G) v = v) → v = 0) :
    ∀ g ∈ ⁅R, K⁆, ρ g = 1 :=
  thm34_aux (Nat.card G) ρ K R hcompl hHall hRp hodd hchar hCV rfl
open OddOrder.RepresentationTheory in
theorem thm34
    {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (K R : Subgroup G) [K.Normal]
    (hcompl : Subgroup.IsComplement' K R)
    (hHall : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R))
    (hRp : ∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p)
    (hodd : Odd (Nat.card G))
    (hchar : (Nat.card G : F) ≠ 0)
    (hCV : ∀ v : V, (∀ r : ↥R, ρ (r : G) v = v) → v = 0) :
    ∀ g ∈ ⁅R, K⁆, ρ g = 1 := by
  have hchar' : (Nat.card G : AlgebraicClosure F) ≠ 0 := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    rwa [Ne, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
  have hCVinv : Representation.invariants (ρ.comp R.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun v hv => hCV v hv
  have hCVinv' : Representation.invariants
      ((baseChangeRepresentation (AlgebraicClosure F) ρ).comp R.subtype) = ⊥ := by
    rw [← baseChangeRepresentation_comp]
    exact invariants_baseChangeRepresentation_eq_bot (AlgebraicClosure F) (ρ.comp R.subtype) hCVinv
  have hCV' : ∀ v : TensorProduct F (AlgebraicClosure F) V,
      (∀ r : ↥R, baseChangeRepresentation (AlgebraicClosure F) ρ (r : G) v = v) → v = 0 := by
    intro v hv
    have hmem : v ∈ Representation.invariants
        ((baseChangeRepresentation (AlgebraicClosure F) ρ).comp R.subtype) := hv
    rwa [hCVinv', Submodule.mem_bot] at hmem
  intro g hg
  have hbar : baseChangeRepresentation (AlgebraicClosure F) ρ g = 1 :=
    thm34_algClosed (baseChangeRepresentation (AlgebraicClosure F) ρ) K R hcompl hHall hRp hodd
      hchar' hCV' g hg
  apply LinearMap.ext
  intro v
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := AlgebraicClosure F) V
  have hmap := congrArg
    (fun f : TensorProduct F (AlgebraicClosure F) V →ₗ[AlgebraicClosure F]
      TensorProduct F (AlgebraicClosure F) V => f (1 ⊗ₜ[F] v)) hbar
  simpa using hmap
end OddOrder.BG.Ch1.S03d
end

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 :=
  fun F G V _ _ _ _ _ _ ρ K R hs ho hK hc hco hp hch hv => by
    haveI := hs
    haveI := hK
    exact OddOrder.BG.Ch1.S03d.thm34 ρ K R hc hco ⟨_, hp, rfl⟩ ho hch (fun v h => hv v (fun r hr => h ⟨r, hr⟩))
