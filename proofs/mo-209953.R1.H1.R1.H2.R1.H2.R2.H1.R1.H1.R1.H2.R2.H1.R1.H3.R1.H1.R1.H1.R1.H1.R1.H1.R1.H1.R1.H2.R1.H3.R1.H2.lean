import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
Theorem 3.5 of Bender and Glauberman: a Frobenius group whose complement has a line of fixed vectors.

The proof is a port of the needed part of the Lean library odd-order by yawara (Apache License 2.0).

Credit: @bigdegenenergy
-/

namespace OddOrder
end OddOrder
namespace OddOrder.BG.Ch1.S03
end OddOrder.BG.Ch1.S03
namespace OddOrder.BG.Ch1.S03b
end OddOrder.BG.Ch1.S03b
namespace OddOrder.BG.Ch1.S03c
end OddOrder.BG.Ch1.S03c
namespace OddOrder.BG.Ch1.S03d
end OddOrder.BG.Ch1.S03d
namespace OddOrder.BG.Ch1.S03e
end OddOrder.BG.Ch1.S03e
namespace OddOrder.Isaacs.Ch03
end OddOrder.Isaacs.Ch03
namespace OddOrder.Isaacs.Ch04
end OddOrder.Isaacs.Ch04
namespace OddOrder.Isaacs.Ch06
end OddOrder.Isaacs.Ch06
namespace OddOrder.RepresentationTheory
end OddOrder.RepresentationTheory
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
namespace OddOrder.Isaacs.Ch06
section
def IsFrobeniusAction (A N : Type*) [Group A] [Group N] [MulDistribMulAction A N] : Prop :=
  ∀ a : A, a ≠ 1 → ∀ n : N, n ≠ 1 → a • n ≠ n
variable {A N : Type*} [Group A] [Group N] [MulDistribMulAction A N]
namespace IsFrobeniusAction
theorem fixedBy_eq_singleton_one (h : IsFrobeniusAction A N) {a : A} (ha : a ≠ 1) :
    MulAction.fixedBy N a = {1} := by
  ext n
  simp only [MulAction.mem_fixedBy, Set.mem_singleton_iff]
  refine ⟨fun hn => ?_, ?_⟩
  · by_contra hne; exact h a ha n hne hn
  · rintro rfl; exact smul_one a
theorem card_modEq_one [Fintype A] [Fintype N] (h : IsFrobeniusAction A N) :
    Fintype.card N ≡ 1 [MOD Fintype.card A] := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient A N) := Quotient.fintype _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A N
  have h_one : Fintype.card (MulAction.fixedBy N (1 : A)) = Fintype.card N := by
    have h_eq : MulAction.fixedBy N (1 : A) = Set.univ := by
      ext n; simp
    calc Fintype.card (MulAction.fixedBy N (1 : A))
        = Fintype.card ((Set.univ : Set N) : Type _) :=
          Fintype.card_congr (Equiv.setCongr h_eq)
      _ = Fintype.card N := Fintype.card_congr (Equiv.Set.univ N)
  have h_other : ∀ a ∈ Finset.univ.erase (1 : A),
      Fintype.card (MulAction.fixedBy N a) = 1 := by
    intro a ha
    have ha_ne : a ≠ 1 := (Finset.mem_erase.mp ha).1
    have h_eq := fixedBy_eq_singleton_one h ha_ne
    calc Fintype.card (MulAction.fixedBy N a)
        = Fintype.card (({1} : Set N) : Type _) :=
          Fintype.card_congr (Equiv.setCongr h_eq)
      _ = 1 := by simp
  have hLHS : ∑ a : A, Fintype.card (MulAction.fixedBy N a)
            = Fintype.card N + (Fintype.card A - 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : A)), h_one,
        Finset.sum_congr rfl h_other, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, add_comm]
  rw [hLHS] at hburn
  have : Nonempty (MulAction.orbitRel.Quotient A N) := ⟨⟦1⟧⟩
  set k := Fintype.card (MulAction.orbitRel.Quotient A N)
  set a := Fintype.card A
  set n := Fintype.card N
  have ha_pos : 0 < a := Fintype.card_pos
  have hn_pos : 0 < n := Fintype.card_pos
  have hk_pos : 0 < k := Fintype.card_pos
  have hdvd : a ∣ n - 1 := by
    refine ⟨k - 1, ?_⟩
    rw [mul_comm a (k - 1), tsub_mul, one_mul]
    omega
  exact ((Nat.modEq_iff_dvd' hn_pos).mpr hdvd).symm
theorem coprime_card [Fintype A] [Fintype N] (h : IsFrobeniusAction A N) :
    Nat.Coprime (Fintype.card N) (Fintype.card A) := by
  unfold Nat.Coprime
  rw [(card_modEq_one h).gcd_eq, Nat.gcd_one_left]
end IsFrobeniusAction
end
end OddOrder.Isaacs.Ch06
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
theorem toFrobeniusAction (h : IsFrobeniusGroup G N A) :
    letI : N.Normal := h.isNormal
    @IsFrobeniusAction A N _ _
      (MulDistribMulAction.compHom N ((MulAut.conjNormal (H := N)).comp A.subtype)) := by
  let : N.Normal := h.isNormal
  let : MulDistribMulAction A N :=
    MulDistribMulAction.compHom N ((MulAut.conjNormal (H := N)).comp A.subtype)
  intro a ha n hn hfix
  have haG : (a : G) ≠ 1 := fun haG => ha (Subtype.ext haG)
  have hnG : (n : G) ≠ 1 := fun hnG => hn (Subtype.ext hnG)
  have hfixG : (a : G) * (n : G) * (a : G)⁻¹ = n := Subtype.ext_iff.mp hfix
  exact h.conj_frobenius (a : G) a.2 haG (n : G) n.2 hnG hfixG
theorem coprime_card_kernel_complement [Finite G] (h : IsFrobeniusGroup G N A) :
    Nat.Coprime (Nat.card N) (Nat.card A) := by
  classical
  let : N.Normal := h.isNormal
  let : MulDistribMulAction A N :=
    MulDistribMulAction.compHom N ((MulAut.conjNormal (H := N)).comp A.subtype)
  have : Fintype N := Fintype.ofFinite N
  have : Fintype A := Fintype.ofFinite A
  simpa only [Fintype.card_eq_nat_card] using
    IsFrobeniusAction.coprime_card (A := A) (N := N) h.toFrobeniusAction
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
theorem centralizer_kernel_le [Finite G] (h : IsFrobeniusGroup G N A) :
    ∀ n ∈ N, n ≠ 1 → Subgroup.centralizer ({n} : Set G) ≤ N := by
  intro n hnN hn_ne c hc
  rw [Subgroup.mem_centralizer_singleton_iff] at hc
  by_contra hcN
  have hX_eq := h.kernel_eq_notConjugateSet
  have hcX : c ∉ notConjugateSet A := by
    intro h_mem
    apply hcN
    have h_in_N_set : c ∈ (N : Set G) := hX_eq ▸ h_mem
    exact h_in_N_set
  simp only [notConjugateSet, Set.mem_ofPred_eq, not_forall, not_not] at hcX
  obtain ⟨a, haA, ha_ne, h_conj⟩ := hcX
  rw [isConj_iff] at h_conj
  obtain ⟨g, hgac⟩ := h_conj
  set m := g⁻¹ * n * g with hm_def
  have hmN : m ∈ N := by
    have := h.isNormal.conj_mem n hnN g⁻¹
    simpa using this
  have hm_ne : m ≠ 1 := by
    intro hm_one
    apply hn_ne
    have h_n_eq : n = g * m * g⁻¹ := by rw [hm_def]; group
    rw [h_n_eq, hm_one, mul_one, mul_inv_cancel]
  have h_am : a * m * a⁻¹ = m := by
    have h_eq : a * m = m * a := by
      have h_cn : c * n = n * c := hc
      have h_cong : g⁻¹ * (c * n) * g = g⁻¹ * (n * c) * g :=
        congrArg (fun x => g⁻¹ * x * g) h_cn
      have hLHS : g⁻¹ * (c * n) * g = a * m := by
        rw [← hgac, hm_def]; group
      have hRHS : g⁻¹ * (n * c) * g = m * a := by
        rw [← hgac, hm_def]; group
      rw [hLHS, hRHS] at h_cong
      exact h_cong
    calc a * m * a⁻¹ = (m * a) * a⁻¹ := by rw [h_eq]
      _ = m := mul_inv_cancel_right m a
  exact h.conj_frobenius a haA ha_ne m hmN hm_ne h_am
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
namespace OddOrder.BG.Ch1.S03
open OddOrder.Isaacs.Ch06
theorem centralizer_complement_inf_kernel_eq_bot
    {G : Type*} [Group G] {K R : Subgroup G}
    (h : IsFrobeniusGroup G K R) :
    ∀ x ∈ R, x ≠ 1 → Subgroup.centralizer ({x} : Set G) ⊓ K = ⊥ := by
  intro x hxR hx_ne
  rw [eq_bot_iff]
  intro y hy
  rw [Subgroup.mem_inf] at hy
  obtain ⟨hy_centralizes, hyK⟩ := hy
  rw [Subgroup.mem_bot]
  by_contra hy_ne
  rw [Subgroup.mem_centralizer_singleton_iff] at hy_centralizes
  have h_conj : x * y * x⁻¹ = y := by
    calc
      x * y * x⁻¹ = (y * x) * x⁻¹ := by rw [← hy_centralizes]
      _ = y := mul_inv_cancel_right y x
  exact h.conj_frobenius x hxR hx_ne y hyK hy_ne h_conj
theorem isFrobeniusGroup_iff_complement_centralizer_inf_kernel_eq_bot
    {G : Type*} [Group G] {K R : Subgroup G}
    (hK : K.Normal) (hC : Subgroup.IsComplement' K R)
    (hK_ne : K ≠ ⊥) (hR_ne : R ≠ ⊥) :
    IsFrobeniusGroup G K R ↔
      ∀ x ∈ R, x ≠ 1 → Subgroup.centralizer ({x} : Set G) ⊓ K = ⊥ := by
  refine ⟨centralizer_complement_inf_kernel_eq_bot, ?_⟩
  intro hcentral
  exact
    { isNormal := hK
      isComplement := hC
      ne_bot_kernel := hK_ne
      ne_bot_complement := hR_ne
      conj_frobenius := by
        intro x hxR hx_ne y hyK hy_ne h_conj
        have h_comm : y * x = x * y := by
          have h_mul := congrArg (fun z => z * x) h_conj
          simpa only [mul_assoc, inv_mul_cancel, mul_one] using h_mul.symm
        have hy_centralizes : y ∈ Subgroup.centralizer ({x} : Set G) :=
          Subgroup.mem_centralizer_singleton_iff.mpr h_comm
        have hy_inf : y ∈ Subgroup.centralizer ({x} : Set G) ⊓ K :=
          Subgroup.mem_inf.mpr ⟨hy_centralizes, hyK⟩
        rw [hcentral x hxR hx_ne, Subgroup.mem_bot] at hy_inf
        exact hy_ne hy_inf }
theorem quotient_complement_of_normal_le_kernel
    {G : Type*} [Group G] {K R N : Subgroup G} [K.Normal] [N.Normal]
    (hC : Subgroup.IsComplement' K R) (hNK : N ≤ K) :
    Subgroup.IsComplement'
      (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff]
    ext q
    constructor
    · intro hq
      rw [Subgroup.mem_inf] at hq
      obtain ⟨hqK, hqR⟩ := hq
      obtain ⟨k, hkK, hkq⟩ := hqK
      obtain ⟨r, hrR, hrq⟩ := hqR
      rw [Subgroup.mem_bot]
      have h_eq : (QuotientGroup.mk' N) k = (QuotientGroup.mk' N) r := by
        rw [hkq, hrq]
      have h_div : k / r ∈ N :=
        (QuotientGroup.eq_iff_div_mem (N := N)).mp h_eq
      have h_divK : k / r ∈ K := hNK h_div
      have hrK : r ∈ K := by
        have hrinvK : r⁻¹ ∈ K := by
          have hmem : k⁻¹ * (k / r) ∈ K :=
            K.mul_mem (K.inv_mem hkK) h_divK
          have h_eq_inv : k⁻¹ * (k / r) = r⁻¹ := by
            rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul]
          rwa [h_eq_inv] at hmem
        simpa using K.inv_mem hrinvK
      have hr_one : r = 1 := Subgroup.disjoint_def.mp hC.disjoint hrK hrR
      rw [← hrq, hr_one]
      simp
    · intro hq
      rw [Subgroup.mem_bot] at hq
      rw [hq]
      exact Subgroup.one_mem _
  · rw [Set.eq_univ_iff_forall]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg_top : g ∈ (K ⊔ R : Subgroup G) := by
      rw [hC.sup_eq_top]
      trivial
    rw [Subgroup.mem_sup_of_normal_left] at hg_top
    obtain ⟨k, hkK, r, hrR, hkr⟩ := hg_top
    refine ⟨QuotientGroup.mk k, ?_, QuotientGroup.mk r, ?_, ?_⟩
    · exact Subgroup.mem_map.mpr ⟨k, hkK, rfl⟩
    · exact Subgroup.mem_map.mpr ⟨r, hrR, rfl⟩
    · change (QuotientGroup.mk k : G ⧸ N) * QuotientGroup.mk r = QuotientGroup.mk g
      rw [← QuotientGroup.mk_mul, hkr]
theorem quotient_kernel_map_ne_bot_of_not_le
    {G : Type*} [Group G] {K N : Subgroup G} [N.Normal]
    (hKN : ¬ K ≤ N) :
    K.map (QuotientGroup.mk' N) ≠ ⊥ := by
  intro hbot
  apply hKN
  intro k hkK
  have hkmap : (QuotientGroup.mk' N) k ∈ K.map (QuotientGroup.mk' N) :=
    Subgroup.mem_map.mpr ⟨k, hkK, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hkmap
  exact (QuotientGroup.eq_one_iff k).mp hkmap
theorem quotient_complement_map_ne_bot_of_le_kernel
    {G : Type*} [Group G] {K R N : Subgroup G} [N.Normal]
    (hC : Subgroup.IsComplement' K R) (hNK : N ≤ K) (hR_ne : R ≠ ⊥) :
    R.map (QuotientGroup.mk' N) ≠ ⊥ := by
  intro hbot
  apply hR_ne
  rw [← le_bot_iff]
  intro r hrR
  have hrmap : (QuotientGroup.mk' N) r ∈ R.map (QuotientGroup.mk' N) :=
    Subgroup.mem_map.mpr ⟨r, hrR, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hrmap
  have hrN : r ∈ N := (QuotientGroup.eq_one_iff r).mp hrmap
  have hrK : r ∈ K := hNK hrN
  exact Subgroup.disjoint_def.mp hC.disjoint hrK hrR
theorem fixedPoint_lift_of_zpowers_quotient_fixed
    {G : Type*} [Group G] [Finite G] {K N : Subgroup G} [K.Normal] [N.Normal]
    (hNK : N ≤ K) {x y : G}
    (hCop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥K))
    (hSolv : Group.IsSolvable ↥(Subgroup.zpowers x) ∨ Group.IsSolvable ↥K)
    (hyK : y ∈ K)
    (hfixed_all :
      ∀ a ∈ Subgroup.zpowers x,
        (QuotientGroup.mk' N) (a * y * a⁻¹) = (QuotientGroup.mk' N) y) :
    ∃ c : G,
      c ∈ K ∧ (QuotientGroup.mk' N) c = (QuotientGroup.mk' N) y ∧
        x * c * x⁻¹ = c := by
  let A : Subgroup G := Subgroup.zpowers x
  let φ : A →* MulAut K := (MulAut.conjNormal : G →* MulAut K).comp A.subtype
  let N_K : Subgroup K := N.subgroupOf K
  have hN_K_normal : N_K.Normal := (inferInstance : N.Normal).subgroupOf K
  have hN_inv : OddOrder.Isaacs.Ch03.IsAInvariant φ N_K := by
    rw [OddOrder.Isaacs.Ch03.isAInvariant_iff_smul_mem]
    intro a n hn
    change ((MulAut.conjNormal (a : G)) n).val ∈ N
    rw [MulAut.conjNormal_apply]
    exact (inferInstance : N.Normal).conj_mem n.val hn (a : G)
  let yK : K := ⟨y, hyK⟩
  have hy_fix :
      ∀ a : A, ∃ n ∈ N_K, (φ a) yK = yK * n := by
    intro a
    have hq : (QuotientGroup.mk' N) ((a : G) * y * (a : G)⁻¹) =
        (QuotientGroup.mk' N) y :=
      hfixed_all (a : G) a.property
    obtain ⟨z, hzN, hz_eq⟩ := (QuotientGroup.mk'_eq_mk' (N := N)).mp hq
    have hz_inv_N : z⁻¹ ∈ N := N.inv_mem hzN
    refine ⟨⟨z⁻¹, hNK hz_inv_N⟩, ?_, ?_⟩
    · exact hz_inv_N
    · apply Subtype.ext
      change (a : G) * y * (a : G)⁻¹ = y * z⁻¹
      exact eq_mul_inv_of_mul_eq hz_eq
  obtain ⟨cK, hc_fixed, ⟨nK, hnK, hc_coset⟩⟩ :=
    OddOrder.Isaacs.Ch04.coprime_fixedPoints_quotient
      (G := K) (A := A) (φ := φ) hCop hSolv hN_inv (g := yK) hy_fix
  refine ⟨cK, cK.property, ?_, ?_⟩
  · have hc_val : (cK : G) = y * (nK : G) := congrArg Subtype.val hc_coset
    rw [hc_val]
    change (y : G ⧸ N) * ((nK : G) : G ⧸ N) = (y : G ⧸ N)
    have hn_one : ((nK : G) : G ⧸ N) = 1 :=
      (QuotientGroup.eq_one_iff (nK : G)).mpr hnK
    rw [hn_one, mul_one]
  · have hx_mem : x ∈ A := Subgroup.mem_zpowers x
    have hx_fixed := hc_fixed ⟨x, hx_mem⟩
    have hx_fixed_val := congrArg Subtype.val hx_fixed
    simpa [φ, A, MulAut.conjNormal_apply] using hx_fixed_val
theorem zpowers_quotient_fixed_of_generator_quotient_fixed
    {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {x y : G}
    (hgen : (QuotientGroup.mk' N) (x * y * x⁻¹) = (QuotientGroup.mk' N) y) :
    ∀ a ∈ Subgroup.zpowers x,
      (QuotientGroup.mk' N) (a * y * a⁻¹) = (QuotientGroup.mk' N) y := by
  intro a ha
  obtain ⟨n, ha_eq⟩ := Subgroup.mem_zpowers_iff.mp ha
  rw [← ha_eq]
  have hgenQ :
      (x : G ⧸ N) * (y : G ⧸ N) * (x : G ⧸ N)⁻¹ = (y : G ⧸ N) := by
    exact hgen
  have hxy_comm : Commute (x : G ⧸ N) (y : G ⧸ N) := by
    have hmul := congrArg (fun z => z * (x : G ⧸ N)) hgenQ
    simpa only [commute_iff_eq, mul_assoc, inv_mul_cancel, mul_one] using hmul
  have hxpow_comm : Commute ((x : G ⧸ N) ^ n) (y : G ⧸ N) :=
    hxy_comm.zpow_left n
  have hconj :
      ((x : G ⧸ N) ^ n) * (y : G ⧸ N) * ((x : G ⧸ N) ^ n)⁻¹ =
        (y : G ⧸ N) := by
    have hmul := congrArg (fun z => z * (((x : G ⧸ N) ^ n)⁻¹)) hxpow_comm.eq
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hmul
  have hmap : ((x ^ n : G) : G ⧸ N) = (x : G ⧸ N) ^ n := by
    simp
  change ((x ^ n : G) : G ⧸ N) * (y : G ⧸ N) *
      ((x ^ n : G) : G ⧸ N)⁻¹ = (y : G ⧸ N)
  rw [hmap]
  exact hconj
theorem fixedPoint_lift_of_generator_quotient_fixed
    {G : Type*} [Group G] [Finite G] {K N : Subgroup G} [K.Normal] [N.Normal]
    (hNK : N ≤ K) {x y : G}
    (hCop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥K))
    (hSolv : Group.IsSolvable ↥(Subgroup.zpowers x) ∨ Group.IsSolvable ↥K)
    (hyK : y ∈ K)
    (hgen : (QuotientGroup.mk' N) (x * y * x⁻¹) = (QuotientGroup.mk' N) y) :
    ∃ c : G,
      c ∈ K ∧ (QuotientGroup.mk' N) c = (QuotientGroup.mk' N) y ∧
        x * c * x⁻¹ = c :=
  fixedPoint_lift_of_zpowers_quotient_fixed hNK hCop hSolv hyK
    (zpowers_quotient_fixed_of_generator_quotient_fixed hgen)
theorem quotient_centralizer_inf_kernel_eq_bot_of_fixedPoint_lift
    {G : Type*} [Group G] {K R N : Subgroup G} [N.Normal]
    (hcentral :
      ∀ x ∈ R, x ≠ 1 → Subgroup.centralizer ({x} : Set G) ⊓ K = ⊥)
    (hlift :
      ∀ x ∈ R, x ≠ 1 → ∀ y ∈ K,
        (QuotientGroup.mk' N) (x * y * x⁻¹) = (QuotientGroup.mk' N) y →
          ∃ c : G,
            c ∈ K ∧ (QuotientGroup.mk' N) c = (QuotientGroup.mk' N) y ∧
              x * c * x⁻¹ = c) :
    ∀ qx ∈ R.map (QuotientGroup.mk' N), qx ≠ 1 →
      Subgroup.centralizer ({qx} : Set (G ⧸ N)) ⊓ K.map (QuotientGroup.mk' N) = ⊥ := by
  intro qx hqxR hqx_ne
  rw [eq_bot_iff]
  intro qy hqy
  rw [Subgroup.mem_inf] at hqy
  obtain ⟨hqy_centralizes, hqyK⟩ := hqy
  obtain ⟨x, hxR, hxq⟩ := hqxR
  obtain ⟨y, hyK, hyq⟩ := hqyK
  rw [Subgroup.mem_bot]
  have hx_ne : x ≠ 1 := by
    intro hx_one
    apply hqx_ne
    rw [← hxq, hx_one]
    simp
  rw [Subgroup.mem_centralizer_singleton_iff] at hqy_centralizes
  have hq_conj : qx * qy * qx⁻¹ = qy := by
    calc
      qx * qy * qx⁻¹ = (qy * qx) * qx⁻¹ := by rw [← hqy_centralizes]
      _ = qy := mul_inv_cancel_right qy qx
  have h_conj_mod :
      (QuotientGroup.mk' N) (x * y * x⁻¹) = (QuotientGroup.mk' N) y := by
    have hxq_coe : (x : G ⧸ N) = qx := hxq
    have hyq_coe : (y : G ⧸ N) = qy := hyq
    change (x : G ⧸ N) * (y : G ⧸ N) * (x : G ⧸ N)⁻¹ = (y : G ⧸ N)
    rw [hxq_coe, hyq_coe]
    exact hq_conj
  obtain ⟨c, hcK, hcy, hc_fixed⟩ := hlift x hxR hx_ne y hyK h_conj_mod
  have hc_centralizes : c ∈ Subgroup.centralizer ({x} : Set G) := by
    have h_comm : c * x = x * c := by
      have h_mul := congrArg (fun z => z * x) hc_fixed
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h_mul.symm
    exact Subgroup.mem_centralizer_singleton_iff.mpr h_comm
  have hc_inf : c ∈ Subgroup.centralizer ({x} : Set G) ⊓ K :=
    Subgroup.mem_inf.mpr ⟨hc_centralizes, hcK⟩
  rw [hcentral x hxR hx_ne, Subgroup.mem_bot] at hc_inf
  rw [← hyq, ← hcy, hc_inf]
  simp
theorem quotient_isFrobeniusGroup_of_le_kernel_of_centralizer
    {G : Type*} [Group G] {K R N : Subgroup G} [N.Normal]
    (h : IsFrobeniusGroup G K R) (hNK : N ≤ K) (hKN : ¬ K ≤ N)
    (hcentral :
      ∀ x ∈ R.map (QuotientGroup.mk' N), x ≠ 1 →
        Subgroup.centralizer ({x} : Set (G ⧸ N)) ⊓
          K.map (QuotientGroup.mk' N) = ⊥) :
    IsFrobeniusGroup
      (G ⧸ N) (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) := by
  let : K.Normal := h.isNormal
  have hK_normal : (K.map (QuotientGroup.mk' N)).Normal := inferInstance
  have hC :
      Subgroup.IsComplement'
        (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) :=
    quotient_complement_of_normal_le_kernel h.isComplement hNK
  have hK_ne : K.map (QuotientGroup.mk' N) ≠ ⊥ :=
    quotient_kernel_map_ne_bot_of_not_le hKN
  have hR_ne : R.map (QuotientGroup.mk' N) ≠ ⊥ :=
    quotient_complement_map_ne_bot_of_le_kernel h.isComplement hNK h.ne_bot_complement
  exact
    (isFrobeniusGroup_iff_complement_centralizer_inf_kernel_eq_bot
      hK_normal hC hK_ne hR_ne).mpr hcentral
theorem quotient_isFrobeniusGroup_of_le_kernel_of_fixedPoint_lift
    {G : Type*} [Group G] {K R N : Subgroup G} [N.Normal]
    (h : IsFrobeniusGroup G K R) (hNK : N ≤ K) (hKN : ¬ K ≤ N)
    (hlift :
      ∀ x ∈ R, x ≠ 1 → ∀ y ∈ K,
        (QuotientGroup.mk' N) (x * y * x⁻¹) = (QuotientGroup.mk' N) y →
          ∃ c : G,
            c ∈ K ∧ (QuotientGroup.mk' N) c = (QuotientGroup.mk' N) y ∧
              x * c * x⁻¹ = c) :
    IsFrobeniusGroup
      (G ⧸ N) (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) := by
  refine quotient_isFrobeniusGroup_of_le_kernel_of_centralizer h hNK hKN ?_
  exact
    quotient_centralizer_inf_kernel_eq_bot_of_fixedPoint_lift
      (centralizer_complement_inf_kernel_eq_bot h) hlift
theorem quotient_isFrobeniusGroup_of_le_kernel_of_coprime_zpowers
    {G : Type*} [Group G] [Finite G] {K R N : Subgroup G} [N.Normal]
    (h : IsFrobeniusGroup G K R) (hNK : N ≤ K) (hKN : ¬ K ≤ N)
    (hCop : ∀ x, x ∈ R → x ≠ 1 →
      Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥K))
    (hSolvK : Group.IsSolvable ↥K) :
    IsFrobeniusGroup
      (G ⧸ N) (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) := by
  let : K.Normal := h.isNormal
  refine quotient_isFrobeniusGroup_of_le_kernel_of_fixedPoint_lift h hNK hKN ?_
  intro x hxR hx_ne y hyK hgen
  exact
    fixedPoint_lift_of_generator_quotient_fixed hNK (hCop x hxR hx_ne)
      (Or.inr hSolvK) hyK hgen
end OddOrder.BG.Ch1.S03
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
theorem kernel_acts_trivially_of_centralizer_eq_bot [Finite G] {K R : Subgroup G}
    (hFrob : IsFrobeniusGroup G K R) (ρ : Representation F G V)
    (hchar : (Nat.card K : F) ≠ 0)
    (hCR : ∀ v : V, (∀ r : R, ρ (r : G) v = v) → v = 0) :
    ∀ k : K, ρ (k : G) = 1 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv0, hvfix⟩ := centralizer_ne_bot_of_nontrivial_kernel hFrob ρ hchar h
  exact hv0 (hCR v hvfix)
end OddOrder.BG.Ch1.S03b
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
theorem finrank_invariants_baseChangeRepresentation
    {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (K : Type*) [Field K] [Algebra F K]
    (ρ : Representation F G V) :
    Module.finrank K (Representation.invariants (baseChangeRepresentation K ρ))
      = Module.finrank F (Representation.invariants ρ) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set f := invariantsObstruction ρ with hf
  set e := TensorProduct.piRight F K K (fun _ : G => V) with he
  have hfactor : invariantsObstruction (baseChangeRepresentation K ρ)
      = e.toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.lTensor K K f := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
        funext g
        simp only [hf, he, invariantsObstruction, LinearMap.pi_apply, LinearMap.sub_apply,
          LinearMap.id_coe, id_eq, baseChangeRepresentation_apply_tmul, LinearMap.comp_apply,
          TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, TensorProduct.tmul_sub]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hkere : LinearMap.ker e.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  have hker : LinearMap.ker (invariantsObstruction (baseChangeRepresentation K ρ))
      = LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor K K f) := by
    rw [hfactor, LinearMap.ker_comp, hkere, Submodule.comap_bot]
  have hinj : Function.Injective (TensorProduct.AlgebraTensorModule.lTensor K K
      (LinearMap.ker f).subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K)
      (LinearMap.ker f).subtype (Submodule.injective_subtype _)
  rw [← ker_invariantsObstruction (baseChangeRepresentation K ρ), hker,
    Module.Flat.ker_lTensor_eq K K f, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_baseChange, hf, ker_invariantsObstruction]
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
theorem subRep_finrank_one {F : Type*} [Field F] [IsAlgClosed F] {A : Type*} [Group A]
    [IsMulCommutative A] {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (τ : Representation F A U) (N : Submodule (MonoidAlgebra F A) τ.asModule)
    [IsSimpleModule (MonoidAlgebra F A) (↥N)] : Module.finrank F (↥N) = 1 := by
  have h := subRep_isIrreducible τ N
  haveI : FiniteDimensional F τ.asModule := inferInstanceAs (FiniteDimensional F U)
  haveI h2 : FiniteDimensional F (↥N) :=
    Module.Finite.of_injective ((N.subtype).restrictScalars F) Subtype.val_injective
  exact @Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative _ _ _ _ _ _ _
    (Subrepresentation.ofSubmodule' N).toRepresentation h h2 _ _
noncomputable def equivAsModule {N : Type*} [AddCommGroup N] [Module k N]
    {ρ₁ : Representation k J M} {ρ₂ : Representation k J N} (φ : ρ₁.Equiv ρ₂) :
    ρ₁.asModule ≃ₗ[k[J]] ρ₂.asModule :=
  LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ₁ ρ₂ φ.toIntertwiningMap)
    φ.toLinearEquiv.bijective
open Representation.IntertwiningMap in
noncomputable def equivOfAsModuleEquiv {N : Type*} [AddCommGroup N] [Module k N]
    {ρ₁ : Representation k J M} {ρ₂ : Representation k J N}
    (e : ρ₁.asModule ≃ₗ[k[J]] ρ₂.asModule) : ρ₁.Equiv ρ₂ :=
  Representation.Equiv.mk (e.restrictScalars k) (by
    have hIM : ∀ v, ((equivLinearMapAsModule ρ₁ ρ₂).symm e.toLinearMap).toLinearMap v = e v := by
      intro v
      have key := (equivLinearMapAsModule ρ₁ ρ₂).apply_symm_apply e.toLinearMap
      have h2 : (equivLinearMapAsModule ρ₁ ρ₂ ((equivLinearMapAsModule ρ₁ ρ₂).symm e.toLinearMap)) v
          = ((equivLinearMapAsModule ρ₁ ρ₂).symm e.toLinearMap).toLinearMap v := rfl
      rw [← h2, key]; rfl
    intro g
    ext v
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change e (ρ₁ g v) = ρ₂ g (e v)
    rw [← hIM (ρ₁ g v), ← hIM v]
    exact LinearMap.congr_fun
      (((equivLinearMapAsModule ρ₁ ρ₂).symm e.toLinearMap).isIntertwining' g) v)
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
end ConjChar
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.BG.Ch1.S03d
open OddOrder.Isaacs.Ch03 OddOrder.Isaacs.Ch04 OddOrder.Isaacs.Ch06
open scoped Pointwise commutatorElement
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
theorem zpowers_eq_of_prime_card {G : Type*} [Group G] [Finite G] {R : Subgroup G}
    (hp : (Nat.card ↥R).Prime) {r : G} (hr : r ∈ R) (hr1 : r ≠ 1) :
    Subgroup.zpowers r = R := by
  have hle : Subgroup.zpowers r ≤ R := (Subgroup.zpowers_le).mpr hr
  have hord : orderOf r = Nat.card ↥R := by
    rcases (Nat.dvd_prime hp).mp (R.orderOf_dvd_natCard hr) with h1 | h
    · exact absurd (orderOf_eq_one_iff.mp h1) hr1
    · exact h
  exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq (by rw [Nat.card_zpowers, hord]))
end OddOrder.BG.Ch1.S03d
end
section
namespace OddOrder.BG.Ch1.S03c
open scoped Pointwise
variable {H : Type*} [Group H] [Finite H]
theorem frobenius_quotient_of_normal_lt_kernel
    {G : Type*} [Group G] [Finite G] {K R N : Subgroup G} [N.Normal]
    (h : OddOrder.Isaacs.Ch06.IsFrobeniusGroup G K R) (hNK : N ≤ K) (hKN : ¬ K ≤ N)
    (hSolvK : Group.IsSolvable ↥K) :
    OddOrder.Isaacs.Ch06.IsFrobeniusGroup (G ⧸ N)
      (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) := by
  refine OddOrder.BG.Ch1.S03.quotient_isFrobeniusGroup_of_le_kernel_of_coprime_zpowers
    h hNK hKN ?_ hSolvK
  intro x hxR _
  have hcop : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R) :=
    h.coprime_card_kernel_complement
  have hdvd : Nat.card ↥(Subgroup.zpowers x) ∣ Nat.card ↥R :=
    Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxR)
  exact (hcop.coprime_dvd_right hdvd).symm
end OddOrder.BG.Ch1.S03c
end
section
namespace OddOrder.BG.Ch1.S03e
open OddOrder.Isaacs.Ch06 (IsFrobeniusGroup)
open scoped commutatorElement
theorem isFrobeniusGroup_subgroupOf_sup
    {G : Type*} [Group G] {K R N : Subgroup G}
    (hFrob : IsFrobeniusGroup G K R) (hNK : N ≤ K) (hNinv : R ≤ Subgroup.normalizer N)
    (hNne : N ≠ ⊥) :
    IsFrobeniusGroup ↥(N ⊔ R) (N.subgroupOf (N ⊔ R)) (R.subgroupOf (N ⊔ R)) where
  isNormal := Subgroup.normal_subgroupOf_of_le_normalizer (sup_le Subgroup.le_normalizer hNinv)
  isComplement := by
    have : (N.subgroupOf (N ⊔ R)).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer (sup_le Subgroup.le_normalizer hNinv)
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
      rw [Subgroup.mem_inf] at hx
      simp only [Subgroup.mem_subgroupOf] at hx
      have hmem : (x : G) ∈ N ⊓ R := ⟨hx.1, hx.2⟩
      have hdisjNR : Disjoint N R := hFrob.isComplement.disjoint.mono_left hNK
      rw [hdisjNR.eq_bot, Subgroup.mem_bot] at hmem
      rw [Subgroup.mem_bot]; exact Subtype.ext (by simpa using hmem)
    · have hsup : (N.subgroupOf (N ⊔ R)) ⊔ (R.subgroupOf (N ⊔ R)) = ⊤ := by
        rw [← Subgroup.subgroupOf_sup le_sup_left le_sup_right, Subgroup.subgroupOf_self]
      have hmul := Subgroup.normal_mul (N.subgroupOf (N ⊔ R)) (R.subgroupOf (N ⊔ R))
      rw [hsup, Subgroup.coe_top] at hmul
      exact hmul.symm
  ne_bot_kernel := by
    rw [Ne, Subgroup.subgroupOf_eq_bot]
    exact fun hd =>
      hNne ((inf_of_le_left (le_sup_left : N ≤ N ⊔ R)).symm.trans (disjoint_iff.mp hd))
  ne_bot_complement := by
    rw [Ne, Subgroup.subgroupOf_eq_bot]
    exact fun hd =>
      hFrob.ne_bot_complement ((inf_of_le_left (le_sup_right : R ≤ N ⊔ R)).symm.trans
        (disjoint_iff.mp hd))
  conj_frobenius := by
    intro a haR ha n hnN hn hconj
    rw [Subgroup.mem_subgroupOf] at haR hnN
    have haG : (a : G) ≠ 1 := fun h => ha (Subtype.ext h)
    have hnG : (n : G) ≠ 1 := fun h => hn (Subtype.ext h)
    have hconjG : (a : G) * (n : G) * (a : G)⁻¹ = (n : G) := by
      have := congrArg (Subtype.val) hconj
      simpa using this
    exact hFrob.conj_frobenius (a : G) haR haG (n : G) (hNK hnN) hnG hconjG
theorem normal_le_kernel_of_not_kernel_le {G : Type*} [Group G] [Finite G]
    {K R N : Subgroup G} (hFrob : IsFrobeniusGroup G K R) [hNnorm : N.Normal]
    (hKN : ¬ K ≤ N) : N ≤ K := by
  have hKnorm : K.Normal := hFrob.isNormal
  intro c hcN
  by_contra hcK
  have hFPF : MonoidHom.FixedPointFree (OddOrder.RepresentationTheory.conjNormalMulAut K c) := by
    intro g hg
    by_contra hg1
    have hgcoe : c * (g : G) * c⁻¹ = (g : G) := by
      have := congrArg (Subtype.val) hg
      rwa [OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe] at this
    have hcent : c ∈ Subgroup.centralizer ({(g : G)} : Set G) :=
      Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hgcoe)
    exact hcK (hFrob.centralizer_kernel_le (g : G) g.2
      (fun h => hg1 (Subtype.ext (by simpa using h))) hcent)
  refine absurd (fun x hxK => ?_) hKN
  obtain ⟨k', hk'⟩ := hFPF.commutatorMap_surjective ⟨x, hxK⟩
  have h : ((MonoidHom.commutatorMap (OddOrder.RepresentationTheory.conjNormalMulAut K c) k'
      : ↥K) : G) = x := by rw [hk']
  rw [MonoidHom.commutatorMap_apply, Subgroup.coe_div,
    OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe] at h
  have hval : x = (k' : G) * c * (k' : G)⁻¹ * c⁻¹ := by rw [← h, div_eq_mul_inv]; group
  rw [hval]
  exact N.mul_mem (hNnorm.conj_mem c hcN (k' : G)) (N.inv_mem hcN)
section Dichotomy35
variable {F : Type*} [Field F] {G : Type*} [Group G] [Finite G]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
omit [FiniteDimensional F V] in
theorem kernel_trivial_on_submodule_of_centralizer_eq_bot
    {K R N : Subgroup G} (hFrob : IsFrobeniusGroup G K R)
    (hNK : N ≤ K) (hNinv : R ≤ Subgroup.normalizer N) (hNne : N ≠ ⊥)
    (ρ : Representation F G V) (hchar : (Nat.card ↥N : F) ≠ 0)
    {A : Submodule F V} (hAinv : ∀ g ∈ N ⊔ R, ∀ a ∈ A, ρ g a ∈ A)
    (hCA : ∀ a ∈ A, (∀ r : ↥R, ρ (r : G) a = a) → a = 0) :
    ∀ n : ↥N, ∀ a ∈ A, ρ (n : G) a = a := by
  set ρNR := ρ.comp (N ⊔ R).subtype with hρNR
  let σ : Subrepresentation ρNR :=
    { toSubmodule := A
      apply_mem_toSubmodule := fun g a ha => hAinv (g : G) g.2 a ha }
  have hcardN : Nat.card ↥(N.subgroupOf (N ⊔ R)) = Nat.card ↥N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left)).toEquiv
  have hchar' : (Nat.card ↥(N.subgroupOf (N ⊔ R)) : F) ≠ 0 := by rw [hcardN]; exact hchar
  have hCR' : ∀ v : ↥σ.toSubmodule,
      (∀ r : ↥(R.subgroupOf (N ⊔ R)), σ.toRepresentation (r : ↥(N ⊔ R)) v = v) → v = 0 := by
    intro v hv
    refine Submodule.coe_eq_zero.mp (hCA (v : V) v.2 (fun r => ?_))
    have hrmem : (r : G) ∈ N ⊔ R := Subgroup.mem_sup_right r.2
    have hr' : (⟨(r : G), hrmem⟩ : ↥(N ⊔ R)) ∈ R.subgroupOf (N ⊔ R) := by
      rw [Subgroup.mem_subgroupOf]; exact r.2
    have key := hv ⟨⟨(r : G), hrmem⟩, hr'⟩
    have := congrArg (Subtype.val) key
    simpa [σ, Subrepresentation.toRepresentation, ρNR] using this
  have hKtriv := OddOrder.BG.Ch1.S03b.kernel_acts_trivially_of_centralizer_eq_bot
    (isFrobeniusGroup_subgroupOf_sup hFrob hNK hNinv hNne) σ.toRepresentation hchar' hCR'
  intro n a ha
  have hnmem : (n : G) ∈ N ⊔ R := Subgroup.mem_sup_left n.2
  have hk : (⟨(n : G), hnmem⟩ : ↥(N ⊔ R)) ∈ N.subgroupOf (N ⊔ R) := by
    rw [Subgroup.mem_subgroupOf]; exact n.2
  set kk : ↥(N.subgroupOf (N ⊔ R)) := ⟨⟨(n : G), hnmem⟩, hk⟩ with hkk
  have h2 : σ.toRepresentation (kk : ↥(N ⊔ R)) ⟨a, ha⟩ = ⟨a, ha⟩ := by
    rw [hKtriv kk]; rfl
  have h3 := congrArg Subtype.val h2
  simpa [σ, Subrepresentation.toRepresentation, ρNR, kk] using h3
theorem dichotomy_3_5
    {K R N : Subgroup G} (hFrob : IsFrobeniusGroup G K R)
    (hNK : N ≤ K) (hNinv : R ≤ Subgroup.normalizer N) (hNne : N ≠ ⊥)
    (ρ : Representation F G V) (hchar : (Nat.card G : F) ≠ 0)
    (hCV1 : Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1)
    {A B : Submodule F V}
    (hAinv : ∀ g ∈ N ⊔ R, ∀ a ∈ A, ρ g a ∈ A)
    (hBinv : ∀ g ∈ N ⊔ R, ∀ b ∈ B, ρ g b ∈ B)
    (hAB : Disjoint A B) :
    (∀ n : ↥N, ∀ a ∈ A, ρ (n : G) a = a) ∨ (∀ n : ↥N, ∀ b ∈ B, ρ (n : G) b = b) := by
  have hcharN : (Nat.card ↥N : F) ≠ 0 := by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card N
    intro h0; exact hchar (by rw [hm, Nat.cast_mul, h0, zero_mul])
  set inv := Representation.invariants (ρ.comp R.subtype) with hinv
  have hmem_inv : ∀ w : V, w ∈ inv ↔ ∀ r : ↥R, ρ (r : G) w = w := by
    intro w; rw [hinv, Representation.mem_invariants]; rfl
  by_cases hA0 : ∀ a ∈ A, (∀ r : ↥R, ρ (r : G) a = a) → a = 0
  · exact Or.inl (kernel_trivial_on_submodule_of_centralizer_eq_bot hFrob hNK hNinv hNne ρ
      hcharN hAinv hA0)
  · refine Or.inr (kernel_trivial_on_submodule_of_centralizer_eq_bot hFrob hNK hNinv hNne ρ
      hcharN hBinv (fun b hb hbfix => ?_))
    push Not at hA0
    obtain ⟨a, haA, hafix, ha0⟩ := hA0
    have hainv : a ∈ inv := (hmem_inv a).mpr hafix
    have hspan : Submodule.span F {a} = inv := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hainv)) ?_
      rw [hCV1, finrank_span_singleton ha0]
    have hbinv : b ∈ inv := (hmem_inv b).mpr hbfix
    rw [← hspan, Submodule.mem_span_singleton] at hbinv
    obtain ⟨c, hc⟩ := hbinv
    have hbA : b ∈ A := hc ▸ A.smul_mem c haA
    exact (Submodule.disjoint_def.mp hAB) b hbA hb
end Dichotomy35
section Step9
variable {F : Type*} [Field F] {G : Type*} [Group G]
variable {W : Type*} [AddCommGroup W] [Module F W]
theorem trivial_on_commutator_of_finrank_eq_one
    (ρ : Representation F G W) (hdim : Module.finrank F W = 1) (K : Subgroup G) :
    ∀ g ∈ (⁅K, K⁆ : Subgroup G), ρ g = 1 := by
  have hsc : ∀ a : G, ∃ c : F, ρ a = algebraMap F (Module.End F W) c := fun a => by
    obtain ⟨c, hc⟩ := (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (ρ a)).exists
    exact ⟨c, by rw [hc]; exact (Algebra.algebraMap_eq_smul_one c).symm⟩
  have hcomm : ∀ x y : G, ρ x * ρ y = ρ y * ρ x := fun x y => by
    obtain ⟨cx, hx⟩ := hsc x; obtain ⟨cy, hy⟩ := hsc y
    rw [hx, hy, ← map_mul, ← map_mul, mul_comm cx cy]
  suffices hle : (⁅K, K⁆ : Subgroup G) ≤ MonoidHom.ker ρ from fun g hg => hle hg
  rw [Subgroup.commutator_le]
  intro a _ b _
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul]
  calc ρ a * ρ b * ρ a⁻¹ * ρ b⁻¹
      = ρ a * (ρ b * ρ a⁻¹) * ρ b⁻¹ := by rw [mul_assoc (ρ a)]
    _ = ρ a * (ρ a⁻¹ * ρ b) * ρ b⁻¹ := by rw [hcomm b a⁻¹]
    _ = (ρ a * ρ a⁻¹) * (ρ b * ρ b⁻¹) := by simp only [mul_assoc]
    _ = ρ (a * a⁻¹) * ρ (b * b⁻¹) := by rw [← map_mul, ← map_mul]
    _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, map_one, mul_one]
theorem trivial_of_invariants_comp_ne_bot
    (ρ : Representation F G W) [ρ.IsIrreducible] (N : Subgroup G) [hNnorm : N.Normal]
    (hne : Representation.invariants (ρ.comp N.subtype) ≠ ⊥) :
    ∀ g ∈ N, ρ g = 1 := by
  let Wρ : Subrepresentation ρ :=
    { toSubmodule := Representation.invariants (ρ.comp N.subtype)
      apply_mem_toSubmodule := fun g v hv => by
        rw [Representation.mem_invariants] at hv ⊢
        intro n
        have hn' : g⁻¹ * (n : G) * g ∈ N := by
          have := hNnorm.conj_mem (n : G) n.2 g⁻¹; simpa using this
        have hfix := hv ⟨g⁻¹ * (n : G) * g, hn'⟩
        change ρ (n : G) (ρ g v) = ρ g v
        have hfix' : ρ (g⁻¹ * (n : G) * g) v = v := hfix
        rw [← Module.End.mul_apply, ← map_mul,
          show (n : G) * g = g * (g⁻¹ * (n : G) * g) by group, map_mul, Module.End.mul_apply,
          hfix'] }
  rcases IsSimpleOrder.eq_bot_or_eq_top Wρ with hbot | htop
  · exact absurd (congrArg Subrepresentation.toSubmodule hbot) hne
  · have htop' : Representation.invariants (ρ.comp N.subtype) = ⊤ :=
      congrArg Subrepresentation.toSubmodule htop
    intro g hg
    ext v
    have hv : v ∈ Representation.invariants (ρ.comp N.subtype) := htop' ▸ Submodule.mem_top
    rw [Representation.mem_invariants] at hv
    exact hv ⟨g, hg⟩
open OddOrder.RepresentationTheory in
theorem map_conjSemilinearEnd_eq_self_of_mem (ρ : Representation F G W)
    {H : Subgroup G} [H.Normal] {g : G} (hg : g ∈ H)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule) :
    M.map (conjSemilinearEnd (H := H) ρ g) = M := by
  have hact : ∀ {h : G} (hh : h ∈ H) (v : (resRep ρ H).asModule),
      (conjSemilinearEnd (H := H) ρ h v)
        = MonoidAlgebra.single (⟨h, hh⟩ : ↥H) (1 : F) • v := by
    intro h hh v
    rw [conjSemilinearEnd_apply, Representation.single_smul, one_smul, resRep_apply]; rfl
  refine le_antisymm ?_ ?_
  · rintro w ⟨v, hv, rfl⟩
    rw [hact hg v]; exact M.smul_mem _ hv
  · intro w hw
    rw [mem_map_conjSemilinearEnd]
    refine ⟨conjSemilinearEnd (H := H) ρ g⁻¹ w, ?_, ?_⟩
    · rw [hact (H.inv_mem hg) w]; exact M.smul_mem _ hw
    · rw [conjSemilinearEnd_apply]
      exact (LinearMap.congr_fun (map_mul ρ g g⁻¹) w).symm.trans (by
        rw [mul_inv_cancel, map_one]; rfl)
open OddOrder.RepresentationTheory in
theorem nonempty_linearEquiv_map_conjSemilinearEnd_forall
    [IsAlgClosed F] [FiniteDimensional F W] (ρ : Representation F G W)
    {H : Subgroup G} [H.Normal] [Finite ↥H] (hHchar : (Nat.card ↥H : F) ≠ 0)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule)
    [IsSimpleModule (MonoidAlgebra F ↥H) M]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hx : ((Subrepresentation.ofSubmodule'
              (M.map (conjSemilinearEnd (H := H) ρ x))).toRepresentation).character
        = ((Subrepresentation.ofSubmodule' M).toRepresentation).character) :
    ∀ g : G, Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ g))) := by
  have : Invertible (Nat.card ↥H : F) := invertibleOfNonzero hHchar
  set χ := ((Subrepresentation.ofSubmodule' M).toRepresentation).character with hχ
  have hcomp : ∀ (a b : G) (h : ↥H),
      conjNormalMulAut H (a * b) h = conjNormalMulAut H a (conjNormalMulAut H b h) := by
    intro a b h; apply Subtype.ext
    rw [conjNormalMulAut_apply_coe, conjNormalMulAut_apply_coe, conjNormalMulAut_apply_coe]; group
  have hone : ∀ h : ↥H, conjNormalMulAut H 1 h = h := by
    intro h; apply Subtype.ext; rw [conjNormalMulAut_apply_coe]; group
  let S : Subgroup G :=
    { carrier := {g | ∀ h : ↥H, χ (conjNormalMulAut H g⁻¹ h) = χ h}
      one_mem' := by intro h; rw [inv_one, hone]
      mul_mem' := fun {a b} ha hb h => by
        rw [mul_inv_rev, hcomp, hb (conjNormalMulAut H a⁻¹ h)]; exact ha h
      inv_mem' := fun {a} ha h => by
        have hkey := ha (conjNormalMulAut H a h)
        rw [← hcomp, inv_mul_cancel, hone] at hkey
        rw [inv_inv]; exact hkey.symm }
  have hHS : (H : Set G) ⊆ (S : Set G) := by
    intro h₀ hh₀ h
    have hMM : M.map (conjSemilinearEnd (H := H) ρ h₀) = M :=
      map_conjSemilinearEnd_eq_self_of_mem ρ hh₀ M
    have hc := character_subRep_conj ρ M h₀ h
    rw [hMM] at hc
    exact hc.symm
  have hxS : x ∈ S := by
    intro h
    have hc := character_subRep_conj ρ M x h
    rw [hx] at hc
    exact hc.symm
  have htop : (⊤ : Subgroup G) ≤ S := by
    rw [← hgen]; exact Subgroup.closure_le S |>.mpr (Set.union_subset hHS (by simpa using hxS))
  intro g
  have hgS : ∀ h : ↥H, χ (conjNormalMulAut H g⁻¹ h) = χ h := htop (Subgroup.mem_top g)
  have hcharg : ((Subrepresentation.ofSubmodule'
      (M.map (conjSemilinearEnd (H := H) ρ g))).toRepresentation).character = χ := by
    funext h; rw [character_subRep_conj]; exact hgS h
  exact submodule_iso_of_character_eq ρ M g hcharg
open OddOrder.RepresentationTheory in
theorem resRep_isIrreducible_of_char_eq_generator
    [IsAlgClosed F] [FiniteDimensional F W] [Nontrivial W] (ρ : Representation F G W)
    [ρ.IsIrreducible] {H : Subgroup G} [H.Normal] [Finite ↥H] (hHchar : (Nat.card ↥H : F) ≠ 0)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule) (hM : M ≠ ⊥)
    [IsSimpleModule (MonoidAlgebra F ↥H) M]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hx : ((Subrepresentation.ofSubmodule'
              (M.map (conjSemilinearEnd (H := H) ρ x))).toRepresentation).character
        = ((Subrepresentation.ofSubmodule' M).toRepresentation).character) :
    (resRep ρ H).IsIrreducible := by
  have : NeZero (Nat.card ↥H : F) := ⟨hHchar⟩
  exact restriction_isIrreducible ρ x hgen M hM
    (nonempty_linearEquiv_map_conjSemilinearEnd_forall ρ hHchar M x hgen hx)
open OddOrder.RepresentationTheory in
theorem character_eq_of_nonempty_linearEquiv [FiniteDimensional F W] (ρ : Representation F G W)
    {H : Subgroup G} [H.Normal]
    {A B : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule}
    (e : ↥A ≃ₗ[MonoidAlgebra F ↥H] ↥B) :
    ((Subrepresentation.ofSubmodule' A).toRepresentation).character
      = ((Subrepresentation.ofSubmodule' B).toRepresentation).character :=
  Representation.char_iso (equivOfAsModuleEquiv
    ((subRepAsModuleEquiv (resRep ρ H) A).symm.trans
      (e.trans (subRepAsModuleEquiv (resRep ρ H) B))))
open OddOrder.RepresentationTheory in
theorem resRep_isIrreducible_of_iso_generator
    [IsAlgClosed F] [FiniteDimensional F W] [Nontrivial W] (ρ : Representation F G W)
    [ρ.IsIrreducible] {H : Subgroup G} [H.Normal] [Finite ↥H] (hHchar : (Nat.card ↥H : F) ≠ 0)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule) (hM : M ≠ ⊥)
    [IsSimpleModule (MonoidAlgebra F ↥H) M]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hx : Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ x)))) :
    (resRep ρ H).IsIrreducible := by
  obtain ⟨e⟩ := hx
  exact resRep_isIrreducible_of_char_eq_generator ρ hHchar M hM x hgen
    (character_eq_of_nonempty_linearEquiv ρ e).symm
open OddOrder.RepresentationTheory in
theorem nonempty_linearEquiv_forall_of_iso_generator
    [IsAlgClosed F] [FiniteDimensional F W] (ρ : Representation F G W)
    {H : Subgroup G} [H.Normal] [Finite ↥H] (hHchar : (Nat.card ↥H : F) ≠ 0)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule)
    [IsSimpleModule (MonoidAlgebra F ↥H) M]
    (x : G) (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hx : Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ x)))) :
    ∀ g : G, Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ g))) := by
  obtain ⟨e⟩ := hx
  exact nonempty_linearEquiv_map_conjSemilinearEnd_forall ρ hHchar M x hgen
    (character_eq_of_nonempty_linearEquiv ρ e).symm
open OddOrder.RepresentationTheory in
theorem not_nonempty_linearEquiv_pow_of_not_generator
    [IsAlgClosed F] [FiniteDimensional F W] [Finite G] (ρ : Representation F G W)
    {H : Subgroup G} [H.Normal] (hHchar : (Nat.card ↥H : F) ≠ 0)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule)
    [IsSimpleModule (MonoidAlgebra F ↥H) M]
    {R : Subgroup G} {x : G} (hxR : Subgroup.zpowers x = R) (hRp : (Nat.card ↥R).Prime)
    (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hniso : ¬ Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ x))))
    {j : ℕ} (hxj : x ^ j ≠ 1) :
    ¬ Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ (x ^ j)))) := by
  intro hiso
  have hxR' : x ∈ R := hxR ▸ Subgroup.mem_zpowers x
  have hxjR : x ^ j ∈ R := R.pow_mem hxR' j
  have hgenj : Subgroup.zpowers (x ^ j) = R :=
    OddOrder.BG.Ch1.S03d.zpowers_eq_of_prime_card hRp hxjR hxj
  have hgenj' : Subgroup.closure ((H : Set G) ∪ {x ^ j}) = ⊤ := by
    have hle : Subgroup.zpowers (x ^ j) ≤ Subgroup.closure ((H : Set G) ∪ {x ^ j}) :=
      (Subgroup.zpowers_le).mpr (Subgroup.subset_closure (Or.inr rfl))
    have hxmem : x ∈ Subgroup.closure ((H : Set G) ∪ {x ^ j}) :=
      hle (by rw [hgenj, ← hxR]; exact Subgroup.mem_zpowers x)
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro s (hsH | hsx)
    · exact Subgroup.subset_closure (Or.inl hsH)
    · rw [Set.mem_singleton_iff] at hsx; rw [hsx]; exact hxmem
  exact hniso
    (nonempty_linearEquiv_forall_of_iso_generator ρ hHchar M (x ^ j) hgenj' hiso x)
open OddOrder.RepresentationTheory in
theorem inf_iSup_map_conjSemilinearEnd_eq_bot
    [IsAlgClosed F] [FiniteDimensional F W] [Finite G] (ρ : Representation F G W)
    {H : Subgroup G} [H.Normal] (hHchar : (Nat.card ↥H : F) ≠ 0)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule)
    [IsSimpleModule (MonoidAlgebra F ↥H) M]
    {R : Subgroup G} {x : G} (hxR : Subgroup.zpowers x = R) (hRp : (Nat.card ↥R).Prime)
    (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hniso : ¬ Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ x)))) :
    M ⊓ (⨆ i ∈ Set.Ioo 0 (Nat.card ↥R),
        M.map (conjSemilinearEnd (H := H) ρ (x ^ i))) = ⊥ := by
  set p := Nat.card ↥R with hp
  have hordx : orderOf x = p := by rw [hp, ← hxR, Nat.card_zpowers]
  set Sup := ⨆ i ∈ Set.Ioo 0 p, M.map (conjSemilinearEnd (H := H) ρ (x ^ i)) with hSup
  have hatom : IsAtom M := IsSimpleModule.isAtom
  rcases eq_or_lt_of_le (inf_le_left : M ⊓ Sup ≤ M) with heq | hlt
  · exfalso
    have hMle : M ≤ Sup := by rw [← heq]; exact inf_le_right
    set s : Set (Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule) :=
      (fun i => M.map (conjSemilinearEnd (H := H) ρ (x ^ i))) '' Set.Ioo 0 p with hs
    have hssup : sSup s = Sup := by rw [hs, sSup_image]
    have hsimple : ∀ m : s, IsSimpleModule (MonoidAlgebra F ↥H)
        ↥(m : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule) := by
      rintro ⟨_, i, _, rfl⟩
      exact isSimpleModule_map_conjSemilinearEnd ρ (x ^ i) M
    obtain ⟨S, hSs, ⟨e⟩⟩ := M.linearEquiv_of_le_sSup s (by rw [hssup]; exact hMle)
    obtain ⟨i, hiIoo, rfl⟩ := hSs
    have hxi1 : x ^ i ≠ 1 := by
      intro h
      have hdvd := orderOf_dvd_of_pow_eq_one h
      rw [hordx] at hdvd
      exact Nat.not_dvd_of_pos_of_lt hiIoo.1 hiIoo.2 hdvd
    exact not_nonempty_linearEquiv_pow_of_not_generator ρ hHchar M hxR hRp hgen hniso hxi1 ⟨e⟩
  · exact hatom.2 (M ⊓ Sup) hlt
open OddOrder.RepresentationTheory in
theorem finrank_eq_one_of_not_iso_generator
    [IsAlgClosed F] [FiniteDimensional F W] [Finite G] (ρ : Representation F G W)
    {H : Subgroup G} [H.Normal] (hHchar : (Nat.card ↥H : F) ≠ 0)
    (M : Submodule (MonoidAlgebra F ↥H) (resRep ρ H).asModule)
    [IsSimpleModule (MonoidAlgebra F ↥H) M]
    {R : Subgroup G} {x : G} (hxR : Subgroup.zpowers x = R) (hRp : (Nat.card ↥R).Prime)
    (hgen : Subgroup.closure ((H : Set G) ∪ {x}) = ⊤)
    (hCV1 : Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1)
    (hniso : ¬ Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥H]
      ↥(M.map (conjSemilinearEnd (H := H) ρ x)))) :
    Module.finrank F ↥M = 1 := by
  set p := Nat.card ↥R with hp
  have hordx : orderOf x = p := by rw [hp, ← hxR, Nat.card_zpowers]
  have hxp : x ^ p = 1 := by rw [← hordx]; exact pow_orderOf_eq_one x
  set a : Module.End F W := ρ x with ha
  have hap : a ^ p = 1 := by rw [ha, ← map_pow, hxp, map_one]
  set Φ : Module.End F W := ∑ i ∈ Finset.range p, a ^ i with hΦ
  have hΦfix : a * Φ = Φ := by
    have hcomm : a * Φ = Φ * a :=
      Commute.sum_right (Finset.range p) (fun i => a ^ i) a
        (fun i _ => (Commute.refl a).pow_right i)
    have hgs := geom_sum_mul a p
    rw [hap, sub_self, ← hΦ, mul_sub, mul_one, sub_eq_zero] at hgs
    rw [hcomm]; exact hgs
  have hdisj := inf_iSup_map_conjSemilinearEnd_eq_bot ρ hHchar M hxR hRp hgen hniso
  set Sup := ⨆ i ∈ Set.Ioo 0 p, M.map (conjSemilinearEnd (H := H) ρ (x ^ i)) with hSup
  let T : ↥M →ₗ[F] W := Φ ∘ₗ (M.subtype.restrictScalars F)
  have hTm : ∀ m : ↥M, T m = Φ (m : (resRep ρ H).asModule) := fun _ => rfl
  have hTsum : ∀ m : ↥M,
      T m = ∑ i ∈ Finset.range p, ρ (x ^ i) (m : (resRep ρ H).asModule) := by
    intro m
    refine (LinearMap.sum_apply (Finset.range p) (fun i => a ^ i)
      (show W from (m : (resRep ρ H).asModule))).trans ?_
    exact Finset.sum_congr rfl (fun i _ => by rw [ha, ← map_pow])
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro m hm
    rw [LinearMap.mem_ker, hTsum] at hm
    have hp0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hRp.pos
    replace hm := (Finset.add_sum_erase (Finset.range p)
      (fun i => ρ (x ^ i) (show W from (m : (resRep ρ H).asModule))) hp0).trans hm
    simp only [pow_zero, map_one, Module.End.one_apply] at hm
    have hmem : (m : (resRep ρ H).asModule) ∈ Sup := by
      have heq : (m : (resRep ρ H).asModule)
          = -(∑ i ∈ (Finset.range p).erase 0, ρ (x ^ i) (m : (resRep ρ H).asModule)) :=
        eq_neg_of_add_eq_zero_left hm
      rw [heq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi => ?_))
      rw [Finset.mem_erase, Finset.mem_range] at hi
      have hiIoo : i ∈ Set.Ioo 0 p := ⟨Nat.pos_of_ne_zero hi.1, hi.2⟩
      have hsub : M.map (conjSemilinearEnd (H := H) ρ (x ^ i)) ≤ Sup :=
        le_iSup₂ (f := fun i (_ : i ∈ Set.Ioo 0 p) =>
          M.map (conjSemilinearEnd (H := H) ρ (x ^ i))) i hiIoo
      refine hsub ?_
      refine (mem_map_conjSemilinearEnd ρ (x ^ i) M _).mpr ?_
      exact ⟨(m : (resRep ρ H).asModule), m.2, rfl⟩
    have hbot : (m : (resRep ρ H).asModule) ∈ M ⊓ Sup := ⟨m.2, hmem⟩
    rw [hdisj, Submodule.mem_bot] at hbot
    rw [Submodule.mem_bot]
    exact Submodule.coe_eq_zero.mp hbot
  have hTinv : LinearMap.range T ≤ Representation.invariants (ρ.comp R.subtype) := by
    rw [SetLike.le_def]
    rintro v ⟨m, rfl⟩
    rw [Representation.mem_invariants]
    have hxfix : ρ x (T m) = T m := by
      have h := LinearMap.congr_fun hΦfix (m : (resRep ρ H).asModule)
      exact h
    let Stab : Subgroup G :=
      { carrier := {g | ρ g (T m) = T m}
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one, Module.End.one_apply]
        mul_mem' := fun {b c} hb hc => by
          simp only [Set.mem_ofPred_eq, map_mul] at *
          rw [Module.End.mul_apply, hc, hb]
        inv_mem' := fun {b} hb => by
          simp only [Set.mem_ofPred_eq] at *
          have h1 : ρ b⁻¹ (ρ b (T m)) = T m := by
            rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
          rwa [hb] at h1 }
    have hRStab : R ≤ Stab := by rw [← hxR, Subgroup.zpowers_le]; exact hxfix
    intro r
    exact hRStab r.2
  have : Nontrivial ↥M := IsSimpleModule.nontrivial (MonoidAlgebra F ↥H) ↥M
  have : Module.Finite F ↥M :=
    Module.Finite.of_injective (M.subtype.restrictScalars F) Subtype.val_injective
  have hle : Module.finrank F ↥M ≤ 1 := by
    rw [← hCV1]
    calc Module.finrank F ↥M
        = Module.finrank F ↥(LinearMap.range T) := (LinearEquiv.ofInjective T hTinj).finrank_eq
      _ ≤ Module.finrank F ↥(Representation.invariants (ρ.comp R.subtype)) :=
          Submodule.finrank_mono hTinv
  have hpos : 0 < Module.finrank F ↥M := Module.finrank_pos
  omega
end Step9
section WeightSpace
variable {F : Type*} [Field F] {G : Type*} [Group G]
variable {W : Type*} [AddCommGroup W] [Module F W]
def weightSpace (ρ : Representation F G W) (K' : Subgroup G) (χ : ↥K' → F) : Submodule F W :=
  ⨅ k' : ↥K', Module.End.eigenspace (ρ (k' : G)) (χ k')
theorem mem_weightSpace {ρ : Representation F G W} {K' : Subgroup G} {χ : ↥K' → F} {v : W} :
    v ∈ weightSpace ρ K' χ ↔ ∀ k' : ↥K', ρ (k' : G) v = χ k' • v := by
  simp only [weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
noncomputable def conjChar (K' : Subgroup G) [K'.Normal] (g : G) (χ : ↥K' → F) : ↥K' → F :=
  fun k' => χ (OddOrder.RepresentationTheory.conjNormalMulAut K' g⁻¹ k')
omit [Field F] in
theorem conjChar_one (K' : Subgroup G) [K'.Normal] (χ : ↥K' → F) : conjChar K' 1 χ = χ := by
  funext k'
  simp only [conjChar, inv_one]
  congr 1
  apply Subtype.ext
  rw [OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe]; group
omit [Field F] in
theorem conjChar_mul (K' : Subgroup G) [K'.Normal] (g₁ g₂ : G) (χ : ↥K' → F) :
    conjChar K' (g₁ * g₂) χ = conjChar K' g₁ (conjChar K' g₂ χ) := by
  funext k'
  simp only [conjChar]
  congr 1
  apply Subtype.ext
  rw [OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe,
    OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe,
    OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe]
  group
theorem map_weightSpace (ρ : Representation F G W) {K' : Subgroup G} [K'.Normal] (g : G)
    (χ : ↥K' → F) :
    (weightSpace ρ K' χ).map (ρ g) = weightSpace ρ K' (conjChar K' g χ) := by
  have hkey : ∀ (h : G) (v : W) (k' : ↥K'),
      ρ (k' : G) (ρ h v)
        = ρ h (ρ ((OddOrder.RepresentationTheory.conjNormalMulAut K' h⁻¹ k' : ↥K') : G) v) := by
    intro h v k'
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    rw [OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe]; group
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_weightSpace] at hv ⊢
    intro k'
    rw [hkey g v k', hv (OddOrder.RepresentationTheory.conjNormalMulAut K' g⁻¹ k'), map_smul]
    rfl
  · intro hw
    rw [mem_weightSpace] at hw
    refine ⟨ρ g⁻¹ w, ?_, ?_⟩
    · rw [mem_weightSpace]
      intro k'
      rw [hkey g⁻¹ w k']
      have hcc : conjChar K' g χ
          (OddOrder.RepresentationTheory.conjNormalMulAut K' (g⁻¹)⁻¹ k') = χ k' := by
        simp only [conjChar]
        rw [OddOrder.RepresentationTheory.conjNormalMulAut_conjNormalMulAut_inv]
      rw [hw (OddOrder.RepresentationTheory.conjNormalMulAut K' (g⁻¹)⁻¹ k'), hcc, map_smul]
    · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
theorem iSupIndep_weightSpace (ρ : Representation F G W) {K' : Subgroup G}
    (hcomm : ∀ a b : ↥K', (a : G) * (b : G) = (b : G) * (a : G)) :
    iSupIndep (weightSpace ρ K') := by
  have hC : ∀ a b : ↥K', Commute (ρ (a : G)) (ρ (b : G)) := fun a b => by
    change ρ (a : G) * ρ (b : G) = ρ (b : G) * ρ (a : G)
    rw [← map_mul, ← map_mul, hcomm a b]
  refine (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun k' : ↥K' => ρ (k' : G))
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hC j i) φ)).mono ?_
  intro χ
  exact iInf_mono (fun _ => Module.End.eigenspace_le_maxGenEigenspace)
theorem exists_conjChar_eq_of_irreducible (ρ : Representation F G W) {H K' : Subgroup G}
    [K'.Normal] (hHirr : Representation.IsIrreducible (ρ.comp H.subtype))
    (hindep : iSupIndep (weightSpace ρ K'))
    {χ₁ χ₂ : ↥K' → F} (h₁ : weightSpace ρ K' χ₁ ≠ ⊥) (h₂ : weightSpace ρ K' χ₂ ≠ ⊥) :
    ∃ h : ↥H, conjChar K' (h : G) χ₁ = χ₂ := by
  classical
  have := hHirr
  set O : Set (↥K' → F) := {χ | ∃ h : ↥H, conjChar K' (h : G) χ₁ = χ} with hO
  set V : Submodule F W := ⨆ χ ∈ O, weightSpace ρ K' χ with hV
  have hmemO : ∀ χ, χ ∈ O → weightSpace ρ K' χ ≤ V :=
    fun χ hχ => le_iSup₂ (f := fun χ (_ : χ ∈ O) => weightSpace ρ K' χ) χ hχ
  have hVinv : ∀ h : ↥H, V.map (ρ (h : G)) ≤ V := by
    intro h
    rw [hV, Submodule.map_iSup]
    refine iSup_le (fun χ => ?_)
    rw [Submodule.map_iSup]
    refine iSup_le (fun hχ => ?_)
    rw [map_weightSpace]
    obtain ⟨h', hh'⟩ := hχ
    refine hmemO (conjChar K' (h : G) χ) ⟨h * h', ?_⟩
    rw [Subgroup.coe_mul, conjChar_mul, hh']
  let Vsub : Subrepresentation (ρ.comp H.subtype) :=
    { toSubmodule := V
      apply_mem_toSubmodule := fun h v hv => hVinv h (Submodule.mem_map_of_mem hv) }
  have hχ₁O : χ₁ ∈ O := ⟨1, by rw [OneMemClass.coe_one, conjChar_one]⟩
  have hVne : V ≠ ⊥ := fun hbot => h₁ (le_bot_iff.mp (hbot ▸ hmemO χ₁ hχ₁O))
  have hVtop : V = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top Vsub with hb | ht
    · exact absurd (congrArg Subrepresentation.toSubmodule hb) hVne
    · exact congrArg Subrepresentation.toSubmodule ht
  by_contra hχ₂
  push Not at hχ₂
  have hle : weightSpace ρ K' χ₂ ≤ ⨆ j, ⨆ _ : j ≠ χ₂, weightSpace ρ K' j := by
    calc weightSpace ρ K' χ₂ ≤ V := le_top.trans_eq hVtop.symm
      _ = ⨆ χ ∈ O, weightSpace ρ K' χ := hV
      _ ≤ ⨆ j, ⨆ _ : j ≠ χ₂, weightSpace ρ K' j := by
          refine iSup₂_mono' (fun χ hχ => ⟨χ, ?_, le_rfl⟩)
          obtain ⟨h, hh⟩ := hχ
          exact fun heq => hχ₂ h (heq ▸ hh)
  exact h₂ ((hindep χ₂).eq_bot_of_le hle)
theorem false_of_two_weights (ρ : Representation F G W) [FiniteDimensional F W] [Finite G]
    {K K' R : Subgroup G} [K'.Normal]
    (hcomm : ∀ a b : ↥K', (a : G) * (b : G) = (b : G) * (a : G))
    (hKirr : Representation.IsIrreducible (ρ.comp K.subtype))
    (hKRirr : Representation.IsIrreducible (ρ.comp (K' ⊔ R).subtype))
    (hcop : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R))
    {χ₁ χ₂ : ↥K' → F}
    (h₁ : weightSpace ρ K' χ₁ ≠ ⊥) (h₂ : weightSpace ρ K' χ₂ ≠ ⊥) (hne : χ₁ ≠ χ₂) :
    False := by
  classical
  have hindep := iSupIndep_weightSpace ρ hcomm
  have hconj_wt : ∀ (g : G) (χ : ↥K' → F),
      weightSpace ρ K' χ ≠ ⊥ → weightSpace ρ K' (conjChar K' g χ) ≠ ⊥ := by
    intro g χ hχ
    rw [← map_weightSpace ρ g χ]
    intro hbot
    refine hχ (eq_bot_iff.mpr fun v hv => ?_)
    have hmem : ρ g v ∈ (weightSpace ρ K' χ).map (ρ g) := Submodule.mem_map_of_mem hv
    rw [hbot, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    exact (ρ.apply_bijective g).injective (by rw [hmem, map_zero])
  have hK'triv : ∀ (k' : G), k' ∈ K' → ∀ χ : ↥K' → F, conjChar K' k' χ = χ := by
    intro k' hk' χ
    funext k''
    simp only [conjChar]
    congr 1
    apply Subtype.ext
    rw [OddOrder.RepresentationTheory.conjNormalMulAut_apply_coe, inv_inv]
    have hc := hcomm k'' ⟨k', hk'⟩
    rw [mul_assoc, hc, ← mul_assoc, inv_mul_cancel, one_mul]
  let actK : MulAction ↥K (↥K' → F) :=
    { smul := fun k χ => conjChar K' (k : G) χ
      one_smul := fun χ => by
        change conjChar K' ((1 : ↥K) : G) χ = χ; rw [OneMemClass.coe_one, conjChar_one]
      mul_smul := fun a b χ => by
        change conjChar K' ((a * b : ↥K) : G) χ = conjChar K' (a : G) (conjChar K' (b : G) χ)
        rw [Subgroup.coe_mul, conjChar_mul] }
  let actR : MulAction ↥R (↥K' → F) :=
    { smul := fun r χ => conjChar K' (r : G) χ
      one_smul := fun χ => by
        change conjChar K' ((1 : ↥R) : G) χ = χ; rw [OneMemClass.coe_one, conjChar_one]
      mul_smul := fun a b χ => by
        change conjChar K' ((a * b : ↥R) : G) χ = conjChar K' (a : G) (conjChar K' (b : G) χ)
        rw [Subgroup.coe_mul, conjChar_mul] }
  have hsmulK : ∀ (k : ↥K) (χ : ↥K' → F), k • χ = conjChar K' (k : G) χ := fun _ _ => rfl
  have hsmulR : ∀ (r : ↥R) (χ : ↥K' → F), r • χ = conjChar K' (r : G) χ := fun _ _ => rfl
  set Ω : Set (↥K' → F) := {χ | weightSpace ρ K' χ ≠ ⊥} with hΩ
  have horbK : MulAction.orbit ↥K χ₁ = Ω := by
    ext χ
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      change weightSpace ρ K' (k • χ₁) ≠ ⊥
      rw [hsmulK]; exact hconj_wt (k : G) χ₁ h₁
    · intro hχ
      obtain ⟨k, hk⟩ := exists_conjChar_eq_of_irreducible ρ hKirr hindep h₁ hχ
      exact ⟨k, by rw [hsmulK]; exact hk⟩
  have horbR : MulAction.orbit ↥R χ₁ = Ω := by
    ext χ
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨r, rfl⟩
      change weightSpace ρ K' (r • χ₁) ≠ ⊥
      rw [hsmulR]; exact hconj_wt (r : G) χ₁ h₁
    · intro hχ
      obtain ⟨h, hh⟩ := exists_conjChar_eq_of_irreducible ρ hKRirr hindep h₁ hχ
      have hmem : (h : G) ∈ (↑(K' ⊔ R) : Set G) := h.2
      rw [Subgroup.normal_mul] at hmem
      obtain ⟨k', hk', r, hr, hkr⟩ := hmem
      refine ⟨⟨r, hr⟩, ?_⟩
      rw [hsmulR]
      have hcr : conjChar K' (h : G) χ₁ = conjChar K' r χ₁ := by
        rw [← hkr, conjChar_mul, hK'triv k' hk']
      rw [← hcr]; exact hh
  have hcardK : Nat.card ↥(MulAction.orbit ↥K χ₁) ∣ Nat.card ↥K := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (G := ↥K) χ₁)]
    exact (MulAction.stabilizer ↥K χ₁).index_dvd_card
  have hcardR : Nat.card ↥(MulAction.orbit ↥R χ₁) ∣ Nat.card ↥R := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (G := ↥R) χ₁)]
    exact (MulAction.stabilizer ↥R χ₁).index_dvd_card
  rw [horbK] at hcardK
  rw [horbR] at hcardR
  have hΩ1 : Nat.card ↥Ω = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hcardK hcardR)
  have hΩfin : Finite ↥Ω := by
    rw [← horbK]; exact Set.finite_coe_iff.mpr (Set.finite_range _)
  have hnt : Nontrivial ↥Ω := ⟨⟨χ₁, h₁⟩, ⟨χ₂, h₂⟩, fun h => hne (Subtype.ext_iff.mp h)⟩
  rw [← Finite.one_lt_card_iff_nontrivial, hΩ1] at hnt
  exact lt_irrefl 1 hnt
end WeightSpace
section Step9Bridges
variable {F : Type*} [Field F] {G : Type*} [Group G]
variable {W : Type*} [AddCommGroup W] [Module F W]
open OddOrder.RepresentationTheory in
theorem exists_weightSpace_ge_of_finrank_one [FiniteDimensional F W] (σ : Representation F G W)
    {K' : Subgroup G}
    (M' : Submodule (MonoidAlgebra F ↥K') (resRep σ K').asModule)
    (hM'ne : M' ≠ ⊥) (hM'dim : Module.finrank F ↥M' = 1) :
    ∃ χ : ↥K' → F, M'.restrictScalars F ≤ weightSpace σ K' χ := by
  classical
  obtain ⟨m₀, hm₀M, hm₀0⟩ := (Submodule.ne_bot_iff M').mp hM'ne
  have hspan : M'.restrictScalars F = Submodule.span F {m₀} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm₀M)) ?_).symm
    rw [finrank_span_singleton hm₀0]
    exact hM'dim.symm
  have hσmem : ∀ k' : ↥K', σ (k' : G) m₀ ∈ M'.restrictScalars F := by
    intro k'
    have h := M'.smul_mem (MonoidAlgebra.single k' (1 : F)) hm₀M
    rwa [Representation.single_smul, one_smul, resRep_apply] at h
  choose χ hχ using fun k' => Submodule.mem_span_singleton.mp (hspan ▸ hσmem k')
  refine ⟨χ, ?_⟩
  rw [hspan]
  intro m hm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
  refine (mem_weightSpace (ρ := σ) (χ := χ) (v := (show W from c • m₀))).mpr fun k' => ?_
  exact ((σ (k' : G)).map_smul c (show W from m₀)).trans
    ((congrArg (fun z : W => c • z) (hχ k').symm).trans (smul_comm c (χ k') (show W from m₀)))
open OddOrder.RepresentationTheory in
theorem restrictScalars_le_invariants_of_finrank_one [FiniteDimensional F W]
    (σ : Representation F G W) {K : Subgroup G}
    (M : Submodule (MonoidAlgebra F ↥K) (resRep σ K).asModule)
    (hMdim : Module.finrank F ↥M = 1) :
    M.restrictScalars F ≤ Representation.invariants (σ.comp (⁅K, K⁆ : Subgroup G).subtype) := by
  set Mρ := (Subrepresentation.ofSubmodule' M).toRepresentation with hMρ
  have hdim1 : Module.finrank F ↥(Subrepresentation.ofSubmodule' M).toSubmodule = 1 := hMdim
  have htriv := trivial_on_commutator_of_finrank_eq_one Mρ hdim1 (⊤ : Subgroup ↥K)
  intro v hv
  refine (Representation.mem_invariants (σ.comp (⁅K, K⁆ : Subgroup G).subtype)
    (show W from v)).mpr fun k' => ?_
  have hk'mem : (k' : G) ∈ (⁅(⊤ : Subgroup ↥K), ⊤⁆ : Subgroup ↥K).map K.subtype := by
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact k'.2
  obtain ⟨g, hg, hgk⟩ := hk'mem
  have hg1 : Mρ g = 1 := htriv g hg
  have hvmem : v ∈ (Subrepresentation.ofSubmodule' M).toSubmodule := hv
  have h2 : Mρ g ⟨v, hvmem⟩ = ⟨v, hvmem⟩ := by rw [hg1]; rfl
  have h3 := congrArg (Subtype.val) h2
  change σ (k' : G) v = v
  rw [← hgk]
  simpa [hMρ, Subrepresentation.toRepresentation] using h3
open OddOrder.RepresentationTheory in
theorem invariants_ne_bot_of_not_irreducible_sup [Finite G] [FiniteDimensional F W] [Nontrivial W]
    (σ : Representation F G W) {K R N : Subgroup G} [N.Normal]
    (hFrob : IsFrobeniusGroup G K R) (hNK : N ≤ K) (hNinv : R ≤ Subgroup.normalizer N)
    (hNne : N ≠ ⊥) (hchar : (Nat.card G : F) ≠ 0) (hcharNR : (Nat.card ↥(N ⊔ R) : F) ≠ 0)
    (hCV1 : Module.finrank F (Representation.invariants (σ.comp R.subtype)) = 1)
    (hNRnotirr : ¬ Representation.IsIrreducible (σ.comp (N ⊔ R).subtype)) :
    Representation.invariants (σ.comp N.subtype) ≠ ⊥ := by
  have : NeZero (Nat.card ↥(N ⊔ R) : F) := ⟨hcharNR⟩
  have : Nontrivial (resRep σ (N ⊔ R)).asModule := inferInstanceAs (Nontrivial W)
  have hss : IsSemisimpleModule (MonoidAlgebra F ↥(N ⊔ R)) (resRep σ (N ⊔ R)).asModule := by
    rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]; infer_instance
  obtain ⟨A, hAsimple⟩ :=
    IsSemisimpleModule.exists_simple_submodule (MonoidAlgebra F ↥(N ⊔ R))
      (resRep σ (N ⊔ R)).asModule
  have := hAsimple
  have hAne : A ≠ ⊥ := IsSimpleModule.isAtom.1
  have hAtop : A ≠ ⊤ := by
    rintro rfl
    refine hNRnotirr ((Representation.irreducible_iff_isSimpleModule_asModule _).mpr ?_)
    exact IsSimpleModule.congr Submodule.topEquiv.symm
  obtain ⟨B, hAB⟩ := exists_isCompl A
  have hBne : B ≠ ⊥ := by
    rintro rfl
    exact hAtop (by simpa using codisjoint_iff.mp hAB.codisjoint)
  have hinv : ∀ (D : Submodule (MonoidAlgebra F ↥(N ⊔ R)) (resRep σ (N ⊔ R)).asModule),
      ∀ g ∈ N ⊔ R, ∀ a ∈ D.restrictScalars F, σ g a ∈ D.restrictScalars F := by
    intro D g hg a ha
    have h := D.smul_mem (MonoidAlgebra.single (⟨g, hg⟩ : ↥(N ⊔ R)) (1 : F)) ha
    rwa [Representation.single_smul, one_smul, resRep_apply] at h
  have hdisj : Disjoint (A.restrictScalars F) (B.restrictScalars F) :=
    Submodule.disjoint_def.mpr fun v hvA hvB =>
      (Submodule.disjoint_def.mp hAB.disjoint) v hvA hvB
  have hmemInv : ∀ (D : Submodule (MonoidAlgebra F ↥(N ⊔ R)) (resRep σ (N ⊔ R)).asModule),
      D ≠ ⊥ → (∀ n : ↥N, ∀ a ∈ D.restrictScalars F, σ (n : G) a = a) →
      Representation.invariants (σ.comp N.subtype) ≠ ⊥ := by
    intro D hDne hDtriv hcontra
    obtain ⟨a₀, ha₀D, ha₀0⟩ := (Submodule.ne_bot_iff _).mp hDne
    have : a₀ ∈ Representation.invariants (σ.comp N.subtype) := by
      exact (Representation.mem_invariants (σ.comp N.subtype) (show W from a₀)).mpr
        fun n => hDtriv n a₀ ha₀D
    exact ha₀0 ((Submodule.mem_bot F).mp (hcontra.le this))
  rcases dichotomy_3_5 hFrob hNK hNinv hNne σ hchar hCV1 (hinv A) (hinv B) hdisj with hA | hB
  · exact hmemInv A hAne hA
  · exact hmemInv B hBne hB
open OddOrder.RepresentationTheory in
theorem finrank_eq_one_of_weight_fixed [Finite G] [FiniteDimensional F W] [Nontrivial W]
    [IsAlgClosed F] (σ : Representation F G W) {K' R : Subgroup G} [K'.Normal]
    (hcomm : ∀ a b : ↥K', (a : G) * (b : G) = (b : G) * (a : G))
    (x : G) (hxR : Subgroup.zpowers x = R)
    (hKRirr : Representation.IsIrreducible (σ.comp (K' ⊔ R).subtype))
    {χ : ↥K' → F} (hχne : weightSpace σ K' χ ≠ ⊥) (hχfix : conjChar K' x χ = χ) :
    Module.finrank F W = 1 := by
  have := hKRirr
  have hgen : Subgroup.closure ((K' : Set G) ∪ {x}) = K' ⊔ R := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure, hxR]
  have hsub : ∀ D : Submodule F W, (∀ g ∈ K' ⊔ R, ∀ d ∈ D, σ g d ∈ D) → D = ⊥ ∨ D = ⊤ := by
    intro D hD
    let Dρ : Subrepresentation (σ.comp (K' ⊔ R).subtype) :=
      { toSubmodule := D
        apply_mem_toSubmodule := fun g d hd => hD (g : G) g.2 d hd }
    rcases IsSimpleOrder.eq_bot_or_eq_top Dρ with h | h
    · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  have hK'fix : ∀ k' : ↥K', conjChar K' (k' : G) χ = χ := by
    intro k'
    funext k''
    simp only [conjChar]
    congr 1
    apply Subtype.ext
    rw [conjNormalMulAut_apply_coe, inv_inv]
    have hc := hcomm k'' k'
    rw [mul_assoc, hc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hSfix : ∀ g ∈ K' ⊔ R, conjChar K' g χ = χ := by
    have hle : (K' ⊔ R : Subgroup G) ≤
        { carrier := {g | conjChar K' g χ = χ}
          one_mem' := conjChar_one K' χ
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at *; rw [conjChar_mul, hb, ha]
          inv_mem' := fun {a} ha => by
            simp only [Set.mem_ofPred_eq] at *
            conv_lhs => rw [← ha]
            rw [← conjChar_mul, inv_mul_cancel, conjChar_one] } := by
      rw [← hgen, Subgroup.closure_le]
      rintro s (hsK' | hsx)
      · exact hK'fix ⟨s, hsK'⟩
      · rw [Set.mem_singleton_iff] at hsx; subst hsx; exact hχfix
    exact fun g hg => hle hg
  have hwtop : weightSpace σ K' χ = ⊤ := by
    refine (hsub _ ?_).resolve_left hχne
    intro g hg d hd
    have : σ g d ∈ (weightSpace σ K' χ).map (σ g) := Submodule.mem_map_of_mem hd
    rwa [map_weightSpace, hSfix g hg] at this
  have hK'scalar : ∀ (k' : ↥K') (w : W), σ (k' : G) w = χ k' • w := by
    intro k' w
    have hw : w ∈ weightSpace σ K' χ := by rw [hwtop]; exact Submodule.mem_top
    rw [mem_weightSpace] at hw
    exact hw k'
  have hcommx : ∀ g ∈ K' ⊔ R, σ g * σ x = σ x * σ g := by
    have hle : (K' ⊔ R : Subgroup G) ≤
        { carrier := {g | σ g * σ x = σ x * σ g}
          one_mem' := by simp only [Set.mem_ofPred_eq, map_one, one_mul, mul_one]
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq, map_mul] at *
            rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
          inv_mem' := fun {a} ha => by
            simp only [Set.mem_ofPred_eq] at *
            have hcomm : Commute (↑(σ.asGroupHom a)) (σ x) := by
              rw [σ.asGroupHom_apply]; exact ha
            have hinv := hcomm.units_inv_left
            have heq : (↑((σ.asGroupHom a)⁻¹) : Module.End F W) = σ a⁻¹ := by
              rw [← map_inv, σ.asGroupHom_apply]
            rwa [heq] at hinv } := by
      rw [← hgen, Subgroup.closure_le]
      rintro s (hsK' | hsx)
      · refine LinearMap.ext fun w => ?_
        simp only [Module.End.mul_apply, hK'scalar ⟨s, hsK'⟩, map_smul]
      · rw [Set.mem_singleton_iff] at hsx; subst hsx; rfl
    exact fun g hg => hle hg
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (σ x)
  have hEtop : Module.End.eigenspace (σ x) lam = ⊤ := by
    refine (hsub _ ?_).resolve_left hlam
    intro g hg d hd
    rw [Module.End.mem_eigenspace_iff] at hd ⊢
    have hcg := LinearMap.congr_fun (hcommx g hg) d
    simp only [Module.End.mul_apply] at hcg
    rw [← hcg, hd, map_smul]
  have hxscalar : ∀ w : W, σ x w = lam • w := by
    intro w
    have hw : w ∈ Module.End.eigenspace (σ x) lam := by rw [hEtop]; exact Submodule.mem_top
    rwa [Module.End.mem_eigenspace_iff] at hw
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hgv : ∀ g ∈ K' ⊔ R, σ g v ∈ Submodule.span F {v} := by
    have hle : (K' ⊔ R : Subgroup G) ≤
        { carrier := {g | σ g v ∈ Submodule.span F {v}}
          one_mem' := by
            simp only [Set.mem_ofPred_eq, map_one, Module.End.one_apply]
            exact Submodule.mem_span_singleton_self v
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at *
            rw [map_mul, Module.End.mul_apply]
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
            rw [← hc, map_smul]
            exact Submodule.smul_mem _ c ha
          inv_mem' := fun {a} ha => by
            simp only [Set.mem_ofPred_eq] at *
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha
            have hc0 : c ≠ 0 := by
              rintro rfl
              rw [zero_smul] at hc
              exact hv ((σ.apply_bijective a).injective (by rw [← hc, map_zero]))
            rw [Submodule.mem_span_singleton]
            refine ⟨c⁻¹, ?_⟩
            have hcav : c • σ a⁻¹ v = v := by
              rw [← map_smul, hc, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                Module.End.one_apply]
            rw [inv_smul_eq_iff₀ hc0]; exact hcav.symm } := by
      rw [← hgen, Subgroup.closure_le]
      rintro s (hsK' | hsx)
      · change σ s v ∈ Submodule.span F {v}
        rw [hK'scalar ⟨s, hsK'⟩]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      · rw [Set.mem_singleton_iff] at hsx; subst hsx
        change σ s v ∈ Submodule.span F {v}
        rw [hxscalar]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    exact fun g hg => hle hg
  have hspan : Submodule.span F {v} = ⊤ := by
    refine (hsub _ ?_).resolve_left (by rw [Submodule.span_singleton_eq_bot]; exact hv)
    intro g hg d hd
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hd
    rw [← ha, map_smul]
    exact Submodule.smul_mem _ a (hgv g hg)
  have hfr := finrank_span_singleton (K := F) hv
  rw [hspan, finrank_top] at hfr
  exact hfr
open OddOrder.RepresentationTheory in
theorem invariants_commutator_ne_bot_of_irreducible
    [IsAlgClosed F] [FiniteDimensional F W] [Nontrivial W] [Finite G]
    (σ : Representation F G W) [σ.IsIrreducible]
    {K R : Subgroup G} (hFrob : IsFrobeniusGroup G K R)
    (x : G) (hxR : Subgroup.zpowers x = R) (hRp : (Nat.card ↥R).Prime)
    (hgen : Subgroup.closure ((K : Set G) ∪ {x}) = ⊤)
    (hchar : (Nat.card G : F) ≠ 0) (hcharK : (Nat.card ↥K : F) ≠ 0)
    (hcharKR : (Nat.card ↥((⁅K, K⁆ : Subgroup G) ⊔ R) : F) ≠ 0)
    (hcop : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R))
    (hK'ne : (⁅K, K⁆ : Subgroup G) ≠ ⊥)
    (hcomm : ∀ a b : ↥(⁅K, K⁆ : Subgroup G), (a : G) * (b : G) = (b : G) * (a : G))
    (hCV1 : Module.finrank F (Representation.invariants (σ.comp R.subtype)) = 1) :
    Representation.invariants (σ.comp (⁅K, K⁆ : Subgroup G).subtype) ≠ ⊥ := by
  have hKnorm : K.Normal := hFrob.isNormal
  have hK'norm : (⁅K, K⁆ : Subgroup G).Normal := Subgroup.commutator_normal K K
  have hK'le : (⁅K, K⁆ : Subgroup G) ≤ K := Subgroup.commutator_le_right K K
  have hRnormK' : R ≤ Subgroup.normalizer (⁅K, K⁆ : Subgroup G) :=
    Subgroup.le_normalizer_of_normal
  have : NeZero (Nat.card ↥K : F) := ⟨hcharK⟩
  have hssK : IsSemisimpleModule (MonoidAlgebra F ↥K) (resRep σ K).asModule := by
    rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]; infer_instance
  have : Nontrivial (resRep σ K).asModule := ‹Nontrivial W›
  obtain ⟨M, hMs⟩ :=
    IsSemisimpleModule.exists_simple_submodule (MonoidAlgebra F ↥K) (resRep σ K).asModule
  have := hMs
  have hMne : M ≠ ⊥ := by
    rintro rfl
    have : Nontrivial ↥(⊥ : Submodule (MonoidAlgebra F ↥K) (resRep σ K).asModule) :=
      IsSimpleModule.nontrivial (MonoidAlgebra F ↥K) _
    exact false_of_nontrivial_of_subsingleton
      ↥(⊥ : Submodule (MonoidAlgebra F ↥K) (resRep σ K).asModule)
  by_cases hMiso : Nonempty (↥M ≃ₗ[MonoidAlgebra F ↥K]
      ↥(M.map (conjSemilinearEnd (H := K) σ x)))
  ·
    have hKirr : (resRep σ K).IsIrreducible :=
      resRep_isIrreducible_of_iso_generator σ hcharK M hMne x hgen hMiso
    by_cases hKRirr : Representation.IsIrreducible (σ.comp ((⁅K, K⁆ : Subgroup G) ⊔ R).subtype)
    ·
      have hcharK' : (Nat.card ↥(⁅K, K⁆ : Subgroup G) : F) ≠ 0 := by
        obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hK'le
        intro h0; exact hcharK (by rw [hm, Nat.cast_mul, h0, zero_mul])
      have : NeZero (Nat.card ↥(⁅K, K⁆ : Subgroup G) : F) := ⟨hcharK'⟩
      have hssK' : IsSemisimpleModule (MonoidAlgebra F ↥(⁅K, K⁆ : Subgroup G))
          (resRep σ (⁅K, K⁆ : Subgroup G)).asModule := by
        rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
        infer_instance
      have : Nontrivial (resRep σ (⁅K, K⁆ : Subgroup G)).asModule := ‹Nontrivial W›
      obtain ⟨M', hM's⟩ := IsSemisimpleModule.exists_simple_submodule
        (MonoidAlgebra F ↥(⁅K, K⁆ : Subgroup G)) (resRep σ (⁅K, K⁆ : Subgroup G)).asModule
      have := hM's
      have hM'ne : M' ≠ ⊥ := by
        rintro rfl
        have : Nontrivial ↥(⊥ : Submodule (MonoidAlgebra F ↥(⁅K, K⁆ : Subgroup G))
            (resRep σ (⁅K, K⁆ : Subgroup G)).asModule) :=
          IsSimpleModule.nontrivial (MonoidAlgebra F ↥(⁅K, K⁆ : Subgroup G)) _
        exact false_of_nontrivial_of_subsingleton
          ↥(⊥ : Submodule (MonoidAlgebra F ↥(⁅K, K⁆ : Subgroup G))
            (resRep σ (⁅K, K⁆ : Subgroup G)).asModule)
      have : IsMulCommutative ↥(⁅K, K⁆ : Subgroup G) :=
        ⟨⟨fun a b => Subtype.ext (hcomm a b)⟩⟩
      have hirr : (Subrepresentation.ofSubmodule' M').toRepresentation.IsIrreducible :=
        subRep_isIrreducible (resRep σ (⁅K, K⁆ : Subgroup G)) M'
      have : Module.Finite F ↥M' :=
        Module.Finite.of_injective ((M'.subtype).restrictScalars F) Subtype.val_injective
      have hM'dim : Module.finrank F ↥M' = 1 :=
        subRep_finrank_one (resRep σ (⁅K, K⁆ : Subgroup G)) M'
      obtain ⟨χ₁, hχ₁⟩ := exists_weightSpace_ge_of_finrank_one σ M' hM'ne hM'dim
      have hwt1 : weightSpace σ (⁅K, K⁆ : Subgroup G) χ₁ ≠ ⊥ := by
        intro hbot
        obtain ⟨m', hm'M, hm'0⟩ := (Submodule.ne_bot_iff M').mp hM'ne
        have hmem : m' ∈ weightSpace σ (⁅K, K⁆ : Subgroup G) χ₁ := hχ₁ hm'M
        exact hm'0 ((Submodule.mem_bot F).mp (hbot.le hmem))
      by_cases hfix : conjChar (⁅K, K⁆ : Subgroup G) x χ₁ = χ₁
      ·
        have hUdim := finrank_eq_one_of_weight_fixed σ hcomm x hxR hKRirr hwt1 hfix
        have htriv := trivial_on_commutator_of_finrank_eq_one σ hUdim K
        obtain ⟨w, hw⟩ := exists_ne (0 : W)
        rw [Submodule.ne_bot_iff]
        refine ⟨w, ?_, hw⟩
        rw [Representation.mem_invariants]
        intro k'
        change σ (k' : G) w = w
        rw [htriv (k' : G) k'.2]; rfl
      ·
        have hwt2 : weightSpace σ (⁅K, K⁆ : Subgroup G)
            (conjChar (⁅K, K⁆ : Subgroup G) x χ₁) ≠ ⊥ := by
          rw [← map_weightSpace σ x χ₁]
          intro hbot
          apply hwt1
          rw [eq_bot_iff]
          intro v hv
          have hmem : σ x v ∈ (weightSpace σ (⁅K, K⁆ : Subgroup G) χ₁).map (σ x) :=
            Submodule.mem_map_of_mem hv
          rw [hbot, Submodule.mem_bot] at hmem
          rw [Submodule.mem_bot]
          exact (σ.apply_bijective x).injective (by rw [hmem, map_zero])
        exact (false_of_two_weights σ hcomm hKirr hKRirr hcop hwt1 hwt2
          (fun h => hfix h.symm)).elim
    ·
      exact invariants_ne_bot_of_not_irreducible_sup σ hFrob hK'le hRnormK' hK'ne hchar
        hcharKR hCV1 hKRirr
  ·
    have hMdim : Module.finrank F ↥M = 1 :=
      finrank_eq_one_of_not_iso_generator σ hcharK M hxR hRp hgen hCV1 hMiso
    have hsub := restrictScalars_le_invariants_of_finrank_one σ M hMdim
    obtain ⟨m, hmM, hm0⟩ := (Submodule.ne_bot_iff M).mp hMne
    rw [Submodule.ne_bot_iff]
    exact ⟨m, hsub hmM, hm0⟩
end Step9Bridges
theorem finrank_invariants_subrep_eq_one {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) {K R : Subgroup G}
    (hFrob : IsFrobeniusGroup G K R) (hcharK : (Nat.card ↥K : F) ≠ 0)
    (hCV1 : Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1)
    (U : Subrepresentation ρ) (hKnt : ∃ k : ↥K, U.toRepresentation (k : G) ≠ 1) :
    Module.finrank F (Representation.invariants (U.toRepresentation.comp R.subtype)) = 1 := by
  obtain ⟨v, hv0, hvfix⟩ :=
    OddOrder.BG.Ch1.S03b.centralizer_ne_bot_of_nontrivial_kernel hFrob U.toRepresentation
      hcharK hKnt
  have hne : Representation.invariants (U.toRepresentation.comp R.subtype) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨v, (Representation.mem_invariants _ _).mpr hvfix, hv0⟩
  have hsubset : (Representation.invariants (U.toRepresentation.comp R.subtype)).map
      U.toSubmodule.subtype ≤ Representation.invariants (ρ.comp R.subtype) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Representation.mem_invariants] at hw
    rw [Representation.mem_invariants]
    intro r
    exact congrArg Subtype.val (hw r)
  have hle : Module.finrank F
      (Representation.invariants (U.toRepresentation.comp R.subtype)) ≤ 1 := by
    rw [← hCV1, (Submodule.equivMapOfInjective U.toSubmodule.subtype
      U.toSubmodule.injective_subtype _).finrank_eq]
    exact Submodule.finrank_mono hsubset
  have : Nontrivial (Representation.invariants (U.toRepresentation.comp R.subtype)) :=
    Submodule.nontrivial_iff_ne_bot.mpr hne
  have hpos : 0 < Module.finrank F
      (Representation.invariants (U.toRepresentation.comp R.subtype)) :=
    Module.finrank_pos
  omega
end OddOrder.BG.Ch1.S03e
end
section
namespace OddOrder.BG.Ch1.S03e
open OddOrder.Isaacs.Ch06 (IsFrobeniusGroup)
open scoped commutatorElement
private theorem thm35_aux : ∀ (n : ℕ)
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (K R : Subgroup G),
    IsFrobeniusGroup G K R → Group.IsSolvable ↥K →
    (∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p) →
    (Nat.card G : F) ≠ 0 →
    Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1 →
    Nat.card G = n →
    ∀ g ∈ ⁅K, K⁆, ρ g = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro F _ _ G _ _ V _ _ _ ρ K R hFrob hKsolv hRp hchar hCV1 hn
    have hKnorm : K.Normal := hFrob.isNormal
    have hKK_le : ⁅K, K⁆ ≤ K := Subgroup.commutator_le_right K K
    by_cases hfaithful : Function.Injective ρ
    ·
      obtain ⟨p, hp, hpcard⟩ := hRp
      have hRp' : (Nat.card ↥R).Prime := hpcard ▸ hp
      have : NeZero (Nat.card G : F) := ⟨hchar⟩
      have hkerbot : MonoidHom.ker ρ = ⊥ := (MonoidHom.ker_eq_bot_iff ρ).mpr hfaithful
      have hcharK : (Nat.card ↥K : F) ≠ 0 := by
        obtain ⟨m, hm⟩ := K.card_subgroup_dvd_card
        intro h0; exact hchar (by rw [hm, Nat.cast_mul, h0, zero_mul])
      have hcharKR : (Nat.card ↥((⁅K, K⁆ : Subgroup G) ⊔ R) : F) ≠ 0 := by
        obtain ⟨m, hm⟩ := ((⁅K, K⁆ : Subgroup G) ⊔ R).card_subgroup_dvd_card
        intro h0; exact hchar (by rw [hm, Nat.cast_mul, h0, zero_mul])
      have hRne : R ≠ ⊥ := by
        intro hR; rw [hR, Subgroup.card_bot] at hpcard; exact hp.ne_one hpcard.symm
      have : Nontrivial ↥R := (Subgroup.nontrivial_iff_ne_bot R).mpr hRne
      obtain ⟨xr, hxr1⟩ := exists_ne (1 : ↥R)
      have hx1 : (xr : G) ≠ 1 := fun h => hxr1 (Subtype.ext (by rw [h]; rfl))
      set x := (xr : G) with hxdef
      have hxR : Subgroup.zpowers x = R :=
        OddOrder.BG.Ch1.S03d.zpowers_eq_of_prime_card hRp' xr.2 hx1
      have hgen : Subgroup.closure ((K : Set G) ∪ {x}) = ⊤ := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure, hxR]
        exact hFrob.isComplement.sup_eq_top
      have hcop : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R) := hFrob.coprime_card_kernel_complement
      rcases eq_or_ne (⁅K, K⁆ : Subgroup G) ⊥ with hK'eq | hK'ne
      ·
        intro g hg; rw [hK'eq, Subgroup.mem_bot] at hg; rw [hg]; exact map_one ρ
      ·
        have hKne : K ≠ ⊥ := fun h => hK'ne (by rw [h, Subgroup.commutator_bot_left])
        have hK'norm : (⁅K, K⁆ : Subgroup G).Normal := Subgroup.commutator_normal K K
        have hRnormK' : R ≤ Subgroup.normalizer (⁅K, K⁆ : Subgroup G) :=
          Subgroup.le_normalizer_of_normal
        have hcomm : ∀ a b : ↥(⁅K, K⁆ : Subgroup G), (a : G) * (b : G) = (b : G) * (a : G) := by
          have : Nontrivial ↥K := (Subgroup.nontrivial_iff_ne_bot K).mpr hKne
          have hK'ltK : (⁅K, K⁆ : Subgroup G) < K := by
            have htop : (⊤ : Subgroup ↥K).map K.subtype = K := by
              rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
            have hmap : (⁅K, K⁆ : Subgroup G) = (commutator ↥K).map K.subtype := by
              rw [commutator_def, Subgroup.map_commutator, htop]
            rw [hmap]
            calc (commutator ↥K).map K.subtype
                < (⊤ : Subgroup ↥K).map K.subtype :=
                  (Subgroup.map_lt_map_iff_of_injective K.subtype_injective).mpr
                    (Group.IsSolvable.commutator_lt_top_of_nontrivial ↥K)
              _ = K := htop
          have hFrobK' := isFrobeniusGroup_subgroupOf_sup hFrob hKK_le hRnormK' hK'ne
          have hK'cardlt : Nat.card ↥(⁅K, K⁆ : Subgroup G) < Nat.card ↥K := by
            refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hKK_le))
              (fun heq => (ne_of_lt hK'ltK) (Subgroup.eq_of_le_of_card_ge hKK_le heq.ge))
          have hlt : Nat.card ↥((⁅K, K⁆ : Subgroup G) ⊔ R) < n := by
            have e1 := hFrobK'.isComplement.card_mul_card
            have e2 := hFrob.isComplement.card_mul_card
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left)).toEquiv,
              Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right)).toEquiv] at e1
            rw [← hn, ← e2, ← e1]
            exact mul_lt_mul_of_pos_right hK'cardlt Nat.card_pos
          have hK'solv0 : Group.IsSolvable ↥(⁅K, K⁆ : Subgroup G) := by
            have : Group.IsSolvable ↥((⁅K, K⁆ : Subgroup G).subgroupOf K) := inferInstance
            exact Group.isSolvable_of_surjective
              (f := (Subgroup.subgroupOfEquivOfLe hKK_le).toMonoidHom)
              (Subgroup.subgroupOfEquivOfLe hKK_le).surjective
          have hK'solv :
              Group.IsSolvable ↥((⁅K, K⁆ : Subgroup G).subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R)) := by
            have e : ↥(⁅K, K⁆ : Subgroup G) ≃*
                ↥((⁅K, K⁆ : Subgroup G).subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R)) :=
              (Subgroup.subgroupOfEquivOfLe (le_sup_left)).symm
            exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
          have hRpK' : ∃ q : ℕ, q.Prime ∧
              Nat.card ↥(R.subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R)) = q :=
            ⟨p, hp, (Nat.card_congr
              (Subgroup.subgroupOfEquivOfLe (le_sup_right)).toEquiv).trans hpcard⟩
          have hCV1K' : Module.finrank F (Representation.invariants
              ((ρ.comp ((⁅K, K⁆ : Subgroup G) ⊔ R).subtype).comp
                (R.subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R)).subtype)) = 1 := by
            have heqinv : Representation.invariants
                ((ρ.comp ((⁅K, K⁆ : Subgroup G) ⊔ R).subtype).comp
                  (R.subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R)).subtype)
                = Representation.invariants (ρ.comp R.subtype) := by
              ext v
              rw [Representation.mem_invariants, Representation.mem_invariants]
              constructor
              · intro hv r
                have hrHR : (r : G) ∈ (⁅K, K⁆ : Subgroup G) ⊔ R := (le_sup_right : R ≤ _) r.2
                have hmem : (⟨(r : G), hrHR⟩ : ↥((⁅K, K⁆ : Subgroup G) ⊔ R))
                    ∈ R.subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R) := by
                  rw [Subgroup.mem_subgroupOf]; exact r.2
                exact hv ⟨⟨(r : G), hrHR⟩, hmem⟩
              · intro hv r'
                have hr'R : ((r' : ↥((⁅K, K⁆ : Subgroup G) ⊔ R)) : G) ∈ R := by
                  have := r'.2; rwa [Subgroup.mem_subgroupOf] at this
                exact hv ⟨((r' : ↥((⁅K, K⁆ : Subgroup G) ⊔ R)) : G), hr'R⟩
            rw [heqinv]; exact hCV1
          have hIH := IH (Nat.card ↥((⁅K, K⁆ : Subgroup G) ⊔ R)) hlt
            (ρ.comp ((⁅K, K⁆ : Subgroup G) ⊔ R).subtype) ((⁅K, K⁆ : Subgroup G).subgroupOf _)
            (R.subgroupOf _) hFrobK' hK'solv hRpK' hcharKR hCV1K' rfl
          have hker : (⁅(⁅K, K⁆ : Subgroup G), (⁅K, K⁆ : Subgroup G)⁆ : Subgroup G) ≤
              MonoidHom.ker ρ := by
            intro g hg
            have hmap : (⁅(⁅K, K⁆ : Subgroup G), (⁅K, K⁆ : Subgroup G)⁆ : Subgroup G)
                = (⁅(⁅K, K⁆ : Subgroup G).subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R),
                    (⁅K, K⁆ : Subgroup G).subgroupOf ((⁅K, K⁆ : Subgroup G) ⊔ R)⁆).map
                  ((⁅K, K⁆ : Subgroup G) ⊔ R).subtype := by
              rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
                inf_eq_left.mpr (le_sup_left)]
            rw [hmap, Subgroup.mem_map] at hg
            obtain ⟨g', hg'mem, hg'eq⟩ := hg
            rw [MonoidHom.mem_ker, ← hg'eq]; exact hIH g' hg'mem
          have hK'cbot : (⁅(⁅K, K⁆ : Subgroup G), (⁅K, K⁆ : Subgroup G)⁆ : Subgroup G) = ⊥ :=
            le_bot_iff.mp (hkerbot ▸ hker)
          intro a b
          have hab : ⁅(a : G), (b : G)⁆ ∈
              (⁅(⁅K, K⁆ : Subgroup G), (⁅K, K⁆ : Subgroup G)⁆ : Subgroup G) :=
            Subgroup.commutator_mem_commutator a.2 b.2
          rw [hK'cbot, Subgroup.mem_bot] at hab
          exact commutatorElement_eq_one_iff_commute.mp hab
        intro g hg
        by_contra hg1
        obtain ⟨U, hUirr, hUg⟩ := OddOrder.BG.Ch1.S03d.exists_irreducible_subrep_apply_ne ρ hg1
        apply hUg
        have := hUirr
        have : Nontrivial ↥U.toSubmodule := by
          by_contra hcon
          rw [not_nontrivial_iff_subsingleton] at hcon
          exact hUg (Subsingleton.elim _ _)
        by_cases hKtrivU : ∀ k : ↥K, U.toRepresentation (k : G) = 1
        · exact hKtrivU ⟨g, hKK_le hg⟩
        · push Not at hKtrivU
          have hCU1 := finrank_invariants_subrep_eq_one ρ hFrob hcharK hCV1 U hKtrivU
          have hCUK' := invariants_commutator_ne_bot_of_irreducible U.toRepresentation hFrob x hxR
            hRp' hgen hchar hcharK hcharKR hcop hK'ne hcomm hCU1
          exact trivial_of_invariants_comp_ne_bot U.toRepresentation (⁅K, K⁆ : Subgroup G)
            hCUK' g hg
    ·
      set C := MonoidHom.ker ρ with hCdef
      have hCnorm : C.Normal := MonoidHom.normal_ker _
      by_cases hKC : K ≤ C
      ·
        intro g hg
        exact MonoidHom.mem_ker.mp (le_trans hKK_le hKC hg)
      ·
        have hCK : C ≤ K := normal_le_kernel_of_not_kernel_le hFrob hKC
        have hIsTriv : Representation.IsTrivial (ρ.comp C.subtype) := by
          refine ⟨fun c => ?_⟩
          change ρ (c : G) = LinearMap.id
          rw [MonoidHom.mem_ker.mp c.2]; rfl
        set ρbar := Representation.ofQuotient ρ C with hρbar
        have : (K.map (QuotientGroup.mk' C)).Normal :=
          hKnorm.map (QuotientGroup.mk' C) (QuotientGroup.mk'_surjective C)
        have hKbarsolv : Group.IsSolvable ↥(K.map (QuotientGroup.mk' C)) :=
          Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' C) K)
        have hCne : C ≠ ⊥ := fun h => hfaithful ((MonoidHom.ker_eq_bot_iff ρ).mp h)
        have hGcard : Nat.card G = Nat.card (G ⧸ C) * Nat.card ↥C :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup C
        have hGCdvd : Nat.card (G ⧸ C) ∣ Nat.card G := ⟨_, hGcard⟩
        have hCgt : 1 < Nat.card ↥C :=
          Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot C).mpr hCne)
        have hlt : Nat.card (G ⧸ C) < n := by
          rw [← hn, hGcard]; exact (Nat.lt_mul_iff_one_lt_right Nat.card_pos).mpr hCgt
        have hcharQ : (Nat.card (G ⧸ C) : F) ≠ 0 := by
          obtain ⟨m, hm⟩ := hGCdvd; intro h0; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
        have hFrobQ : IsFrobeniusGroup (G ⧸ C) (K.map (QuotientGroup.mk' C))
            (R.map (QuotientGroup.mk' C)) :=
          OddOrder.BG.Ch1.S03c.frobenius_quotient_of_normal_lt_kernel hFrob hCK hKC hKsolv
        have hCR : C ⊓ R = ⊥ := by
          rw [eq_bot_iff]
          exact le_trans (inf_le_inf_right R hCK) (le_of_eq hFrob.isComplement.disjoint.eq_bot)
        obtain ⟨p, hp, hpcard⟩ := hRp
        have hRp' : (Nat.card ↥R).Prime := hpcard ▸ hp
        have hRQcard : Nat.card ↥(R.map (QuotientGroup.mk' C)) = Nat.card ↥R := by
          rcases (Nat.dvd_prime hRp').mp (Subgroup.card_map_dvd R (QuotientGroup.mk' C)) with h1 | h
          · exfalso
            have hbot : R.map (QuotientGroup.mk' C) = ⊥ := Subgroup.card_eq_one.mp h1
            rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
            have hRbot : R = ⊥ := by
              rw [eq_bot_iff]; intro x hx
              have : x ∈ C ⊓ R := ⟨hbot hx, hx⟩
              rwa [hCR, Subgroup.mem_bot] at this
            exact hp.ne_one (hpcard ▸ Subgroup.card_eq_one.mpr hRbot)
          · exact h
        have hRpQ : ∃ q : ℕ, q.Prime ∧ Nat.card ↥(R.map (QuotientGroup.mk' C)) = q :=
          ⟨p, hp, hRQcard.trans hpcard⟩
        have heqinv : Representation.invariants (ρbar.comp (R.map (QuotientGroup.mk' C)).subtype)
            = Representation.invariants (ρ.comp R.subtype) := by
          ext v
          rw [Representation.mem_invariants, Representation.mem_invariants]
          constructor
          · intro hv r
            have hkey : ρbar ((r : G) : G ⧸ C) v = v :=
              hv ⟨QuotientGroup.mk' C (r : G), Subgroup.mem_map_of_mem _ r.2⟩
            rwa [hρbar, Representation.ofQuotient_coe_apply] at hkey
          · intro hv rbar
            obtain ⟨r', hr', hr'eq⟩ := rbar.2
            change ρbar (rbar : G ⧸ C) v = v
            rw [← hr'eq, hρbar, QuotientGroup.mk'_apply, Representation.ofQuotient_coe_apply]
            exact hv ⟨r', hr'⟩
        have hCV1Q : Module.finrank F
            (Representation.invariants (ρbar.comp (R.map (QuotientGroup.mk' C)).subtype)) = 1 := by
          rw [heqinv]; exact hCV1
        have hIHconcl := IH (Nat.card (G ⧸ C)) hlt ρbar (K.map (QuotientGroup.mk' C))
          (R.map (QuotientGroup.mk' C)) hFrobQ hKbarsolv hRpQ hcharQ hCV1Q rfl
        intro g hg
        have hgbar : (QuotientGroup.mk' C) g ∈
            ⁅K.map (QuotientGroup.mk' C), K.map (QuotientGroup.mk' C)⁆ := by
          rw [← Subgroup.map_commutator]; exact Subgroup.mem_map_of_mem _ hg
        have h1 := hIHconcl _ hgbar
        apply LinearMap.ext
        intro v
        have h2 : ρbar ((g : G) : G ⧸ C) v = (1 : Module.End F V) v :=
          congrFun (congrArg DFunLike.coe h1) v
        rwa [hρbar, Representation.ofQuotient_coe_apply] at h2
theorem thm35_algClosed
    {F : Type*} [Field F] [IsAlgClosed F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (K R : Subgroup G)
    (hFrob : IsFrobeniusGroup G K R) (hKsolv : Group.IsSolvable ↥K)
    (hRp : ∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p)
    (hchar : (Nat.card G : F) ≠ 0)
    (hCV1 : Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1) :
    ∀ g ∈ ⁅K, K⁆, ρ g = 1 :=
  thm35_aux (Nat.card G) ρ K R hFrob hKsolv hRp hchar hCV1 rfl
open OddOrder.RepresentationTheory in
theorem thm35
    {F : Type*} [Field F]
    {G : Type*} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (K R : Subgroup G)
    (hFrob : IsFrobeniusGroup G K R) (hKsolv : Group.IsSolvable ↥K)
    (hRp : ∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p)
    (hchar : (Nat.card G : F) ≠ 0)
    (hCV1 : Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1) :
    ∀ g ∈ ⁅K, K⁆, ρ g = 1 := by
  have hchar' : (Nat.card G : AlgebraicClosure F) ≠ 0 := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    rwa [Ne, map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective]
  have hCV1' : Module.finrank (AlgebraicClosure F) (Representation.invariants
      ((baseChangeRepresentation (AlgebraicClosure F) ρ).comp R.subtype)) = 1 := by
    rw [← baseChangeRepresentation_comp, finrank_invariants_baseChangeRepresentation]
    exact hCV1
  intro g hg
  have hbar : baseChangeRepresentation (AlgebraicClosure F) ρ g = 1 :=
    thm35_algClosed (baseChangeRepresentation (AlgebraicClosure F) ρ) K R hFrob hKsolv hRp
      hchar' hCV1' g hg
  apply LinearMap.ext
  intro v
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := AlgebraicClosure F) V
  have hmap := congrArg
    (fun f : TensorProduct F (AlgebraicClosure F) V →ₗ[AlgebraicClosure F]
      TensorProduct F (AlgebraicClosure F) V => f (1 ⊗ₜ[F] v)) hbar
  simpa using hmap
end OddOrder.BG.Ch1.S03e
end

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 :=
  fun F G V _ _ _ _ _ _ ρ K R hs hK hc hb hp hf hch hd => by
    refine OddOrder.BG.Ch1.S03e.thm35 ρ K R ⟨hK, hc, hb, ?_, ?_⟩ hs ⟨_, hp, rfl⟩ hch hd
    · intro h
      rw [h, Subgroup.card_bot] at hp
      exact Nat.not_prime_one hp
    · intro a ha ha1 n hn hn1 h
      exact hn1 (hf a ha ha1 n hn (mul_inv_eq_iff_eq_mul.mp h))
