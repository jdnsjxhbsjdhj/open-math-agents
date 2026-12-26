import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
Theorem 3.6 of Bender and Glauberman, by the study of a minimal counterexample.

The proof is a port of the needed part of the Lean library odd-order by yawara (Apache License 2.0).

Credit: @bigdegenenergy
-/

section
open Subgroup
class OMAH : Prop where
 k1 : ∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] (ρ : Representation F G V), Odd (Nat.card G) → Module.finrank F V = 2 →
  Function.Injective ρ → (∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q) → ∀ a b : G, a * b = b * a
 k2 : ∀ (A G : Type) [Group A] [Finite A] [IsMulCommutative A] [Group G] [Finite G] (φ : A →* MulAut G),
  (Nat.card A).Coprime (Nat.card G) → ¬ IsCyclic A →
  closure {g | ∃ Y : Subgroup A, (∃ a : A, Y ⊔ zpowers a = ⊤) ∧ ∀ y ∈ Y, φ y g = g} = ⊤
 k3 : ∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] (ρ : Representation F G V) (K R : Subgroup G), Group.IsSolvable G →
  Odd (Nat.card G) → K.Normal → K.IsComplement' R → (Nat.card K).Coprime (Nat.card R) →
  (Nat.card R).Prime → (Nat.card G : F) ≠ 0 → (∀ v, (∀ r ∈ R, ρ r v = v) → v = 0) →
  ∀ g ∈ ⁅R, K⁆, ρ g = 1
 k4 : ∀ (F G V : Type) [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] (ρ : Representation F G V) (K R : Subgroup G), Group.IsSolvable K →
  K.Normal → K.IsComplement' R → K ≠ ⊥ → (Nat.card R).Prime →
  (∀ a ∈ R, a ≠ 1 → ∀ n ∈ K, a * n = n * a → n = 1) → (Nat.card G : F) ≠ 0 →
  Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1 → ∀ g ∈ ⁅K, K⁆, ρ g = 1
end
section OMAMain
variable [OMAH]
namespace Od
end Od
namespace Od.BG.Ch1
end Od.BG.Ch1
namespace Od.BG.Ch1.OperatorQuotientAction
end Od.BG.Ch1.OperatorQuotientAction
namespace Od.BG.Ch1.S01
end Od.BG.Ch1.S01
namespace Od.BG.Ch1.S02
end Od.BG.Ch1.S02
namespace Od.BG.Ch1.S03
end Od.BG.Ch1.S03
namespace Od.BG.Ch1.S03d
end Od.BG.Ch1.S03d
namespace Od.BG.Ch1.S03e
end Od.BG.Ch1.S03e
namespace Od.BG.Ch1.S03f
end Od.BG.Ch1.S03f
namespace Od.BG.Ch1.S04
end Od.BG.Ch1.S04
namespace Od.BG.Ch1_Preliminary
end Od.BG.Ch1_Preliminary
namespace Od.GroupTheory
end Od.GroupTheory
namespace Od.Is
end Od.Is
namespace Od.Is.Ch01
end Od.Is.Ch01
namespace Od.Is.Ch02
end Od.Is.Ch02
namespace Od.Is.Ch03
end Od.Is.Ch03
namespace Od.Is.Ch03.IsAInvariant
end Od.Is.Ch03.IsAInvariant
namespace Od.Is.Ch04
end Od.Is.Ch04
namespace Od.Is.Ch06
end Od.Is.Ch06
namespace Od.RepresentationTheory
end Od.RepresentationTheory
section
namespace Subgroup
variable {G : Type} [Group G]
open scoped Pointwise
theorem zi (H K : Subgroup G) :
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
  ·
   intro hrel
   apply Subtype.ext
   change QuotientGroup.mk h₁.val = QuotientGroup.mk h₂.val
   rw [QuotientGroup.eq]
   exact hrel
  ·
   intro hrel
   have : QuotientGroup.mk h₁.val = (QuotientGroup.mk h₂.val : G ⧸ K) :=
    congrArg Subtype.val hrel
   rwa [QuotientGroup.eq] at this
 have hquot_img_card : Nat.card (H ⧸ K.subgroupOf H) = Nat.card ↥img :=
  (Nat.card_congr (Quotient.congrRight hsetoid_rel)).trans
   (Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf_surj))
 have hzpf : Nat.card H = Nat.card (H ⧸ K.subgroupOf H) * Nat.card ↥(K.subgroupOf H) :=
  (K.subgroupOf H).card_eq_card_quotient_mul_card_subgroup
 have hKHinf : K.subgroupOf H = (H ⊓ K).subgroupOf H := by
  ext x
  simp only [mem_subgroupOf, mem_inf, and_iff_right x.property]
 have hker_card : Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
  rw [hKHinf]
  exact Nat.card_congr (subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).toEquiv
 rw [hquot_img_card, hker_card] at hzpf
 rw [mul_assoc, ← hzpf, Nat.mul_comm]
def fixedPointsOfMulAut {A G : Type} [Group A] [Group G] (φ : A →* MulAut G) :
  Subgroup G where
 carrier := {g | ∀ a : A, (φ a) g = g}
 one_mem' := fun a => map_one (φ a)
 mul_mem' := fun {x y} hx hy a => by rw [map_mul, hx, hy]
 inv_mem' := fun {x} hx a => by rw [map_inv, hx]
@[simp]
theorem zq {A G : Type} [Group A] [Group G]
  {φ : A →* MulAut G} {g : G} :
  g ∈ fixedPointsOfMulAut φ ↔ ∀ a : A, (φ a) g = g := Iff.rfl
theorem zec {G : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (K : Subgroup G) :
  Nat.card ((↥K) ⧸ (N.subgroupOf K)) = Nat.card (K.map (QuotientGroup.mk' N)) := by
 let f0 : ↥K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
 have hker : f0.ker = N.subgroupOf K := by
  ext ⟨x, hx⟩
  simp only [f0, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
   QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
 have hrange : f0.range = K.map (QuotientGroup.mk' N) := by
  ext y
  constructor
  ·
   rintro ⟨⟨x, hx⟩, hxy⟩
   exact ⟨x, hx, hxy⟩
  ·
   rintro ⟨x, hx, hxy⟩
   exact ⟨⟨x, hx⟩, hxy⟩
 have hEq : Nat.card ((↥K) ⧸ f0.ker) = Nat.card ↥(f0.range) :=
  Nat.card_congr (QuotientGroup.quotientKerEquivRange f0).toEquiv
 conv_lhs => rw [show N.subgroupOf K = f0.ker from hker.symm]
 conv_rhs => rw [show K.map (QuotientGroup.mk' N) = f0.range from hrange.symm]
 exact hEq
theorem zgw {G : Type} [Group G] [Finite G]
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
theorem zfg
  {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) :
  M ⊓ (E ⊔ A) = E ⊔ (M ⊓ A) := by
 apply le_antisymm
 ·
  intro x hx
  have hxM : x ∈ M := hx.1
  have hxEA : x ∈ E ⊔ A := hx.2
  obtain ⟨e, he, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hxEA
  have ha_in_M : a ∈ M := by
   have : e⁻¹ * (e * a) ∈ M := M.mul_mem (M.inv_mem (hEM he)) hxM
   simpa [mul_assoc] using this
  exact Subgroup.mul_mem_sup he ⟨ha_in_M, ha⟩
 ·
  refine sup_le ?_ ?_
  ·
   intro x hx
   exact ⟨hEM hx, Subgroup.mem_sup_left hx⟩
  ·
   intro x ⟨hxM, hxA⟩
   exact ⟨hxM, Subgroup.mem_sup_right hxA⟩
theorem zca
  {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) (hMle : M ≤ E ⊔ A) :
  M = E ⊔ (M ⊓ A) := by
 rw [← zfg hEM]
 exact (inf_eq_left.mpr hMle).symm
end Subgroup
end
section
open scoped IsMulCommutative
namespace Od.GroupTheory
def IsElementaryAbelian (p : ℕ) (G : Type) [Group G] : Prop :=
 (∀ x y : G, x * y = y * x) ∧ (∀ x : G, x ^ p = 1)
namespace IsElementaryAbelian
variable {p : ℕ} {G : Type} [Group G]
theorem comm (h : IsElementaryAbelian p G) (x y : G) : x * y = y * x := h.1 x y
theorem pow_eq_one (h : IsElementaryAbelian p G) (x : G) : x ^ p = 1 := h.2 x
theorem isPGroup (h : IsElementaryAbelian p G) : IsPGroup p G := fun x =>
 ⟨1, by simpa using h.pow_eq_one x⟩
theorem of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
  (h : IsElementaryAbelian p A) : IsElementaryAbelian p B := by
 refine ⟨fun x y => ?_, fun x => ?_⟩
 ·
  have := h.comm (e.symm x) (e.symm y)
  have h2 := congrArg e this
  simpa using h2
 ·
  have := h.pow_eq_one (e.symm x)
  have h2 := congrArg e this
  simpa using h2
end IsElementaryAbelian
end Od.GroupTheory
namespace Subgroup
variable {G : Type} [Group G]
def IsElementaryAbelian (H : Subgroup G) (p : ℕ) : Prop :=
 Od.GroupTheory.IsElementaryAbelian p ↥H
theorem IsElementaryAbelian.map {p : ℕ} {N : Type} [Group N] {H : Subgroup G}
  {f : G →* N} (hf : Function.Injective f) (hH : H.IsElementaryAbelian p) :
  (H.map f).IsElementaryAbelian p :=
 Od.GroupTheory.IsElementaryAbelian.of_mulEquiv
  (Subgroup.equivMapOfInjective H f hf) hH
end Subgroup
end
section
open scoped Pointwise
open scoped IsMulCommutative
namespace Subgroup
variable {G : Type} [Group G]
theorem IsComplement'.map_mk' {N K : Subgroup G} [Finite G] [N.Normal]
  (hK : IsComplement' N K) (h_cop : Nat.Coprime (Nat.card N) (Nat.card K))
  (L : Subgroup G) [L.Normal] :
  IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) := by
 apply isComplement'_of_disjoint_and_mul_eq_univ
 ·
  refine disjoint_of_coprime_natCard ?_
  refine h_cop.coprime_dvd_left ?_ |>.coprime_dvd_right ?_
  ·
   exact Subgroup.card_map_dvd _ _
  ·
   exact Subgroup.card_map_dvd _ _
 ·
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg_top : g ∈ (N ⊔ K : Subgroup G) := by rw [hK.sup_eq_top]; trivial
  rw [mem_sup_of_normal_left] at hg_top
  obtain ⟨n, hn, k, hk, hnk⟩ := hg_top
  refine ⟨QuotientGroup.mk n, ?_, QuotientGroup.mk k, ?_, ?_⟩
  ·
   exact mem_map.mpr ⟨n, hn, rfl⟩
  ·
   exact mem_map.mpr ⟨k, hk, rfl⟩
  ·
   change (QuotientGroup.mk n : G ⧸ L) * QuotientGroup.mk k = QuotientGroup.mk g
   rw [← QuotientGroup.mk_mul, hnk]
theorem IsComplement'.zhd {N K U : Subgroup G} [N.Normal]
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
namespace SchurZassenhausConj
private def IH (G : Type) [Group G] [Finite G] : Prop :=
 ∀ (G' : Type) [Group G'] [Finite G'],
  Nat.card G' < Nat.card G → ∀ {N' : Subgroup G'} [N'.Normal],
   Nat.Coprime (Nat.card N') N'.index →
   (Group.IsSolvable N' ∨ Group.IsSolvable (G' ⧸ N')) →
   ∀ {K K' : Subgroup G'}, IsComplement' N' K → IsComplement' N' K' →
   ∃ n : G', n ∈ N' ∧ K.map (MulAut.conj n).toMonoidHom = K'
variable {G : Type} [Group G]
private def subgroupOfInclToN (N U : Subgroup G) : ↥(N.subgroupOf U) →* ↥N where
 toFun x := ⟨x.val.val, x.property⟩
 map_one' := rfl
 map_mul' _ _ := rfl
private theorem zgq (N U : Subgroup G) :
  Function.Injective (subgroupOfInclToN N U) := by
 intro x y h
 have h1 : ((x : U) : G) = ((y : U) : G) := by
  have h2 := congrArg (fun z : ↥N => (z : G)) h
  exact h2
 exact Subtype.ext (Subtype.ext h1)
instance subgroupOf_isSolvable_of_isSolvable (N U : Subgroup G) [Group.IsSolvable N] :
  Group.IsSolvable (N.subgroupOf U) :=
 Group.isSolvable_of_isSolvable_injective (zgq N U)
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
private theorem zco {U K : Subgroup G} (hKU : K ≤ U) :
  (K.subgroupOf U).map U.subtype = K := by
 rw [subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype, inf_of_le_right hKU]
omit [Finite G] in
private theorem zht {U : Subgroup G} (n' : ↥U) :
  U.subtype.comp ((MulAut.conj n').toMonoidHom) =
   ((MulAut.conj (n'.val : G)).toMonoidHom).comp U.subtype := by
 ext ⟨x, hx⟩
 rfl
omit [Finite G] in
private theorem zdy {U : Subgroup G} (n' : ↥U) (K : Subgroup G)
  (hKU : K ≤ U) :
  ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
   K.map (MulAut.conj (n'.val : G)).toMonoidHom := by
 rw [Subgroup.map_map, zht, ← Subgroup.map_map, zco hKU]
private theorem zfn
  (h1 : Nat.Coprime (Nat.card N) N.index)
  (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
  (ih : IH G)
  {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
  {U : Subgroup G} (hKU : K ≤ U) (hK'U : K' ≤ U) (hU_lt : U ≠ ⊤) :
  ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
 have hcard_lt : Nat.card ↥U < Nat.card G := by
  have h_idx : 1 < U.index := Subgroup.one_lt_index_of_ne_top hU_lt
  calc
   Nat.card ↥U = Nat.card ↥U * 1 := (mul_one _).symm
   _ < Nat.card ↥U * U.index := (Nat.mul_lt_mul_left Nat.card_pos).mpr h_idx
   _ = Nat.card G := Subgroup.card_mul_index U
 have hzru : Nat.card (N.subgroupOf U) ∣ Nat.card N :=
  Subgroup.card_comap_dvd_of_injective N U.subtype U.subtype_injective
 have hzqb : (N.subgroupOf U).index ∣ N.index :=
  Subgroup.relIndex_dvd_index_of_normal N U
 have h_cop : Nat.Coprime (Nat.card (N.subgroupOf U)) (N.subgroupOf U).index :=
  (h1.coprime_dvd_left hzru).coprime_dvd_right hzqb
 have h_solv : Group.IsSolvable (N.subgroupOf U) ∨ Group.IsSolvable (↥U ⧸ N.subgroupOf U) := by
  rcases hSolv with h | h
  ·
   left; have := h; infer_instance
  ·
   right; have := h; infer_instance
 have hK_U : IsComplement' (N.subgroupOf U) (K.subgroupOf U) := hK.zhd hKU
 have hK'_U : IsComplement' (N.subgroupOf U) (K'.subgroupOf U) := hK'.zhd hK'U
 obtain ⟨n', hn'_mem, hconj⟩ := ih ↥U hcard_lt h_cop h_solv hK_U hK'_U
 refine ⟨n'.val, hn'_mem, ?_⟩
 have hpush : ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
        (K'.subgroupOf U).map U.subtype := by rw [hconj]
 rw [zdy n' K hKU, zco hK'U] at hpush
 exact hpush
omit [Finite G] in
private theorem zid {L : Subgroup G} [L.Normal] (g : G) :
  (QuotientGroup.mk' L).comp (MulAut.conj g).toMonoidHom =
   ((MulAut.conj (QuotientGroup.mk g : G ⧸ L)).toMonoidHom).comp (QuotientGroup.mk' L) := by
 ext x
 change (QuotientGroup.mk (g * x * g⁻¹) : G ⧸ L) =
    (QuotientGroup.mk g) * (QuotientGroup.mk x) * (QuotientGroup.mk g)⁻¹
 rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
private theorem zhn
  (h1 : Nat.Coprime (Nat.card N) N.index)
  (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
  (ih : IH G)
  {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
  {L : Subgroup G} [L.Normal] (hzjb : L ≠ ⊥) :
  ∃ g : G, g ∈ N ∧ (K.map (MulAut.conj g).toMonoidHom) ⊔ L = K' ⊔ L := by
 have hcard_lt := Subgroup.zgw hzjb
 have hzvs : Nat.Coprime (Nat.card N) (Nat.card K) := by
  rw [show Nat.card K = N.index from hK.symm.index_eq_card.symm]
  exact h1
 have hztt : Nat.Coprime (Nat.card N) (Nat.card K') := by
  rw [show Nat.card K' = N.index from hK'.symm.index_eq_card.symm]
  exact h1
 have hK_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) :=
  hK.map_mk' hzvs L
 have hK'_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K'.map (QuotientGroup.mk' L)) :=
  hK'.map_mk' hztt L
 have hzyf : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' L)))
         (N.map (QuotientGroup.mk' L)).index :=
  (h1.coprime_dvd_left (Subgroup.card_map_dvd _ _)).coprime_dvd_right
   (N.index_map_dvd (QuotientGroup.mk'_surjective L))
 have hzvt : Group.IsSolvable (N.map (QuotientGroup.mk' L)) ∨
          Group.IsSolvable ((G ⧸ L) ⧸ (N.map (QuotientGroup.mk' L))) := by
  rcases hSolv with h | h
  ·
   left
   have : Group.IsSolvable N := h
   let f : N →* ↥(N.map (QuotientGroup.mk' L)) :=
    ((QuotientGroup.mk' L).comp N.subtype).codRestrict _ (fun x =>
     Subgroup.mem_map.mpr ⟨x.val, x.property, rfl⟩)
   have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨n, hn, hny⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨n, hn⟩, by ext; exact hny⟩
   exact Group.isSolvable_of_surjective hf_surj
  ·
   right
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
 obtain ⟨x, hx_mem, hx_conj⟩ := ih (G ⧸ L) hcard_lt hzyf hzvt hK_q hK'_q
 obtain ⟨g, hg_N, hg_eq⟩ := Subgroup.mem_map.mp hx_mem
 refine ⟨g, hg_N, ?_⟩
 have key : (K.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' L) =
       K'.map (QuotientGroup.mk' L) := by
  rw [Subgroup.map_map, zid, ← Subgroup.map_map]
  rw [show (QuotientGroup.mk g : G ⧸ L) = x from hg_eq]
  exact hx_conj
 have heq := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' L)).mp key
 rwa [QuotientGroup.ker_mk'] at heq
omit [Finite G] in
private theorem zbs
  {N L : Subgroup G} [N.Normal] [L.Normal] (hL_le : L ≤ N) (hL_ne : L ≠ ⊥)
  (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L)
  (hzlb : Group.IsSolvable N) : IsMulCommutative L := by
 have hzbbs : Group.IsSolvable N := hzlb
 have hzyg : ⁅L, L⁆ ≤ L := Subgroup.commutator_le_self L
 have hzqc : (⁅L, L⁆ : Subgroup G).Normal := Subgroup.commutator_normal L L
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
  have h_eq : (⁅L, L⁆ : Subgroup G) = L := hL_min _ hzqc hzyg h
  have hzyh : Group.IsSolvable L := by
   have : Group.IsSolvable (L.subgroupOf N) := inferInstance
   let e := (subgroupOfEquivOfLe hL_le).symm
   exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hzrv : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = ⁅L, L⁆ := by
   rw [Subgroup.map_commutator, ← L.subtype.range_eq_map, Subgroup.range_subtype]
  have hzqd : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = L.subtype.range := by
   rw [hzrv, h_eq, Subgroup.range_subtype]
  have hzrw : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L) = ⊤ := by
   have := Subgroup.map_eq_range_iff.mp hzqd
   rw [show L.subtype.ker = ⊥ from L.ker_subtype] at this
   exact codisjoint_bot.mp this
  have hzvu : ∀ n, derivedSeries L n = ⊤ := by
   intro n
   induction n with
   | zero => rfl
   | succ n ih => rw [derivedSeries_succ]; rw [ih]; exact hzrw
  have : Nontrivial ↥L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
  obtain ⟨n, hn⟩ := hzyh.solvable
  rw [hzvu] at hn
  exact bot_lt_top.ne' hn
omit [Finite G] in
private theorem zff
  {L : Subgroup G} [Finite G] [L.Normal] [Group.IsSolvable L]
  (hL_ne : L ≠ ⊥)
  (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L) :
  ∃ p : ℕ, p.Prime ∧ IsPGroup p L := by
 have hzrg : IsMulCommutative L :=
  zbs (N := L) le_rfl hL_ne hL_min inferInstance
 have hzbaz : Nontrivial L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
 have hzqe : 1 < Nat.card L := Finite.one_lt_card
 obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hzqe.ne'
 refine ⟨p, hp_prime, ?_⟩
 have : Fact p.Prime := ⟨hp_prime⟩
 let T : Subgroup ↥L :=
  {
   carrier := {x | x ^ p = 1}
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
 have hzyi : T.Characteristic := by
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
 have hzlx : T ≠ ⊥ := by
  intro hbot
  have hx_T : x ∈ T := hx_pow
  rw [hbot, Subgroup.mem_bot] at hx_T
  exact hx_ne_one hx_T
 have hzrx : (T.map L.subtype).Normal := inferInstance
 have hTL_le : T.map L.subtype ≤ L := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2
 have hzry : T.map L.subtype ≠ ⊥ := by
  intro hbot
  have hT_eq : T = ⊥ := by
   have h : T.map L.subtype = (⊥ : Subgroup ↥L).map L.subtype := by
    rw [hbot, Subgroup.map_bot]
   exact Subgroup.map_injective L.subtype_injective h
  exact hzlx hT_eq
 have hTL_eq : T.map L.subtype = L := hL_min _ hzrx hTL_le hzry
 have hT_top : T = ⊤ := by
  have hztu : (⊤ : Subgroup ↥L).map L.subtype = L := by
   rw [← L.subtype.range_eq_map, Subgroup.range_subtype]
  have hh : T.map L.subtype = (⊤ : Subgroup ↥L).map L.subtype := by
   rw [hztu, hTL_eq]
  exact Subgroup.map_injective L.subtype_injective hh
 intro x
 refine ⟨1, ?_⟩
 have hxT : x ∈ T := by rw [hT_top]; trivial
 change x ^ p = 1 at hxT
 rw [pow_one]
 exact hxT
omit [Finite G] [N.Normal] in
private theorem zcx {K : Subgroup G} [N.Normal]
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
   ·
    rintro ⟨y, hyK, hxy⟩
    change (y * k⁻¹ : G) = x at hxy
    rw [← hxy]
    exact K.mul_mem hyK (K.inv_mem hkK)
   ·
    change ((x * k) * k⁻¹ : G) = x
    group
  have hzyj :
    (MulOpposite.op (k⁻¹ : G)) • (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
     = ⟨(K : Set G), hK.symm⟩ := Subtype.ext h_set
  exact congrArg Quotient.mk'' hzyj
 have hzqf : IsComplement' N (MulAction.stabilizer G αK) :=
  isComplement'_stabilizer_of_coprime hN
 have hzvv : Nat.card K = N.index := hK.symm.index_eq_card.symm
 have hzqg : Nat.card (MulAction.stabilizer G αK) = N.index :=
  hzqf.symm.index_eq_card.symm
 have h_eq : Nat.card (MulAction.stabilizer G αK) = Nat.card K := by
  rw [hzqg, ← hzvv]
 exact (Subgroup.eq_of_le_of_card_ge hK_le h_eq.le).symm
omit [Finite G] in
private theorem zhr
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
 rw [zcx hN hK' αK' hαK',
   zcx hN hK αK hαK] at hstab
 exact hstab.symm
theorem zew {N : Subgroup G} (hzjs : N.Normal) (hN : N ≠ ⊥) :
  ∃ L : Subgroup G, L.Normal ∧ L ≤ N ∧ L ≠ ⊥ ∧
   ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L := by
 let S : Set (Subgroup G) := {L | L.Normal ∧ L ≤ N ∧ L ≠ ⊥}
 have hS_fin : S.Finite := Set.toFinite S
 have hS_ne : S.Nonempty := ⟨N, hzjs, le_refl N, hN⟩
 obtain ⟨L, hL_min⟩ := hS_fin.exists_minimal hS_ne
 obtain ⟨⟨hzjt, hL_le, hL_ne⟩, hzrz⟩ := hL_min
 refine ⟨L, hzjt, hL_le, hL_ne, ?_⟩
 intro L' hzsa hL'_le hL'_ne
 have hzyk : L' ∈ S := ⟨hzsa, hL'_le.trans hL_le, hL'_ne⟩
 exact le_antisymm hL'_le (hzrz hzyk hL'_le)
private theorem step_caseA
  (h1 : Nat.Coprime (Nat.card N) N.index)
  (hzlb : Group.IsSolvable N)
  (ih : IH G)
  {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
  ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
 by_cases hN_bot : N = ⊥
 ·
  subst hN_bot
  have hK_top : K = ⊤ := by
   have := hK.sup_eq_top
   rwa [bot_sup_eq] at this
  have hznr : K' = ⊤ := by
   have := hK'.sup_eq_top
   rwa [bot_sup_eq] at this
  refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
  rw [hK_top, hznr]
  ext x
  simp
 have hzns : N.Normal := inferInstance
 obtain ⟨L, hzjt, hL_le, hzjb, hL_min⟩ :=
  zew hzns hN_bot
 have : L.Normal := hzjt
 have hzrg : IsMulCommutative L :=
  zbs hL_le hzjb hL_min hzlb
 obtain ⟨g_f, hg_f_N, hzle⟩ :=
  zhn h1 (Or.inl hzlb) ih hK hK' hzjb
 have hzlf : IsComplement' N (K.map (MulAut.conj g_f).toMonoidHom) := by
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
   ·
    subst h
    exact ⟨N.one_mem, 1, K.one_mem, by simp⟩
  ·
   rw [Set.eq_univ_iff_forall]
   intro x
   have hzje : g_f⁻¹ * x * g_f ∈ (N ⊔ K : Subgroup G) := by
    rw [hK.sup_eq_top]; trivial
   rw [mem_sup_of_normal_left] at hzje
   obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := hzje
   have hznd : N.Normal := inferInstance
   refine ⟨g_f * n' * g_f⁻¹, hznd.conj_mem n' hn'_N g_f,
       g_f * k' * g_f⁻¹, ?_, ?_⟩
   ·
    exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
   ·
    change g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = x
    have : g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = g_f * (n' * k') * g_f⁻¹ := by group
    rw [this, hnk']
    group
 by_cases hH_top : (K.map (MulAut.conj g_f).toMonoidHom) ⊔ L = ⊤
 ·
  have hzkd : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L = ⊥ := by
   apply le_bot_iff.mp
   have h_KgN : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N = ⊥ := by
    rw [inf_comm]; exact hzlf.disjoint.eq_bot
   calc
    (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L
     ≤ (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N := inf_le_inf_left _ hL_le
    _ = ⊥ := h_KgN
  have hzsb : IsComplement' (K.map (MulAut.conj g_f).toMonoidHom) L := by
   apply isComplement'_of_disjoint_and_mul_eq_univ
   ·
    rw [disjoint_iff]; exact hzkd
   ·
    rw [Set.eq_univ_iff_forall]
    intro x
    have hx_top : x ∈ (K.map (MulAut.conj g_f).toMonoidHom ⊔ L : Subgroup G) := by
     rw [hH_top]; trivial
    rw [mem_sup_of_normal_right] at hx_top
    obtain ⟨k, hk, l, hl, hkl⟩ := hx_top
    exact ⟨k, hk, l, hl, hkl⟩
  have hzov : Nat.card ↥L = Nat.card N := by
   have h1' : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥L = Nat.card G :=
    hzsb.card_mul_card
   have h2' : Nat.card ↥N * Nat.card (K.map (MulAut.conj g_f).toMonoidHom) = Nat.card G :=
    hzlf.card_mul_card
   have h_swap : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥N = Nat.card G := by
    rw [mul_comm]; exact h2'
   exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1'.trans h_swap.symm)
  have hzyl : L = N :=
   Subgroup.eq_of_le_of_card_ge hL_le hzov.ge
  subst hzyl
  exact zhr h1 hK hK'
 ·
  have hKgU : K.map (MulAut.conj g_f).toMonoidHom ≤
        K.map (MulAut.conj g_f).toMonoidHom ⊔ L := le_sup_left
  have hK'U : K' ≤ K.map (MulAut.conj g_f).toMonoidHom ⊔ L := by
   rw [hzle]; exact le_sup_left
  obtain ⟨n', hn'_N, h_conj⟩ :=
   zfn h1 (Or.inl hzlb) ih hzlf hK' hKgU hK'U hH_top
  refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
  rw [show (MulAut.conj (n' * g_f)).toMonoidHom =
     (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom from ?_,
    ← Subgroup.map_map]
  ·
   exact h_conj
  ·
   ext x
   change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
   group
omit [Finite G] in
theorem zex {N K : Subgroup G} [N.Normal]
  (hK : IsComplement' N K) (g : G) :
  IsComplement' N (K.map (MulAut.conj g).toMonoidHom) := by
 have hzjs : N.Normal := inferInstance
 apply isComplement'_of_disjoint_and_mul_eq_univ
 ·
  rw [disjoint_iff]
  ext x
  simp only [Subgroup.mem_inf, Subgroup.mem_bot, Subgroup.mem_map,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨hxN, k, hkK, hkx⟩ => ?_, fun h => ?_⟩
  ·
   have hk_eq : k = g⁻¹ * x * g := by rw [← hkx]; group
   have hkN : k ∈ N := by
    rw [hk_eq]
    have := hzjs.conj_mem x hxN g⁻¹
    simpa [mul_assoc] using this
   have hk_inter : k ∈ N ⊓ K := ⟨hkN, hkK⟩
   rw [hK.disjoint.eq_bot, Subgroup.mem_bot] at hk_inter
   rw [hk_inter, mul_one, mul_inv_cancel] at hkx
   exact hkx.symm
  ·
   subst h
   exact ⟨N.one_mem, 1, K.one_mem, by simp⟩
 ·
  rw [Set.eq_univ_iff_forall]
  intro x
  have hzje : g⁻¹ * x * g ∈ (N ⊔ K : Subgroup G) := by
   rw [hK.sup_eq_top]; trivial
  rw [mem_sup_of_normal_left] at hzje
  obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := hzje
  refine ⟨g * n' * g⁻¹, hzjs.conj_mem n' hn'_N g,
      g * k' * g⁻¹, ?_, ?_⟩
  ·
   exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
  ·
   change g * n' * g⁻¹ * (g * k' * g⁻¹) = x
   have hcalc : g * n' * g⁻¹ * (g * k' * g⁻¹) = g * (n' * k') * g⁻¹ := by group
   rw [hcalc, hnk']
   group
private theorem step_caseB
  (h1 : Nat.Coprime (Nat.card N) N.index)
  (hzlg : Group.IsSolvable (G ⧸ N))
  (ih : IH G)
  {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
  ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
 by_cases hN_top : N = ⊤
 ·
  subst hN_top
  have hK_bot : K = ⊥ := by
   have h_inf : ⊤ ⊓ K = ⊥ := hK.disjoint.eq_bot
   rwa [top_inf_eq] at h_inf
  have hzym : K' = ⊥ := by
   have h_inf : ⊤ ⊓ K' = ⊥ := hK'.disjoint.eq_bot
   rwa [top_inf_eq] at h_inf
  refine ⟨1, (⊤ : Subgroup G).one_mem, ?_⟩
  rw [hK_bot, hzym]
  ext x
  simp [Subgroup.mem_bot]
 by_cases hN_bot : N = ⊥
 ·
  subst hN_bot
  have hK_top : K = ⊤ := by
   have hsup := hK.sup_eq_top
   rwa [bot_sup_eq] at hsup
  have hznr : K' = ⊤ := by
   have hsup := hK'.sup_eq_top
   rwa [bot_sup_eq] at hsup
  refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
  rw [hK_top, hznr]
  ext x
  simp
 have hzbaw : Nontrivial (G ⧸ N) := by
  have h_idx : 1 < N.index := Subgroup.one_lt_index_of_ne_top hN_top
  have h_card : 1 < Nat.card (G ⧸ N) := h_idx
  exact Finite.one_lt_card_iff_nontrivial.mp h_card
 have hzpg : (⊤ : Subgroup (G ⧸ N)) ≠ ⊥ := by
  intro h_eq
  obtain ⟨a, b, hab⟩ := exists_pair_ne (G ⧸ N)
  have ha : a ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
  have hb : b ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
  rw [h_eq, Subgroup.mem_bot] at ha hb
  exact hab (ha.trans hb.symm)
 obtain ⟨M_bar, hzow, _, hzls, hzsc⟩ :=
  zew (N := (⊤ : Subgroup (G ⧸ N))) inferInstance hzpg
 have : M_bar.Normal := hzow
 let M : Subgroup G := M_bar.comap (QuotientGroup.mk' N)
 have hzbbf : M.Normal := M_bar.normal_comap (QuotientGroup.mk' N)
 have hzmi : N ≤ M := by
  intro n hn
  change (QuotientGroup.mk n : G ⧸ N) ∈ M_bar
  rw [(QuotientGroup.eq_one_iff n).mpr hn]
  exact M_bar.one_mem
 have hziv : M ≠ ⊥ := fun hbot => hN_bot (le_bot_iff.mp (hzmi.trans hbot.le))
 have : Group.IsSolvable M_bar := inferInstance
 obtain ⟨p, hp_prime, hp_pgroup⟩ :=
  zff (L := M_bar) hzls hzsc
 have : Fact p.Prime := ⟨hp_prime⟩
 obtain ⟨g_f, hg_f_N, hzle⟩ :=
  zhn h1 (Or.inr hzlg) ih hK hK' hziv
 set H := K.map (MulAut.conj g_f).toMonoidHom with hH_def
 have hzjx : IsComplement' N H := zex hK g_f
 by_cases hzrh : H ⊔ M = ⊤
 ·
  have hztv : M ≤ N ⊔ H := by
   rw [hzjx.sup_eq_top]; exact le_top
  have h_M_eq : M = N ⊔ (M ⊓ H) := by
   exact Subgroup.zca hzmi hztv
  have hzsd : (M ⊓ H : Subgroup G) ⊓ N = ⊥ := by
   have h_le : (M ⊓ H : Subgroup G) ⊓ N ≤ H ⊓ N := by
    intro x ⟨⟨_, hxH⟩, hxN⟩
    exact ⟨hxH, hxN⟩
   have hzvw : (H : Subgroup G) ⊓ N = ⊥ := by
    rw [inf_comm]; exact hzjx.disjoint.eq_bot
   exact le_bot_iff.mp (h_le.trans hzvw.le)
  have hzse : (M ⊓ H : Subgroup G) ⊔ N = M := by
   rw [sup_comm]; exact h_M_eq.symm
  have hztw : Nat.card (M ⊓ H : Subgroup G) * Nat.card N = Nat.card M := by
   have h_card := zi (M ⊓ H : Subgroup G) N
   rw [hzsd, Subgroup.card_bot, mul_one] at h_card
   have hzmp : (↑(M ⊓ H : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
    rw [← Subgroup.mul_normal, hzse]
   rw [hzmp] at h_card
   exact h_card.symm
  have hzmq : Nat.card N * Nat.card M_bar = Nat.card M := by
   have hzsf : M.index = M_bar.index :=
    M_bar.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
   have hzph : Nat.card ↥M * M.index = Nat.card G := M.card_mul_index
   have hzmr : Nat.card ↥M_bar * M_bar.index = N.index := by
    rw [show N.index = Nat.card (G ⧸ N) from rfl]
    exact M_bar.card_mul_index
   have hzpi : Nat.card ↥N * N.index = Nat.card G := N.card_mul_index
   have hzqh : 0 < M.index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
   apply Nat.eq_of_mul_eq_mul_right hzqh
   calc
    Nat.card N * Nat.card M_bar * M.index
     = Nat.card N * (Nat.card M_bar * M_bar.index) := by rw [hzsf]; ring
    _ = Nat.card N * N.index := by rw [hzmr]
    _ = Nat.card G := hzpi
    _ = Nat.card M * M.index := hzph.symm
  have hzly : Nat.card (M ⊓ H : Subgroup G) = Nat.card M_bar := by
   have hN_pos : 0 < Nat.card N := Nat.card_pos
   apply Nat.eq_of_mul_eq_mul_right hN_pos
   rw [hztw, mul_comm, hzmq]
  obtain ⟨k, hk_eq⟩ := hp_pgroup.exists_card_eq
  have hzkw : Nat.card ↥(M ⊓ H : Subgroup G) = p ^ k := by
   rw [hzly, hk_eq]
  have hk_pos : 1 ≤ k := by
   by_contra h
   push Not at h
   interval_cases k
   rw [pow_zero] at hk_eq
   have hzyn : Nontrivial M_bar :=
    (Subgroup.bot_or_nontrivial _).resolve_left hzls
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
   intro hzyo
   have hzoe : p ∣ Nat.gcd (Nat.card N) N.index := Nat.dvd_gcd hzyo hp_dvd_idx
   rw [h1] at hzoe
   exact hp_prime.one_lt.ne' (Nat.dvd_one.mp hzoe)
  have hzms : Nat.card ↥N ≠ 0 := Nat.card_pos.ne'
  have hzlh : Nat.card ↥M_bar ≠ 0 := Nat.card_pos.ne'
  have hzkl : (Nat.card ↥M).factorization p = k := by
   rw [← hzmq]
   rw [Nat.factorization_mul hzms hzlh]
   rw [Finsupp.add_apply]
   rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_N, zero_add]
   rw [hk_eq, hp_prime.factorization_pow, Finsupp.single_apply, if_pos rfl]
  have hzkv :
    Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = Nat.card ↥(M ⊓ H : Subgroup G) :=
   Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)).toEquiv
  have hzli :
    Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
   rw [hzkv, hzkw, hzkl]
  have : Fact p.Prime := ⟨hp_prime⟩
  let P_H : Sylow p ↥M := Sylow.ofCard ((M ⊓ H : Subgroup G).subgroupOf M) hzli
  have hzbbt : K' ⊔ M = ⊤ := by rw [← hzle]; exact hzrh
  have hzsg : M ≤ N ⊔ K' := by rw [hK'.sup_eq_top]; exact le_top
  have hztx : M = N ⊔ (M ⊓ K') :=
   Subgroup.zca hzmi hzsg
  have hzqi : (M ⊓ K' : Subgroup G) ⊓ N = ⊥ := by
   have h_le : (M ⊓ K' : Subgroup G) ⊓ N ≤ K' ⊓ N := by
    intro x ⟨⟨_, hxK'⟩, hxN⟩
    exact ⟨hxK', hxN⟩
   have hzty : (K' : Subgroup G) ⊓ N = ⊥ := by
    rw [inf_comm]; exact hK'.disjoint.eq_bot
   exact le_bot_iff.mp (h_le.trans hzty.le)
  have hzqj : (M ⊓ K' : Subgroup G) ⊔ N = M := by
   rw [sup_comm]; exact hztx.symm
  have hzsh : Nat.card (M ⊓ K' : Subgroup G) * Nat.card N = Nat.card M := by
   have h_card := zi (M ⊓ K' : Subgroup G) N
   rw [hzqi, Subgroup.card_bot, mul_one] at h_card
   have hzmp : (↑(M ⊓ K' : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
    rw [← Subgroup.mul_normal, hzqj]
   rw [hzmp] at h_card
   exact h_card.symm
  have hzlw : Nat.card (M ⊓ K' : Subgroup G) = Nat.card M_bar := by
   have hN_pos : 0 < Nat.card N := Nat.card_pos
   apply Nat.eq_of_mul_eq_mul_right hN_pos
   rw [hzsh, mul_comm, hzmq]
  have hzmt : Nat.card ↥(M ⊓ K' : Subgroup G) = p ^ k := by
   rw [hzlw, hk_eq]
  have hzkp :
    Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) =
     Nat.card ↥(M ⊓ K' : Subgroup G) :=
   Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe
     (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)).toEquiv
  have hzlc :
    Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
   rw [hzkp, hzmt, hzkl]
  let P_K' : Sylow p ↥M := Sylow.ofCard ((M ⊓ K' : Subgroup G).subgroupOf M) hzlc
  obtain ⟨m_M, hztz⟩ : ∃ m_M : ↥M, m_M • P_K' = P_H :=
   MulAction.exists_smul_eq ↥M P_K' P_H
  let m : G := m_M.val
  have hm_M : m ∈ M := m_M.2
  have hzqk :
    ((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom =
     (M ⊓ H : Subgroup G).subgroupOf M := by
   have h := congr_arg (Sylow.toSubgroup) hztz
   rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
   exact h
  have h_push : (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom = M ⊓ H := by
   have h_rhs : ((M ⊓ H : Subgroup G).subgroupOf M).map M.subtype = M ⊓ H :=
    zco (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)
   have hzvx :
     (((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom).map M.subtype =
      (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom :=
    zdy m_M (M ⊓ K' : Subgroup G)
     (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)
   rw [← h_rhs, ← hzqk, hzvx]
  set K'm : Subgroup G := K'.map (MulAut.conj m).toMonoidHom with hzvy
  have hzox : M ⊓ K'm = M ⊓ H := by
   rw [← h_push]
   ext x
   simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
   have : M.Normal := inferInstance
   constructor
   ·
    rintro ⟨hxM, y, hyK', rfl⟩
    refine ⟨y, ⟨?_, hyK'⟩, rfl⟩
    have : m⁻¹ * (m * y * m⁻¹) * m ∈ M :=
     M.mul_mem (M.mul_mem (M.inv_mem hm_M) hxM) hm_M
    simpa [mul_assoc] using this
   ·
    rintro ⟨y, ⟨hyM, hyK'⟩, rfl⟩
    refine ⟨?_, y, hyK', rfl⟩
    exact (inferInstance : M.Normal).conj_mem _ hyM _
  set L : Subgroup G := M ⊓ H with hL_def
  have hL_eq : L = M ⊓ K'm := hzox.symm
  have hzyp : L ≤ H := inf_le_right
  have hzbbg : L ≤ K'm := hL_eq ▸ inf_le_right
  have hzjb : L ≠ ⊥ := by
   intro hbot
   have h_card : Nat.card ↥L = 1 := by rw [hbot]; exact Subgroup.card_bot
   have : Nat.card ↥L = p ^ k := hzkw
   rw [h_card] at this
   have : p ^ k = 1 := this.symm
   have hk_pos' := Nat.one_le_iff_ne_zero.mp hk_pos
   have hp_gt_one : 1 < p := hp_prime.one_lt
   exact absurd this (Nat.ne_of_gt (Nat.one_lt_pow hk_pos' hp_gt_one))
  have hzvz : H ≤ normalizer (L : Set G) := by
   intro h hHmem
   rw [Subgroup.mem_normalizer_iff]
   intro x
   have : M.Normal := inferInstance
   constructor
   ·
    rintro ⟨hxM, hxH⟩
    refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
    exact H.mul_mem (H.mul_mem hHmem hxH) (H.inv_mem hHmem)
   ·
    rintro ⟨hcM, hcH⟩
    refine ⟨?_, ?_⟩
    ·
     have : h⁻¹ * (h * x * h⁻¹) * h ∈ M := by
      have hin := (inferInstance : M.Normal).conj_mem (h * x * h⁻¹) hcM h⁻¹
      simpa [mul_assoc] using hin
     simpa [mul_assoc] using this
    ·
     have : h⁻¹ * (h * x * h⁻¹) * h ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem hHmem) hcH) hHmem
     simpa [mul_assoc] using this
  have hzsi : K'm ≤ normalizer (L : Set G) := by
   intro k hKmem
   rw [Subgroup.mem_normalizer_iff]
   intro x
   have : M.Normal := inferInstance
   constructor
   ·
    intro hxL
    have hxL' : x ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hxL
    obtain ⟨hxM, hxK'm⟩ := hxL'
    have hznt : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
    rw [← hznt]
    refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
    exact K'm.mul_mem (K'm.mul_mem hKmem hxK'm) (K'm.inv_mem hKmem)
   ·
    intro hL
    have hL' : k * x * k⁻¹ ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hL
    obtain ⟨hcM, hcKm⟩ := hL'
    have hznt : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
    rw [← hznt]
    refine ⟨?_, ?_⟩
    ·
     have : k⁻¹ * (k * x * k⁻¹) * k ∈ M := by
      have hin := (inferInstance : M.Normal).conj_mem (k * x * k⁻¹) hcM k⁻¹
      simpa [mul_assoc] using hin
     simpa [mul_assoc] using this
    ·
     have : k⁻¹ * (k * x * k⁻¹) * k ∈ K'm :=
      K'm.mul_mem (K'm.mul_mem (K'm.inv_mem hKmem) hcKm) hKmem
     simpa [mul_assoc] using this
  have hzsj : IsComplement' N K'm := zex hK' m
  by_cases hzri : normalizer (L : Set G) = ⊤
  ·
   have hzjt : L.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hg_mem : g ∈ normalizer (L : Set G) := by rw [hzri]; trivial
    exact (Subgroup.mem_normalizer_iff.mp hg_mem n).mp hn
   obtain ⟨g', hg'_N, hzsk⟩ :=
    zhn h1 (Or.inr hzlg) ih hzjx hK' hzjb
   have hzwa : L ≤ H.map (MulAut.conj g').toMonoidHom := by
    intro x hxL
    rw [Subgroup.mem_map]
    refine ⟨g'⁻¹ * x * g', ?_, ?_⟩
    ·
     have h_in_L : g'⁻¹ * x * g' ∈ L := by
      have := hzjt.conj_mem x hxL g'⁻¹
      simpa [mul_assoc] using this
     exact hzyp h_in_L
    ·
     change g' * (g'⁻¹ * x * g') * g'⁻¹ = x; group
   have hzyq : (H.map (MulAut.conj g').toMonoidHom) ⊔ L =
     H.map (MulAut.conj g').toMonoidHom :=
    sup_eq_left.mpr hzwa
   have hzsl : H.map (MulAut.conj g').toMonoidHom = K' ⊔ L := by
    rw [← hzyq, hzsk]
   have hzua : K' ≤ H.map (MulAut.conj g').toMonoidHom := by
    rw [hzsl]; exact le_sup_left
   have hzub : IsComplement' N (H.map (MulAut.conj g').toMonoidHom) :=
    zex hzjx g'
   have hzne : Nat.card ↥K' = Nat.card ↥(H.map (MulAut.conj g').toMonoidHom) :=
    hK'.symm.index_eq_card.symm.trans hzub.symm.index_eq_card
   have hzuc : K' = H.map (MulAut.conj g').toMonoidHom :=
    Subgroup.eq_of_le_of_card_ge hzua hzne.symm.le
   refine ⟨g' * g_f, N.mul_mem hg'_N hg_f_N, ?_⟩
   have hcomp : (MulAut.conj (g' * g_f)).toMonoidHom =
      (MulAut.conj g').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
    ext x
    change g' * g_f * x * (g' * g_f)⁻¹ = g' * (g_f * x * g_f⁻¹) * g'⁻¹
    group
   rw [hcomp, ← Subgroup.map_map]
   exact hzuc.symm
  ·
   obtain ⟨n', hn'_N, h_conj⟩ :=
    zfn h1 (Or.inr hzlg) ih hzjx hzsj hzvz hzsi hzri
   have hzyr : K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom = K' := by
    have h1 : K.map (MulAut.conj g_f).toMonoidHom = H := rfl
    have h2 : H.map (MulAut.conj n').toMonoidHom = K'm := h_conj
    have h3 : K'm.map (MulAut.conj m⁻¹).toMonoidHom = K' := by
     rw [hzvy, Subgroup.map_map]
     have hzsm : (MulAut.conj m⁻¹).toMonoidHom.comp (MulAut.conj m).toMonoidHom =
       MonoidHom.id G := by
      ext x
      change m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x
      group
     rw [hzsm]
     ext; simp
    have hcomp : (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom =
       (MulAut.conj m⁻¹).toMonoidHom.comp
        ((MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom) := by
     ext x
     change m⁻¹ * n' * g_f * x * (m⁻¹ * n' * g_f)⁻¹ =
      m⁻¹ * (n' * (g_f * x * g_f⁻¹) * n'⁻¹) * m⁻¹⁻¹
     group
    rw [hcomp, ← Subgroup.map_map, ← Subgroup.map_map, h1, h2, h3]
   have hznf : (m⁻¹ * n' * g_f) ∈ (N ⊔ K : Subgroup G) := by
    rw [hK.sup_eq_top]; trivial
   rw [mem_sup_of_normal_left] at hznf
   obtain ⟨n_N, hn_N_N, k_K, hk_K_K, hg_decomp⟩ := hznf
   refine ⟨n_N, hn_N_N, ?_⟩
   have hcomp_NK : (MulAut.conj (n_N * k_K)).toMonoidHom =
      (MulAut.conj n_N).toMonoidHom.comp (MulAut.conj k_K).toMonoidHom := by
    ext x
    change n_N * k_K * x * (n_N * k_K)⁻¹ = n_N * (k_K * x * k_K⁻¹) * n_N⁻¹
    group
   have hzql : K.map (MulAut.conj k_K).toMonoidHom = K := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    ·
     rintro ⟨z, hzK, rfl⟩
     exact K.mul_mem (K.mul_mem hk_K_K hzK) (K.inv_mem hk_K_K)
    ·
     intro hyK
     refine ⟨k_K⁻¹ * y * k_K, ?_, ?_⟩
     ·
      exact K.mul_mem (K.mul_mem (K.inv_mem hk_K_K) hyK) hk_K_K
     ·
      group
   calc
    K.map (MulAut.conj n_N).toMonoidHom
     = (K.map (MulAut.conj k_K).toMonoidHom).map (MulAut.conj n_N).toMonoidHom := by
       rw [hzql]
    _ = K.map (MulAut.conj (n_N * k_K)).toMonoidHom := by
       rw [hcomp_NK, ← Subgroup.map_map]
    _ = K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom := by rw [hg_decomp]
    _ = K' := hzyr
 ·
  have hHU : H ≤ H ⊔ M := le_sup_left
  have hK'U : K' ≤ H ⊔ M := by rw [hzle]; exact le_sup_left
  obtain ⟨n', hn'_N, h_conj⟩ :=
   zfn h1 (Or.inr hzlg) ih hzjx hK' hHU hK'U hzrh
  refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
  have hcomp : (MulAut.conj (n' * g_f)).toMonoidHom =
     (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
   ext x
   change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
   group
  rw [hcomp, ← Subgroup.map_map]
  exact h_conj
private theorem main_aux {n : ℕ} :
  ∀ {G : Type} [Group G] [Finite G] (_hG : Nat.card G = n)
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
  ·
   exact step_caseA h1 hN ih_G hK hK'
  ·
   exact step_caseB h1 hGN ih_G hK hK'
end SchurZassenhausConj
theorem IsComplement'.zfl {G : Type} [Group G] [Finite G]
  {N : Subgroup G} [N.Normal]
  (hN : Nat.Coprime (Nat.card N) N.index)
  (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
  {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
  ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' :=
 SchurZassenhausConj.main_aux rfl hN hSolv hK hK'
end Subgroup
end
section
namespace Od.Is.Ch01
open scoped IsMulCommutative
section
open scoped Pointwise
variable {G : Type} [Group G]
def opCore (p : ℕ) (G : Type) [Group G] : Subgroup G :=
 ⨅ P : Sylow p G, (P : Subgroup G)
@[simp]
theorem mem_opCore {p : ℕ} {x : G} :
  x ∈ opCore p G ↔ ∀ P : Sylow p G, x ∈ (P : Subgroup G) := by
 simp [opCore, Subgroup.mem_iInf]
theorem opCore_le {p : ℕ} (P : Sylow p G) : opCore p G ≤ (P : Subgroup G) :=
 iInf_le _ P
theorem zs (p : ℕ) [Fact p.Prime] (G : Type) [Group G] :
  IsPGroup p (opCore p G) := by
 obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
 exact P.2.of_injective (Subgroup.inclusion (opCore_le P))
  (Subgroup.inclusion_injective _)
instance opCore.normal (p : ℕ) (G : Type) [Group G] : (opCore p G).Normal := by
 apply Subgroup.Normal.of_conjugate_fixed
 intro g
 ext x
 simp only [mem_opCore, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
 constructor
 ·
  intro h P
  have hQ : (MulAut.conj g)⁻¹ x ∈ (↑(g⁻¹ • P) : Subgroup G) := h (g⁻¹ • P)
  rw [Sylow.coe_subgroup_smul, ← map_inv,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hQ
  simp only [map_inv, inv_inv, MulAut.smul_def] at hQ
  rwa [MulAut.apply_inv_self] at hQ
 ·
  intro h P
  have hQ : x ∈ (↑(g • P) : Subgroup G) := h (g • P)
  rw [Sylow.coe_subgroup_smul,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hQ
  exact hQ
instance opCore.characteristic (p : ℕ) (G : Type) [Group G] :
  (opCore p G).Characteristic := by
 rw [Subgroup.characteristic_iff_le_comap]
 intro φ x hx
 rw [Subgroup.mem_comap, mem_opCore]
 rw [mem_opCore] at hx
 intro Q
 have hinj : Function.Injective (φ.toMonoidHom : G →* G) := φ.injective
 have hrange : (Q : Subgroup G) ≤ (φ.toMonoidHom : G →* G).range := by
  rw [MonoidHom.range_eq_top.mpr φ.surjective]; exact le_top
 have hxQ' := hx (Q.comapOfInjective (φ.toMonoidHom : G →* G) hinj hrange)
 rwa [Sylow.coe_comapOfInjective, Subgroup.mem_comap] at hxQ'
theorem zda {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
  [Finite (Sylow p G)]
  {N : Subgroup G} [N.Normal] (hN : IsPGroup p N) :
  N ≤ opCore p G := by
 rw [opCore, le_iInf_iff]
 intro P
 obtain ⟨Q, hNQ⟩ := hN.exists_le_sylow
 obtain ⟨g, hgQ⟩ := MulAction.exists_smul_eq G Q P
 calc
  (N : Subgroup G)
   = MulAut.conj g • N := (Subgroup.Normal.conj_smul_eq_self g N).symm
  _ ≤ MulAut.conj g • (Q : Subgroup G) :=
    Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hNQ
  _ = ↑(g • Q) := Sylow.coe_subgroup_smul.symm
  _ = ↑P := by rw [hgQ]
theorem zfb [Finite G] :
  Group.IsNilpotent G ↔
   ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (↑P : Subgroup G).Normal :=
 Group.isNilpotent_of_finite_tfae.out 0 3
theorem Sylow.zdn [Finite G] [Group.IsNilpotent G]
  {p : ℕ} [Fact p.Prime] (P : Sylow p G) : (↑P : Subgroup G).Normal :=
 zfb.mp ‹_› p P
def fitting (G : Type) [Group G] : Subgroup G :=
 ⨆ p : Nat.Primes, opCore (p : ℕ) G
theorem zdl (p : Nat.Primes) (G : Type) [Group G] :
  opCore (p : ℕ) G ≤ fitting G :=
 le_iSup (fun q : Nat.Primes => opCore (q : ℕ) G) p
instance fitting.characteristic (G : Type) [Group G] : (fitting G).Characteristic := by
 rw [Subgroup.characteristic_iff_map_eq]
 intro φ
 change (⨆ p : Nat.Primes, opCore (p : ℕ) G).map φ.toMonoidHom
  = ⨆ p : Nat.Primes, opCore (p : ℕ) G
 rw [Subgroup.map_iSup]
 exact iSup_congr fun _ =>
  Subgroup.characteristic_iff_map_eq.mp (opCore.characteristic _ _) φ
instance fitting.normal (G : Type) [Group G] : (fitting G).Normal := by
 refine ⟨fun n hn g => ?_⟩
 refine Subgroup.iSup_induction _ (C := fun x => g * x * g⁻¹ ∈ fitting G) hn
  ?mem ?one ?mul
 case mem =>
  intro p x hx
  exact (zdl p G) ((opCore.normal (p : ℕ) G).conj_mem x hx g)
 case one =>
  simp
 case mul =>
  intro x y hx hy
  have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
  rw [heq]
  exact (fitting G).mul_mem hx hy
theorem zel
  (N : Type) [Group N] [Finite N] [Group.IsNilpotent N] :
  ⨆ p : (Nat.card N).primeFactors,
    ((default : Sylow (p : ℕ) N) : Subgroup N) = ⊤ := by
 classical
 have hnormal : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p N), P.Normal := fun P =>
  Sylow.zdn P
 have _ := Fintype.ofFinite N
 set ps := (Nat.card N).primeFactors with hps
 let P : ∀ p, Sylow p N := default
 have hPfin : ∀ p, Fintype (P p) := fun p ↦ Fintype.ofFinite (P p)
 have hcomm : Pairwise fun p₁ p₂ : ps =>
   ∀ x y : N, x ∈ (P p₁ : Subgroup N) → y ∈ (P p₂ : Subgroup N) → Commute x y := by
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
  have hp₁' := Fact.mk (Nat.prime_of_mem_primeFactors hp₁)
  have hp₂' := Fact.mk (Nat.prime_of_mem_primeFactors hp₂)
  have hne' : p₁ ≠ p₂ := by simpa using hne
  apply Subgroup.commute_of_normal_of_disjoint _ _ (hnormal (P p₁)) (hnormal (P p₂))
  exact IsPGroup.disjoint_of_ne p₁ p₂ hne' _ _ (P p₁).isPGroup' (P p₂).isPGroup'
 set f := Subgroup.noncommPiCoprod (G := N) (H := fun p : ps => (P p : Subgroup N)) hcomm
  with hf
 have hinj : Function.Injective f := by
  apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
  apply Subgroup.independent_of_coprime_order hcomm
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
  have hp₁' := Fact.mk (Nat.prime_of_mem_primeFactors hp₁)
  have hp₂' := Fact.mk (Nat.prime_of_mem_primeFactors hp₂)
  have hne' : p₁ ≠ p₂ := by simpa using hne
  simp only [← Nat.card_eq_fintype_card]
  exact IsPGroup.coprime_card_of_ne p₁ p₂ hne' _ _ (P p₁).isPGroup' (P p₂).isPGroup'
 have hcard : Fintype.card (∀ p : ps, P p) = Fintype.card N := by
  simp only [← Nat.card_eq_fintype_card]
  calc
   Nat.card (∀ p : ps, P p)
    = ∏ p : ps, Nat.card (P p) := Nat.card_pi
   _ = ∏ p : ps, p.1 ^ (Nat.card N).factorization p.1 := by
     refine Finset.prod_congr rfl ?_
     rintro ⟨p, hp⟩ _
     exact @Sylow.card_eq_multiplicity _ _ _ p
      ⟨Nat.prime_of_mem_primeFactors hp⟩ (P p)
   _ = ∏ p ∈ ps, p ^ (Nat.card N).factorization p :=
     Finset.prod_finset_coe (fun p => p ^ (Nat.card N).factorization p) _
   _ = (Nat.card N).factorization.prod (· ^ ·) := rfl
   _ = Nat.card N := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
 have hbij : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
 have hrange : f.range = (⊤ : Subgroup N) :=
  MonoidHom.range_eq_top.mpr hbij.surjective
 have hrange' : f.range = ⨆ p : ps, (P p : Subgroup N) :=
  Subgroup.noncommPiCoprod_range
 rw [hrange'] at hrange
 exact hrange
theorem zbh [Finite G] {N : Subgroup G} [N.Normal]
  [Group.IsNilpotent N] : N ≤ fitting G := by
 have hsup : (⊤ : Subgroup N).map N.subtype = N := by
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
 rw [← hsup, ← zel N, Subgroup.map_iSup]
 refine iSup_le ?_
 rintro ⟨p, hp⟩
 have hp' : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
 have hPN : (default : Sylow p N).Normal := Sylow.zdn _
 have : ((default : Sylow p N) : Subgroup N).Characteristic :=
  Sylow.characteristic_of_normal _ hPN
 have : (((default : Sylow p N) : Subgroup N).map N.subtype).Normal :=
  inferInstance
 have hpGroup : IsPGroup p (((default : Sylow p N) : Subgroup N).map N.subtype) :=
  (default : Sylow p N).2.map N.subtype
 calc
  ((default : Sylow p N) : Subgroup N).map N.subtype
   ≤ opCore p G := zda hpGroup
  _ ≤ fitting G := zdl ⟨p, hp'.out⟩ G
theorem zei
  (M : Type) [Group M] [Finite M] [Nontrivial M] [Group.IsSolvable M] :
  fitting M ≠ ⊥ := by
 classical
 obtain ⟨N, hN⟩ := (Group.isSolvable_def M).mp inferInstance
 have hex : ∃ n, derivedSeries M n = ⊥ := ⟨N, hN⟩
 set n := Nat.find hex with hn_def
 have hn_bot : derivedSeries M n = ⊥ := Nat.find_spec hex
 have hn_pos : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  ·
   exfalso
   have : derivedSeries M 0 = ⊥ := h0 ▸ hn_bot
   rw [derivedSeries_zero] at this
   exact (bot_ne_top (α := Subgroup M)) this.symm
  ·
   exact hpos
 set m := n - 1 with hm_def
 have hm_succ : m + 1 = n := by omega
 set L := derivedSeries M m with hL_def
 have hzjb : L ≠ ⊥ := by
  rw [hL_def]
  exact Nat.find_min hex (by omega)
 have hzrj : ⁅L, L⁆ = ⊥ := by
  rw [hL_def, ← derivedSeries_succ, hm_succ, hn_bot]
 have hzrg : IsMulCommutative L := by
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hzrj
  refine ⟨⟨fun a b => ?_⟩⟩
  have ha_cent : (a : M) ∈ Subgroup.centralizer (L : Set M) := hzrj a.property
  rw [Subgroup.mem_centralizer_iff] at ha_cent
  apply Subtype.ext
  exact (ha_cent b.val b.property).symm
 have hzjt : L.Normal := by
  rw [hL_def]
  exact derivedSeries_normal M m
 have hzbcl : Group.IsNilpotent ↥L := inferInstance
 have hzlt : L ≤ fitting M := zbh
 intro hF_bot
 rw [hF_bot, le_bot_iff] at hzlt
 exact hzjb hzlt
theorem zes [Finite G]
  {p : ℕ} [Fact p.Prime] (hp : p ∉ (Nat.card G).primeFactors) :
  opCore p G = ⊥ := by
 obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
 have hcard : Nat.card (P : Subgroup G) = 1 := by
  rw [Sylow.card_eq_multiplicity P]
  have hfact : (Nat.card G).factorization p = 0 := by
   by_cases hdvd : p ∣ Nat.card G
   ·
    exfalso
    exact hp (Nat.mem_primeFactors.mpr
     ⟨(Fact.out : p.Prime), hdvd, Nat.card_pos.ne'⟩)
   ·
    exact Nat.factorization_eq_zero_of_not_dvd hdvd
  rw [hfact, pow_zero]
 have hPbot : (P : Subgroup G) = ⊥ := Subgroup.eq_bot_of_card_eq _ hcard
 exact le_bot_iff.mp (le_of_le_of_eq (opCore_le P) hPbot)
theorem zby [Finite G] :
  fitting G = ⨆ p : (Nat.card G).primeFactors, opCore (p : ℕ) G := by
 apply le_antisymm
 ·
  refine iSup_le (fun p => ?_)
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  by_cases hmem : (p : ℕ) ∈ (Nat.card G).primeFactors
  ·
   exact le_iSup (fun q : (Nat.card G).primeFactors => opCore (q : ℕ) G) ⟨p, hmem⟩
  ·
   rw [zes hmem]
   exact bot_le
 ·
  refine iSup_le (fun p => ?_)
  have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  exact zdl ⟨(p : ℕ), hp⟩ G
instance fitting.isNilpotent [Finite G] : Group.IsNilpotent (fitting G) := by
 classical
 have _ := Fintype.ofFinite G
 set ps := (Nat.card G).primeFactors with hps
 have hcomm : Pairwise fun p₁ p₂ : ps =>
   ∀ x y : G, x ∈ opCore (p₁ : ℕ) G → y ∈ opCore (p₂ : ℕ) G → Commute x y := by
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
  have hp₁' : Fact (p₁ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₁⟩
  have hp₂' : Fact (p₂ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₂⟩
  have hne' : p₁ ≠ p₂ := by simpa using hne
  apply Subgroup.commute_of_normal_of_disjoint _ _ (opCore.normal p₁ G)
   (opCore.normal p₂ G)
  exact IsPGroup.disjoint_of_ne p₁ p₂ hne' _ _
   (zs p₁ G) (zs p₂ G)
 set f := Subgroup.noncommPiCoprod (G := G)
  (H := fun p : ps => opCore (p : ℕ) G) hcomm with hf
 have hinj : Function.Injective f := by
  apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
  apply Subgroup.independent_of_coprime_order hcomm
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
  have hp₁' : Fact (p₁ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₁⟩
  have hp₂' : Fact (p₂ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₂⟩
  have hne' : p₁ ≠ p₂ := by simpa using hne
  simp only [← Nat.card_eq_fintype_card]
  exact IsPGroup.coprime_card_of_ne p₁ p₂ hne' _ _
   (zs p₁ G) (zs p₂ G)
 have hrange : f.range = fitting G := by
  rw [hf, Subgroup.noncommPiCoprod_range, ← zby]
 let e : (∀ p : ps, opCore (p : ℕ) G) ≃* fitting G :=
  (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
 have hnilp : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := by
  rintro ⟨p, hp⟩
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact (zs p G).isNilpotent
 have : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := hnilp
 have : Group.IsNilpotent (∀ p : ps, opCore (p : ℕ) G) := Group.isNilpotent_pi
 exact Group.nilpotent_of_mulEquiv e
end
end Od.Is.Ch01
end
section
open Od.Is.Ch01
namespace Od.Is.Ch02
section
variable {G : Type} [Group G]
def IsMinimalNormal (M : Subgroup G) : Prop :=
 M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M
theorem zcj [Finite G] (N : Subgroup G) [N.Normal]
  (hN : N ≠ ⊥) : ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N := by
 classical
 suffices h : ∀ (k : ℕ) (N : Subgroup G), N.Normal → Nat.card N ≤ k → N ≠ ⊥ →
   ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N by
  exact h (Nat.card N) N ‹N.Normal› le_rfl hN
 intro k
 induction k with
 | zero =>
  intro N _ hcard _
  exact absurd (Nat.le_zero.mp hcard) Nat.card_pos.ne'
 | succ k ih =>
  intro N hNn hcard hNne
  by_cases hmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N
  ·
   exact ⟨N, ⟨hNn, hNne, hmin⟩, le_rfl⟩
  ·
   push Not at hmin
   obtain ⟨K, hKnorm, hKleN, hzwb, hKne_N⟩ := hmin
   have hKlt : K < N := lt_of_le_of_ne hKleN hKne_N
   have hsub : (K : Set G) ⊂ (N : Set G) := SetLike.coe_ssubset_coe.mpr hKlt
   obtain ⟨x, hxN, hxK⟩ := Set.exists_of_ssubset hsub
   have hcard_K : Nat.card K < Nat.card N := by
    have hequiv : K ≃ {n : N // (n : G) ∈ K} :=
     {
      toFun := fun ⟨g, hg⟩ => ⟨⟨g, hKleN hg⟩, hg⟩
      invFun := fun ⟨⟨g, _⟩, hg⟩ => ⟨g, hg⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [Nat.card_congr hequiv]
    exact Finite.card_subtype_lt (p := fun n : N => (n : G) ∈ K)
     (x := ⟨x, hxN⟩) hxK
   have hcard_K_le : Nat.card K ≤ k := by omega
   obtain ⟨M, hMmin, hMleK⟩ := ih K hKnorm hcard_K_le hzwb
   exact ⟨M, hMmin, hMleK.trans hKleN⟩
end
end Od.Is.Ch02
end
section
open scoped commutatorElement Pointwise
namespace Od.Is.Ch04
variable {G : Type} [Group G]
def iterCommutator (E F : Subgroup G) : ℕ → Subgroup G
 | 0 => E
 | n + 1 => ⁅iterCommutator E F n, F⁆
@[simp]
theorem zgg (E F : Subgroup G) :
  iterCommutator E F 0 = E := rfl
@[simp]
theorem zeo (E F : Subgroup G) (n : ℕ) :
  iterCommutator E F (n + 1) = ⁅iterCommutator E F n, F⁆ := rfl
theorem zev (E F : Subgroup G) (n : ℕ) :
  iterCommutator E F n ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
 induction n with
 | zero =>
  simp only [zgg, Subgroup.lowerCentralSeries_zero]
  exact le_top
 | succ n ih =>
  rw [zeo, Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mono ih le_top
theorem zdj
  [Group.IsNilpotent G] (E F : Subgroup G) :
  ∃ n, iterCommutator E F n = ⊥ := by
 obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹_›
 refine ⟨n, le_antisymm ?_ bot_le⟩
 exact (zev E F n).trans (le_of_eq hn)
theorem zbr
  [Group.IsNilpotent G] {E F : Subgroup G} [E.Normal] (hE : E ≠ ⊥) :
  ⁅E, F⁆ < E := by
 refine lt_of_le_of_ne (Subgroup.commutator_le_left E F) ?_
 intro heq
 have hconst : ∀ n, iterCommutator E F n = E := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
   rw [zeo, ih]
   exact heq
 obtain ⟨n, hn⟩ := zdj E F
 rw [hconst n] at hn
 exact hE hn
theorem zeb
  {G : Type} [Group G]
  (E : Subgroup G) [Group.IsSolvable ↥E] [Nontrivial ↥E] :
  ⁅E, E⁆ < E := by
 rw [← E.range_subtype, MonoidHom.range_eq_map, ← Subgroup.map_commutator,
   Subgroup.map_subtype_lt_map_subtype]
 exact Group.IsSolvable.commutator_lt_top_of_nontrivial ↥E
end Od.Is.Ch04
end
section
namespace Od.Is.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {N H : Type} [Group N] [Group H] (φ : H →* MulAut N)
instance inl_range_normal : ((inl : N →* N ⋊[φ] H)).range.Normal := by
 rw [range_inl_eq_ker_rightHom]
 infer_instance
theorem zfq :
  ((inl : N →* N ⋊[φ] H).range).IsComplement' ((inr : H →* N ⋊[φ] H).range) := by
 rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
 refine ⟨?_, ?_⟩
 ·
  rintro ⟨⟨_, n₁, rfl⟩, ⟨_, h₁, rfl⟩⟩ ⟨⟨_, n₂, rfl⟩, ⟨_, h₂, rfl⟩⟩ heq
  have hL : (inl n₁ * inr h₁ : N ⋊[φ] H).left  = (inl n₂ * inr h₂ : N ⋊[φ] H).left  :=
   congrArg left heq
  have hR : (inl n₁ * inr h₁ : N ⋊[φ] H).right = (inl n₂ * inr h₂ : N ⋊[φ] H).right :=
   congrArg right heq
  simp only [mul_left, mul_right, left_inl, right_inl, left_inr, right_inr,
        map_one, mul_one, one_mul] at hL hR
  subst hL; subst hR; rfl
 ·
  intro g
  exact ⟨(⟨inl g.left, g.left, rfl⟩, ⟨inr g.right, g.right, rfl⟩), inl_left_mul_inr_right g⟩
end
end Od.Is.Ch03
end
section
namespace Od.Is.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type} [Group G]
open scoped commutatorElement in
theorem zem {G : Type} [Group G]
  {M : Subgroup G} [Group.IsSolvable ↥M] (hM : Od.Is.Ch02.IsMinimalNormal M) :
  ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
 have hzil : M.Normal := hM.1
 have hziv : M ≠ ⊥ := hM.2.1
 have : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hziv
 have hcomm_lt : ⁅M, M⁆ < M :=
  Od.Is.Ch04.zeb M
 have hzqm : (⁅M, M⁆ : Subgroup G).Normal := inferInstance
 have hcomm_eq_bot : ⁅M, M⁆ = ⊥ := by
  rcases hM.2.2 ⁅M, M⁆ hzqm hcomm_lt.le with h | h
  ·
   exact h
  ·
   exact absurd h hcomm_lt.ne
 intro x hx y hy
 have hcomm_xy : ⁅x, y⁆ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator hx hy
 rw [hcomm_eq_bot, Subgroup.mem_bot] at hcomm_xy
 exact commutatorElement_eq_one_iff_mul_comm.mp hcomm_xy
theorem zbb
  {M : Subgroup G} [Finite ↥M] [Group.IsSolvable ↥M]
  (hM : Od.Is.Ch02.IsMinimalNormal M) :
  ∃ p : ℕ, p.Prime ∧ M.IsElementaryAbelian p := by
 have hzil : M.Normal := hM.1
 have hziv : M ≠ ⊥ := hM.2.1
 have habel := zem hM
 have hMcomm : IsMulCommutative ↥M :=
  ⟨⟨fun a b => Subtype.ext (habel a a.2 b b.2)⟩⟩
 have hMnt : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hziv
 have hzqn : 1 < Nat.card ↥M := Finite.one_lt_card
 obtain ⟨p, hp_prime, hp_dvd⟩ :=
  Nat.exists_prime_and_dvd hzqn.ne'
 refine ⟨p, hp_prime, ?_⟩
 have hpFact : Fact p.Prime := ⟨hp_prime⟩
 let T : Subgroup ↥M :=
  {
   carrier := {x | x ^ p = 1}
   one_mem' := one_pow p
   mul_mem' := by
    intro a b ha hb
    change (a * b) ^ p = 1
    change a ^ p = 1 at ha
    change b ^ p = 1 at hb
    have hcomm : Commute a b := Subtype.ext (habel a a.2 b b.2)
    rw [hcomm.mul_pow, ha, hb, one_mul]
   inv_mem' := by
    intro a ha
    change a⁻¹ ^ p = 1
    change a ^ p = 1 at ha
    rw [inv_pow, ha, inv_one] }
 have hzyi : T.Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ x hx
  rw [Subgroup.mem_comap]
  change (φ x) ^ p = 1
  change x ^ p = 1 at hx
  rw [← map_pow, hx, map_one]
 obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥M) p hp_dvd
 have hx_pow : x ^ p = 1 := by
  rw [← hx_ord]; exact pow_orderOf_eq_one x
 have hx_ne_one : x ≠ 1 := by
  intro heq
  rw [heq, orderOf_one] at hx_ord
  exact hp_prime.ne_one hx_ord.symm
 have hzlx : T ≠ ⊥ := by
  intro hbot
  have hx_T : x ∈ T := hx_pow
  rw [hbot, Subgroup.mem_bot] at hx_T
  exact hx_ne_one hx_T
 have hzsn : (T.map M.subtype).Normal := inferInstance
 have hzwc : T.map M.subtype ≤ M := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2
 rcases hM.2.2 (T.map M.subtype) hzsn hzwc with hzys | hTM_eq
 ·
  exfalso
  have hzud : T = ⊥ := by
   have : T.map M.subtype = (⊥ : Subgroup ↥M).map M.subtype := by
    rw [hzys, Subgroup.map_bot]
   exact Subgroup.map_injective M.subtype_injective this
  exact hzlx hzud
 ·
  refine ⟨fun a b => Subtype.ext (habel a a.2 b b.2), fun y => ?_⟩
  have hy_TM : (y : G) ∈ T.map M.subtype := by
   rw [hTM_eq]; exact y.2
  obtain ⟨z, hz_T, hz_eq⟩ := hy_TM
  have hzy : z = y := Subtype.ext hz_eq
  exact hzy ▸ hz_T
end
section
variable {G : Type} [Group G]
def IsHallSubgroup (π : Set ℕ) (H : Subgroup G) : Prop :=
 (∀ p ∈ (Nat.card H).primeFactors, p ∈ π) ∧
 (∀ p ∈ H.index.primeFactors, p ∉ π)
theorem IsHallSubgroup.bot_iff (π : Set ℕ) :
  IsHallSubgroup π (⊥ : Subgroup G) ↔ ∀ p ∈ (Nat.card G).primeFactors, p ∉ π := by
 unfold IsHallSubgroup
 rw [Subgroup.index_bot, Subgroup.card_bot, Nat.primeFactors_one]
 simp
theorem IsHallSubgroup.zhw (π : Set ℕ) (h : Nat.card G = 1) :
  IsHallSubgroup π (⊥ : Subgroup G) := by
 rw [IsHallSubgroup.bot_iff]
 intro p hp
 rw [h, Nat.primeFactors_one] at hp
 exact absurd hp (Finset.notMem_empty p)
private theorem zib : ∀ n : ℕ,
  ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
   Nat.card G ≤ n → ∀ (π : Set ℕ),
   ∃ H : Subgroup G, IsHallSubgroup π H := by
 intro n
 induction n with
 | zero =>
  intro G _ _ _ hcard _
  exact absurd hcard (Nat.not_le_of_lt Nat.card_pos)
 | succ n ih =>
  intro G _ _ _ hcard π
  by_cases hsmall : Nat.card G ≤ n
  ·
   exact ih G hsmall π
  ·
   by_cases hG_one : Nat.card G = 1
   ·
    exact ⟨⊥, IsHallSubgroup.zhw π hG_one⟩
   ·
    have hzoy : Nontrivial G :=
     Finite.one_lt_card_iff_nontrivial.mp
      (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hG_one⟩)
    obtain ⟨M, hM, _⟩ :=
     Od.Is.Ch02.zcj (⊤ : Subgroup G) top_ne_bot
    have hzil : M.Normal := hM.1
    have hziv : M ≠ ⊥ := hM.2.1
    obtain ⟨_p, _hp_prime, _hp_elem⟩ := zbb hM
    have hzoz : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hziv
    have hzjy : 2 ≤ Nat.card ↥M := Finite.one_lt_card
    have hquot_card : Nat.card (G ⧸ M) ≤ n := by
     have key : Nat.card G = Nat.card (G ⧸ M) * Nat.card M :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup M
     have hQ_pos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
     have h1 : Nat.card (G ⧸ M) * 2 ≤ Nat.card G := by
      rw [key]
      exact Nat.mul_le_mul_left _ hzjy
     omega
    have hzbbh : Group.IsSolvable (G ⧸ M) := inferInstance
    obtain ⟨Hbar, hHbar⟩ := ih (G ⧸ M) hquot_card π
    set H : Subgroup G := Subgroup.comap (QuotientGroup.mk' M) Hbar with hH_def
    have hzmu : H.index = Hbar.index :=
     Hbar.index_comap_of_surjective (QuotientGroup.mk'_surjective (N := M))
    have hzpa : 0 < Hbar.index := Nat.pos_of_ne_zero
     (Subgroup.index_ne_zero_of_finite)
    have hzlj : Nat.card H = Nat.card Hbar * Nat.card ↥M := by
     have eq1 : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
     have eq2 : Nat.card Hbar * Hbar.index = Nat.card (G ⧸ M) :=
      Subgroup.card_mul_index Hbar
     have eq3 : Nat.card (G ⧸ M) * Nat.card ↥M = Nat.card G :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup M).symm
     have h_eq : Nat.card H * Hbar.index = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by
      calc
       Nat.card H * Hbar.index
        = Nat.card H * H.index := by rw [hzmu]
       _ = Nat.card G := eq1
       _ = Nat.card (G ⧸ M) * Nat.card ↥M := eq3.symm
       _ = (Nat.card Hbar * Hbar.index) * Nat.card ↥M := by rw [eq2]
       _ = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by ring
     exact Nat.mul_right_cancel hzpa h_eq
    have hzlz : ∃ k, Nat.card ↥M = _p ^ k := by
     have : Fact _p.Prime := ⟨_hp_prime⟩
     have hPG : IsPGroup _p ↥M := fun x => ⟨1, by
      rw [pow_one]
      exact _hp_elem.2 x⟩
     exact IsPGroup.iff_card.mp hPG
    have hzjh : ∀ q ∈ (Nat.card ↥M).primeFactors, q = _p := by
     obtain ⟨k, hk⟩ := hzlz
     intro q hq
     rw [hk] at hq
     rw [Nat.mem_primeFactors] at hq
     obtain ⟨hq_prime, hq_dvd, _⟩ := hq
     exact (Nat.prime_dvd_prime_iff_eq hq_prime _hp_prime).mp
      (hq_prime.dvd_of_dvd_pow hq_dvd)
    by_cases hp_pi : _p ∈ π
    ·
     refine ⟨H, ?_, ?_⟩
     ·
      intro q hq_pf
      rw [hzlj] at hq_pf
      rw [Nat.mem_primeFactors] at hq_pf
      obtain ⟨hq_prime, hq_dvd, hq_ne0⟩ := hq_pf
      rcases hq_prime.dvd_mul.mp hq_dvd with hzue | h_in_M
      ·
       refine hHbar.1 q ?_
       exact Nat.mem_primeFactors.mpr ⟨hq_prime, hzue, Nat.card_pos.ne'⟩
      ·
       have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
       rw [hzjh q hq_in_M_pf]
       exact hp_pi
     ·
      rw [hzmu]
      exact hHbar.2
    ·
     have hznu : M ≤ H := QuotientGroup.le_comap_mk' M Hbar
     have hzkx : Nat.card ↥(M.subgroupOf H) = Nat.card ↥M :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hznu).toEquiv
     have hzso : Disjoint (Nat.card ↥M).primeFactors (Nat.card Hbar).primeFactors := by
      rw [Finset.disjoint_left]
      intro q hq_M hq_Hbar
      exact hp_pi (hzjh q hq_M ▸ hHbar.1 q hq_Hbar)
     have hzmv : Nat.Coprime (Nat.card ↥M) (Nat.card Hbar) :=
      (Nat.disjoint_primeFactors Nat.card_pos.ne' Nat.card_pos.ne').mp hzso
     have hzwd : (M.subgroupOf H).index = Nat.card Hbar := by
      have hzrk : Nat.card ↥(M.subgroupOf H) * (M.subgroupOf H).index = Nat.card ↥H :=
       Subgroup.card_mul_index (M.subgroupOf H)
      rw [hzkx, hzlj] at hzrk
      have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
      have : Nat.card ↥M * (M.subgroupOf H).index = Nat.card ↥M * Nat.card Hbar := by
       rw [hzrk, mul_comm (Nat.card Hbar)]
      exact Nat.mul_left_cancel hM_pos this
     have hzpj : Nat.Coprime (Nat.card ↥(M.subgroupOf H)) (M.subgroupOf H).index := by
      rw [hzkx, hzwd]; exact hzmv
     have : (M.subgroupOf H).Normal := hzil.subgroupOf H
     obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hzpj
     have hzwe : K.index = Nat.card ↥(M.subgroupOf H) := hK.index_eq_card
     have hzyt : Nat.card ↥K = Nat.card Hbar := by
      have := hK.card_mul_card
      rw [hzkx, hzlj] at this
      have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
      have h_eq : Nat.card ↥M * Nat.card ↥K = Nat.card ↥M * Nat.card Hbar := by
       rw [this, mul_comm]
      exact Nat.mul_left_cancel hM_pos h_eq
     have hzqo : Nat.card ↥(K.map H.subtype) = Nat.card Hbar := by
      rw [Subgroup.card_subtype, hzyt]
     have hzpk : (K.map H.subtype).index = Nat.card ↥M * Hbar.index := by
      rw [Subgroup.index_map, Subgroup.ker_subtype, sup_bot_eq, hzwe, hzkx,
        Subgroup.range_subtype, hzmu]
     refine ⟨K.map H.subtype, ?_, ?_⟩
     ·
      intro q hq_pf
      rw [hzqo] at hq_pf
      exact hHbar.1 q hq_pf
     ·
      intro q hq_pf hq_pi
      rw [hzpk] at hq_pf
      rw [Nat.mem_primeFactors] at hq_pf
      obtain ⟨hq_prime, hq_dvd, _⟩ := hq_pf
      rcases hq_prime.dvd_mul.mp hq_dvd with h_in_M | hzpl
      ·
       have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
       have hq_eq_p : q = _p := hzjh q hq_in_M_pf
       rw [hq_eq_p] at hq_pi
       exact hp_pi hq_pi
      ·
       have hq_in_HbarIdx_pf : q ∈ Hbar.index.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, hzpl, Subgroup.index_ne_zero_of_finite⟩
       exact hHbar.2 q hq_in_HbarIdx_pf hq_pi
theorem zij [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
  ∃ H : Subgroup G, IsHallSubgroup π H :=
 zib (Nat.card G) G le_rfl π
private theorem zic : ∀ n : ℕ,
  ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
   Nat.card G ≤ n → ∀ {π : Set ℕ} {H K : Subgroup G},
   IsHallSubgroup π H → IsHallSubgroup π K →
   ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K := by
 intro n
 induction n with
 | zero =>
  intro G _ _ _ hcard _ _ _ _ _
  exact absurd hcard (Nat.not_le_of_lt Nat.card_pos)
 | succ n ih =>
  intro G _ _ _ hcard π H K hH hK
  by_cases hsmall : Nat.card G ≤ n
  ·
   exact ih G hsmall hH hK
  by_cases hG_one : Nat.card G = 1
  ·
   have : Subsingleton G := Nat.card_eq_one_iff_unique.mp hG_one |>.1
   refine ⟨1, ?_⟩
   apply Subgroup.ext
   intro x
   have hx : x = 1 := Subsingleton.elim x 1
   subst hx
   simp
  have hzoy : Nontrivial G :=
   Finite.one_lt_card_iff_nontrivial.mp
    (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hG_one⟩)
  obtain ⟨M, hM, _⟩ :=
   Od.Is.Ch02.zcj (⊤ : Subgroup G) top_ne_bot
  have hzil : M.Normal := hM.1
  have hziv : M ≠ ⊥ := hM.2.1
  obtain ⟨p, hp_prime, hp_elem⟩ := zbb hM
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hzoz : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hziv
  have hzjy : 2 ≤ Nat.card ↥M := Finite.one_lt_card
  have hquot_card : Nat.card (G ⧸ M) ≤ n := by
   have key : Nat.card G = Nat.card (G ⧸ M) * Nat.card ↥M :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup M
   have h1 : Nat.card (G ⧸ M) * 2 ≤ Nat.card G := by
    rw [key]
    exact Nat.mul_le_mul_left _ hzjy
   omega
  have hzlz : ∃ k, Nat.card ↥M = p ^ k := by
   have hPG : IsPGroup p ↥M := fun x => ⟨1, by rw [pow_one]; exact hp_elem.2 x⟩
   exact IsPGroup.iff_card.mp hPG
  have hzjh : ∀ q ∈ (Nat.card ↥M).primeFactors, q = p := by
   obtain ⟨k, hk⟩ := hzlz
   intro q hq
   rw [hk, Nat.mem_primeFactors] at hq
   exact (Nat.prime_dvd_prime_iff_eq hq.1 hp_prime).mp (hq.1.dvd_of_dvd_pow hq.2.1)
  have hbar_hall : ∀ {S : Subgroup G}, IsHallSubgroup π S →
    IsHallSubgroup π (S.map (QuotientGroup.mk' M)) := by
   intro S hS
   refine ⟨?_, ?_⟩
   ·
    intro q hq
    apply hS.1
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hq.1, hq.2.1.trans (Subgroup.card_map_dvd _ _), Nat.card_pos.ne'⟩
   ·
    intro q hq
    apply hS.2
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hq.1,
     hq.2.1.trans (S.index_map_dvd (QuotientGroup.mk'_surjective M)),
     Subgroup.index_ne_zero_of_finite⟩
  have hzqp := hbar_hall hH
  have hzqq := hbar_hall hK
  have : Group.IsSolvable (G ⧸ M) := inferInstance
  obtain ⟨gbar, h_gbar⟩ := ih (G ⧸ M) hquot_card hzqp hzqq
  obtain ⟨g, hg_mk⟩ : ∃ g : G, (QuotientGroup.mk g : G ⧸ M) = gbar :=
   QuotientGroup.mk_surjective gbar
  have hznv : (H.map (MulAut.conj g).toMonoidHom) ⊔ M = K ⊔ M := by
   have hzkq : (QuotientGroup.mk' M).comp (MulAut.conj g).toMonoidHom =
     ((MulAut.conj (QuotientGroup.mk g : G ⧸ M)).toMonoidHom).comp (QuotientGroup.mk' M) := by
    ext x
    change (QuotientGroup.mk (g * x * g⁻¹) : G ⧸ M) =
       (QuotientGroup.mk g) * (QuotientGroup.mk x) * (QuotientGroup.mk g)⁻¹
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
   have hzuf : (H.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' M) =
     K.map (QuotientGroup.mk' M) := by
    rw [Subgroup.map_map, hzkq, ← Subgroup.map_map, hg_mk]
    exact h_gbar
   have h_iff := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' M)).mp hzuf
   rwa [QuotientGroup.ker_mk'] at h_iff
  by_cases hp_pi : p ∈ π
  ·
   have π_hall_max : ∀ {T : Subgroup G}, IsHallSubgroup π T →
     ∀ {S : Subgroup G}, (∀ q ∈ (Nat.card ↥S).primeFactors, q ∈ π) →
     Nat.card ↥S ∣ Nat.card ↥T := by
    intro T hT S hS_pi
    have hzof : Nat.card ↥S ∣ Nat.card G := Subgroup.card_subgroup_dvd_card S
    have h_cop : Nat.Coprime (Nat.card ↥S) T.index := by
     rw [Nat.coprime_iff_gcd_eq_one]
     by_contra hne
     obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
     rw [Nat.dvd_gcd_iff] at hq_dvd
     have hq_S_pf : q ∈ (Nat.card ↥S).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.1, Nat.card_pos.ne'⟩
     have hq_idx_pf : q ∈ T.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.2, Subgroup.index_ne_zero_of_finite⟩
     exact hT.2 q hq_idx_pf (hS_pi q hq_S_pf)
    have h_G_eq : Nat.card G = Nat.card ↥T * T.index := (Subgroup.card_mul_index T).symm
    rw [h_G_eq] at hzof
    exact h_cop.dvd_of_dvd_mul_right hzof
   have hM_pi : ∀ q ∈ (Nat.card ↥M).primeFactors, q ∈ π := fun q hq =>
    hzjh q hq ▸ hp_pi
   have hzyu : ∀ {S : Subgroup G}, IsHallSubgroup π S →
     ∀ q ∈ (Nat.card ↥(S ⊔ M : Subgroup G)).primeFactors, q ∈ π := by
    intro S hS q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hq_prime, hq_dvd, _⟩ := hq
    have hzkh : Nat.card ↥(S ⊔ M : Subgroup G) * Nat.card ↥(S ⊓ M : Subgroup G)
      = Nat.card ↥S * Nat.card ↥M := by
     have h_hk := Subgroup.zi S M
     rwa [show (↑S * ↑M : Set G) = ↑(S ⊔ M : Subgroup G) from
      (Subgroup.mul_normal S M).symm] at h_hk
    have hzsp : q ∣ Nat.card ↥S * Nat.card ↥M := by
     rw [← hzkh]; exact hq_dvd.mul_right _
    rcases (Nat.Prime.dvd_mul hq_prime).mp hzsp with hS_dvd | hM_dvd
    ·
     exact hS.1 q (Nat.mem_primeFactors.mpr ⟨hq_prime, hS_dvd, Nat.card_pos.ne'⟩)
    ·
     exact hM_pi q (Nat.mem_primeFactors.mpr ⟨hq_prime, hM_dvd, Nat.card_pos.ne'⟩)
   have hzng : ∀ {S : Subgroup G}, IsHallSubgroup π S → M ≤ S := by
    intro S hS
    have hzpb : Nat.card ↥(S ⊔ M : Subgroup G) ∣ Nat.card ↥S :=
     π_hall_max hS (hzyu hS)
    have hzog : S ≤ S ⊔ M := le_sup_left
    have hzqr : Nat.card ↥S ≤ Nat.card ↥(S ⊔ M : Subgroup G) :=
     Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hzog)
    have hzkh : Nat.card ↥(S ⊔ M : Subgroup G) = Nat.card ↥S :=
     Nat.le_antisymm (Nat.le_of_dvd Nat.card_pos hzpb) hzqr
    have hzyv : (S ⊔ M : Subgroup G) = S :=
     (Subgroup.eq_of_le_of_card_ge hzog hzkh.le).symm
    intro x hxM
    have : x ∈ (S ⊔ M : Subgroup G) := Subgroup.mem_sup_right hxM
    rwa [hzyv] at this
   have hznu : M ≤ H := hzng hH
   have hzyw : M ≤ K := hzng hK
   have hzwf : M ≤ H.map (MulAut.conj g).toMonoidHom := by
    intro x hxM
    rw [Subgroup.mem_map]
    refine ⟨g⁻¹ * x * g, ?_, by
     change g * (g⁻¹ * x * g) * g⁻¹ = x
     group⟩
    apply hznu
    have := hzil.conj_mem x hxM g⁻¹
    simpa using this
   have hzwg : (H.map (MulAut.conj g).toMonoidHom) ⊔ M =
     H.map (MulAut.conj g).toMonoidHom := sup_eq_left.mpr hzwf
   have hzyx : K ⊔ M = K := sup_eq_left.mpr hzyw
   refine ⟨g, ?_⟩
   rw [← hzwg, hznv, hzyx]
  ·
   have hzkd : ∀ {S : Subgroup G}, IsHallSubgroup π S →
     (S ⊓ M : Subgroup G) = ⊥ := by
    intro S hS
    apply Subgroup.eq_bot_of_card_eq
    have hzyy : Nat.card ↥(S ⊓ M : Subgroup G) ∣ Nat.card ↥S :=
     Subgroup.card_dvd_of_le inf_le_left
    have hzyz : Nat.card ↥(S ⊓ M : Subgroup G) ∣ Nat.card ↥M :=
     Subgroup.card_dvd_of_le inf_le_right
    have h_cop : Nat.Coprime (Nat.card ↥S) (Nat.card ↥M) := by
     rw [Nat.coprime_iff_gcd_eq_one]
     by_contra hne
     obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
     rw [Nat.dvd_gcd_iff] at hq_dvd
     have hq_S_pf : q ∈ (Nat.card ↥S).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.1, Nat.card_pos.ne'⟩
     have hq_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.2, Nat.card_pos.ne'⟩
     exact hp_pi (hzjh q hq_M_pf ▸ hS.1 q hq_S_pf)
    have h := Nat.dvd_gcd hzyy hzyz
    rw [h_cop] at h
    exact Nat.dvd_one.mp h
   set Hg : Subgroup G := H.map (MulAut.conj g).toMonoidHom with hzbcm
   have hzug : Nat.card ↥Hg = Nat.card ↥H :=
    Nat.card_congr (Subgroup.equivMapOfInjective H _
     (MulEquiv.injective _)).toEquiv.symm
   have hzsq : Hg.index = H.index := Subgroup.index_map_equiv H (MulAut.conj g)
   have hzpm : IsHallSubgroup π Hg := by
    refine ⟨?_, ?_⟩
    ·
     intro q hq
     apply hH.1
     rwa [hzug] at hq
    ·
     intro q hq
     apply hH.2
     rwa [hzsq] at hq
   have hzma : (Hg ⊓ M : Subgroup G) = ⊥ := hzkd hzpm
   have hzqs : (K ⊓ M : Subgroup G) = ⊥ := hzkd hK
   set HM : Subgroup G := Hg ⊔ M with hzza
   have hzlk : M ≤ HM := le_sup_right
   have hzoh : Hg ≤ HM := le_sup_left
   have hzpn : K ≤ HM := hznv.symm ▸ (le_sup_left : K ≤ K ⊔ M)
   have hzbba : Finite ↥HM := inferInstance
   have hzsr : (M.subgroupOf HM).Normal :=
    Subgroup.normal_subgroupOf
   have hzmm : Nat.card ↥(M.subgroupOf HM) = Nat.card ↥M :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzlk).toEquiv
   have hzss : Subgroup.IsComplement' (M.subgroupOf HM) (Hg.subgroupOf HM) := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    ·
     rw [disjoint_iff]
     ext ⟨x, hx⟩
     simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_bot,
           Subtype.ext_iff, OneMemClass.coe_one]
     refine ⟨fun ⟨hxM, hxHg⟩ => ?_, fun h => by simp [h]⟩
     have : x ∈ (M ⊓ Hg : Subgroup G) := ⟨hxM, hxHg⟩
     rw [show (M ⊓ Hg : Subgroup G) = ⊥ by rw [inf_comm]; exact hzma,
      Subgroup.mem_bot] at this
     exact this
    ·
     rw [Set.eq_univ_iff_forall]
     rintro ⟨x, hx_HM⟩
     have hx_sup : x ∈ (Hg ⊔ M : Subgroup G) := hx_HM
     rw [Subgroup.mem_sup_of_normal_right] at hx_sup
     obtain ⟨h, hhHg, m, hmM, h_eq⟩ := hx_sup
     refine ⟨⟨h * m * h⁻¹, ?_⟩,
      Subgroup.mem_subgroupOf.mpr (hzil.conj_mem m hmM h), ⟨h, ?_⟩,
      Subgroup.mem_subgroupOf.mpr hhHg, ?_⟩
     ·
      exact hzlk (hzil.conj_mem m hmM h)
     ·
      exact hzoh hhHg
     ·
      ext
      change h * m * h⁻¹ * h = x
      rw [← h_eq]
      group
   have hzuh : Subgroup.IsComplement' (M.subgroupOf HM) (K.subgroupOf HM) := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    ·
     rw [disjoint_iff]
     ext ⟨x, hx⟩
     simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_bot,
           Subtype.ext_iff, OneMemClass.coe_one]
     refine ⟨fun ⟨hxM, hxK⟩ => ?_, fun h => by simp [h]⟩
     have : x ∈ (M ⊓ K : Subgroup G) := ⟨hxM, hxK⟩
     rw [show (M ⊓ K : Subgroup G) = ⊥ by rw [inf_comm]; exact hzqs,
      Subgroup.mem_bot] at this
     exact this
    ·
     rw [Set.eq_univ_iff_forall]
     rintro ⟨x, hx_HM⟩
     have hx_sup : x ∈ (K ⊔ M : Subgroup G) := by rw [← hznv]; exact hx_HM
     rw [Subgroup.mem_sup_of_normal_right] at hx_sup
     obtain ⟨h, hhK, m, hmM, h_eq⟩ := hx_sup
     refine ⟨⟨h * m * h⁻¹, ?_⟩,
      Subgroup.mem_subgroupOf.mpr (hzil.conj_mem m hmM h), ⟨h, ?_⟩,
      Subgroup.mem_subgroupOf.mpr hhK, ?_⟩
     ·
      exact hzlk (hzil.conj_mem m hmM h)
     ·
      exact hzpn hhK
     ·
      ext
      change h * m * h⁻¹ * h = x
      rw [← h_eq]
      group
   have hzzb : Group.IsSolvable ↥(M.subgroupOf HM) := by
    have h_iso := Subgroup.subgroupOfEquivOfLe hzlk
    exact Group.isSolvable_of_isSolvable_injective (f := h_iso.toMonoidHom) h_iso.injective
   have hzui : Nat.card ↥HM = Nat.card ↥Hg * Nat.card ↥M := by
    have h_hk := Subgroup.zi Hg M
    rw [show Hg ⊓ M = (⊥ : Subgroup G) from hzma, Subgroup.card_bot,
      mul_one] at h_hk
    have h_set : (↑Hg * ↑M : Set G) = (↑HM : Set G) := by
     rw [← Subgroup.mul_normal, ← hzza]
    rw [h_set] at h_hk
    omega
   have hzst : (M.subgroupOf HM).index = Nat.card ↥Hg := by
    have h1 : Nat.card ↥(M.subgroupOf HM) * (M.subgroupOf HM).index = Nat.card ↥HM :=
     (M.subgroupOf HM).card_mul_index
    rw [hzmm, hzui] at h1
    have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
    have h2 : Nat.card ↥M * (M.subgroupOf HM).index = Nat.card ↥M * Nat.card ↥Hg := by
     rw [h1]; ring
    exact Nat.eq_of_mul_eq_mul_left hM_pos h2
   have h_cop : Nat.Coprime (Nat.card ↥(M.subgroupOf HM)) (M.subgroupOf HM).index := by
    rw [hzmm, hzst]
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    rw [Nat.dvd_gcd_iff] at hq_dvd
    have hq_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
     Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.1, Nat.card_pos.ne'⟩
    have hq_Hg_pf : q ∈ (Nat.card ↥Hg).primeFactors :=
     Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.2, Nat.card_pos.ne'⟩
    exact hp_pi (hzjh q hq_M_pf ▸ hzpm.1 q hq_Hg_pf)
   obtain ⟨n_HM, hn_HM_mem, hn_eq⟩ :=
    Subgroup.IsComplement'.zfl h_cop (Or.inl hzzb)
     hzss hzuh
   let m : G := n_HM.val
   have hm_M : m ∈ M := Subgroup.mem_subgroupOf.mp hn_HM_mem
   have hzqt : Hg.map (MulAut.conj m).toMonoidHom = K := by
    have hzkq : HM.subtype.comp ((MulAut.conj n_HM).toMonoidHom) =
      ((MulAut.conj (n_HM.val : G)).toMonoidHom).comp HM.subtype := by
     ext ⟨x, hx⟩; rfl
    have h_lhs : (((Hg.subgroupOf HM).map (MulAut.conj n_HM).toMonoidHom).map
      HM.subtype) = Hg.map (MulAut.conj m).toMonoidHom := by
     rw [Subgroup.map_map, hzkq, ← Subgroup.map_map]
     congr 1
     rw [Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype,
       inf_of_le_right hzoh]
    have h_rhs : ((K.subgroupOf HM).map HM.subtype) = K := by
     rw [Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype,
       inf_of_le_right hzpn]
    have := congrArg (·.map HM.subtype) hn_eq
    rw [h_lhs, h_rhs] at this
    exact this
   refine ⟨m * g, ?_⟩
   have hcomp : (MulAut.conj (m * g)).toMonoidHom =
      (MulAut.conj m).toMonoidHom.comp (MulAut.conj g).toMonoidHom := by
    ext x
    change m * g * x * (m * g)⁻¹ = m * (g * x * g⁻¹) * m⁻¹
    group
   rw [hcomp, ← Subgroup.map_map]
   exact hzqt
theorem hall_C [Finite G] [Group.IsSolvable G] {π : Set ℕ} {H K : Subgroup G}
  (hH : IsHallSubgroup π H) (hK : IsHallSubgroup π K) :
  ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
 zic (Nat.card G) G le_rfl hH hK
end
end Od.Is.Ch03
end
section
namespace Subgroup
variable {G : Type} [Group G]
def IsPiSubgroup (π : Set ℕ) (N : Subgroup G) : Prop :=
 ∀ p ∈ (Nat.card N).primeFactors, p ∈ π
end Subgroup
end
section
namespace Od.Is.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type} [Group G]
def IsPiGroup (π : Set ℕ) (G : Type) [Group G] : Prop :=
 ∀ p ∈ (Nat.card G).primeFactors, p ∈ π
abbrev Subgroup.IsPiGroup (π : Set ℕ) (H : Subgroup G) : Prop :=
 H.IsPiSubgroup π
def oPiCore (π : Set ℕ) (G : Type) [Group G] : Subgroup G :=
 ⨆ H : {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H}, (H.val : Subgroup G)
instance oPiCore.normal (π : Set ℕ) (G : Type) [Group G] : (oPiCore π G).Normal := by
 refine ⟨fun n hn g => ?_⟩
 refine Subgroup.iSup_induction _ (C := fun x => g * x * g⁻¹ ∈ oPiCore π G) hn
  ?mem ?one ?mul
 case mem =>
  rintro ⟨H, hN, _⟩ x hx
  have hHle : H ≤ oPiCore π G :=
   le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
    (K.val : Subgroup G)) ⟨H, hN, ‹_›⟩
  exact hHle (hN.conj_mem x hx g)
 case one => simp
 case mul =>
  intro x y hx hy
  have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
  rw [heq]
  exact (oPiCore π G).mul_mem hx hy
instance oPiCore.characteristic (π : Set ℕ) (G : Type) [Group G] :
  (oPiCore π G).Characteristic := by
 rw [Subgroup.characteristic_iff_le_comap]
 intro φ
 refine iSup_le ?_
 rintro ⟨H, hHN, hHpi⟩ h hh
 rw [Subgroup.mem_comap]
 have hMapN : (H.map φ.toMonoidHom).Normal := hHN.map φ.toMonoidHom φ.surjective
 have hMapPi : Subgroup.IsPiGroup π (H.map φ.toMonoidHom) := by
  intro p hp
  have hcardEq : Nat.card ↥(H.map φ.toMonoidHom) = Nat.card ↥H :=
   Nat.card_congr (Subgroup.equivMapOfInjective H φ.toMonoidHom φ.injective).symm.toEquiv
  rw [hcardEq] at hp
  exact hHpi p hp
 have hzzc : φ h ∈ H.map φ.toMonoidHom := ⟨h, hh, rfl⟩
 exact le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
  (K.val : Subgroup G)) ⟨H.map φ.toMonoidHom, hMapN, hMapPi⟩ hzzc
theorem Subgroup.IsPiGroup.le_oPiCore {G : Type} [Group G] {π : Set ℕ} {H : Subgroup G}
  [H.Normal] (hH : Subgroup.IsPiGroup π H) : H ≤ oPiCore π G :=
 le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
  (K.val : Subgroup G)) ⟨H, ‹_›, hH⟩
theorem Subgroup.IsPiGroup.subgroupOf {G : Type} [Group G] {π : Set ℕ}
  {B K : Subgroup G} (hBK : B ≤ K) (hB : Subgroup.IsPiGroup π B) :
  Subgroup.IsPiGroup π (B.subgroupOf K) := by
 intro p hp
 have hcard : Nat.card ↥(B.subgroupOf K) = Nat.card ↥B :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBK).toEquiv
 rw [hcard] at hp
 exact hB p hp
theorem IsPiGroup.zhy {H : Type} [Group H] [Finite H]
  {π : Set ℕ} (N : Subgroup H) [N.Normal]
  (hN : ∀ p ∈ (Nat.card ↥N).primeFactors, p ∈ π)
  (hQ : ∀ p ∈ (Nat.card (H ⧸ N)).primeFactors, p ∈ π) :
  IsPiGroup π H := by
 intro p hp
 rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N] at hp
 rw [Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hp
 rcases Finset.mem_union.mp hp with h | h
 ·
  exact hQ p h
 ·
  exact hN p h
theorem Subgroup.IsPiGroup.zih {G : Type} [Group G] [Finite G] {π : Set ℕ}
  {H K : Subgroup G} [H.Normal] [K.Normal]
  (hH : Subgroup.IsPiGroup π H) (hK : Subgroup.IsPiGroup π K) :
  Subgroup.IsPiGroup π (H ⊔ K) := by
 intro p hp
 have hcard_eq : Nat.card ↥(H ⊔ K) = Nat.card (↑H * ↑K : Set G) := by
  refine Nat.card_congr ⟨fun x => ⟨x.val, ?_⟩, fun y => ⟨y.val, ?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  ·
   obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp x.2
   exact ⟨a, ha, b, hb, hab⟩
  ·
   obtain ⟨a, ha, b, hb, hab⟩ := y.2
   rw [← hab]
   exact Subgroup.mul_mem_sup ha hb
 have hzsu : Nat.card (↑H * ↑K : Set G) * Nat.card ↥(H ⊓ K)
   = Nat.card H * Nat.card K :=
  Subgroup.zi H K
 have hdvd : Nat.card ↥(H ⊔ K) ∣ Nat.card ↥H * Nat.card ↥K := by
  rw [hcard_eq]
  exact ⟨_, hzsu.symm⟩
 have hne : Nat.card ↥H * Nat.card ↥K ≠ 0 :=
  mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
 have hsubset : (Nat.card ↥(H ⊔ K)).primeFactors
   ⊆ (Nat.card ↥H * Nat.card ↥K).primeFactors :=
  Nat.primeFactors_mono hdvd hne
 rw [Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hsubset
 rcases Finset.mem_union.mp (hsubset hp) with hpH | hpK
 ·
  exact hH p hpH
 ·
  exact hK p hpK
theorem oPiCore.isPiGroup [Finite G] (π : Set ℕ) :
  Subgroup.IsPiGroup π (oPiCore π G) := by
 classical
 have hSubF : Fintype {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H} :=
  Fintype.ofFinite _
 set p : Subgroup G → Prop := fun H => H.Normal ∧ Subgroup.IsPiGroup π H with hp_def
 have hgoal : p (oPiCore π G) := by
  change p (⨆ H : {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H},
    (H.val : Subgroup G))
  have hsup : (⨆ H : {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H},
    (H.val : Subgroup G)) =
    (Finset.univ : Finset {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H}).sup
     (fun H => (H.val : Subgroup G)) := by
   rw [Finset.sup_eq_iSup]
   simp [iSup_pos]
  rw [hsup]
  refine Finset.sup_induction (p := p) ?_ ?_ ?_
  ·
   refine ⟨inferInstance, ?_⟩
   intro q hq
   simp at hq
  ·
   rintro a₁ ⟨ha₁N, ha₁Pi⟩ a₂ ⟨ha₂N, ha₂Pi⟩
   have := ha₁N
   have := ha₂N
   exact ⟨inferInstance, Subgroup.IsPiGroup.zih ha₁Pi ha₂Pi⟩
  ·
   intro b _
   exact ⟨b.2.1, b.2.2⟩
 exact hgoal.2
theorem Subgroup.IsPiGroup.zfr
  {G : Type} [Group G] [Finite G] {π : Set ℕ}
  {N : Subgroup G} [N.Normal] {K : Subgroup G}
  (hMap : Subgroup.IsPiGroup π (K.map (QuotientGroup.mk' N))) :
  ∀ p ∈ (Nat.card ((↥K) ⧸ (N.subgroupOf K))).primeFactors, p ∈ π := by
 intro p hp
 rw [Subgroup.zec N K] at hp
 exact hMap p hp
theorem oPiCore.zgd {G H : Type} [Group G] [Finite G] [Group H] (π : Set ℕ)
  (f : G →* H) (hf : Function.Surjective f) :
  (oPiCore π G).map f ≤ oPiCore π H := by
 rw [oPiCore, Subgroup.map_iSup]
 refine iSup_le ?_
 rintro ⟨K, hKN, hKpi⟩
 have hKmapN : (K.map f).Normal := hKN.map f hf
 have hzzd : Subgroup.IsPiGroup π (K.map f) :=
  fun p hp => hKpi p (Nat.primeFactors_mono (K.card_map_dvd f) Nat.card_pos.ne' hp)
 exact Subgroup.IsPiGroup.le_oPiCore hzzd
private theorem oPiCore.zgr {G H : Type} [Group G] [Group H]
  (π : Set ℕ) (e : G ≃* H) :
  (oPiCore π G).map (e : G →* H) ≤ oPiCore π H := by
 rw [oPiCore, Subgroup.map_le_iff_le_comap]
 refine iSup_le fun N => ?_
 rw [← Subgroup.map_le_iff_le_comap]
 have : (N.val.map (e : G →* H)).Normal := N.2.1.map _ e.surjective
 refine Subgroup.IsPiGroup.le_oPiCore fun q hq => N.2.2 q ?_
 rwa [Nat.card_congr (Subgroup.equivMapOfInjective N.val (e : G →* H) e.injective).toEquiv]
theorem oPiCore.zcf {G H : Type} [Group G] [Group H]
  (π : Set ℕ) (e : G ≃* H) :
  (oPiCore π G).map e = oPiCore π H := by
 refine le_antisymm (oPiCore.zgr π e) ?_
 have h := Subgroup.map_mono (f := (e : G →* H)) (oPiCore.zgr π e.symm)
 rwa [Subgroup.map_map,
  show ((e : G →* H).comp (e.symm : H →* G)) = MonoidHom.id H from by ext x; simp,
  Subgroup.map_id] at h
theorem zgi {G : Type} [Group G] [Finite G] (π : Set ℕ) :
  oPiCore π (G ⧸ oPiCore π G) = ⊥ := by
 let N : Subgroup G := oPiCore π G
 let q : G →* G ⧸ N := QuotientGroup.mk' N
 let Kbar : Subgroup (G ⧸ N) := oPiCore π (G ⧸ N)
 let K : Subgroup G := Kbar.comap q
 have hzjs : N.Normal := inferInstance
 have hzky : K.Normal := inferInstance
 have hzrl : N ≤ K := by
  intro x hx
  change q x ∈ Kbar
  rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
  exact Kbar.one_mem
 have hK_map : K.map q = Kbar := by
  dsimp [K, q]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Kbar
 have hzwh : Subgroup.IsPiGroup π (K.map q) := by
  rw [hK_map]
  exact oPiCore.isPiGroup π
 have hzwi : Subgroup.IsPiGroup π (N.subgroupOf K) :=
  Subgroup.IsPiGroup.subgroupOf hzrl (oPiCore.isPiGroup π)
 have hzuj :
   ∀ p ∈ (Nat.card (↥K ⧸ N.subgroupOf K)).primeFactors, p ∈ π :=
  Subgroup.IsPiGroup.zfr hzwh
 have hK_pi : Subgroup.IsPiGroup π K :=
  IsPiGroup.zhy (N.subgroupOf K) hzwi hzuj
 have hzja : K ≤ N := hK_pi.le_oPiCore
 have hzze : K = N := le_antisymm hzja hzrl
 have hzsv : N.map q = ⊥ := by
  rw [Subgroup.map_eq_bot_iff N]
  dsimp [q]
  rw [QuotientGroup.ker_mk']
 calc
  Kbar = K.map q := hK_map.symm
  _ = N.map q := by rw [hzze]
  _ = ⊥ := hzsv
end
end Od.Is.Ch03
end
section
instance SemidirectProduct.finite {N G : Type} [Group N] [Group G] [Finite N] [Finite G]
  {φ : G →* MulAut N} : Finite (N ⋊[φ] G) :=
 Finite.of_equiv _ SemidirectProduct.equivProd.symm
theorem SemidirectProduct.zdh
  {N G : Type} [Group N] [Group G] {φ : G →* MulAut N} :
  (SemidirectProduct.inl : N →* N ⋊[φ] G).range ⊔
   (SemidirectProduct.inr : G →* N ⋊[φ] G).range = ⊤ := by
 refine top_le_iff.mp fun x _ => ?_
 rw [← SemidirectProduct.inl_left_mul_inr_right x]
 exact Subgroup.mul_mem_sup ⟨x.left, rfl⟩ ⟨x.right, rfl⟩
open scoped commutatorElement in
theorem SemidirectProduct.zce
  {N G : Type} [Group N] [Group G] {φ : G →* MulAut N} (n : N) (g : G) :
  ⁅(SemidirectProduct.inl n : N ⋊[φ] G), (SemidirectProduct.inr g : N ⋊[φ] G)⁆ =
   SemidirectProduct.inl (n * (φ g) n⁻¹) := by
 rw [commutatorElement_def]
 ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc]
end
section
namespace Od.Is.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type} [Group G]
def oPiPrimePiCore (π : Set ℕ) (G : Type) [Group G] : Subgroup G :=
 Subgroup.comap (QuotientGroup.mk' (oPiCore {p | p ∉ π} G))
  (oPiCore π (G ⧸ oPiCore {p | p ∉ π} G))
instance oPiPrimePiCore.normal (π : Set ℕ) (G : Type) [Group G] :
  (oPiPrimePiCore π G).Normal := by
 rw [oPiPrimePiCore]
 infer_instance
theorem zcy (π : Set ℕ) (G : Type) [Group G] :
  oPiCore {p | p ∉ π} G ≤ oPiPrimePiCore π G := by
 intro g hg
 rw [oPiPrimePiCore, Subgroup.mem_comap]
 rw [show (QuotientGroup.mk' (oPiCore {p | p ∉ π} G)) g = 1
   from (QuotientGroup.eq_one_iff g).mpr hg]
 exact (oPiCore π (G ⧸ oPiCore {p | p ∉ π} G)).one_mem
end
section
variable {G : Type} [Group G]
def IsAInvariant {A : Type} [Group A] (φ : A →* MulAut G) (H : Subgroup G) : Prop :=
 ∀ a : A, (φ a : MulAut G) • H = H
theorem IsAInvariant.smul_mem {A : Type} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
  (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a) g ∈ H := by
 have : (φ a) g ∈ (φ a) • H := ⟨g, hg, rfl⟩
 rwa [hH a] at this
theorem zf {A : Type} [Group A] {φ : A →* MulAut G} {H : Subgroup G} :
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
theorem IsAInvariant.zcc {A : Type} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
  (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a)⁻¹ g ∈ H := by
 have hHinv : (φ a⁻¹) • H = H := hH a⁻¹
 rw [φ.map_inv] at hHinv
 have : (φ a)⁻¹ g ∈ (φ a)⁻¹ • H := ⟨g, hg, rfl⟩
 rwa [hHinv] at this
theorem IsAInvariant.top {A : Type} [Group A] (φ : A →* MulAut G) :
  IsAInvariant φ (⊤ : Subgroup G) := fun a => by
 ext x
 simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_top]
theorem IsAInvariant.sup {A : Type} [Group A] {φ : A →* MulAut G} {H K : Subgroup G}
  (hH : IsAInvariant φ H) (hK : IsAInvariant φ K) : IsAInvariant φ (H ⊔ K) := fun a => by
 rw [Subgroup.smul_sup, hH a, hK a]
theorem IsAInvariant.zm {A : Type} [Group A] (φ : A →* MulAut G)
  {H : Subgroup G} [hH : H.Characteristic] : IsAInvariant φ H := fun a => by
 change H.map (φ a).toMonoidHom = H
 exact (Subgroup.characteristic_iff_map_eq.mp hH) (φ a)
theorem IsAInvariant.derivedSeries {A : Type} [Group A] (φ : A →* MulAut G) (n : ℕ) :
  IsAInvariant φ (derivedSeries G n) :=
 IsAInvariant.zm φ
theorem IsAInvariant.center {A : Type} [Group A] (φ : A →* MulAut G) :
  IsAInvariant φ (Subgroup.center G) :=
 IsAInvariant.zm φ
theorem IsAInvariant.zhj {A : Type} [Group A] (φ : A →* MulAut G) :
  IsAInvariant φ (commutator G) := by
 rw [← derivedSeries_one]
 exact IsAInvariant.derivedSeries φ 1
theorem IsAInvariant.frattini {A : Type} [Group A] (φ : A →* MulAut G) :
  IsAInvariant φ (_root_.frattini G) :=
 IsAInvariant.zm φ
theorem IsAInvariant.zeu {A : Type} [Group A] {φ : A →* MulAut G}
  {S : Set G} (hS : ∀ a : A, (φ a) '' S = S) :
  IsAInvariant φ (Subgroup.closure S) := fun a => by
 change (Subgroup.closure S).map (φ a).toMonoidHom = Subgroup.closure S
 rw [MonoidHom.map_closure]
 congr 1
 exact hS a
theorem IsAInvariant.normalizer {A : Type} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
  (hH : IsAInvariant φ H) : IsAInvariant φ (Subgroup.normalizer H) := fun a => by
 change (Subgroup.normalizer H).map (φ a).toMonoidHom = Subgroup.normalizer H
 rw [Subgroup.map_normalizer_eq_of_bijective H (φ a).bijective,
   show H.map (φ a).toMonoidHom = H from hH a]
def IsAInvariant.restrict {A : Type} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
  (hH : IsAInvariant φ H) : A →* MulAut ↥H where
 toFun a := {
  toFun := fun h => ⟨(φ a) h.val, hH.smul_mem a h.property⟩
  invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.zcc a h.property⟩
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
theorem IsAInvariant.zt {A : Type} [Group A] {φ : A →* MulAut G}
  {H : Subgroup G} (hH : IsAInvariant φ H) (a : A) (h : ↥H) :
  ((hH.restrict a) h).val = (φ a) h.val := rfl
end
end Od.Is.Ch03
end
section
namespace Od.Is.Ch04
open scoped Pointwise
open Od.Is.Ch03 (IsAInvariant)
open Subgroup
variable {G : Type} [Group G]
section CompatibleAction
variable {A : Type} [Group A] (φ : A →* MulAut G) (Ω : Type)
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
@[simp] lemma IsCompatibleMulAction.zed
  [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (g : G) (ω : Ω) :
  letI := h.toMulAction
  (SemidirectProduct.inl g : SemidirectProduct G A φ) • ω = g • ω := by
 let := h.toMulAction
 change h.toPermHom (SemidirectProduct.inl g) ω = g • ω
 simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inl]
@[simp] lemma IsCompatibleMulAction.zhv
  [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (a : A) (ω : Ω) :
  letI := h.toMulAction
  (SemidirectProduct.inr a : SemidirectProduct G A φ) • ω = a • ω := by
 let := h.toMulAction
 change h.toPermHom (SemidirectProduct.inr a) ω = a • ω
 simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inr]
end CompatibleAction
section Glauberman
variable {A : Type} [Group A] [Finite A] [Finite G]
omit [Finite A] in
omit [Finite G] in
private lemma zfk {φ : A →* MulAut G} [Group.IsSolvable G] :
  Group.IsSolvable (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
 Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective
  (SemidirectProduct.inl : G →* SemidirectProduct G A φ))
omit [Finite A] in
omit [Finite G] in
private lemma zdm
  {φ : A →* MulAut G} [Group.IsSolvable A] :
  Group.IsSolvable (SemidirectProduct G A φ ⧸
   (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range) := by
 have hzwj : (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range =
   (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom
 have h_iso1 : SemidirectProduct G A φ ⧸
   (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range ≃*
   SemidirectProduct G A φ ⧸
   (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
  QuotientGroup.quotientMulEquivOfEq hzwj
 have h_iso2 :
   SemidirectProduct G A φ ⧸
    (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker ≃* A :=
  QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective
 let h_iso : A ≃* SemidirectProduct G A φ ⧸
   (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
  (h_iso1.trans h_iso2).symm
 exact Group.isSolvable_of_surjective (f := h_iso.toMonoidHom) h_iso.surjective
omit [Finite A] in
private lemma zhb {φ : A →* MulAut G} :
  (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range.index = Nat.card A := by
 have hzpo : Nat.card (SemidirectProduct G A φ) = Nat.card G * Nat.card A :=
  SemidirectProduct.card
 have hzjp : Nat.card
   (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range = Nat.card G :=
  Nat.card_range_of_injective SemidirectProduct.inl_injective
 have key := Subgroup.card_mul_index
  (H := (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range)
 rw [hzjp, hzpo] at key
 exact Nat.eq_of_mul_eq_mul_left Nat.card_pos key
theorem zbu
  {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
  {Ω : Type} [MulAction G Ω] [MulAction A Ω] [Nonempty Ω]
  (h : IsCompatibleMulAction φ Ω) (hzmw : MulAction.IsPretransitive G Ω) :
  ∃ α : Ω, ∀ a : A, a • α = α := by
 let := h.toMulAction
 set α₀ : Ω := Classical.arbitrary Ω with hα₀_def
 set Γ := SemidirectProduct G A φ with hΓ_def
 set inlG : Subgroup Γ := (SemidirectProduct.inl : G →* Γ).range with hinlG_def
 set inrA : Subgroup Γ := (SemidirectProduct.inr : A →* Γ).range with hinrA_def
 set U : Subgroup Γ := MulAction.stabilizer Γ α₀ with hU_def
 have hinlG_normal : inlG.Normal := by
  rw [hinlG_def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
 have hzoi : inlG.index = Nat.card A := zhb
 have hzjp : Nat.card inlG = Nat.card G := by
  rw [hinlG_def]; exact Nat.card_range_of_injective SemidirectProduct.inl_injective
 have hznw : Nat.Coprime (Nat.card inlG) inlG.index := by
  rw [hzjp, hzoi]; exact hCop.symm
 have hzsw : Group.IsSolvable inlG ∨ Group.IsSolvable (Γ ⧸ inlG) := by
  rcases hSolv with hA | hG
  ·
   exact Or.inr (zdm (φ := φ))
  ·
   exact Or.inl (zfk (φ := φ))
 have hzwk : U ⊔ inlG = ⊤ := by
  rw [eq_top_iff]; intro γ _
  obtain ⟨g, hg⟩ := hzmw.exists_smul_eq α₀ (γ • α₀)
  have h_eq : (SemidirectProduct.inl g : Γ) • α₀ = γ • α₀ := by
   rw [show ((SemidirectProduct.inl g : Γ) • α₀ : Ω) = g • α₀ from
    IsCompatibleMulAction.zed h g α₀]
   exact hg
  have h_in_U : (SemidirectProduct.inl g : Γ)⁻¹ * γ ∈ U := by
   rw [hU_def, MulAction.mem_stabilizer_iff, mul_smul]
   rw [show (γ • α₀ : Ω) = (SemidirectProduct.inl g : Γ) • α₀ from h_eq.symm]
   rw [← mul_smul, inv_mul_cancel, one_smul]
  have hzuk : (SemidirectProduct.inl g : Γ) ∈ inlG := ⟨g, rfl⟩
  have hzwl : γ = (SemidirectProduct.inl g : Γ) * ((SemidirectProduct.inl g : Γ)⁻¹ * γ) := by
   group
  rw [hzwl, sup_comm]
  exact Subgroup.mul_mem_sup hzuk h_in_U
 have hzsx : inlG.relIndex U = Nat.card A := by
  rw [← Subgroup.relIndex_sup_right (H := U) (K := inlG), hzwk,
    Subgroup.relIndex_top_right, hzoi]
 have hzmb : Nat.card (inlG.subgroupOf U) ∣ Nat.card G := by
  have h_iso : (inlG.subgroupOf U : Subgroup U) ≃* ((U ⊓ inlG).subgroupOf U) := by
   rw [Subgroup.inf_subgroupOf_left]
  have hzkh : Nat.card (inlG.subgroupOf U) = Nat.card (U ⊓ inlG : Subgroup Γ) := by
   rw [Nat.card_congr h_iso.toEquiv]
   exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [hzkh, ← hzjp]
  exact Subgroup.card_dvd_of_le inf_le_right
 have hzlu : (inlG.subgroupOf U).index = Nat.card A := by
  change inlG.relIndex U = Nat.card A
  exact hzsx
 have hznh : Nat.Coprime (Nat.card (inlG.subgroupOf U)) (inlG.subgroupOf U).index := by
  rw [hzlu]
  exact hCop.symm.coprime_dvd_left hzmb
 have hzbbi : Finite U := Subtype.finite
 obtain ⟨H_in_U, hzlv⟩ :=
  Subgroup.exists_right_complement'_of_coprime (N := inlG.subgroupOf U) hznh
 set H : Subgroup Γ := H_in_U.map U.subtype with hH_def
 have hzwm : Nat.card H = Nat.card A := by
  rw [hH_def, Subgroup.card_subtype]
  exact hzlv.symm.index_eq_card.symm.trans hzlu
 have hzwn : H ≤ U := by rintro x ⟨y, _, rfl⟩; exact y.property
 have hzpc : inlG.IsComplement' H := by
  rw [Subgroup.isComplement'_iff_card_mul_and_disjoint]
  refine ⟨?_, ?_⟩
  ·
   rw [hzjp, hzwm, hΓ_def, SemidirectProduct.card]
  ·
   rw [disjoint_iff]
   ext x
   simp only [Subgroup.mem_inf, Subgroup.mem_bot]
   refine ⟨?_, fun hx => by rw [hx]; exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩⟩
   rintro ⟨hx_inlG, ⟨y, hy_in, rfl⟩⟩
   have hy_in_subof : y ∈ inlG.subgroupOf U := hx_inlG
   have hzmn : Disjoint (inlG.subgroupOf U) H_in_U := hzlv.disjoint
   rw [disjoint_iff] at hzmn
   have : y ∈ (inlG.subgroupOf U) ⊓ H_in_U := ⟨hy_in_subof, hy_in⟩
   rw [hzmn, Subgroup.mem_bot] at this
   rw [this]; rfl
 have hzpp : inlG.IsComplement' inrA := by
  rw [hinlG_def, hinrA_def]
  exact Od.Is.Ch03.zfq φ
 have hΓ_finite : Finite Γ := by rw [hΓ_def]; infer_instance
 obtain ⟨n, hn_in_inlG, hn_conj⟩ :=
  Subgroup.IsComplement'.zfl hznw hzsw
   hzpp hzpc
 obtain ⟨g, rfl⟩ := hn_in_inlG
 refine ⟨g⁻¹ • α₀, ?_⟩
 intro a
 have hzwo : (a • (g⁻¹ • α₀) : Ω) = ((SemidirectProduct.inr a : Γ) *
   (SemidirectProduct.inl g : Γ)⁻¹) • α₀ := by
  rw [mul_smul, ← map_inv,
    IsCompatibleMulAction.zed h g⁻¹ α₀,
    IsCompatibleMulAction.zhv h a (g⁻¹ • α₀)]
 rw [hzwo]
 have hzul : (SemidirectProduct.inr a : Γ) * (SemidirectProduct.inl g : Γ)⁻¹ =
   (SemidirectProduct.inl g : Γ)⁻¹ *
    ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
     (SemidirectProduct.inl g : Γ)⁻¹) := by group
 rw [hzul, mul_smul]
 have hzwp : (SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
   (SemidirectProduct.inl g : Γ)⁻¹ ∈ H := by
  rw [← hn_conj]
  exact ⟨SemidirectProduct.inr a, ⟨a, rfl⟩, rfl⟩
 have hzzf : ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
   (SemidirectProduct.inl g : Γ)⁻¹) • α₀ = α₀ :=
  hzwn hzwp
 rw [hzzf]
 rw [← map_inv, IsCompatibleMulAction.zed h g⁻¹ α₀]
end Glauberman
section AInvariantSylow
variable {A : Type} [Group A] [Finite A] [Finite G]
theorem zhg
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
  ·
   rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
   refine ⟨(φ a) z, ⟨z, hz, rfl⟩, ?_⟩
   change MulAut.conj (φ a g) ((φ a) z) = (φ a) ((MulAut.conj g) z)
   simp [MulAut.conj_apply, map_mul, map_inv]
  ·
   rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
   refine ⟨(MulAut.conj g) z, ⟨z, hz, rfl⟩, ?_⟩
   change (φ a) ((MulAut.conj g) z) = MulAut.conj (φ a g) ((φ a) z)
   simp [MulAut.conj_apply, map_mul, map_inv]
 have hzbat : Nonempty (Sylow p G) := inferInstance
 have hzbax : Finite (Sylow p G) := inferInstance
 have hzmw : MulAction.IsPretransitive G (Sylow p G) := Sylow.isPretransitive_of_finite
 obtain ⟨P, hP_fix⟩ :=
  zbu (G := G) (A := A) (φ := φ) hCop hSolv (Ω := Sylow p G)
   hcompat hzmw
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
variable {A : Type} [Group A] [Finite A] [Finite G]
theorem zck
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
 have hzwq : MulAction.IsPretransitive ↥N Ω := by
  constructor
  intro ω₁ ω₂
  obtain ⟨n₁, hn₁, hω₁_eq⟩ := ω₁.property
  obtain ⟨n₂, hn₂, hω₂_eq⟩ := ω₂.property
  refine ⟨⟨n₂⁻¹ * n₁, N.mul_mem (N.inv_mem hn₂) hn₁⟩, ?_⟩
  apply Subtype.ext
  change ω₁.val * (n₂⁻¹ * n₁)⁻¹ = ω₂.val
  rw [hω₁_eq, hω₂_eq, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc n₁, mul_inv_cancel, one_mul]
 have hzbbj : Finite ↥N := Subtype.finite
 obtain ⟨ω₀, hω₀_fix⟩ :=
  zbu (G := ↥N) (A := A) (φ := hN_inv.restrict)
   hCop hSolv (Ω := Ω) hcompat hzwq
 refine ⟨ω₀.val, ω₀.property, ?_⟩
 intro a
 have := hω₀_fix a
 have h_eq : ((a • ω₀ : Ω) : G) = (φ a) ω₀.val := rfl
 rw [← h_eq, this]
theorem zcz
  {φ : A →* MulAut G}
  {N : Subgroup G} [N.Normal]
  (hCop : Nat.Coprime (Nat.card A) (Nat.card ↥N))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable ↥N)
  (hN_inv : IsAInvariant φ N) {g : G}
  (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
  ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
 obtain ⟨c, hc_coset, hc_fixed⟩ :=
  zck hCop hSolv hN_inv hg_fix
 exact ⟨c, hc_fixed, hc_coset⟩
theorem zx
  {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
  {N : Subgroup G} [N.Normal] (hN_inv : IsAInvariant φ N) {g : G}
  (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
  ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
 have hCopN : Nat.Coprime (Nat.card A) (Nat.card ↥N) :=
  hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card N)
 have hSolvN : Group.IsSolvable A ∨ Group.IsSolvable ↥N := by
  rcases hSolv with hA | hG
  ·
   exact Or.inl hA
  ·
   have := hG
   exact Or.inr inferInstance
 exact zcz
  hCopN hSolvN hN_inv hg_fix
end CosetFixed
section FrattiniAction
variable {A : Type} [Group A] [Finite A] [Finite G]
theorem zek
  {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
  (hziy : ∀ a : A, ∀ g : G, ∃ x ∈ (_root_.frattini G), (φ a) g = g * x) :
  ∀ a : A, ∀ g : G, (φ a) g = g := by
 set C : Subgroup G := fixedPointsOfMulAut φ with hC_def
 have hΦ_inv : IsAInvariant φ (_root_.frattini G) := IsAInvariant.frattini φ
 have hzzg : C ⊔ _root_.frattini G = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨c, hc_fix, hc_coset⟩ :=
   zx hCop hSolv hΦ_inv (fun a => hziy a g)
  obtain ⟨n, hn_in, hc_eq⟩ := hc_coset
  have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
  rw [hg_eq]
  refine Subgroup.mul_mem_sup ?_ ?_
  ·
   exact hc_fix
  ·
   exact Subgroup.inv_mem _ hn_in
 have : IsCoatomic (Subgroup G) := inferInstance
 have hC_top : C = ⊤ := frattini_nongenerating hzzg
 intro a g
 have hg_in_C : g ∈ C := by rw [hC_top]; exact Subgroup.mem_top g
 exact hg_in_C a
theorem zha
  {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hziy : ∀ a : A, ∀ g : G, ∃ x ∈ (_root_.frattini G), (φ a) g = g * x) :
  ∀ a : A, ∀ g : G, (φ a) g = g := by
 intro a g
 have : Group.IsSolvable ↥(Subgroup.zpowers a) := by
  let : CommGroup ↥(Subgroup.zpowers a) := IsCyclic.commGroup
  infer_instance
 have hcop' : Nat.Coprime (Nat.card ↥(Subgroup.zpowers a)) (Nat.card G) :=
  Nat.Coprime.coprime_dvd_left (Subgroup.card_subgroup_dvd_card _) hCop
 have hres := zek
  (φ := φ.comp (Subgroup.zpowers a).subtype) hcop' (Or.inl inferInstance)
  (fun b g' => hziy (b : A) g')
 exact hres ⟨a, Subgroup.mem_zpowers a⟩ g
end FrattiniAction
end Od.Is.Ch04
end
section
namespace Od.Is.Ch04
open scoped commutatorElement
variable {G : Type} [Group G]
section
private lemma zho (g a b : G) :
  g * ⁅a, b⁆ * g⁻¹ = ⁅g * a, b⁆ * ⁅b, g⁆ := by
 simp only [commutatorElement_def]
 group
theorem zg (H K : Subgroup G) :
  H ≤ Subgroup.normalizer (⁅H, K⁆ : Subgroup G) := by
 have key : ∀ h ∈ H, ∀ x ∈ (⁅H, K⁆ : Subgroup G),
   h * x * h⁻¹ ∈ (⁅H, K⁆ : Subgroup G) := by
  intro h hh x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
   rcases hy with ⟨h', hh', k, hk, rfl⟩
   rw [zho]
   refine Subgroup.mul_mem _ ?_ ?_
   ·
    exact Subgroup.commutator_mem_commutator (H.mul_mem hh hh') hk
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
theorem zd (H K : Subgroup G) :
  K ≤ Subgroup.normalizer (⁅H, K⁆ : Subgroup G) := by
 rw [Subgroup.commutator_comm]
 exact zg K H
theorem zbq {H K : Subgroup G} (hsup : H ⊔ K = ⊤) :
  (⁅H, K⁆ : Subgroup G).Normal := by
 refine Subgroup.normalizer_eq_top_iff.mp ?_
 rw [← top_le_iff, ← hsup]
 exact sup_le (zg H K)
  (zd H K)
lemma zcb (x y : G) :
  ⁅x, y⁆ ∈ _root_.commutator G := by
 rw [_root_.commutator_def]
 exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
private lemma zcg
  {P : Type} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
  (hP : IsPGroup p P) {M : Subgroup P} (hMax : IsCoatom M) : M.index = p := by
 have : Group.IsNilpotent P := hP.isNilpotent
 have hzil : M.Normal :=
  Subgroup.NormalizerCondition.normal_of_coatom M
   (Group.normalizerCondition_of_isNilpotent (G := P)) hMax
 have := hzil
 have hPQuot : IsPGroup p (P ⧸ M) := hP.to_quotient M
 obtain ⟨k, hk⟩ := hPQuot.exists_card_eq
 have h_idx : M.index = Nat.card (P ⧸ M) := Subgroup.index_eq_card _
 have hzum : M ≠ ⊤ := hMax.1
 have hk_pos : 1 ≤ k := by
  by_contra h
  push Not at h
  interval_cases k
  rw [pow_zero] at hk
  have hsub : Subsingleton (P ⧸ M) := Nat.card_eq_one_iff_unique.mp hk |>.1
  apply hzum
  rw [Subgroup.eq_top_iff']
  intro x
  have h1 : (QuotientGroup.mk x : P ⧸ M) = 1 := Subsingleton.elim _ _
  exact (QuotientGroup.eq_one_iff x).mp h1
 by_contra hzwr
 have hk_ne_1 : k ≠ 1 := fun h_eq => hzwr (by rw [h_idx, hk, h_eq, pow_one])
 have hk_ge_2 : 2 ≤ k := Nat.lt_of_le_of_ne hk_pos (Ne.symm hk_ne_1)
 have hp_dvd : p ∣ Nat.card (P ⧸ M) := by
  rw [hk]; exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk_pos)
 obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
 let H : Subgroup (P ⧸ M) := Subgroup.zpowers g
 have hzrm : Nat.card H = p := by rw [Nat.card_zpowers, hg_ord]
 have hp_lt : p < Nat.card (P ⧸ M) := by
  rw [hk]
  calc
   p = p^1 := (pow_one p).symm
   _ < p^k := by apply pow_lt_pow_right₀ hp.out.one_lt; omega
 have hzun : H ≠ ⊤ := by
  intro hH_top
  have hcard_eq : Nat.card H = Nat.card (P ⧸ M) := by
   rw [hH_top]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [hzrm] at hcard_eq
  omega
 have hzmc : H ≠ ⊥ := by
  intro hH_bot
  have : Nat.card H = 1 := Subgroup.card_eq_one.mpr hH_bot
  rw [hzrm] at this
  exact hp.out.one_lt.ne this.symm
 let H' : Subgroup P := H.comap (QuotientGroup.mk' M)
 have hzuo : M ≤ H' := by
  intro x hx
  change (QuotientGroup.mk' M) x ∈ H
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
  exact Subgroup.one_mem H
 have hzqu : H' < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro hzws
  apply hzun
  rw [Subgroup.eq_top_iff']
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hxH' : x ∈ H' := hzws ▸ Subgroup.mem_top x
  exact hxH'
 have hzup : M < H' := by
  rw [lt_iff_le_and_ne]
  refine ⟨hzuo, ?_⟩
  intro h_eq
  apply hzmc
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx_H
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  have hy_H' : y ∈ H' := hx_H
  rw [← h_eq] at hy_H'
  exact (QuotientGroup.eq_one_iff y).mpr hy_H'
 exact hzqu.ne (hMax.2 H' hzup)
private lemma zfe
  {P : Type} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
  (hP : IsPGroup p P) {M : Subgroup P} (hMax : IsCoatom M) :
  _root_.commutator P ≤ M := by
 have : Group.IsNilpotent P := hP.isNilpotent
 have hzil : M.Normal :=
  Subgroup.NormalizerCondition.normal_of_coatom M
   (Group.normalizerCondition_of_isNilpotent (G := P)) hMax
 have := hzil
 have h_idx : M.index = p := zcg hP hMax
 have hzke : Nat.card (P ⧸ M) = p := by
  rw [← Subgroup.index_eq_card]; exact h_idx
 have : Fact (Nat.card (P ⧸ M)).Prime := ⟨hzke ▸ hp.out⟩
 have : IsCyclic (P ⧸ M) := isCyclic_of_prime_card hzke
 rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
 let := IsCyclic.commGroup (α := P ⧸ M)
 exact ⟨⟨mul_comm⟩⟩
private lemma zfv
  {P : Type} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
  (hP : IsPGroup p P) {M : Subgroup P} (hMax : IsCoatom M) (x : P) :
  x^p ∈ M := by
 have : Group.IsNilpotent P := hP.isNilpotent
 have hzil : M.Normal :=
  Subgroup.NormalizerCondition.normal_of_coatom M
   (Group.normalizerCondition_of_isNilpotent (G := P)) hMax
 have := hzil
 have h_idx : M.index = p := zcg hP hMax
 have hzke : Nat.card (P ⧸ M) = p := by
  rw [← Subgroup.index_eq_card]; exact h_idx
 rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
 rw [← hzke]
 exact pow_card_eq_one'
theorem zbn
  {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) :
  _root_.commutator P ≤ frattini P := by
 refine le_iInf fun M => ?_
 refine le_iInf fun hM => ?_
 exact zfe hP hM
theorem zdp
  {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (x : P) :
  x^p ∈ frattini P := by
 refine Subgroup.mem_iInf.mpr fun M => Subgroup.mem_iInf.mpr fun hM => ?_
 exact zfv hP hM x
theorem zch
  {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
  {N : Subgroup P} [N.Normal] (hΦ : frattini P ≤ N) :
  Od.GroupTheory.IsElementaryAbelian p (P ⧸ N) := by
 refine ⟨?_, ?_⟩
 ·
  have hzuq : _root_.commutator P ≤ N :=
   le_trans (zbn hP) hΦ
  exact (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hzuq).is_comm.comm
 ·
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact hΦ (zdp hP x)
private lemma zhi {G : Type} [Group G] {M : Subgroup G}
  {p : ℕ} (hp : p.Prime) (h_idx : M.index = p) : IsCoatom M := by
 refine ⟨?_, ?_⟩
 ·
  intro h_top
  rw [h_top, Subgroup.index_top] at h_idx
  exact hp.one_lt.ne' h_idx.symm
 ·
  intro K hMK
  by_contra hzsy
  have hMK_le : M ≤ K := hMK.le
  have h_eq : M.relIndex K * K.index = M.index :=
   Subgroup.relIndex_mul_index hMK_le
  rw [h_idx] at h_eq
  have h_dvd : K.index ∣ p := by
   refine ⟨M.relIndex K, ?_⟩
   linarith [h_eq, Nat.mul_comm K.index (M.relIndex K)]
  rcases hp.eq_one_or_self_of_dvd _ h_dvd with h1 | hp_eq
  ·
   have hK_top : K = ⊤ := Subgroup.index_eq_one.mp h1
   exact hzsy hK_top
  ·
   rw [hp_eq] at h_eq
   have hzur : M.relIndex K = 1 := by
    have hp_pos : 0 < p := hp.pos
    have : M.relIndex K * p = 1 * p := by rw [h_eq, one_mul]
    exact Nat.eq_of_mul_eq_mul_right hp_pos this
   have hzzh : M = K := by
    have := Subgroup.relIndex_eq_one.mp hzur
    exact le_antisymm hMK_le this
   exact absurd hzzh (ne_of_lt hMK)
open scoped IsMulCommutative in
theorem zci
  {P : Type} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime] (_hP : IsPGroup p P)
  {N : Subgroup P} [N.Normal]
  (hN : Od.GroupTheory.IsElementaryAbelian p (P ⧸ N)) :
  frattini P ≤ N := by
 intro x hx_frat
 by_contra hx_notN
 have hzbbu : IsMulCommutative (P ⧸ N) := ⟨⟨hN.comm⟩⟩
 have hp_smul : ∀ a : Additive (P ⧸ N), (p : ℕ) • a = 0 := fun a => by
  apply Additive.toMul.injective
  show (p • a).toMul = (0 : Additive _).toMul
  rw [toMul_nsmul, toMul_zero]
  exact hN.pow_eq_one _
 have hMod : Module (ZMod p) (Additive (P ⧸ N)) := AddCommGroup.zmodModule hp_smul
 have hFree : Module.Free (ZMod p) (Additive (P ⧸ N)) :=
  @Module.Free.of_divisionRing (ZMod p) (Additive (P ⧸ N)) _ _ inferInstance
 have hProj : Module.Projective (ZMod p) (Additive (P ⧸ N)) := Module.Projective.of_free
 set xa : Additive (P ⧸ N) := Additive.ofMul ((x : P ⧸ N)) with hxa_def
 have hxa_ne_zero : xa ≠ 0 := by
  intro h_eq
  apply hx_notN
  have hzus : (x : P ⧸ N) = 1 := by
   have := congr_arg Additive.toMul h_eq
   rwa [toMul_ofMul, toMul_zero] at this
  exact (QuotientGroup.eq_one_iff x).mp hzus
 obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hxa_ne_zero
 let φ : (P ⧸ N) →* Multiplicative (ZMod p) :=
  AddMonoidHom.toMultiplicativeRight f.toAddMonoidHom
 let M_quot : Subgroup (P ⧸ N) := φ.ker
 let M : Subgroup P := M_quot.comap (QuotientGroup.mk' N)
 have hzmi : N ≤ M := by
  intro y hy
  change QuotientGroup.mk' N y ∈ M_quot
  change φ (QuotientGroup.mk' N y) = 1
  have hzmx : QuotientGroup.mk' N y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
  rw [hzmx, map_one]
 have hx_notM : x ∉ M := by
  intro hx_M
  apply hf
  have hx_in : φ ((x : P ⧸ N)) = 1 := hx_M
  change Multiplicative.ofAdd (f xa) = 1 at hx_in
  rwa [show (1 : Multiplicative (ZMod p)) = Multiplicative.ofAdd 0 from rfl,
     Multiplicative.ofAdd.injective.eq_iff] at hx_in
 have hf_range_top : LinearMap.range f = ⊤ := by
  have hzwt : LinearMap.range f ≠ ⊥ := fun h_bot => hf <| by
   have h_in : f xa ∈ LinearMap.range f := ⟨xa, rfl⟩
   rw [h_bot] at h_in
   exact (Submodule.mem_bot _).mp h_in
  rcases eq_bot_or_eq_top (LinearMap.range f) with h | h
  ·
   exact absurd h hzwt
  ·
   exact h
 have hφ_surj : Function.Surjective φ := by
  intro y
  have hzwu : y.toAdd ∈ LinearMap.range f := hf_range_top.symm ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := hzwu
  refine ⟨a.toMul, ?_⟩
  change Multiplicative.ofAdd (f (Additive.ofMul (a.toMul))) = y
  rw [ofMul_toMul, ha, ofAdd_toAdd]
 have hznx : M_quot.index = p := by
  have hzqv : Nat.card ((P ⧸ N) ⧸ M_quot) = p := by
   have e : ((P ⧸ N) ⧸ φ.ker) ≃* Multiplicative (ZMod p) :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
   rw [Nat.card_congr e.toEquiv]
   exact Nat.card_zmod p
  rw [Subgroup.index, hzqv]
 have hzut : M.index = p := by
  rw [show M = M_quot.comap (QuotientGroup.mk' N) from rfl]
  rw [Subgroup.index_comap_of_surjective _ QuotientGroup.mk_surjective]
  exact hznx
 have hzsz : IsCoatom M := zhi hp.out hzut
 have hfrat_le_M : frattini P ≤ M := frattini_le_coatom hzsz
 exact hx_notM (hfrat_le_M hx_frat)
theorem zcd
  {P : Type} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
  {N : Subgroup P} [N.Normal] :
  frattini P ≤ N ↔ Od.GroupTheory.IsElementaryAbelian p (P ⧸ N) :=
 ⟨zch hP,
  zci hP⟩
end
end Od.Is.Ch04
end
section
namespace Od.Is.Ch04
open scoped commutatorElement
variable {G : Type} [Group G]
section
private lemma zhq (x y : G) :
  y * x = ⁅y, x⁆ * x * y := by
 simp only [commutatorElement_def]
 group
lemma zfc
  (hC : _root_.commutator G ≤ Subgroup.center G) (x y : G) :
  y * x = x * y * ⁅y, x⁆ := by
 have hc : ⁅y, x⁆ ∈ Subgroup.center G :=
  hC (zcb y x)
 rw [zhq, mul_assoc]
 exact (Subgroup.mem_center_iff.mp hc (x * y)).symm
private lemma zbg
  (hC : _root_.commutator G ≤ Subgroup.center G) (x y z : G) :
  Commute ⁅y, x⁆ z := by
 have hc : ⁅y, x⁆ ∈ Subgroup.center G :=
  hC (zcb y x)
 exact (Subgroup.mem_center_iff.mp hc z).symm
private lemma zcq
  (hC : _root_.commutator G ≤ Subgroup.center G) (x y : G) (k : ℕ) :
  y^k * x = x * y^k * ⁅y, x⁆^k := by
 induction k with
 | zero => simp
 | succ j ih =>
  have hzzi : ⁅y, x⁆^j * y = y * ⁅y, x⁆^j :=
   (zbg hC x y y).pow_left j
  have step : y^(j+1) * x = x * y^(j+1) * ⁅y, x⁆^(j+1) := by
   rw [pow_succ y j, mul_assoc (y^j) y x,
     zfc hC x y]
   rw [show y^j * (x * y * ⁅y, x⁆) = y^j * x * y * ⁅y, x⁆ by ac_rfl]
   rw [ih]
   rw [show x * y^j * ⁅y, x⁆^j * y * ⁅y, x⁆ =
      x * y^j * (⁅y, x⁆^j * y) * ⁅y, x⁆ by ac_rfl, hzzi]
   rw [show x * y^j * (y * ⁅y, x⁆^j) * ⁅y, x⁆ =
      x * (y^j * y) * (⁅y, x⁆^j * ⁅y, x⁆) by ac_rfl]
   rw [← pow_succ y j, ← pow_succ ⁅y, x⁆ j]
  exact step
theorem zhf
  (hC : _root_.commutator G ≤ Subgroup.center G) (x y : G) (n : ℕ) :
  (x * y)^n = x^n * y^n * ⁅y, x⁆^(n * (n - 1) / 2) := by
 induction n with
 | zero => simp
 | succ k ih =>
  rw [pow_succ, ih]
  have h_xy : ⁅y, x⁆^(k * (k - 1) / 2) * (x * y) = (x * y) * ⁅y, x⁆^(k * (k - 1) / 2) :=
   ((zbg hC x y (x * y)).pow_left _)
  have h_ky : ⁅y, x⁆^k * y = y * ⁅y, x⁆^k :=
   ((zbg hC x y y).pow_left k)
  rw [show x^k * y^k * ⁅y, x⁆^(k * (k - 1) / 2) * (x * y) =
     x^k * y^k * (⁅y, x⁆^(k * (k - 1) / 2) * (x * y)) by ac_rfl, h_xy]
  rw [show x^k * y^k * (x * y * ⁅y, x⁆^(k * (k - 1) / 2)) =
     x^k * (y^k * x) * y * ⁅y, x⁆^(k * (k - 1) / 2) by ac_rfl,
    zcq hC x y k]
  rw [show x^k * (x * y^k * ⁅y, x⁆^k) * y * ⁅y, x⁆^(k * (k - 1) / 2) =
     x^k * x * y^k * (⁅y, x⁆^k * y) * ⁅y, x⁆^(k * (k - 1) / 2) by ac_rfl,
    h_ky]
  rw [show x^k * x * y^k * (y * ⁅y, x⁆^k) * ⁅y, x⁆^(k * (k - 1) / 2) =
     (x^k * x) * (y^k * y) * (⁅y, x⁆^k * ⁅y, x⁆^(k * (k - 1) / 2)) by ac_rfl]
  rw [← pow_succ x k, ← pow_succ y k, ← pow_add]
  congr 2
  rcases k with _ | j
  ·
   simp
  ·
   simp only [Nat.add_succ_sub_one, Nat.add_zero]
   have h1 : 2 ∣ (j+1) * j := by
    rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self j).two_dvd
   have h2 : 2 ∣ (j+1+1) * (j+1) := by
    rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self (j+1)).two_dvd
   obtain ⟨m, hm⟩ := h1
   obtain ⟨n, hn⟩ := h2
   have key : (j+1+1) * (j+1) = (j+1) * j + 2 * (j+1) := by ring
   rw [key, hm] at hn
   omega
end
end Od.Is.Ch04
end
section
namespace Od.Is.Ch04
open scoped commutatorElement
variable {G : Type} [Group G]
section
theorem zfh {H₁ H₂ H₃ N : Subgroup G} [N.Normal]
  (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N) (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) :
  ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
 set π : G →* G ⧸ N := QuotientGroup.mk' N with hπ
 have to_quot : ∀ {K : Subgroup G}, K ≤ N ↔ K.map π = ⊥ := by
  intro K
  rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]
  constructor
  ·
   intro h x hx
   rw [Subgroup.mem_comap, hπ, Subgroup.mem_bot, QuotientGroup.mk'_apply,
     QuotientGroup.eq_one_iff]
   exact h hx
  ·
   intro h x hx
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
theorem zga {G : Type} [Group G] [Finite G]
  {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hH : IsPGroup p H) :
  Od.Is.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H := by
 intro q hq
 obtain ⟨n, hn⟩ := (IsPGroup.iff_card (G := H)).mp hH
 rw [hn] at hq
 by_cases hn0 : n = 0
 ·
  simp [hn0] at hq
 ·
  rw [Nat.primeFactors_prime_pow hn0 Fact.out] at hq
  simpa using hq
theorem zfy {G : Type} [Group G] [Finite G]
  {p : ℕ} [Fact p.Prime] {H : Subgroup G}
  (hH : Od.Is.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H) :
  IsPGroup p H := by
 rw [IsPGroup.iff_card]
 exact ⟨(Nat.card H).primeFactorsList.length,
  Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {q} hq_prime hq_dvd => by
   have hq_pf : q ∈ (Nat.card H).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, Nat.card_pos.ne'⟩
   simpa using hH q hq_pf)⟩
theorem zdz {G : Type} [Group G] [Finite G]
  (p : ℕ) [Fact p.Prime] :
  Od.Is.Ch03.oPiCore ({p} : Set ℕ) G =
   Od.Is.Ch01.opCore p G := by
 apply le_antisymm
 ·
  exact Od.Is.Ch01.zda
   (zfy (Od.Is.Ch03.oPiCore.isPiGroup ({p} : Set ℕ)))
 ·
  exact Od.Is.Ch03.Subgroup.IsPiGroup.le_oPiCore
   (zga (Od.Is.Ch01.zs p G))
def actionCommutator {A G : Type} [Group A] [Group G] (φ : A →* MulAut G) : Subgroup G :=
 Subgroup.closure {x : G | ∃ g : G, ∃ a : A, x = g * (φ a) g⁻¹}
theorem _root_.Od.Is.Ch03.IsAInvariant.actionCommutator
  {A G : Type} [Group A] [Group G] (φ : A →* MulAut G) :
  Od.Is.Ch03.IsAInvariant φ (actionCommutator φ) := by
 apply Od.Is.Ch03.IsAInvariant.zeu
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
  ·
   exact MulAut.apply_inv_self (M := G) (φ b) g
  rw [show ((φ b)⁻¹ g)⁻¹ = (φ b)⁻¹ g⁻¹ from (map_inv ((φ b)⁻¹) g).symm,
    show φ (b⁻¹ * a * b) = (φ b)⁻¹ * (φ a) * (φ b) from by rw [map_mul, map_mul, map_inv],
    MulAut.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self, MulAut.apply_inv_self]
theorem zbc
  {A G : Type} [Group A] [Group G] (φ : A →* MulAut G) :
  (actionCommutator φ).map (SemidirectProduct.inl : G →* G ⋊[φ] A) =
   ⁅(SemidirectProduct.inl : G →* G ⋊[φ] A).range,
    (SemidirectProduct.inr : A →* G ⋊[φ] A).range⁆ := by
 rw [actionCommutator, MonoidHom.map_closure, Subgroup.commutator_def]
 congr 1
 ext y
 refine ⟨?_, ?_⟩
 ·
  rintro ⟨_, ⟨g, a, rfl⟩, rfl⟩
  refine ⟨SemidirectProduct.inl g, ⟨g, rfl⟩, SemidirectProduct.inr a, ⟨a, rfl⟩, ?_⟩
  exact SemidirectProduct.zce (φ := φ) g a
 ·
  rintro ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
  refine ⟨g * (φ a) g⁻¹, ⟨g, a, rfl⟩, ?_⟩
  exact (SemidirectProduct.zce (φ := φ) g a).symm
theorem zgf
  {A B G : Type} [Group A] [Group B] [Group G]
  (φ : A →* MulAut G) (i : B →* A) :
  (actionCommutator (φ.comp i)).map (SemidirectProduct.inl : G →* G ⋊[φ] A) =
   ⁅(SemidirectProduct.inl : G →* G ⋊[φ] A).range,
    ((SemidirectProduct.inr : A →* G ⋊[φ] A).comp i).range⁆ := by
 rw [actionCommutator, MonoidHom.map_closure, Subgroup.commutator_def]
 congr 1
 ext y
 refine ⟨?_, ?_⟩
 ·
  rintro ⟨_, ⟨g, b, rfl⟩, rfl⟩
  refine ⟨SemidirectProduct.inl g, ⟨g, rfl⟩,
   SemidirectProduct.inr (i b), ⟨b, rfl⟩, ?_⟩
  exact SemidirectProduct.zce (φ := φ) g (i b)
 ·
  rintro ⟨_, ⟨g, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  refine ⟨g * (φ (i b)) g⁻¹, ⟨g, b, rfl⟩, ?_⟩
  exact (SemidirectProduct.zce (φ := φ) g (i b)).symm
instance actionCommutator.normal {A G : Type} [Group A] [Group G] (φ : A →* MulAut G) :
  (actionCommutator φ).Normal := by
 refine Subgroup.Normal.of_map_injective
  (φ := (SemidirectProduct.inl : G →* G ⋊[φ] A)) SemidirectProduct.inl_injective ?_
 rw [zbc]
 exact zbq SemidirectProduct.zdh
theorem zhh {A G : Type} [Group A] [Group G]
  (φ : A →* MulAut G) (N : Subgroup G) :
  actionCommutator φ ≤ N ↔ ∀ a : A, ∀ g : G, (φ a) g * g⁻¹ ∈ N := by
 constructor
 ·
  intro h a g
  have h_gen : g * (φ a) g⁻¹ ∈ actionCommutator φ :=
   Subgroup.subset_closure ⟨g, a, rfl⟩
  have h_inv : (φ a) g * g⁻¹ = (g * (φ a) g⁻¹)⁻¹ := by
   rw [show (φ a) g⁻¹ = ((φ a) g)⁻¹ from map_inv (φ a) g]
   group
  rw [h_inv]
  exact Subgroup.inv_mem _ (h h_gen)
 ·
  intro h
  rw [actionCommutator, Subgroup.closure_le]
  rintro _ ⟨g, a, rfl⟩
  have h_form : g * (φ a) g⁻¹ = ((φ a) g * g⁻¹)⁻¹ := by
   rw [show (φ a) g⁻¹ = ((φ a) g)⁻¹ from map_inv (φ a) g]
   group
  rw [h_form]
  exact Subgroup.inv_mem _ (h a g)
theorem zdo {A G : Type} [Group A] [Group G]
  (φ : A →* MulAut G) (N : Subgroup G) :
  actionCommutator φ ≤ N ↔ ∀ a : A, ∀ g : G, g⁻¹ * (φ a) g ∈ N := by
 rw [zhh]
 constructor
 ·
  intro h a x
  have h' := h a x⁻¹
  rw [show (φ a) x⁻¹ = ((φ a) x)⁻¹ from map_inv (φ a) x] at h'
  have h_eq : ((φ a) x)⁻¹ * x⁻¹⁻¹ = (x⁻¹ * (φ a) x)⁻¹ := by group
  rw [h_eq] at h'
  simpa using Subgroup.inv_mem _ h'
 ·
  intro h a x
  have h' := h a x⁻¹
  rw [show (φ a) x⁻¹ = ((φ a) x)⁻¹ from map_inv (φ a) x] at h'
  have h_eq : x⁻¹⁻¹ * ((φ a) x)⁻¹ = ((φ a) x * x⁻¹)⁻¹ := by group
  rw [h_eq] at h'
  simpa using Subgroup.inv_mem _ h'
theorem zw {A G : Type} [Group A] [Group G]
  (φ : A →* MulAut G) :
  actionCommutator φ = ⊥ ↔ ∀ a : A, ∀ g : G, (φ a) g = g := by
 rw [eq_bot_iff, zdo]
 refine ⟨fun h a g => ?_, fun h a g => ?_⟩
 ·
  have hg := h a g
  rw [Subgroup.mem_bot, inv_mul_eq_one] at hg
  exact hg.symm
 ·
  rw [Subgroup.mem_bot, h a g, inv_mul_cancel]
def _root_.Od.Is.Ch03.IsAInvariant.toMulAutHom {A G : Type} [Group A] [Group G]
  {φ : A →* MulAut G} {H : Subgroup G}
  (hH : Od.Is.Ch03.IsAInvariant φ H) : A →* MulAut H where
 toFun a := {
  toFun := fun h => ⟨(φ a) h.val, hH.smul_mem a h.property⟩
  invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.zcc a h.property⟩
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
noncomputable def _root_.Od.Is.Ch03.IsAInvariant.quotientMulAutHom
  {A G : Type} [Group A] [Group G] {φ : A →* MulAut G}
  {N : Subgroup G} [N.Normal]
  (hN : Od.Is.Ch03.IsAInvariant φ N) : A →* MulAut (G ⧸ N) where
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
@[simp] lemma _root_.Od.Is.Ch03.IsAInvariant.zk
  {A G : Type} [Group A] [Group G] {φ : A →* MulAut G}
  {N : Subgroup G} [N.Normal]
  (hN : Od.Is.Ch03.IsAInvariant φ N) (a : A) (g : G) :
  (_root_.Od.Is.Ch03.IsAInvariant.quotientMulAutHom hN a)
    (QuotientGroup.mk' N g) =
   QuotientGroup.mk' N ((φ a) g) := rfl
@[simp] lemma _root_.Od.Is.Ch03.IsAInvariant.zz
  {A G : Type} [Group A] [Group G] {φ : A →* MulAut G}
  {N : Subgroup G} [N.Normal]
  (hN : Od.Is.Ch03.IsAInvariant φ N) (a : A) (g : G) :
  (_root_.Od.Is.Ch03.IsAInvariant.quotientMulAutHom hN a) (g : G ⧸ N) =
   ((φ a) g : G ⧸ N) := rfl
end
end Od.Is.Ch04
end
section
namespace Od.Is.Ch04
open scoped commutatorElement
variable {G : Type} [Group G]
section
theorem zo
  {A G : Type} [Group A] [Group G] [Finite A] [Finite G]
  {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) :
  Subgroup.fixedPointsOfMulAut φ ⊔ actionCommutator φ = ⊤ := by
 rw [eq_top_iff]
 intro g _
 have hN_inv : Od.Is.Ch03.IsAInvariant φ (actionCommutator φ) :=
  Od.Is.Ch03.IsAInvariant.actionCommutator φ
 have hg_fix : ∀ a : A, ∃ n ∈ actionCommutator φ, (φ a) g = g * n := by
  intro a
  refine ⟨g⁻¹ * (φ a) g, ?_, ?_⟩
  ·
   exact (zdo φ (actionCommutator φ)).mp le_rfl a g
  ·
   group
 obtain ⟨c, hc_fix, ⟨n, hn_mem, hc_eq⟩⟩ :=
  zx hCop hSolv hN_inv hg_fix
 have hc_mem : c ∈ Subgroup.fixedPointsOfMulAut φ := hc_fix
 have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
 rw [hg_eq]
 exact Subgroup.mul_mem_sup hc_mem ((actionCommutator φ).inv_mem hn_mem)
theorem zfj
  {A G : Type} [Group A] [Group G] [Finite A] [Finite G]
  {φ : A →* MulAut G}
  (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) :
  iterCommutator (SemidirectProduct.inl : G →* G ⋊[φ] A).range
          (SemidirectProduct.inr : A →* G ⋊[φ] A).range 2 =
  iterCommutator (SemidirectProduct.inl : G →* G ⋊[φ] A).range
          (SemidirectProduct.inr : A →* G ⋊[φ] A).range 1 := by
 set XG : Subgroup (G ⋊[φ] A) := (SemidirectProduct.inl : G →* G ⋊[φ] A).range
 set YA : Subgroup (G ⋊[φ] A) := (SemidirectProduct.inr : A →* G ⋊[φ] A).range
 have hzbbb : (⁅XG, YA⁆).Normal :=
  zbq SemidirectProduct.zdh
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
   rw [zo hCop hSolv]
   exact Subgroup.mem_top _
  rw [Subgroup.mem_sup_of_normal_right] at h_top
  obtain ⟨c, hc_fix, x, hx_ac, h_eq⟩ := h_top
  have h_fix : (φ a) c = c := hc_fix a
  have hzmd : Commute (SemidirectProduct.inl c : G ⋊[φ] A)
    (SemidirectProduct.inr a) := by
   change (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a =
     SemidirectProduct.inr a * SemidirectProduct.inl c
   have h_aut := SemidirectProduct.inl_aut (φ := φ) a c
   rw [h_fix] at h_aut
   have hzmy : (SemidirectProduct.inr a⁻¹ : G ⋊[φ] A) =
     (SemidirectProduct.inr a)⁻¹ := map_inv SemidirectProduct.inr a
   rw [hzmy] at h_aut
   rw [show (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a =
      (SemidirectProduct.inr a * SemidirectProduct.inl c * (SemidirectProduct.inr a)⁻¹) *
       SemidirectProduct.inr a from by rw [← h_aut]]
   group
  have hzmz : ⁅(SemidirectProduct.inl c : G ⋊[φ] A),
    SemidirectProduct.inr a⁆ = 1 :=
   commutatorElement_eq_one_iff_commute.mpr hzmd
  rw [← h_eq, map_mul SemidirectProduct.inl]
  have h_id : ⁅(SemidirectProduct.inl c * SemidirectProduct.inl x : G ⋊[φ] A),
    (SemidirectProduct.inr a : G ⋊[φ] A)⁆ =
    (SemidirectProduct.inl c : G ⋊[φ] A) *
     ⁅(SemidirectProduct.inl x : G ⋊[φ] A), SemidirectProduct.inr a⁆ *
     (SemidirectProduct.inl c)⁻¹ *
     ⁅(SemidirectProduct.inl c : G ⋊[φ] A), SemidirectProduct.inr a⁆ := by
   simp only [commutatorElement_def]
   group
  rw [h_id, hzmz, mul_one]
  rw [conjugate_commutatorElement]
  have hzuu : (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a *
    (SemidirectProduct.inl c)⁻¹ = SemidirectProduct.inr a := by
   rw [show (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inr a =
     SemidirectProduct.inr a * SemidirectProduct.inl c from hzmd]
   group
  rw [hzuu]
  have h_lift : (SemidirectProduct.inl c : G ⋊[φ] A) * SemidirectProduct.inl x *
    (SemidirectProduct.inl c)⁻¹ = SemidirectProduct.inl (c * x * c⁻¹) := by
   have h_inv : ((SemidirectProduct.inl c : G ⋊[φ] A))⁻¹ = SemidirectProduct.inl c⁻¹ :=
    (map_inv SemidirectProduct.inl c).symm
   rw [h_inv, ← map_mul, ← map_mul]
  rw [h_lift]
  have : (actionCommutator φ).Normal := actionCommutator.normal φ
  have hzwv : c * x * c⁻¹ ∈ actionCommutator φ :=
   ‹(actionCommutator φ).Normal›.conj_mem _ hx_ac c
  have hzzj : (SemidirectProduct.inl (c * x * c⁻¹) : G ⋊[φ] A) ∈ ⁅XG, YA⁆ := by
   have := zbc (φ := φ)
   rw [← this]
   exact ⟨c * x * c⁻¹, hzwv, rfl⟩
  exact Subgroup.commutator_mem_commutator hzzj ⟨a, rfl⟩
noncomputable def fittingProductHom {A G : Type} [CommGroup G] [Group A] [Fintype A]
  (φ : A →* MulAut G) : G →* G where
 toFun g := ∏ a : A, (φ a) g
 map_one' := by simp
 map_mul' x y := by
  simp_rw [map_mul]
  exact Finset.prod_mul_distrib
lemma zfp {A G : Type} [CommGroup G] [Group A] [Fintype A]
  {φ : A →* MulAut G} {c : G} (hc : ∀ a : A, (φ a) c = c) :
  fittingProductHom φ c = c ^ Nat.card A := by
 change ∏ a : A, (φ a) c = c ^ Nat.card A
 have h_eq : ∏ a : A, (φ a) c = ∏ _a : A, c :=
  Finset.prod_congr rfl (fun a _ => hc a)
 rw [h_eq, Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
lemma zfw {A G : Type} [CommGroup G] [Group A] [Fintype A]
  {φ : A →* MulAut G} (g : G) (a : A) :
  fittingProductHom φ ((φ a) g) = fittingProductHom φ g := by
 change ∏ b : A, (φ b) ((φ a) g) = ∏ b : A, (φ b) g
 have hzuv : ∀ b : A, (φ b) ((φ a) g) = (φ (b * a)) g := fun b => by
  rw [← MulAut.mul_apply, ← map_mul]
 rw [Finset.prod_congr (rfl : (Finset.univ : Finset A) = Finset.univ)
    (fun b _ => hzuv b)]
 exact Finset.prod_bijective (fun b => b * a) (Group.mulRight_bijective a)
  (fun b => by simp) (fun _ _ => rfl)
lemma zdx
  {A G : Type} [CommGroup G] [Group A] [Fintype A] (φ : A →* MulAut G) :
  actionCommutator φ ≤ (fittingProductHom φ).ker := by
 rw [actionCommutator, Subgroup.closure_le]
 rintro _ ⟨g, a, rfl⟩
 rw [SetLike.mem_coe, MonoidHom.mem_ker]
 have hzmy : (φ a) g⁻¹ = ((φ a) g)⁻¹ := map_inv (φ a) g
 rw [hzmy, map_mul, map_inv, zfw]
 exact mul_inv_cancel _
theorem zba
  {A G : Type} [CommGroup G] [Group A] [Finite A] [Finite G]
  (φ : A →* MulAut G) (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) :
  Subgroup.fixedPointsOfMulAut φ ⊓ actionCommutator φ = ⊥ := by
 rw [eq_bot_iff]
 intro c hc
 rw [Subgroup.mem_bot]
 obtain ⟨hc_fix, hc_ac⟩ := Subgroup.mem_inf.mp hc
 have hc_fixed : ∀ a : A, (φ a) c = c := hc_fix
 have : Fintype A := Fintype.ofFinite A
 have hc_ker : fittingProductHom φ c = 1 :=
  zdx φ hc_ac
 have hc_pow_A : c ^ Nat.card A = 1 := by
  rw [← zfp hc_fixed]; exact hc_ker
 have hc_pow_G : c ^ Nat.card G = 1 := pow_card_eq_one'
 have h_one : c = 1 := by
  have h_gcd : Nat.gcd (Nat.card A) (Nat.card G) = 1 := hCop
  have hzzk : orderOf c ∣ Nat.card A := orderOf_dvd_of_pow_eq_one hc_pow_A
  have hzzl : orderOf c ∣ Nat.card G := orderOf_dvd_of_pow_eq_one hc_pow_G
  have hzoj : orderOf c ∣ Nat.gcd (Nat.card A) (Nat.card G) :=
   Nat.dvd_gcd hzzk hzzl
  rw [h_gcd] at hzoj
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hzoj)
 exact h_one
end
end Od.Is.Ch04
end
section
namespace Od.Is.Ch06
open scoped IsMulCommutative
section
structure IsFrobeniusGroup (G : Type) [Group G] (N A : Subgroup G) : Prop where
 isNormal : N.Normal
 isComplement : Subgroup.IsComplement' N A
 ne_bot_kernel : N ≠ ⊥
 ne_bot_complement : A ≠ ⊥
 conj_frobenius : ∀ a ∈ A, a ≠ 1 → ∀ n ∈ N, n ≠ 1 → a * n * a⁻¹ ≠ n
end
end Od.Is.Ch06
end
section
namespace Od.BG.Ch1.S01
open Od.Is.Ch06
variable {A G : Type} [Group A] [Group G]
def zhm (φ : A →* MulAut G) : Subgroup G :=
 Subgroup.closure {g | ∃ Y : Subgroup A, (∃ a : A, Y ⊔ Subgroup.zpowers a = ⊤) ∧
  ∀ y ∈ Y, φ y g = g}
theorem zde
  {A : Type} {G : Type} [Group A] [Finite A] [IsMulCommutative A]
  [Group G] [Finite G] (φ : A →* MulAut G)
  (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) (hNC : ¬ IsCyclic A) :
  zhm φ = ⊤ :=
 OMAH.k2 A G φ hCop hNC
end Od.BG.Ch1.S01
end
section
namespace Od.GroupTheory
private theorem zfz
  {G : Type} [Group G] [Finite G] {C F : Subgroup G} [C.Normal]
  (hzla : ¬ C ≤ F) :
  ∃ K : Subgroup G, K.Normal ∧ K ≤ C ∧ ¬ K ≤ F ∧
   ∀ K' : Subgroup G, K'.Normal → K' ≤ K → ¬ K' ≤ F → K ≤ K' := by
 classical
 let S : Set (Subgroup G) := {K | K.Normal ∧ K ≤ C ∧ ¬ K ≤ F}
 have hS_fin : S.Finite := Set.toFinite S
 have hzqw : S.Nonempty := ⟨C, inferInstance, le_rfl, hzla⟩
 obtain ⟨K, hK_min⟩ := hS_fin.exists_minimal hzqw
 obtain ⟨⟨hzky, hzko, hzkf⟩, hzta⟩ := hK_min
 refine ⟨K, hzky, hzko, hzkf, ?_⟩
 intro K' hztb hK'_le hzpq
 have hzzm : K' ∈ S := ⟨hztb, hK'_le.trans hzko, hzpq⟩
 exact hzta hzzm hK'_le
private theorem zds
  {G : Type} [Group G] {K F : Subgroup G}
  (hzko : K ≤ Subgroup.centralizer (F : Set G)) :
  (K ⊓ F).subgroupOf K ≤ Subgroup.center K := by
 intro x hx
 rw [Subgroup.mem_center_iff]
 intro y
 apply Subtype.ext
 have hx_inf : (x : G) ∈ K ⊓ F := hx
 have hxF : (x : G) ∈ F := hx_inf.2
 have hyC : (y : G) ∈ Subgroup.centralizer (F : Set G) := hzko y.2
 exact (Subgroup.mem_centralizer_iff.mp hyC (x : G) hxF).symm
theorem zr
  {G : Type} [Group G] [Finite G] [Group.IsSolvable G] :
  Subgroup.centralizer ((Od.Is.Ch01.fitting G : Subgroup G) : Set G) ≤
   Od.Is.Ch01.fitting G := by
 classical
 set F : Subgroup G := Od.Is.Ch01.fitting G with hF_def
 set C : Subgroup G := Subgroup.centralizer (F : Set G) with hC_def
 have hzbbk : F.Normal := by
  dsimp [F]
  infer_instance
 have hzbbl : C.Normal := by
  dsimp [C]
  exact Subgroup.normal_centralizer
 by_contra hzla
 obtain ⟨K, hzky, hzko, hzkf, hK_min⟩ :=
  zfz (C := C) (F := F) hzla
 have hzzn : K.Normal := hzky
 have hzuw : K ≠ ⊥ := by
  intro hK_bot
  apply hzkf
  rw [hK_bot]
  exact bot_le
 have hcomm_lt : ⁅K, K⁆ < K := Group.IsSolvable.commutator_lt_of_ne_bot hzuw
 have hcomm_le_F : ⁅K, K⁆ ≤ F := by
  by_contra hcomm_not_le_F
  have hztc : K ≤ ⁅K, K⁆ :=
   hK_min ⁅K, K⁆ inferInstance (Subgroup.commutator_le_left K K) hcomm_not_le_F
  exact hcomm_lt.not_ge hztc
 let N : Subgroup K := (K ⊓ F).subgroupOf K
 have hzjs : N.Normal := by
  dsimp [N]
  infer_instance
 have hzpr : N ≤ Subgroup.center K := by
  dsimp [N]
  exact zds hzko
 have hcomm_K_le_N : commutator K ≤ N := by
  intro x hx
  have hx_map : (x : G) ∈ (commutator K).map K.subtype := ⟨x, hx, rfl⟩
  rw [Subgroup.map_subtype_commutator] at hx_map
  exact ⟨x.2, hcomm_le_F hx_map⟩
 have hquot_mul_comm : ∀ x y : K ⧸ N, x * y = y * x :=
  (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm_K_le_N).is_comm.comm
 have hquot_nilpotent : Group.IsNilpotent (K ⧸ N) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨1, ?_⟩
  rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_bot_iff_center_eq_top, eq_top_iff]
  intro q _
  rw [Subgroup.mem_center_iff]
  intro r
  exact hquot_mul_comm r q
 have hker_le_center : (QuotientGroup.mk' N).ker ≤ Subgroup.center K := by
  rw [QuotientGroup.ker_mk']
  exact hzpr
 have hzbau : Group.IsNilpotent K :=
  Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' N) hker_le_center
 have hzpd : K ≤ Od.Is.Ch01.fitting G :=
  Od.Is.Ch01.zbh
 apply hzkf
 simpa [F, hF_def] using hzpd
end Od.GroupTheory
end
section
open scoped commutatorElement
open scoped IsMulCommutative
namespace Od.GroupTheory
namespace IsPGroup
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Group R] [Finite R]
lemma _root_.IsCoatom.zez
  (hR : IsPGroup p R) {M : Subgroup R} (hM : IsCoatom M) : M.Normal := by
 have : Group.IsNilpotent R := hR.isNilpotent
 exact Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
private lemma zgm {M : Subgroup R} (hM : IsCoatom M) [M.Normal]
  (H' : Subgroup (R ⧸ M)) : H' = ⊥ ∨ H' = ⊤ := by
 set K : Subgroup R := H'.comap (QuotientGroup.mk' M) with hK_def
 have hMleK : M ≤ K := by
  intro x hx
  change (QuotientGroup.mk' M) x ∈ H'
  have hone : (QuotientGroup.mk' M) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
  rw [hone]; exact H'.one_mem
 rcases lt_or_eq_of_le hMleK with hMlt | hMeq
 ·
  right
  have hKtop : K = ⊤ := hM.2 K hMlt
  have hsurj := QuotientGroup.mk'_surjective M
  have hH'_eq : H' = K.map (QuotientGroup.mk' M) :=
   (Subgroup.map_comap_eq_self_of_surjective hsurj H').symm
  rw [hH'_eq, hKtop, Subgroup.map_top_of_surjective _ hsurj]
 ·
  left
  have hmap_eq : H' = K.map (QuotientGroup.mk' M) :=
   (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) H').symm
  rw [hmap_eq, ← hMeq]
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_bot]
  refine ⟨?_, fun h => ⟨1, M.one_mem, by rw [h, map_one]⟩⟩
  rintro ⟨x, hxM, rfl⟩
  exact (QuotientGroup.eq_one_iff x).mpr hxM
lemma _root_.IsCoatom.zer
  (hR : IsPGroup p R) {M : Subgroup R} (hM : IsCoatom M) :
  Nat.card (R ⧸ M) = p := by
 have hMnorm : M.Normal := hM.zez hR
 have hzww : IsPGroup p (R ⧸ M) := hR.to_quotient M
 have hntriv : Nontrivial (R ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
 obtain ⟨n, hn_card⟩ := IsPGroup.iff_card.mp hzww
 have hn_pos : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  ·
   exfalso
   have h1 : (1 : ℕ) < Nat.card (R ⧸ M) := Finite.one_lt_card_iff_nontrivial.mpr hntriv
   rw [hn_card] at h1
   simp at h1
  ·
   exact hpos
 have hp_dvd : p ∣ Nat.card (R ⧸ M) := by
  rw [hn_card]; exact dvd_pow_self p hn_pos.ne'
 obtain ⟨y, hy_order⟩ := exists_prime_orderOf_dvd_card' (G := R ⧸ M) p hp_dvd
 have hy_ne_one : y ≠ 1 := by
  intro hy_eq
  rw [hy_eq, orderOf_one] at hy_order
  exact hp.out.one_lt.ne' hy_order.symm
 have hzpowers_ne_bot : Subgroup.zpowers y ≠ ⊥ := by
  rw [Subgroup.zpowers_ne_bot]; exact hy_ne_one
 have hzpowers_top : Subgroup.zpowers y = ⊤ :=
  (zgm hM (Subgroup.zpowers y)).resolve_left hzpowers_ne_bot
 have hcard_eq : Nat.card (R ⧸ M) = Nat.card (Subgroup.zpowers y) := by
  rw [hzpowers_top]; exact (Subgroup.card_top).symm
 rw [hcard_eq, Nat.card_zpowers, hy_order]
theorem zhe
  (hR : IsPGroup p R) (x y : R) : ⁅x, y⁆ ∈ frattini R := by
 rw [frattini, Order.radical, Subgroup.mem_iInf]
 intro M
 rw [Subgroup.mem_iInf]
 intro hM
 have hMnorm : M.Normal := hM.zez hR
 have hcard : Nat.card (R ⧸ M) = p := hM.zer hR
 have : IsCyclic (R ⧸ M) := isCyclic_of_prime_card hcard
 suffices h : (QuotientGroup.mk' M) ⁅x, y⁆ = 1 by
  exact (QuotientGroup.eq_one_iff _).mp h
 rw [map_commutatorElement]
 exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
theorem zgz
  (hR : IsPGroup p R) (x : R) : x ^ p ∈ frattini R := by
 rw [frattini, Order.radical, Subgroup.mem_iInf]
 intro M
 rw [Subgroup.mem_iInf]
 intro hM
 have hMnorm : M.Normal := hM.zez hR
 have hcard : Nat.card (R ⧸ M) = p := hM.zer hR
 suffices h : (QuotientGroup.mk' M) (x ^ p) = 1 by
  exact (QuotientGroup.eq_one_iff _).mp h
 rw [map_pow, ← hcard]
 exact pow_card_eq_one'
theorem zen
  (hR : IsPGroup p R) (hFrat : frattini R = ⊥) :
  IsElementaryAbelian p R := by
 refine ⟨?_, ?_⟩
 ·
  intro x y
  have h : ⁅x, y⁆ ∈ frattini R := zhe hR x y
  rw [hFrat] at h
  have hzmx : ⁅x, y⁆ = 1 := Subgroup.mem_bot.mp h
  exact commutatorElement_eq_one_iff_mul_comm.mp hzmx
 ·
  intro x
  have h : x ^ p ∈ frattini R := zgz hR x
  rw [hFrat] at h
  exact Subgroup.mem_bot.mp h
end IsPGroup
end Od.GroupTheory
end
section
namespace Od.GroupTheory
variable (G : Type) [Group G]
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
 ·
  rintro ⟨g, hg, rfl⟩
  rw [← map_pow, hg, map_one]
 ·
  intro hh
  exact ⟨φ.symm h, by rw [← map_pow, hh, map_one], φ.apply_symm_apply h⟩
end Omega
open scoped commutatorElement
variable {p : ℕ}
end Od.GroupTheory
end
section
namespace Od.GroupTheory
variable {G : Type} [Group G]
section ClassTwoExponent
variable {K : Type} [Group K]
open scoped commutatorElement
private theorem zig (k : ℕ) :
  (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
 have h := Nat.choose_succ_succ' k 1
 rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_one_right] at h
 omega
private theorem zcs (x y : K)
  (hz : ⁅y, x⁆ ∈ Subgroup.center K) (n : ℕ) :
  y ^ n * x = ⁅y, x⁆ ^ n * x * y ^ n := by
 have hzc : ∀ g : K, ⁅y, x⁆ * g = g * ⁅y, x⁆ :=
  fun g => (Subgroup.mem_center_iff.mp hz g).symm
 have hbase : y * x = ⁅y, x⁆ * x * y := by
  rw [commutatorElement_def]; group
 have hycomm : ∀ j : ℕ, y * ⁅y, x⁆ ^ j = ⁅y, x⁆ ^ j * y :=
  fun j => (Commute.pow_right (show Commute y ⁅y, x⁆ from (hzc y).symm) j).eq
 induction n with
 | zero => simp
 | succ k ih =>
  calc
   y ^ (k + 1) * x
    = y * (y ^ k * x) := by rw [pow_succ']; group
   _ = y * (⁅y, x⁆ ^ k * x * y ^ k) := by rw [ih]
   _ = (y * ⁅y, x⁆ ^ k) * x * y ^ k := by group
   _ = (⁅y, x⁆ ^ k * y) * x * y ^ k := by rw [hycomm]
   _ = ⁅y, x⁆ ^ k * (y * x) * y ^ k := by group
   _ = ⁅y, x⁆ ^ k * (⁅y, x⁆ * x * y) * y ^ k := by rw [hbase]
   _ = ⁅y, x⁆ ^ (k + 1) * x * (y ^ (k + 1)) := by
     rw [pow_succ ⁅y, x⁆ k, pow_succ' y k]; simp only [mul_assoc]
theorem zdg
  (hcl : _root_.commutator K ≤ Subgroup.center K) (x y : K) (n : ℕ) :
  (x * y) ^ n = ⁅y, x⁆ ^ (n * (n - 1) / 2) * x ^ n * y ^ n := by
 have hz : ⁅y, x⁆ ∈ Subgroup.center K :=
  hcl (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
 have hzc : ∀ g : K, ⁅y, x⁆ * g = g * ⁅y, x⁆ :=
  fun g => (Subgroup.mem_center_iff.mp hz g).symm
 have hzpow : ∀ (j : ℕ) (g : K), Commute (⁅y, x⁆ ^ j) g :=
  fun j g => Commute.pow_left (hzc g) j
 induction n with
 | zero => simp
 | succ k ih =>
  have hexp : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := zig k
  calc
   (x * y) ^ (k + 1)
    = ⁅y, x⁆ ^ (k * (k - 1) / 2) * x ^ k * y ^ k * (x * y) := by rw [pow_succ, ih]
   _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * x ^ k * (y ^ k * x) * y := by group
   _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * x ^ k * (⁅y, x⁆ ^ k * x * y ^ k) * y := by
     rw [zcs x y hz k]
   _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * (x ^ k * ⁅y, x⁆ ^ k) * x * (y ^ k * y) := by group
   _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * (⁅y, x⁆ ^ k * x ^ k) * x * (y ^ k * y) := by
     rw [(hzpow k (x ^ k)).eq]
   _ = ⁅y, x⁆ ^ (k * (k - 1) / 2 + k) * (x ^ k * x) * (y ^ k * y) := by
     rw [pow_add]; group
   _ = ⁅y, x⁆ ^ ((k + 1) * (k + 1 - 1) / 2) * x ^ (k + 1) * y ^ (k + 1) := by
     rw [hexp, pow_succ x, pow_succ y]
theorem zey {p : ℕ} (hp_odd : Odd p)
  (hcl : _root_.commutator K ≤ Subgroup.center K) {x y : K}
  (hx : x ^ p = 1) (hy : y ^ p = 1) : (x * y) ^ p = 1 := by
 have hz : ⁅y, x⁆ ∈ Subgroup.center K :=
  hcl (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
 have hzp : ⁅y, x⁆ ^ p = 1 := by
  have h := zcs x y hz p
  rw [hy, one_mul, mul_one] at h
  nth_rewrite 1 [← one_mul x] at h
  exact (mul_right_cancel h).symm
 have hdvd : p ∣ p * (p - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hp_odd
  rw [show 2 * k + 1 - 1 = 2 * k by omega,
   Nat.mul_div_assoc _ (Dvd.intro k rfl : 2 ∣ 2 * k), Nat.mul_div_cancel_left k two_pos]
  exact Dvd.intro k rfl
 obtain ⟨m, hm⟩ := hdvd
 rw [zdg hcl, hx, hy, mul_one, mul_one, hm,
  pow_mul, hzp, one_pow]
end ClassTwoExponent
section Omega1ClassTwo
variable {K : Type} [Group K] {p : ℕ}
private def omega1OfClassLeTwo (K : Type) [Group K] (p : ℕ) (hp_odd : Odd p)
  (hcl : _root_.commutator K ≤ Subgroup.center K) : Subgroup K where
 carrier := {g : K | g ^ p = 1}
 mul_mem' := fun {x y} hx hy => zey hp_odd hcl hx hy
 one_mem' := one_pow p
 inv_mem' := fun {x} hx => by rw [Set.mem_ofPred_eq, inv_pow, hx, inv_one]
theorem Omega.zgv (hp_odd : Odd p)
  (hcl : _root_.commutator K ≤ Subgroup.center K) {g : K}
  (hg : g ∈ Omega K p 1) : g ^ p = 1 := by
 have hle : Omega K p 1 ≤ omega1OfClassLeTwo K p hp_odd hcl := by
  rw [Omega, Subgroup.closure_le]
  intro x hx
  change x ^ p = 1
  exact pow_one p ▸ hx
 simpa [omega1OfClassLeTwo] using hle hg
end Omega1ClassTwo
end Od.GroupTheory
end
section
namespace Od.BG.Ch1.S01
open Od.Is.Ch01
open Pointwise
section AInvariantHall
private abbrev HallSubgroups (π : Set ℕ) (G : Type) [Group G] :=
 {H : Subgroup G // Od.Is.Ch03.IsHallSubgroup π H}
private theorem zgs {G : Type} [Group G] (φ : MulAut G) (H : Subgroup G) :
  φ • H = H.map (φ : G →* G) := by
 rw [Subgroup.pointwise_smul_def]
 rfl
private theorem zgt {G : Type} [Group G] [Finite G]
  {π : Set ℕ} {H : Subgroup G} (φ : MulAut G)
  (hH : Od.Is.Ch03.IsHallSubgroup π H) :
  Od.Is.Ch03.IsHallSubgroup π (φ • H) := by
 rw [zgs]
 refine ⟨?_, ?_⟩
 ·
  have hcard :
    Nat.card ↥(H.map (φ : G →* G)) = Nat.card ↥H :=
   (Nat.card_congr (Subgroup.equivMapOfInjective H _ φ.injective).toEquiv).symm
  rw [hcard]
  exact hH.1
 ·
  have hidx : (H.map (φ : G →* G)).index = H.index :=
   Subgroup.index_map_equiv H φ
  rw [hidx]
  exact hH.2
private instance hallSubgroupsMulAutAction {G : Type} [Group G] [Finite G] (π : Set ℕ) :
  MulAction (MulAut G) (HallSubgroups π G) where
 smul φ H := ⟨φ • H.1, zgt φ H.2⟩
 one_smul H := by
  apply Subtype.ext
  change (1 : MulAut G) • H.1 = H.1
  simp
 mul_smul φ ψ H := by
  apply Subtype.ext
  change (φ * ψ) • H.1 = φ • (ψ • H.1)
  simp [mul_smul]
private instance hallSubgroupsConjAction {G : Type} [Group G] [Finite G] (π : Set ℕ) :
  MulAction G (HallSubgroups π G) :=
 MulAction.compHom (HallSubgroups π G) (MulAut.conj : G →* MulAut G)
private theorem zgn {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
  (π : Set ℕ) :
  MulAction.IsPretransitive G (HallSubgroups π G) := by
 constructor
 intro H K
 obtain ⟨g, hg⟩ :=
  Od.Is.Ch03.hall_C (G := G) (π := π) H.2 K.2
 refine ⟨g, ?_⟩
 apply Subtype.ext
 change MulAut.conj g • H.1 = K.1
 rw [zgs]
 exact hg
theorem zhl {G A : Type} [Group G] [Finite G] [Group.IsSolvable G]
  [Group A] [Finite A] {φ : A →* MulAut G}
  (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) (π : Set ℕ) :
  ∃ H : Subgroup G, Od.Is.Ch03.IsHallSubgroup π H ∧
   Od.Is.Ch03.IsAInvariant φ H := by
 let Ω := HallSubgroups π G
 let : MulAction A Ω := MulAction.compHom Ω φ
 have hΩ_nonempty : Nonempty Ω := by
  obtain ⟨H, hH⟩ := Od.Is.Ch03.zij (G := G) π
  exact ⟨⟨H, hH⟩⟩
 have hcompat : Od.Is.Ch04.IsCompatibleMulAction φ Ω := by
  intro a g H
  apply Subtype.ext
  change (φ a) • (MulAut.conj g • H.1) =
   MulAut.conj ((φ a) g) • ((φ a) • H.1)
  rw [← mul_smul, ← mul_smul]
  congr 1
  ext x
  simp [MulAut.conj_apply, map_mul, map_inv]
 obtain ⟨H, hH_fix⟩ :=
  Od.Is.Ch04.zbu
   (G := G) (A := A) (φ := φ) hCop (Or.inr inferInstance)
   (Ω := Ω) hcompat (zgn π)
 refine ⟨H.1, H.2, ?_⟩
 intro a
 exact congrArg Subtype.val (hH_fix a)
theorem zl
  {G A : Type} [CommGroup G] [Finite G] [Group.IsSolvable G]
  [Group A] [Finite A] {φ : A →* MulAut G}
  (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) :
  Subgroup.IsComplement' (Subgroup.fixedPointsOfMulAut φ)
   (Od.Is.Ch04.actionCommutator φ) := by
 have hsup : Subgroup.fixedPointsOfMulAut φ ⊔
   Od.Is.Ch04.actionCommutator φ = ⊤ :=
  Od.Is.Ch04.zo
   (φ := φ) hCop (Or.inr inferInstance)
 have hinf : Subgroup.fixedPointsOfMulAut φ ⊓
   Od.Is.Ch04.actionCommutator φ = ⊥ :=
  Od.Is.Ch04.zba φ hCop
 apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
 ·
  rw [disjoint_iff]
  exact hinf
 ·
  rw [Set.eq_univ_iff_forall]
  intro g
  have hg : g ∈ Subgroup.fixedPointsOfMulAut φ ⊔
    Od.Is.Ch04.actionCommutator φ := by
   rw [hsup]
   trivial
  rw [Subgroup.mem_sup_of_normal_right] at hg
  obtain ⟨c, hc, d, hd, hcd⟩ := hg
  exact ⟨c, hc, d, hd, hcd⟩
end AInvariantHall
end Od.BG.Ch1.S01
end
section
namespace Od.BG.Ch1.S01
open Od.Is.Ch01
open Pointwise
private theorem zfs
  {p : ℕ} {R : Type} [Group R]
  (hR : Od.GroupTheory.IsElementaryAbelian p R) :
  Od.GroupTheory.IsElementaryAbelian p (R ⧸ (⊥ : Subgroup R)) := by
 refine ⟨?_, ?_⟩
 ·
  intro a b
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup R) a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup R) b
  rw [← map_mul, hR.1 x y, map_mul]
 ·
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup R) a
  rw [← map_pow, hR.2 x, map_one]
theorem zbt
  {p : ℕ} [Fact p.Prime] {R : Type} [Group R] [Finite R]
  (hR : IsPGroup p R) :
  frattini R = ⊥ ↔ Od.GroupTheory.IsElementaryAbelian p R := by
 refine ⟨Od.GroupTheory.IsPGroup.zen hR,
  fun hElem => ?_⟩
 have hle : frattini R ≤ (⊥ : Subgroup R) :=
  (Od.Is.Ch04.zcd
   (P := R) (p := p) (N := (⊥ : Subgroup R)) hR).2
   (zfs hElem)
 exact le_antisymm hle bot_le
theorem zia {p : ℕ} [Fact p.Prime] {R : Type} [Group R] [Finite R]
  {A : Type} [Group A] [Finite A]
  (_hP : IsPGroup p R) {φ : A →* MulAut R}
  (hCop : Nat.Coprime (Nat.card A) (Nat.card R))
  (hziy : ∀ a : A, ∀ r : R, ∃ x ∈ _root_.frattini R, (φ a) r = r * x) :
  ∀ a : A, ∀ r : R, (φ a) r = r := by
 exact Od.Is.Ch04.zha hCop hziy
theorem zbj {p : ℕ} [Fact p.Prime]
  {H : Type} [Group H] [Finite H] (hH : IsPGroup p H)
  (f : MulAut H) (hcop : Nat.Coprime (orderOf f) p)
  (htriv : ∀ z : ℤ, ∀ r : H, ∃ x ∈ _root_.frattini H, (f ^ z) r = r * x) :
  f = 1 := by
 classical
 set B : Subgroup (MulAut H) := Subgroup.zpowers f with hB
 set ψ : ↥B →* MulAut H := B.subtype with hψ
 obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hH
 have hcop' : Nat.Coprime (Nat.card ↥B) (Nat.card H) := by
  rw [hB, Nat.card_zpowers, hn]
  exact Nat.Coprime.pow_right n hcop
 have htriv' : ∀ b : ↥B, ∀ r : H, ∃ x ∈ _root_.frattini H, (ψ b) r = r * x := by
  rintro ⟨b, hb⟩ r
  rw [hB, Subgroup.mem_zpowers_iff] at hb
  obtain ⟨z, rfl⟩ := hb
  exact htriv z r
 have hconc := zia hH (φ := ψ) hcop' htriv'
 ext r
 rw [MulAut.one_apply]
 exact hconc ⟨f, Subgroup.mem_zpowers f⟩ r
theorem zbl
  {G : Type} [Group G] [Finite G]
  {A : Type} [Group A] [Finite A]
  {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
  {N : Subgroup G} [N.Normal]
  (hN_inv : Od.Is.Ch03.IsAInvariant φ N)
  (hzwx : ∀ a : A, ∀ n ∈ N, (φ a) n = n)
  (hziy : ∀ a : A, ∀ g : G, ∃ x ∈ N, (φ a) g = g * x) :
  ∀ a : A, ∀ g : G, (φ a) g = g := by
 intro a g
 obtain ⟨c, hc_fix, hc_coset⟩ :=
  Od.Is.Ch04.zx hCop hSolv hN_inv
   (fun a' => hziy a' g)
 obtain ⟨n, hn_in, hc_eq⟩ := hc_coset
 have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
 rw [hg_eq, map_mul, hc_fix a, map_inv, hzwx a n hn_in]
end Od.BG.Ch1.S01
end
section
namespace Od.BG.Ch1.S03
open Od.Is.Ch06
theorem zef
  {G : Type} [Group G] {K R N : Subgroup G} [K.Normal] [N.Normal]
  (hC : Subgroup.IsComplement' K R) (hNK : N ≤ K) :
  Subgroup.IsComplement'
   (K.map (QuotientGroup.mk' N)) (R.map (QuotientGroup.mk' N)) := by
 apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
 ·
  rw [disjoint_iff]
  ext q
  constructor
  ·
   intro hq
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
     have hzwy : k⁻¹ * (k / r) = r⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul]
     rwa [hzwy] at hmem
    simpa using K.inv_mem hrinvK
   have hr_one : r = 1 := Subgroup.disjoint_def.mp hC.disjoint hrK hrR
   rw [← hrq, hr_one]
   simp
  ·
   intro hq
   rw [Subgroup.mem_bot] at hq
   rw [hq]
   exact Subgroup.one_mem _
 ·
  rw [Set.eq_univ_iff_forall]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg_top : g ∈ (K ⊔ R : Subgroup G) := by
   rw [hC.sup_eq_top]
   trivial
  rw [Subgroup.mem_sup_of_normal_left] at hg_top
  obtain ⟨k, hkK, r, hrR, hkr⟩ := hg_top
  refine ⟨QuotientGroup.mk k, ?_, QuotientGroup.mk r, ?_, ?_⟩
  ·
   exact Subgroup.mem_map.mpr ⟨k, hkK, rfl⟩
  ·
   exact Subgroup.mem_map.mpr ⟨r, hrR, rfl⟩
  ·
   change (QuotientGroup.mk k : G ⧸ N) * QuotientGroup.mk r = QuotientGroup.mk g
   rw [← QuotientGroup.mk_mul, hkr]
end Od.BG.Ch1.S03
end
section
namespace Od.BG.Ch1
open Od.Is
def hasPLengthOne (p : ℕ) (G : Type) [Group G] : Prop :=
 ¬ p ∣ Nat.card (G ⧸ Ch03.oPiPrimePiCore {p} G)
end Od.BG.Ch1
end
section
namespace Od.BG.Ch1
open Od.Is
variable {p : ℕ}
theorem zfu (G : Type) [Group G] [Finite G] :
  Nat.card (G ⧸ Ch03.oPiPrimePiCore ({p} : Set ℕ) G) =
   Nat.card ((G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) ⧸
    Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)) := by
 classical
 set K : Subgroup G := Ch03.oPiCore (({p} : Set ℕ)ᶜ) G with hK
 set q : G →* G ⧸ K := QuotientGroup.mk' K with hq
 have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective K
 have hKle : K ≤ Ch03.oPiPrimePiCore ({p} : Set ℕ) G :=
  Ch03.zcy ({p} : Set ℕ) G
 have hmap : (Ch03.oPiPrimePiCore ({p} : Set ℕ) G).map q
   = Ch03.oPiCore ({p} : Set ℕ) (G ⧸ K) := by
  rw [hq]
  exact Subgroup.map_comap_eq_self_of_surjective hsurj _
 refine Nat.card_congr ?_
 rw [← hmap]
 exact (QuotientGroup.quotientQuotientEquivQuotient K _ hKle).toEquiv.symm
theorem zbp (G : Type) [Group G] [Finite G] :
  hasPLengthOne p G ↔
   ¬ p ∣ Nat.card ((G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) ⧸
    Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)) := by
 rw [hasPLengthOne, zfu G]
theorem zct {G : Type} [Group G] [Finite G] (π : Set ℕ)
  {H : Subgroup G} [H.Normal] (hπH : Ch03.Subgroup.IsPiGroup π H) :
  Ch03.oPiCore π (G ⧸ H) = (Ch03.oPiCore π G).map (QuotientGroup.mk' H) := by
 classical
 set q : G →* G ⧸ H := QuotientGroup.mk' H with hq
 have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective H
 refine le_antisymm ?_ (Ch03.oPiCore.zgd _ q hsurj)
 set Kbar : Subgroup (G ⧸ H) := Ch03.oPiCore π (G ⧸ H) with hKbar
 have hKbarN : Kbar.Normal := by rw [hKbar]; infer_instance
 set N : Subgroup G := Kbar.comap q with hN
 have hzwz : N.Normal := by rw [hN]; infer_instance
 have hzxa : Ch03.Subgroup.IsPiGroup π Kbar := by rw [hKbar]; exact Ch03.oPiCore.isPiGroup _
 have hidx : N.index = Kbar.index := by
  rw [hN]; exact Subgroup.index_comap_of_surjective Kbar hsurj
 have hKpos : 0 < Kbar.index := Nat.card_pos
 have hcardN : Nat.card N = Nat.card H * Nat.card Kbar := by
  have key : Nat.card N * Kbar.index = (Nat.card H * Nat.card Kbar) * Kbar.index :=
   calc
    Nat.card N * Kbar.index = Nat.card N * N.index := by rw [hidx]
    _ = Nat.card G := Subgroup.card_mul_index N
    _ = Nat.card H * Nat.card (G ⧸ H) := (Subgroup.card_mul_index H).symm
    _ = Nat.card H * (Nat.card Kbar * Kbar.index) := by
       rw [← Subgroup.card_mul_index Kbar]
    _ = (Nat.card H * Nat.card Kbar) * Kbar.index := by ring
  exact Nat.eq_of_mul_eq_mul_right hKpos key
 have hNpi : Ch03.Subgroup.IsPiGroup π N := by
  intro r hr
  rw [hcardN, Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hr
  rcases Finset.mem_union.mp hr with h | h
  ·
   exact hπH r h
  ·
   exact hzxa r h
 have hNle : N ≤ Ch03.oPiCore π G := Ch03.Subgroup.IsPiGroup.le_oPiCore hNpi
 have hKN : Kbar = N.map q := (Subgroup.map_comap_eq_self_of_surjective hsurj Kbar).symm
 rw [hKN]; exact Subgroup.map_mono hNle
private theorem zeg {G : Type} [Group G] {H : Subgroup G}
  (hHp' : ¬ p ∣ Nat.card H) : Ch03.Subgroup.IsPiGroup (({p} : Set ℕ)ᶜ) H := by
 intro r hr
 have hrp : r ≠ p := fun h => hHp' (h ▸ Nat.dvd_of_mem_primeFactors hr)
 simpa using hrp
theorem zdq [Fact p.Prime] {G : Type} [Group G]
  [Finite G] {H : Subgroup G} [H.Normal] (hHp' : ¬ p ∣ Nat.card H)
  (hquot : hasPLengthOne p (G ⧸ H)) : hasPLengthOne p G := by
 classical
 rw [zbp] at hquot ⊢
 have hHle : H ≤ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G :=
  Ch03.Subgroup.IsPiGroup.le_oPiCore (zeg hHp')
 have hcorr : Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H)
   = (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G).map (QuotientGroup.mk' H) :=
  zct _ (zeg hHp')
 have hmapN : ((Ch03.oPiCore (({p} : Set ℕ)ᶜ) G).map (QuotientGroup.mk' H)).Normal :=
  Subgroup.Normal.map inferInstance (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
 have φ : ((G ⧸ H) ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H)) ≃*
   (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) :=
  (QuotientGroup.quotientMulEquivOfEq hcorr).trans
   (QuotientGroup.quotientQuotientEquivQuotient H _ hHle)
 have hOp : (Ch03.oPiCore ({p} : Set ℕ)
    ((G ⧸ H) ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H))).map φ
   = Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) :=
  Ch03.oPiCore.zcf ({p} : Set ℕ) φ
 have hcard_quot :
   Nat.card ((G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) ⧸
     Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G))
    = Nat.card (((G ⧸ H) ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H)) ⧸
     Ch03.oPiCore ({p} : Set ℕ) ((G ⧸ H) ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H))) := by
  change (Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)).index
    = (Ch03.oPiCore ({p} : Set ℕ)
      ((G ⧸ H) ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H))).index
  rw [← hOp]
  exact Subgroup.index_map_equiv _ φ
 rw [hcard_quot]; exact hquot
theorem zp {G : Type} [Group G] [Finite G]
  (h : Ch03.oPiCore (({p} : Set ℕ)ᶜ) G = ⊥) :
  Ch03.oPiPrimePiCore ({p} : Set ℕ) G = Ch03.oPiCore ({p} : Set ℕ) G := by
 have key : ∀ (M : Subgroup G) [M.Normal], M = ⊥ →
   Subgroup.comap (QuotientGroup.mk' M) (Ch03.oPiCore ({p} : Set ℕ) (G ⧸ M))
    = Ch03.oPiCore ({p} : Set ℕ) G := by
  intro M _ hM
  subst hM
  rw [show (QuotientGroup.mk' (⊥ : Subgroup G))
    = (QuotientGroup.quotientBot (G := G)).symm.toMonoidHom from rfl]
  rw [Subgroup.comap_equiv_eq_map_symm']
  simp only [MulEquiv.symm_symm]
  exact Ch03.oPiCore.zcf ({p} : Set ℕ) (QuotientGroup.quotientBot (G := G))
 exact key _ h
private theorem zcl [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {H : Subgroup G} (hHp : IsPGroup p ↥H) : Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H := by
 intro r hr
 have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
 obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hHp
 have hrdvd : r ∣ p ^ k := hk ▸ Nat.dvd_of_mem_primeFactors hr
 exact (Nat.prime_dvd_prime_iff_eq hrp Fact.out).mp (hrp.prime.dvd_of_dvd_pow hrdvd)
theorem zdt [Fact p.Prime] {G : Type} [Group G]
  [Finite G] {H : Subgroup G} [H.Normal] (hHp : IsPGroup p ↥H)
  (hOp' : Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H) = ⊥)
  (hquot : hasPLengthOne p (G ⧸ H)) : hasPLengthOne p G := by
 classical
 have hOp'G : Ch03.oPiCore (({p} : Set ℕ)ᶜ) G = ⊥ := by
  have hle : Ch03.oPiCore (({p} : Set ℕ)ᶜ) G ≤ H := by
   have h1 : (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G).map (QuotientGroup.mk' H)
     ≤ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (G ⧸ H) :=
    Ch03.oPiCore.zgd _ _ (QuotientGroup.mk'_surjective H)
   rw [hOp', le_bot_iff, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h1
   exact h1
  have hpgroup : IsPGroup p ↥(Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) :=
   hHp.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have hp_ndvd : ¬ p ∣ Nat.card ↥(Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) := fun hd =>
   (Ch03.oPiCore.isPiGroup _ p (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, Nat.card_pos.ne'⟩))
    (Set.mem_singleton p)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hpgroup
  have hk0 : k = 0 := by by_contra hk0; exact hp_ndvd (hk ▸ dvd_pow_self p hk0)
  exact Subgroup.card_eq_one.mp (by rw [hk, hk0, pow_zero])
 rw [hasPLengthOne, zp hOp'G]
 rw [hasPLengthOne, zp hOp'] at hquot
 have hHpi : Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H := zcl hHp
 have hHleOp : H ≤ Ch03.oPiCore ({p} : Set ℕ) G := Ch03.Subgroup.IsPiGroup.le_oPiCore hHpi
 have hcorr : Ch03.oPiCore ({p} : Set ℕ) (G ⧸ H)
   = (Ch03.oPiCore ({p} : Set ℕ) G).map (QuotientGroup.mk' H) :=
  zct _ hHpi
 have hmapN : ((Ch03.oPiCore ({p} : Set ℕ) G).map (QuotientGroup.mk' H)).Normal :=
  Subgroup.Normal.map inferInstance (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
 have φ : ((G ⧸ H) ⧸ Ch03.oPiCore ({p} : Set ℕ) (G ⧸ H)) ≃*
   (G ⧸ Ch03.oPiCore ({p} : Set ℕ) G) :=
  (QuotientGroup.quotientMulEquivOfEq hcorr).trans
   (QuotientGroup.quotientQuotientEquivQuotient H _ hHleOp)
 rw [(Nat.card_congr φ.toEquiv).symm]
 exact hquot
theorem zep [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {K : Subgroup G} [K.Normal]
  (hK : IsPGroup p ↥(K.map (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)))) :
  K ≤ Ch03.oPiPrimePiCore ({p} : Set ℕ) G := by
 classical
 set Op' : Subgroup G := Ch03.oPiCore (({p} : Set ℕ)ᶜ) G with hOp'
 have : (K.map (QuotientGroup.mk' Op')).Normal :=
  Subgroup.Normal.map inferInstance (QuotientGroup.mk' Op') (QuotientGroup.mk'_surjective Op')
 have hle : K.map (QuotientGroup.mk' Op') ≤ Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Op') :=
  Ch03.Subgroup.IsPiGroup.le_oPiCore (zcl hK)
 exact Subgroup.map_le_iff_le_comap.mp hle
theorem zgl [Fact p.Prime] {G : Type} [Group G] [Finite G] :
  IsPGroup p ↥((Ch03.oPiPrimePiCore ({p} : Set ℕ) G).map
   (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G))) := by
 have heq : (Ch03.oPiPrimePiCore ({p} : Set ℕ) G).map
    (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G))
   = Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) :=
  Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
 rw [heq]
 exact IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
  (fun {d} hd hdvd => Set.mem_singleton_iff.mp
   (Ch03.oPiCore.isPiGroup ({p} : Set ℕ) d
    (Nat.mem_primeFactors.mpr ⟨hd, hdvd, Nat.card_pos.ne'⟩))))
theorem zgp [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {H : Subgroup G} :
  (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G).subgroupOf H
   ≤ Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥H := by
 have : ((Ch03.oPiCore (({p} : Set ℕ)ᶜ) G).subgroupOf H).Normal :=
  Subgroup.Normal.comap inferInstance H.subtype
 refine Ch03.Subgroup.IsPiGroup.le_oPiCore ?_
 intro r hr
 have hcard : Nat.card ↥((Ch03.oPiCore (({p} : Set ℕ)ᶜ) G).subgroupOf H)
   ∣ Nat.card ↥(Ch03.oPiCore (({p} : Set ℕ)ᶜ) G) := by
  rw [← Subgroup.card_map_of_injective H.subtype_injective,
   Subgroup.subgroupOf_map_subtype]
  exact Subgroup.card_dvd_of_le inf_le_left
 exact Ch03.oPiCore.isPiGroup (({p} : Set ℕ)ᶜ) r
  (Nat.primeFactors_mono hcard Nat.card_pos.ne' hr)
theorem zfx [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {H : Subgroup G} :
  IsPGroup p ↥((Ch03.oPiPrimePiCore ({p} : Set ℕ) G ⊓ H).map
   (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G))) := by
 have hle : (Ch03.oPiPrimePiCore ({p} : Set ℕ) G ⊓ H).map
    (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G))
   ≤ (Ch03.oPiPrimePiCore ({p} : Set ℕ) G).map
    (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)) :=
  Subgroup.map_mono inf_le_left
 exact zgl.of_injective
  (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem zgk [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {H : Subgroup G} :
  (Ch03.oPiPrimePiCore ({p} : Set ℕ) G).subgroupOf H
   ≤ Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥H := by
 classical
 have hKnorm : ((Ch03.oPiPrimePiCore ({p} : Set ℕ) G).subgroupOf H).Normal :=
  Subgroup.Normal.comap inferInstance H.subtype
 apply zep
 set A : Subgroup G := Ch03.oPiPrimePiCore ({p} : Set ℕ) G ⊓ H with hAdef
 have hAH : A ≤ H := inf_le_right
 set gA : ↥A →* G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G :=
  (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)).comp A.subtype with hgA
 set fA : ↥A →* ↥H ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥H :=
  (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥H)).comp (Subgroup.inclusion hAH) with hfA
 have hgA_range : gA.range = A.map (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)) := by
  rw [hgA, MonoidHom.range_comp, Subgroup.range_subtype]
 have hgA_pg : IsPGroup p ↥gA.range := by rw [hgA_range]; exact zfx
 have hfA_range : fA.range
   = ((Ch03.oPiPrimePiCore ({p} : Set ℕ) G).subgroupOf H).map
     (QuotientGroup.mk' (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥H)) := by
  rw [hfA, MonoidHom.range_comp, Subgroup.inclusion_range, hAdef,
   Subgroup.inf_subgroupOf_right]
 have hker_le : gA.ker ≤ fA.ker := by
  intro a ha
  rw [hgA, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
   QuotientGroup.eq_one_iff] at ha
  rw [hfA, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
   QuotientGroup.eq_one_iff]
  apply zgp
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_inclusion]
  exact ha
 rw [← hfA_range]
 have hcard_dvd : Nat.card ↥fA.range ∣ Nat.card ↥gA.range := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange fA).toEquiv,
   ← Nat.card_congr (QuotientGroup.quotientKerEquivRange gA).toEquiv]
  exact Subgroup.index_dvd_of_le hker_le
 obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hgA_pg
 rw [hn] at hcard_dvd
 obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Fact.out).mp hcard_dvd
 exact IsPGroup.of_card hm
theorem zhk [Fact p.Prime] {G : Type} [Group G] [Finite G]
  (hpl : hasPLengthOne p G) (H : Subgroup G) : hasPLengthOne p ↥H := by
 rw [hasPLengthOne] at hpl ⊢
 have hchain : (Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥H).index
   ∣ (Ch03.oPiPrimePiCore ({p} : Set ℕ) G).index :=
  dvd_trans (Subgroup.index_dvd_of_le zgk)
   (Subgroup.relIndex_dvd_index_of_normal (Ch03.oPiPrimePiCore ({p} : Set ℕ) G) H)
 exact fun hdvd => hpl (dvd_trans hdvd hchain)
theorem zhx {A B : Type} [Group A] [Group B] [Finite A] [Finite B] (π : Set ℕ) :
  Ch03.oPiCore π (A × B) = (Ch03.oPiCore π A).prod (Ch03.oPiCore π B) := by
 classical
 have hfst : Function.Surjective (MonoidHom.fst A B) := fun a => ⟨(a, 1), rfl⟩
 have hsnd : Function.Surjective (MonoidHom.snd A B) := fun b => ⟨(1, b), rfl⟩
 refine le_antisymm ?_ ?_
 ·
  rw [Subgroup.le_prod_iff]
  refine ⟨?_, ?_⟩
  ·
   have : ((Ch03.oPiCore π (A × B)).map (MonoidHom.fst A B)).Normal :=
    Subgroup.Normal.map inferInstance (MonoidHom.fst A B) hfst
   refine Ch03.Subgroup.IsPiGroup.le_oPiCore (fun r hr => ?_)
   exact Ch03.oPiCore.isPiGroup π r
    (Nat.primeFactors_mono (Subgroup.card_map_dvd _ _) Nat.card_pos.ne' hr)
  ·
   have : ((Ch03.oPiCore π (A × B)).map (MonoidHom.snd A B)).Normal :=
    Subgroup.Normal.map inferInstance (MonoidHom.snd A B) hsnd
   refine Ch03.Subgroup.IsPiGroup.le_oPiCore (fun r hr => ?_)
   exact Ch03.oPiCore.isPiGroup π r
    (Nat.primeFactors_mono (Subgroup.card_map_dvd _ _) Nat.card_pos.ne' hr)
 ·
  refine Ch03.Subgroup.IsPiGroup.le_oPiCore (fun r hr => ?_)
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
   Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hr
  rcases Finset.mem_union.mp hr with h | h
  ·
   exact Ch03.oPiCore.isPiGroup π r h
  ·
   exact Ch03.oPiCore.isPiGroup π r h
theorem zv [Fact p.Prime] {G G' : Type} [Group G] [Finite G]
  [Group G'] [Finite G'] (e : G ≃* G') (h : hasPLengthOne p G) : hasPLengthOne p G' := by
 rw [zbp] at h ⊢
 have hmapN : (Ch03.oPiCore (({p} : Set ℕ)ᶜ) G).map e = Ch03.oPiCore (({p} : Set ℕ)ᶜ) G' :=
  Ch03.oPiCore.zcf _ e
 let ē := QuotientGroup.congr _ _ e hmapN
 have hmapO : (Ch03.oPiCore ({p} : Set ℕ) (G ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G)).map ē
   = Ch03.oPiCore ({p} : Set ℕ) (G' ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) G') :=
  Ch03.oPiCore.zcf _ ē
 rw [← Nat.card_congr (QuotientGroup.congr _ _ ē hmapO).toEquiv]
 exact h
noncomputable def zft {A B : Type} [Group A] [Group B]
  (H : Subgroup A) [H.Normal] (K : Subgroup B) [K.Normal] :
  (A × B) ⧸ H.prod K ≃* (A ⧸ H) × (B ⧸ K) := by
 have hker : ((QuotientGroup.mk' H).prodMap (QuotientGroup.mk' K)).ker = H.prod K := by
  rw [MonoidHom.ker_prodMap, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
 have hsurj : Function.Surjective ⇑((QuotientGroup.mk' H).prodMap (QuotientGroup.mk' K)) := by
  rw [MonoidHom.coe_prodMap]
  exact (QuotientGroup.mk'_surjective H).prodMap (QuotientGroup.mk'_surjective K)
 exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
  (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)
theorem zhz [Fact p.Prime] {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
  (hA : hasPLengthOne p A) (hB : hasPLengthOne p B) : hasPLengthOne p (A × B) := by
 rw [zbp] at hA hB ⊢
 have e1 : (A × B) ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (A × B) ≃*
   (A ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) A) × (B ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) B) :=
  (QuotientGroup.quotientMulEquivOfEq (zhx _)).trans (zft _ _)
 have hmapO : (Ch03.oPiCore ({p} : Set ℕ) ((A × B) ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) (A × B))).map e1
   = Ch03.oPiCore ({p} : Set ℕ)
     ((A ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) A) × (B ⧸ Ch03.oPiCore (({p} : Set ℕ)ᶜ) B)) :=
  Ch03.oPiCore.zcf _ e1
 let Φ := (QuotientGroup.congr _ _ e1 hmapO).trans
  ((QuotientGroup.quotientMulEquivOfEq (zhx ({p} : Set ℕ))).trans
   (zft _ _))
 rw [Nat.card_congr Φ.toEquiv, Nat.card_prod]
 exact fun hd => ((Nat.Prime.dvd_mul Fact.out).mp hd).elim hA hB
theorem zgo [Fact p.Prime] {G : Type} [Group G] [Finite G]
  {H N : Subgroup G} [H.Normal] [N.Normal] (hHN : H ⊓ N = ⊥)
  (hH : hasPLengthOne p (G ⧸ H)) (hN : hasPLengthOne p (G ⧸ N)) : hasPLengthOne p G := by
 have hker : ((QuotientGroup.mk' H).prod (QuotientGroup.mk' N)).ker = ⊥ := by
  rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']; exact hHN
 have hinj : Function.Injective ⇑((QuotientGroup.mk' H).prod (QuotientGroup.mk' N)) :=
  (MonoidHom.ker_eq_bot_iff _).mp hker
 have hrange : hasPLengthOne p ↥((QuotientGroup.mk' H).prod (QuotientGroup.mk' N)).range :=
  zhk (zhz hH hN) _
 exact zv (MonoidHom.ofInjective hinj).symm hrange
end Od.BG.Ch1
end
section
namespace Od.BG.Ch1.S03f
open scoped commutatorElement
theorem zdu {G : Type} [Group G] [Finite G]
  {p : ℕ} (hp : p.Prime) (h : Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) G = ⊥) :
  Od.Is.Ch01.fitting G = Od.Is.Ch01.opCore p G := by
 have : Fact p.Prime := ⟨hp⟩
 refine le_antisymm ?_ (Od.Is.Ch01.zdl ⟨p, hp⟩ G)
 rw [Od.Is.Ch01.zby]
 refine iSup_le (fun q => ?_)
 have : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
 by_cases hq : (q : ℕ) = p
 ·
  subst hq; exact le_refl _
 ·
  have hle : Od.Is.Ch01.opCore (q : ℕ) G
    ≤ Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) G := by
   refine Od.Is.Ch03.Subgroup.IsPiGroup.le_oPiCore ?_
   intro r hr
   obtain ⟨nq, hnq⟩ := (Od.Is.Ch01.zs (q : ℕ) G).exists_card_eq
   rw [hnq] at hr
   have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
   have hrq : r = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq hrp Fact.out).mp
    (hrp.dvd_of_dvd_pow (Nat.mem_primeFactors.mp hr).2.1)
   simp [hrq, hq]
  rw [h] at hle
  exact le_trans hle bot_le
theorem zdk {p : ℕ} [hp : Fact p.Prime]
  {W : Type} [Group W] [Finite W]
  (h : ∀ w : W, ¬ p ∣ orderOf w → w = 1) : IsPGroup p W := by
 intro g
 refine ⟨(orderOf g).factorization p, h _ ?_⟩
 have ho : orderOf g ≠ 0 := (orderOf_pos g).ne'
 have hdvd : p ^ (orderOf g).factorization p ∣ orderOf g := Nat.ordProj_dvd _ _
 rw [orderOf_pow g, Nat.gcd_eq_right hdvd]
 exact hp.out.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp.out ho)
theorem zfd {Hb : Type} [Group Hb] [Finite Hb] :
  ((_root_.frattini ↥(Od.Is.Ch01.fitting Hb)).map
   (Od.Is.Ch01.fitting Hb).subtype).Characteristic := by
 set V : Subgroup Hb := Od.Is.Ch01.fitting Hb with hVdef
 have hVchar : V.Characteristic := by rw [hVdef]; infer_instance
 rw [Subgroup.characteristic_iff_map_le]
 intro φ y hy
 rw [Subgroup.mem_map] at hy ⊢
 obtain ⟨x, hxPhi, rfl⟩ := hy
 rw [Subgroup.mem_map] at hxPhi
 obtain ⟨k, hkfr, rfl⟩ := hxPhi
 have hVmap : V.map φ.toMonoidHom = V := Subgroup.characteristic_iff_map_eq.mp hVchar φ
 set ψ : ↥V ≃* ↥V := (φ.subgroupMap V).trans (MulEquiv.subgroupCongr hVmap) with hψ
 have hψk : ψ k ∈ _root_.frattini ↥V := by
  have hmap := Subgroup.characteristic_iff_map_eq.mp (frattini_characteristic (G := ↥V)) ψ
  rw [← hmap]; exact Subgroup.mem_map_of_mem _ hkfr
 exact ⟨ψ k, hψk, rfl⟩
theorem zdc
  {p : ℕ} [hp : Fact p.Prime] {Hb : Type} [Group Hb] [Finite Hb] [Group.IsSolvable Hb]
  (hVp : IsPGroup p ↥(Od.Is.Ch01.fitting Hb))
  [hzbbv : ((_root_.frattini ↥(Od.Is.Ch01.fitting Hb)).map
   (Od.Is.Ch01.fitting Hb).subtype).Normal] :
  Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ)
   (Hb ⧸ ((_root_.frattini ↥(Od.Is.Ch01.fitting Hb)).map
    (Od.Is.Ch01.fitting Hb).subtype)) = ⊥ := by
 classical
 set V : Subgroup Hb := Od.Is.Ch01.fitting Hb with hVdef
 have hVnorm : V.Normal := by rw [hVdef]; infer_instance
 set Phi : Subgroup Hb := (_root_.frattini ↥V).map V.subtype with hzrn
 set Ō : Subgroup (Hb ⧸ Phi) := Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) (Hb ⧸ Phi) with hOdef
 set W : Subgroup Hb := Ō.comap (QuotientGroup.mk' Phi) with hWdef
 set Vbar : Subgroup (Hb ⧸ Phi) := V.map (QuotientGroup.mk' Phi) with hzna
 have hzbbm : Vbar.Normal :=
  hzna ▸ hVnorm.map (QuotientGroup.mk' Phi) (QuotientGroup.mk'_surjective Phi)
 have hVbarP : IsPGroup p ↥Vbar :=
  hzna ▸ hVp.of_surjective (MonoidHom.subgroupMap (QuotientGroup.mk' Phi) V)
   (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' Phi) V)
 have hO_p' : ¬ p ∣ Nat.card ↥Ō := by
  intro hd
  have hmem := Od.Is.Ch03.oPiCore.isPiGroup (G := Hb ⧸ Phi) ({p}ᶜ : Set ℕ) p
   (Nat.mem_primeFactors.mpr ⟨hp.out, hd, Nat.card_pos.ne'⟩)
  simp at hmem
 have hcop : Nat.Coprime (Nat.card ↥Vbar) (Nat.card ↥Ō) := by
  obtain ⟨k, hk⟩ := hVbarP.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_left k (hp.out.coprime_iff_not_dvd.mpr hO_p')
 have hcomm_bot : (⁅Vbar, Ō⁆ : Subgroup (Hb ⧸ Phi)) = ⊥ := by
  have hle : (⁅Vbar, Ō⁆ : Subgroup (Hb ⧸ Phi)) ≤ Vbar ⊓ Ō := Subgroup.commutator_le_inf Vbar Ō
  rw [(Subgroup.disjoint_of_coprime_natCard hcop).eq_bot] at hle
  exact le_bot_iff.mp hle
 have hztd : (⁅V, W⁆ : Subgroup Hb) ≤ Phi := by
  rw [Subgroup.commutator_le]
  intro v hv w hw
  have hmv : QuotientGroup.mk' Phi v ∈ Vbar := hzna ▸ Subgroup.mem_map_of_mem _ hv
  have hmw : QuotientGroup.mk' Phi w ∈ Ō := (Subgroup.mem_comap).mp hw
  have hmem : QuotientGroup.mk' Phi ⁅v, w⁆ ∈ (⊥ : Subgroup (Hb ⧸ Phi)) := by
   rw [← hcomm_bot, map_commutatorElement]
   exact Subgroup.commutator_mem_commutator hmv hmw
  rw [Subgroup.mem_bot] at hmem
  have hker : ⁅v, w⁆ ∈ (QuotientGroup.mk' Phi).ker := MonoidHom.mem_ker.mpr hmem
  rwa [QuotientGroup.ker_mk'] at hker
 have hWp' : ∀ w : ↥W, ¬ p ∣ orderOf w → w = 1 := by
  rintro ⟨g, hgW⟩ hg_p'
  have hord_eq : orderOf (⟨g, hgW⟩ : ↥W) = orderOf g :=
   (orderOf_injective W.subtype (Subgroup.subtype_injective W) ⟨g, hgW⟩).symm
  rw [hord_eq] at hg_p'
  set f : MulAut ↥V := MulAut.conjNormal (G := Hb) (H := V) g with hf
  have hf_ord : orderOf f ∣ orderOf g := by
   apply orderOf_dvd_of_pow_eq_one
   rw [hf, ← map_pow, pow_orderOf_eq_one, map_one]
  have hf_p' : ¬ p ∣ orderOf f := fun hd => hg_p' (hd.trans hf_ord)
  have hfcop : Nat.Coprime (orderOf f) p := (hp.out.coprime_iff_not_dvd.mpr hf_p').symm
  have hftriv : ∀ z : ℤ, ∀ r : ↥V, ∃ x ∈ _root_.frattini ↥V, (f ^ z) r = r * x := by
   intro z r
   refine ⟨r⁻¹ * (f ^ z) r, ?_, by group⟩
   set x : ↥V := r⁻¹ * (f ^ z) r with hx
   have hcoe : ((f ^ z) r : Hb) = (g ^ z) * (r : Hb) * (g ^ z)⁻¹ := by
    rw [hf, ← map_zpow MulAut.conjNormal g z, MulAut.conjNormal_apply]
   have hxcoe : (x : Hb) = ⁅(r : Hb)⁻¹, g ^ z⁆ := by
    rw [hx, Subgroup.coe_mul, Subgroup.coe_inv, hcoe, commutatorElement_def]; group
   have hmemVW : ⁅(r : Hb)⁻¹, g ^ z⁆ ∈ (⁅V, W⁆ : Subgroup Hb) :=
    Subgroup.commutator_mem_commutator (V.inv_mem r.2) (W.zpow_mem hgW z)
   have hxPhi : (x : Hb) ∈ Phi := by rw [hxcoe]; exact hztd hmemVW
   obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxPhi
   rw [Subgroup.coe_subtype] at hyx
   have hyx' : y = x := Subtype.coe_injective hyx
   rwa [hyx'] at hy
  have hf1 : f = 1 :=
   Od.BG.Ch1.S01.zbj hVp f hfcop hftriv
  have hg_cent : g ∈ Subgroup.centralizer (V : Set Hb) := by
   rw [Subgroup.mem_centralizer_iff]
   intro v hv
   have h1 : ((MulAut.conjNormal (G := Hb) (H := V) g) ⟨v, hv⟩ : Hb) = v := by
    rw [show (MulAut.conjNormal (G := Hb) (H := V) g) = f from hf.symm, hf1, MulAut.one_apply]
   rw [MulAut.conjNormal_apply] at h1
   exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  have hgV : g ∈ V := by
   have := Od.GroupTheory.zr (G := Hb)
   rw [← hVdef] at this
   exact this hg_cent
  obtain ⟨m, hm⟩ := hVp ⟨g, hgV⟩
  have hordV : orderOf (⟨g, hgV⟩ : ↥V) = orderOf g :=
   (orderOf_injective V.subtype (Subgroup.subtype_injective V) ⟨g, hgV⟩).symm
  have hdvd : orderOf g ∣ p ^ m := by
   rw [← hordV]; exact orderOf_dvd_of_pow_eq_one hm
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  ·
   have hgone : orderOf g = 1 := by rw [ha, ha0, pow_zero]
   exact Subtype.ext (orderOf_eq_one_iff.mp hgone)
  ·
   exact absurd (ha ▸ dvd_pow_self p hapos.ne') hg_p'
 have hWp : IsPGroup p ↥W := zdk hWp'
 have hO_eq : Ō = W.map (QuotientGroup.mk' Phi) :=
  hWdef ▸ (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Phi) Ō).symm
 have hzux : IsPGroup p ↥Ō :=
  hO_eq ▸ hWp.of_surjective (MonoidHom.subgroupMap (QuotientGroup.mk' Phi) W)
   (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' Phi) W)
 obtain ⟨k, hk⟩ := hzux.exists_card_eq
 have hk0 : k = 0 := by by_contra hk0; exact hO_p' (hk ▸ dvd_pow_self p hk0)
 exact Subgroup.card_eq_one.mp (by rw [hk, hk0, pow_zero])
section
open scoped Pointwise
theorem ze
  {G A : Type} [Group G] [Group A] {φ : A →* MulAut G}
  {U : Subgroup G} (hU : Od.Is.Ch03.IsAInvariant φ U)
  {L : Subgroup ↥U} (hL : Od.Is.Ch03.IsAInvariant hU.restrict L) :
  Od.Is.Ch03.IsAInvariant φ (L.map U.subtype) := by
 rw [Od.Is.Ch03.zf]
 intro a x hx
 rw [Subgroup.mem_map] at hx ⊢
 obtain ⟨l, hl, rfl⟩ := hx
 exact ⟨(hU.restrict a) l, hL.smul_mem a hl,
  Od.Is.Ch03.IsAInvariant.zt hU a l⟩
theorem zbi
  {G : Type} [Group G] {H R : Subgroup G} [H.Normal] (hsup : H ⊔ R = ⊤)
  {X : Subgroup ↥H} [hXn : X.Normal]
  (hX_inv : Od.Is.Ch03.IsAInvariant
   ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) X) :
  (X.map H.subtype).Normal := by
 constructor
 rintro _ ⟨x, hx, rfl⟩ g
 have hg : g ∈ (H : Set G) * (R : Set G) := by
  rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top]; trivial
 obtain ⟨h, hh, r, hr, rfl⟩ := hg
 set y : ↥H := ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) ⟨r, hr⟩ x with hy
 have hyX : y ∈ X := hX_inv.smul_mem ⟨r, hr⟩ hx
 have hyval : (y : G) = r * (x : G) * r⁻¹ := by
  simp only [hy, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
 refine ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, hXn.conj_mem y hyX ⟨h, hh⟩, ?_⟩
 rw [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hyval]
 group
theorem zeh {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G']
  (f : G ≃* G') :
  (Od.Is.Ch01.fitting G).map f.toMonoidHom ≤ Od.Is.Ch01.fitting G' := by
 have : ((Od.Is.Ch01.fitting G).map f.toMonoidHom).Normal :=
  Subgroup.Normal.map inferInstance f.toMonoidHom f.surjective
 have : Group.IsNilpotent ↥((Od.Is.Ch01.fitting G).map f.toMonoidHom) := by
  have e' := Subgroup.equivMapOfInjective (Od.Is.Ch01.fitting G) f.toMonoidHom
   f.injective
  exact Group.nilpotent_of_surjective e'.toMonoidHom e'.surjective
 exact Od.Is.Ch01.zbh
theorem zgu {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G']
  (e : G ≃* G') :
  (Od.Is.Ch01.fitting G).map e.toMonoidHom = Od.Is.Ch01.fitting G' := by
 refine le_antisymm (zeh e) ?_
 have h2 := zeh e.symm
 rw [Subgroup.map_equiv_eq_comap_symm', MulEquiv.symm_symm] at h2
 have h3 := Subgroup.map_mono (f := e.toMonoidHom) h2
 rwa [Subgroup.map_comap_eq_self_of_surjective e.surjective] at h3
theorem zge {G G' : Type} [Group G] [Finite G] [Group G'] [Finite G']
  {π : Set ℕ} {K : Subgroup G} (e : G ≃* G')
  (hK : Od.Is.Ch03.IsHallSubgroup π K) :
  Od.Is.Ch03.IsHallSubgroup π (K.map e.toMonoidHom) := by
 have hcard : Nat.card ↥(K.map e.toMonoidHom) = Nat.card ↥K :=
  Subgroup.card_map_of_injective e.injective
 have hidx : (K.map e.toMonoidHom).index = K.index := by
  have h1 := Subgroup.card_mul_index K
  have h2 := Subgroup.card_mul_index (K.map e.toMonoidHom)
  rw [hcard, ← Nat.card_congr e.toEquiv] at h2
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)
 exact ⟨fun q hq => hK.1 q (hcard ▸ hq), fun q hq => hK.2 q (hidx ▸ hq)⟩
theorem zc {G : Type} [Group G] {A : Subgroup G} {g : G}
  (hg : g ∈ Subgroup.normalizer (A : Set G)) :
  A.map (MulAut.conj g).toMonoidHom = A := by
 rw [Subgroup.mem_normalizer_iff] at hg
 ext x
 simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
 constructor
 ·
  rintro ⟨a, ha, rfl⟩
  exact (hg a).mp ha
 ·
  intro hx
  refine ⟨g⁻¹ * x * g, (hg _).mpr ?_, by group⟩
  have heq : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rwa [heq]
theorem zb {G : Type} [Group G] {A : Subgroup G} {g : G}
  (hmap : A.map (MulAut.conj g).toMonoidHom = A) :
  g ∈ Subgroup.normalizer (A : Set G) := by
 rw [Subgroup.mem_normalizer_iff]
 intro x
 constructor
 ·
  intro hx
  have h1 : (MulAut.conj g).toMonoidHom x ∈ A.map (MulAut.conj g).toMonoidHom :=
   Subgroup.mem_map_of_mem _ hx
  rw [hmap] at h1
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h1
 ·
  intro hx
  rw [← hmap, Subgroup.mem_map] at hx
  obtain ⟨a, ha, haeq⟩ := hx
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at haeq
  have hax : a = x := mul_left_cancel (mul_right_cancel haeq)
  rwa [← hax]
theorem zbo {G : Type} [Group G] {A B : Subgroup G} {g : G}
  (hA : g ∈ Subgroup.normalizer (A : Set G)) (hB : g ∈ Subgroup.normalizer (B : Set G)) :
  g ∈ Subgroup.normalizer ((A ⊔ B : Subgroup G) : Set G) :=
 zb (by
  rw [Subgroup.map_sup, zc hA,
   zc hB])
theorem zgy {G : Type} [Group G] {A B : Subgroup G} {g : G}
  (hA : g ∈ Subgroup.normalizer (A : Set G)) (hB : g ∈ Subgroup.normalizer (B : Set G)) :
  g ∈ Subgroup.normalizer ((⁅A, B⁆ : Subgroup G) : Set G) :=
 zb (by
  rw [Subgroup.map_commutator, zc hA,
   zc hB])
theorem zj {G : Type} [Group G] {W : Subgroup G}
  {C : Subgroup ↥W} [hC : C.Characteristic] {g : G}
  (hg : g ∈ Subgroup.normalizer (W : Set G)) :
  g ∈ Subgroup.normalizer ((C.map W.subtype : Subgroup G) : Set G) := by
 have key : ∀ k : G, k ∈ Subgroup.normalizer (W : Set G) →
   ∀ x ∈ C.map W.subtype, k * x * k⁻¹ ∈ C.map W.subtype := by
  intro k hk x hx
  obtain ⟨c, hc, rfl⟩ := hx
  have hWmap : W.map (MulAut.conj k).toMonoidHom = W :=
   zc hk
  set ψ : ↥W ≃* ↥W :=
   ((MulAut.conj k).subgroupMap W).trans (MulEquiv.subgroupCongr hWmap) with hψ
  have hψc : ψ c ∈ C := by
   have hmap := Subgroup.characteristic_iff_map_eq.mp hC ψ
   rw [← hmap]
   exact Subgroup.mem_map_of_mem _ hc
  refine ⟨ψ c, hψc, ?_⟩
  rfl
 rw [Subgroup.mem_normalizer_iff]
 intro x
 constructor
 ·
  exact fun hx => key g hg x hx
 ·
  intro hx
  have h2 := key g⁻¹ (Subgroup.inv_mem _ hg) _ hx
  have heq : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
  rwa [heq] at h2
theorem za {G : Type} [Group G] {H R : Subgroup G}
  [H.Normal] {L : Subgroup ↥H}
  (hL : Od.Is.Ch03.IsAInvariant
   ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) L)
  {g : G} (hg : g ∈ R) :
  g ∈ Subgroup.normalizer ((L.map H.subtype : Subgroup G) : Set G) := by
 set φ : ↥R →* MulAut ↥H := (MulAut.conjNormal (G := G) (H := H)).comp R.subtype with hφ
 rw [Subgroup.mem_normalizer_iff]
 intro x
 constructor
 ·
  rintro ⟨k, hk, rfl⟩
  refine ⟨φ ⟨g, hg⟩ k, hL.smul_mem _ hk, ?_⟩
  simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
 ·
  rintro ⟨k, hk, hkeq⟩
  refine ⟨(φ ⟨g, hg⟩)⁻¹ k, hL.zcc _ hk, ?_⟩
  have hv2 : ((φ ⟨g, hg⟩ ((φ ⟨g, hg⟩)⁻¹ k) : ↥H) : G)
    = g * ((((φ ⟨g, hg⟩)⁻¹ k : ↥H)) : G) * g⁻¹ := by
   simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
  rw [MulAut.apply_inv_self] at hv2
  have h3 := hv2.symm.trans hkeq
  exact mul_left_cancel (mul_right_cancel h3)
theorem zbv {G : Type} [Group G] {W : Subgroup G}
  {A : Type} [Group A] {φ : A →* MulAut ↥W} {L : Subgroup ↥W}
  (hL : Od.Is.Ch03.IsAInvariant φ L) {a : A} {g : G}
  (hval : ∀ k : ↥W, ((φ a k : ↥W) : G) = g * (k : G) * g⁻¹) :
  g ∈ Subgroup.normalizer ((L.map W.subtype : Subgroup G) : Set G) := by
 rw [Subgroup.mem_normalizer_iff]
 intro x
 constructor
 ·
  rintro ⟨k, hk, rfl⟩
  exact ⟨φ a k, hL.smul_mem _ hk, hval k⟩
 ·
  rintro ⟨k, hk, hkeq⟩
  refine ⟨(φ a)⁻¹ k, hL.zcc _ hk, ?_⟩
  have hv2 := hval ((φ a)⁻¹ k)
  rw [MulAut.apply_inv_self] at hv2
  have h3 := hv2.symm.trans hkeq
  exact mul_left_cancel (mul_right_cancel h3)
theorem zcw {p : ℕ} [hp : Fact p.Prime]
  {W : Type} [Group W] [Finite W] {N : Subgroup W} [N.Normal] (hNp : IsPGroup p ↥N)
  (hCent : Subgroup.centralizer (N : Set W) ≤ N) :
  Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) W = ⊥ := by
 set O : Subgroup W := Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) W with hO
 have hOnorm : O.Normal := by rw [hO]; infer_instance
 have hOp' : ¬ p ∣ Nat.card ↥O := by
  intro hd
  have hmem := Od.Is.Ch03.oPiCore.isPiGroup (G := W) ({p}ᶜ : Set ℕ) p
   (Nat.mem_primeFactors.mpr ⟨hp.out, hO ▸ hd, Nat.card_pos.ne'⟩)
  simp at hmem
 have hcop : Nat.Coprime (Nat.card ↥N) (Nat.card ↥O) := by
  obtain ⟨k, hk⟩ := hNp.exists_card_eq
  rw [hk]
  exact Nat.Coprime.pow_left k (hp.out.coprime_iff_not_dvd.mpr hOp')
 have hcomm : (⁅O, N⁆ : Subgroup W) = ⊥ := by
  have hle : (⁅N, O⁆ : Subgroup W) ≤ N ⊓ O := Subgroup.commutator_le_inf N O
  rw [(Subgroup.disjoint_of_coprime_natCard hcop).eq_bot] at hle
  rw [Subgroup.commutator_comm]
  exact le_bot_iff.mp hle
 have hzzo : O ≤ N :=
  (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm).trans hCent
 have hOp : IsPGroup p ↥O := hNp.to_le hzzo
 obtain ⟨k, hk⟩ := hOp.exists_card_eq
 have hk0 : k = 0 := by
  by_contra h
  exact hOp' (hk ▸ dvd_pow_self p h)
 exact Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])
theorem zfa {G : Type} [Group G] [Finite G] {π : Set ℕ}
  {A B : Subgroup G} (hAB : A ≤ B) (hnorm : (A.subgroupOf B).Normal)
  (hB : Od.Is.Ch03.oPiCore π ↥B = ⊥) :
  Od.Is.Ch03.oPiCore π ↥A = ⊥ := by
 set O : Subgroup ↥A := Od.Is.Ch03.oPiCore π ↥A with hO
 have hOchar : O.Characteristic := by rw [hO]; infer_instance
 set L : Subgroup G := O.map A.subtype with hL
 have hLA : L ≤ A := Subgroup.map_subtype_le O
 have hLB : L ≤ B := hLA.trans hAB
 have hbn : ∀ b : ↥B, (b : G) ∈ Subgroup.normalizer (A : Set G) := by
  intro b
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  ·
   intro hx
   have h1 : (⟨x, hAB hx⟩ : ↥B) ∈ A.subgroupOf B := Subgroup.mem_subgroupOf.mpr hx
   have h2 := hnorm.conj_mem _ h1 b
   rw [Subgroup.mem_subgroupOf] at h2
   simpa using h2
  ·
   intro hx
   have h1 : (⟨(b : G) * x * (b : G)⁻¹, hAB hx⟩ : ↥B) ∈ A.subgroupOf B :=
    Subgroup.mem_subgroupOf.mpr hx
   have h2 := hnorm.conj_mem _ h1 b⁻¹
   rw [Subgroup.mem_subgroupOf] at h2
   have h4 : ((b⁻¹ * (⟨(b : G) * x * (b : G)⁻¹, hAB hx⟩ : ↥B) * b⁻¹⁻¹ : ↥B) : G) = x := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    group
   rwa [h4] at h2
 have hLnorm : (L.subgroupOf B).Normal := by
  constructor
  intro n hn b
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have hkey := zj (C := O) (hbn b)
  rw [Subgroup.mem_normalizer_iff] at hkey
  have h2 := (hkey (n : G)).mp hn
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  exact h2
 have hcardL : Nat.card ↥(L.subgroupOf B) = Nat.card ↥O := by
  rw [hL]
  exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLB).toEquiv).trans
   (Subgroup.card_map_of_injective (Subgroup.subtype_injective A))
 have hpiL : Od.Is.Ch03.Subgroup.IsPiGroup π (L.subgroupOf B) := by
  intro q hq
  rw [hcardL] at hq
  exact Od.Is.Ch03.oPiCore.isPiGroup (G := ↥A) π q (hO ▸ hq)
 have hle : L.subgroupOf B ≤ Od.Is.Ch03.oPiCore π ↥B :=
  Od.Is.Ch03.Subgroup.IsPiGroup.le_oPiCore hpiL
 rw [hB] at hle
 have hLbot : L = ⊥ := by
  have hdisj := Subgroup.subgroupOf_eq_bot.mp (le_bot_iff.mp hle)
  have h2 : L ⊓ B = ⊥ := disjoint_iff.mp hdisj
  rwa [inf_eq_left.mpr hLB] at h2
 have h3 : O.map A.subtype = (⊥ : Subgroup ↥A).map A.subtype := by
  rw [Subgroup.map_bot, ← hL]
  exact hLbot
 exact Subgroup.map_injective (Subgroup.subtype_injective A) h3
theorem zh {G : Type} [Group G] [Finite G]
  {A B : Subgroup G} (hn : B ≤ Subgroup.normalizer (A : Set G)) (hd : Disjoint A B) :
  Nat.card ↥(A ⊔ B : Subgroup G) = Nat.card ↥A * Nat.card ↥B := by
 set S : Subgroup G := A ⊔ B with hS
 have hA_le : A ≤ S := le_sup_left
 have hB_le : B ≤ S := le_sup_right
 have hnorm : S ≤ Subgroup.normalizer (A : Set G) := sup_le Subgroup.le_normalizer hn
 have hzbbw : ((A.subgroupOf S) : Subgroup ↥S).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer hnorm
 have hcompl' : Subgroup.IsComplement' (A.subgroupOf S) (B.subgroupOf S) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  ·
   refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
   rw [Subgroup.mem_inf] at hx
   simp only [Subgroup.mem_subgroupOf] at hx
   have hmem : (x : G) ∈ A ⊓ B := ⟨hx.1, hx.2⟩
   rw [hd.eq_bot, Subgroup.mem_bot] at hmem
   rw [Subgroup.mem_bot]
   exact Subtype.ext (by simpa using hmem)
  ·
   have hsup : ((A.subgroupOf S) : Subgroup ↥S) ⊔ (B.subgroupOf S) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hA_le hB_le, Subgroup.subgroupOf_self]
   have hmul := Subgroup.normal_mul ((A.subgroupOf S) : Subgroup ↥S) (B.subgroupOf S)
   rw [hsup, Subgroup.coe_top] at hmul
   exact hmul.symm
 have hcard := hcompl'.card_mul_card
 rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA_le).toEquiv,
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB_le).toEquiv] at hcard
 exact hcard.symm
theorem zcn
  {p : ℕ} [hp : Fact p.Prime] {W : Type} [Group W] [Finite W]
  (hpl : hasPLengthOne p W)
  (hOp' : Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) W = ⊥)
  {Q : Subgroup W} (hQ : IsPGroup p ↥Q) :
  Q ≤ Od.Is.Ch01.opCore p W := by
 rw [hasPLengthOne, zp hOp'] at hpl
 have hQmap : Q.map (QuotientGroup.mk' (Od.Is.Ch03.oPiCore ({p} : Set ℕ) W)) = ⊥ := by
  have hQp : IsPGroup p
    ↥(Q.map (QuotientGroup.mk' (Od.Is.Ch03.oPiCore ({p} : Set ℕ) W))) :=
   hQ.map _
  obtain ⟨k, hk⟩ := hQp.exists_card_eq
  have hdvd : Nat.card
    ↥(Q.map (QuotientGroup.mk' (Od.Is.Ch03.oPiCore ({p} : Set ℕ) W)))
    ∣ Nat.card (W ⧸ Od.Is.Ch03.oPiCore ({p} : Set ℕ) W) :=
   Subgroup.card_subgroup_dvd_card _
  have hk0 : k = 0 := by
   by_contra hk0
   exact hpl ((hk ▸ dvd_pow_self p hk0).trans hdvd)
  exact Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])
 rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hQmap
 rwa [← Od.Is.Ch04.zdz]
end
section PhaseF
open scoped IsMulCommutative
variable {G : Type} [Group G]
def avgFactor (B W : Subgroup G) [W.Normal] (v : ↥W) (b : ↥B) : ↥W :=
 ⟨(b : G) * (v : G) * (b : G)⁻¹,
  Subgroup.Normal.conj_mem inferInstance _ v.2 _⟩
theorem zbm (B W : Subgroup G) [W.Normal] (v : ↥W) (b : ↥B) :
  ((avgFactor B W v b : ↥W) : G) = (b : G) * (v : G) * (b : G)⁻¹ :=
 rfl
def avgConj (B W : Subgroup G) [W.Normal] [IsMulCommutative ↥W] [Fintype ↥B] : ↥W →* ↥W :=
 MonoidHom.mk' (fun v => ∏ b : ↥B, avgFactor B W v b) (fun v w => by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => Subtype.ext ?_
  simp only [zbm, Subgroup.coe_mul]
  group)
theorem zdd (B W : Subgroup G) [W.Normal] [IsMulCommutative ↥W] [Fintype ↥B]
  (v : ↥W) :
  avgConj B W v = ∏ b : ↥B, avgFactor B W v b :=
 rfl
theorem zea (B W : Subgroup G) [W.Normal] [IsMulCommutative ↥W]
  [Fintype ↥B] (v : ↥W) :
  ((avgConj B W v : ↥W) : G) ∈ Subgroup.centralizer (B : Set G) := by
 rw [Subgroup.mem_centralizer_iff]
 intro b hb
 set c : ↥W →* ↥W := MonoidHom.mk' (fun w => avgFactor B W w ⟨b, hb⟩) (fun w₁ w₂ => by
  refine Subtype.ext ?_
  simp only [zbm, Subgroup.coe_mul]
  group) with hc
 have h1 : c (avgConj B W v) = avgConj B W v := by
  have h2 : ∀ b' : ↥B, c (avgFactor B W v b') = avgFactor B W v (⟨b, hb⟩ * b') := by
   intro b'
   refine Subtype.ext ?_
   have hcval : (c (avgFactor B W v b') : G)
     = b * ((avgFactor B W v b' : ↥W) : G) * b⁻¹ := rfl
   rw [hcval, zbm, zbm]
   simp only [Subgroup.coe_mul]
   group
  calc
   c (avgConj B W v) = ∏ b' : ↥B, c (avgFactor B W v b') := by
     rw [zdd, map_prod]
   _ = ∏ b' : ↥B, avgFactor B W v (⟨b, hb⟩ * b') :=
     Finset.prod_congr rfl fun b' _ => h2 b'
   _ = ∏ b' : ↥B, avgFactor B W v b' :=
     Fintype.prod_equiv (Equiv.mulLeft (⟨b, hb⟩ : ↥B)) _ _ (fun _ => rfl)
   _ = avgConj B W v := (zdd B W v).symm
 have h3 : b * ((avgConj B W v : ↥W) : G) * b⁻¹ = ((avgConj B W v : ↥W) : G) :=
  congrArg Subtype.val h1
 rw [mul_inv_eq_iff_eq_mul] at h3
 exact h3
theorem zfm (B W : Subgroup G) [W.Normal] [IsMulCommutative ↥W]
  [Fintype ↥B] {v : ↥W} (hv : (v : G) ∈ Subgroup.centralizer (B : Set G)) :
  avgConj B W v = v ^ Nat.card ↥B := by
 rw [zdd]
 have h1 : ∀ b : ↥B, avgFactor B W v b = v := by
  intro b
  refine Subtype.ext ?_
  rw [zbm, Subgroup.mem_centralizer_iff.mp hv (b : G) b.2, mul_inv_cancel_right]
 rw [Finset.prod_congr rfl fun b _ => h1 b, Finset.prod_const, Finset.card_univ,
  Nat.card_eq_fintype_card]
theorem zif (B W : Subgroup G) [W.Normal] [IsMulCommutative ↥W] [Fintype ↥B]
  {X : Subgroup G} (hX : ∀ b ∈ B, ∀ x ∈ X, b * x * b⁻¹ ∈ X) {v : ↥W} (hv : (v : G) ∈ X) :
  ((avgConj B W v : ↥W) : G) ∈ X := by
 rw [zdd]
 refine Finset.prod_induction _ (fun w : ↥W => (w : G) ∈ X)
  (fun a b ha hb => by
   change ((a * b : ↥W) : G) ∈ X
   rw [Subgroup.coe_mul]
   exact X.mul_mem ha hb)
  (by
   change ((1 : ↥W) : G) ∈ X
   rw [Subgroup.coe_one]
   exact X.one_mem)
  (fun b _ => ?_)
 show ((avgFactor B W v b : ↥W) : G) ∈ X
 rw [zbm]
 exact hX (b : G) b.2 _ hv
theorem zgj {M : Type} [Group M] [IsMulCommutative M] {ι : Type}
  (V : ι → Subgroup M) (e : ι → (M →* M)) {m : ℕ}
  (hfix : ∀ i, ∀ v ∈ V i, e i v = v ^ m)
  (hkill : ∀ i j, i ≠ j → ∀ v ∈ V j, e i v = 1)
  (hm : ∀ x : M, x ^ m = 1 → x = 1)
  (s t : Finset ι) (hst : Disjoint s t) :
  Disjoint (⨆ i ∈ s, V i) (⨆ i ∈ t, V i) := by
 rw [disjoint_iff_inf_le]
 intro z hz
 obtain ⟨hzs, hzt⟩ := Subgroup.mem_inf.mp hz
 set E : M →* M := ∏ l ∈ t, e l with hE
 have hEt : E z = z ^ m := by
  have hle : (⨆ i ∈ t, V i : Subgroup M) ≤ MonoidHom.eqLocus E (powMonoidHom m) := by
   refine iSup₂_le fun j hj => fun v hv => ?_
   change E v = powMonoidHom m v
   rw [powMonoidHom_apply, hE, MonoidHom.finsetProd_apply]
   rw [Finset.prod_eq_single j (fun b _ hbj => hkill b j hbj v hv)
    (fun hj' => absurd hj hj')]
   exact hfix j v hv
  exact hle hzt
 have hEs : E z = 1 := by
  rw [hE, MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one fun l hl => ?_
  have hker : (⨆ i ∈ s, V i : Subgroup M) ≤ (e l).ker := by
   refine iSup₂_le fun k hk => fun v hv => ?_
   rw [MonoidHom.mem_ker]
   refine hkill l k (fun h => ?_) v hv
   exact Finset.disjoint_left.mp hst hk (h ▸ hl)
  exact hker hzs
 rw [Subgroup.mem_bot]
 exact hm z (by rw [← hEt, hEs])
def conjSubtypeMulAction (A : Subgroup G) (P : Subgroup G → Prop)
  (hP : ∀ (a : ↥A) (X : Subgroup G), P X → P (X.map (MulAut.conj (a : G)).toMonoidHom)) :
  MulAction ↥A {X : Subgroup G // P X} where
 smul a X := ⟨(X : Subgroup G).map (MulAut.conj (a : G)).toMonoidHom, hP a X X.2⟩
 one_smul X := by
  refine Subtype.ext ?_
  change Subgroup.map _ _ = _
  have h1 : (MulAut.conj ((1 : ↥A) : G)).toMonoidHom = MonoidHom.id G := by
   ext g
   simp
  rw [h1, Subgroup.map_id]
 mul_smul a b X := by
  refine Subtype.ext ?_
  change Subgroup.map _ _ = Subgroup.map _ (Subgroup.map _ _)
  rw [Subgroup.map_map]
  congr 1
  ext g
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
   Subgroup.coe_mul]
  group
theorem zbw {W : Subgroup G} [IsCyclic ↥W] {a b : G}
  (ha : a ∈ Subgroup.normalizer (W : Set G)) (hb : b ∈ Subgroup.normalizer (W : Set G)) :
  ⁅a, b⁆ ∈ Subgroup.centralizer (W : Set G) := by
 set ψ := W.normalizerMonoidHom with hψ
 obtain ⟨ma, hma⟩ := (ψ ⟨a, ha⟩).toMonoidHom.map_cyclic
 obtain ⟨mb, hmb⟩ := (ψ ⟨b, hb⟩).toMonoidHom.map_cyclic
 have hcomm : ψ ⟨a, ha⟩ * ψ ⟨b, hb⟩ = ψ ⟨b, hb⟩ * ψ ⟨a, ha⟩ := by
  ext w
  have h1 : ∀ w : ↥W, ψ ⟨a, ha⟩ w = w ^ ma := fun w => hma w
  have h2 : ∀ w : ↥W, ψ ⟨b, hb⟩ w = w ^ mb := fun w => hmb w
  rw [MulAut.mul_apply, MulAut.mul_apply, h1, h2, h1, h2, ← zpow_mul, ← zpow_mul,
   mul_comm ma mb]
 have hker : ψ ⁅(⟨a, ha⟩ : ↥(Subgroup.normalizer (W : Set G))), ⟨b, hb⟩⁆ = 1 := by
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
 rw [Subgroup.mem_centralizer_iff]
 intro w hw
 have h5 : ⁅a, b⁆ * w * ⁅a, b⁆⁻¹ = w := by
  have h3 : (ψ ⁅(⟨a, ha⟩ : ↥(Subgroup.normalizer (W : Set G))), ⟨b, hb⟩⁆ ⟨w, hw⟩ : G)
    = ⁅a, b⁆ * w * ⁅a, b⁆⁻¹ := rfl
  rw [← h3, hker]
  rfl
 calc
  w * ⁅a, b⁆ = ⁅a, b⁆ * w * ⁅a, b⁆⁻¹ * ⁅a, b⁆ := by rw [h5]
  _ = ⁅a, b⁆ * w := by group
theorem zgc (g : G) (K : Subgroup G) :
  Subgroup.centralizer ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)
   = (Subgroup.centralizer (K : Set G)).map (MulAut.conj g).toMonoidHom := by
 ext x
 simp only [Subgroup.mem_map, Subgroup.mem_centralizer_iff, MulEquiv.coe_toMonoidHom,
  MulAut.conj_apply]
 constructor
 ·
  intro hx
  refine ⟨g⁻¹ * x * g, fun k hk => ?_, by group⟩
  have h1 := hx (g * k * g⁻¹) ⟨k, hk, rfl⟩
  calc
   k * (g⁻¹ * x * g) = g⁻¹ * (g * k * g⁻¹ * x) * g := by group
   _ = g⁻¹ * (x * (g * k * g⁻¹)) * g := by rw [h1]
   _ = g⁻¹ * x * g * k := by group
 ·
  rintro ⟨y, hy, rfl⟩ z hz
  obtain ⟨k, hk, rfl⟩ := hz
  have h1 := hy k hk
  calc
   g * k * g⁻¹ * (g * y * g⁻¹) = g * (k * y) * g⁻¹ := by group
   _ = g * (y * k) * g⁻¹ := by rw [h1]
   _ = g * y * g⁻¹ * (g * k * g⁻¹) := by group
end PhaseF
end Od.BG.Ch1.S03f
end
section
namespace Od.BG.Ch1.S03f
open scoped commutatorElement Pointwise IsMulCommutative
open Od.GroupTheory
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem zgx
  {G : Type} [Group G] [Finite G]
  {p q r : ℕ} (hp : p.Prime) (hq_prime : q.Prime) (hr_prime : r.Prime)
  (hq_ne_p : q ≠ p) (hpr : p ≠ r) (hodd : Odd (Nat.card G))
  {H : Subgroup G} {V K P : Subgroup ↥H} {R₀ VG KG A : Subgroup G}
  (hVG : VG = V.map H.subtype) (hKG : KG = K.map H.subtype)
  [hzjg : VG.Normal]
  (hzip : IsElementaryAbelian p ↥VG)
  (hzjc : V ≠ ⊥)
  (hKcomm : ∀ a b : ↥KG, a * b = b * a)
  (hK_exp : Monoid.exponent ↥KG = q)
  (hKGq : IsPGroup q ↥KG)
  (h337 : q ^ 2 < Nat.card ↥KG)
  (h314C : V ⊓ Subgroup.centralizer (K : Set ↥H) = ⊥)
  (hzir : V ⊓ K = ⊥)
  (hCHV : Subgroup.centralizer ((V : Subgroup ↥H) : Set ↥H) = V)
  (hPp : IsPGroup p ↥P)
  (hr_card : Nat.card ↥R₀ = r)
  (hAdef : A = (P.map H.subtype : Subgroup G) ⊔ R₀)
  (hzju : A ≤ Subgroup.normalizer (KG : Set G))
  (h311 : ∀ (A' B' : Subgroup G) [A'.Normal] [B'.Normal], A' ≤ H → B' ≤ H →
   A' ⊓ B' = ⊥ → A' = ⊥ ∨ B' = ⊥)
  (h313G : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) ≠ ⊥)
  (h319 : Nat.card ↥(VG ⊓ Subgroup.centralizer (R₀ : Set G)) = p)
  (h321G : (⁅(P.map H.subtype : Subgroup G), R₀⁆ : Subgroup G) = P.map H.subtype)
  (h323G : VG ⊔ KG ⊔ (P.map H.subtype) ⊔ R₀ = ⊤)
  (h324 : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) = KG)
  (hzjk : ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG).index = q) :
  False := by
 have : Fact p.Prime := ⟨hp⟩
 have : Fact q.Prime := ⟨hq_prime⟩
 have hzll : VG ≤ H := hVG ▸ Subgroup.map_subtype_le V
 classical
 have hzbbx : IsMulCommutative ↥VG := ⟨⟨hzip.1⟩⟩
 have hzte : VG ≠ ⊥ := by
  intro hbot
  apply hzjc
  rwa [hVG, Subgroup.map_eq_bot_iff, Subgroup.ker_subtype, le_bot_iff] at hbot
 have hzqx : KG ≠ ⊥ := by
  intro hbot
  apply h313G
  rw [hbot, Subgroup.commutator_bot_left]
 have hzzp : ∀ a ∈ KG, ∀ b ∈ KG, a * b = b * a := by
  intro a ha b hb
  exact congrArg Subtype.val (hKcomm ⟨a, ha⟩ ⟨b, hb⟩)
 have hzkg : VG ⊓ Subgroup.centralizer (KG : Set G) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxV, hxC⟩
  rw [hVG] at hxV
  obtain ⟨v, hv, rfl⟩ := hxV
  have hvC : v ∈ Subgroup.centralizer (K : Set ↥H) := by
   rw [Subgroup.mem_centralizer_iff]
   intro k hk
   have h2 := Subgroup.mem_centralizer_iff.mp hxC (H.subtype k) (by
    rw [hKG]
    exact ⟨k, hk, rfl⟩)
   exact Subtype.ext (by simpa using h2)
  have h3 : v ∈ V ⊓ Subgroup.centralizer (K : Set ↥H) := ⟨hv, hvC⟩
  rw [h314C, Subgroup.mem_bot] at h3
  rw [Subgroup.mem_bot, h3, map_one]
 have hzbbc : VG ⊓ KG = ⊥ := by
  rw [hVG, hKG, ← Subgroup.map_inf _ _ H.subtype H.subtype_injective, hzir,
   Subgroup.map_bot]
 have hzkr : ∀ (a : ℕ) (x : ↥VG), x ^ q ^ a = 1 → x = 1 := by
  intro a x hx
  have h1 : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (hzip.2 x)
  have h2 : orderOf x ∣ q ^ a := orderOf_dvd_of_pow_eq_one hx
  have h4 : Nat.Coprime p (q ^ a) :=
   Nat.Coprime.pow_right a ((Nat.coprime_primes hp hq_prime).mpr (Ne.symm hq_ne_p))
  have h3 : orderOf x ∣ Nat.gcd p (q ^ a) := Nat.dvd_gcd h1 h2
  rw [Nat.Coprime] at h4
  rw [h4, Nat.dvd_one] at h3
  exact orderOf_eq_one_iff.mp h3
 set Pfam : Subgroup G → Prop := fun Ki =>
  Ki ≤ KG ∧ Ki.relIndex KG = q ∧ VG ⊓ Subgroup.centralizer (Ki : Set G) ≠ ⊥ with hzxb
 set Vfam : {Ki : Subgroup G // Pfam Ki} → Subgroup G := fun i =>
  VG ⊓ Subgroup.centralizer (((i : Subgroup G) : Subgroup G) : Set G) with hzxc
 have hKi_le : ∀ i : {Ki : Subgroup G // Pfam Ki}, (i : Subgroup G) ≤ KG := fun i => i.2.1
 have hzmj : ∀ i : {Ki : Subgroup G // Pfam Ki}, ((i : Subgroup G)).relIndex KG = q :=
  fun i => i.2.2.1
 have hzji : ∀ i : {Ki : Subgroup G // Pfam Ki}, Vfam i ≠ ⊥ := fun i => i.2.2.2
 have hzik : ∀ i : {Ki : Subgroup G // Pfam Ki}, Vfam i ≤ VG := fun i => inf_le_left
 obtain ⟨kK, hkK⟩ := hKGq.exists_card_eq
 have hkK_pos : 1 ≤ kK := by
  rcases Nat.eq_zero_or_pos kK with h0 | h1
  ·
   exact absurd (Subgroup.eq_bot_of_card_eq _ (by rw [hkK, h0, pow_zero])) hzqx
  ·
   exact h1
 have hzlm : ∀ i : {Ki : Subgroup G // Pfam Ki},
   Nat.card ↥((i : Subgroup G)) = q ^ (kK - 1) := by
  intro i
  have h0 := Subgroup.card_mul_index (((i : Subgroup G)).subgroupOf KG)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hKi_le i)).toEquiv] at h0
  have h1 : Nat.card ↥((i : Subgroup G)) * ((i : Subgroup G)).relIndex KG
    = Nat.card ↥KG := h0
  have h2 : q ^ (kK - 1) * q = q ^ kK := by
   rw [← pow_succ]
   congr 1
   omega
  rw [hzmj i, hkK, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_right hq_prime.pos h1
 have hzzq : ∀ i j : {Ki : Subgroup G // Pfam Ki}, i ≠ j →
   (i : Subgroup G) ⊔ (j : Subgroup G) = KG := by
  intro i j hij
  have hS_le : (i : Subgroup G) ⊔ (j : Subgroup G) ≤ KG := sup_le (hKi_le i) (hKi_le j)
  have h1 : ((i : Subgroup G)).relIndex ((i : Subgroup G) ⊔ (j : Subgroup G))
    * ((i : Subgroup G) ⊔ (j : Subgroup G)).relIndex KG = q := by
   rw [← hzmj i]
   exact Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left hS_le
  have h2 : ((i : Subgroup G) ⊔ (j : Subgroup G)).relIndex KG = 1
    ∨ ((i : Subgroup G) ⊔ (j : Subgroup G)).relIndex KG = q :=
   hq_prime.eq_one_or_self_of_dvd _ (Dvd.intro_left _ h1)
  rcases h2 with h2 | h2
  ·
   have h3 : KG ≤ (i : Subgroup G) ⊔ (j : Subgroup G) := by
    rw [← Subgroup.subgroupOf_eq_top]
    rw [← Subgroup.index_eq_one]
    exact h2
   exact le_antisymm hS_le h3
  ·
   exfalso
   rw [h2] at h1
   have h3 : ((i : Subgroup G)).relIndex ((i : Subgroup G) ⊔ (j : Subgroup G)) = 1 := by
    have := Nat.eq_of_mul_eq_mul_right hq_prime.pos (h1.trans (one_mul q).symm)
    exact this
   have h4 : (i : Subgroup G) ⊔ (j : Subgroup G) ≤ (i : Subgroup G) := by
    rw [← Subgroup.subgroupOf_eq_top]
    rw [← Subgroup.index_eq_one]
    exact h3
   have h5 : (j : Subgroup G) ≤ (i : Subgroup G) := le_sup_right.trans h4
   have h6 : (j : Subgroup G) = (i : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge h5 (by rw [hzlm i, hzlm j])
   exact hij (Subtype.ext h6.symm)
 have hzni : ∀ i j : {Ki : Subgroup G // Pfam Ki}, i ≠ j → Vfam i ⊓ Vfam j = ⊥ := by
  intro i j hij
  rw [eq_bot_iff]
  rintro x ⟨⟨hxV, hxCi⟩, -, hxCj⟩
  have hCi : (i : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) := by
   intro k hk
   rw [Subgroup.mem_centralizer_iff]
   intro s hs
   rw [Set.mem_singleton_iff] at hs
   subst hs
   exact (Subgroup.mem_centralizer_iff.mp hxCi k hk).symm
  have hCj : (j : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) := by
   intro k hk
   rw [Subgroup.mem_centralizer_iff]
   intro s hs
   rw [Set.mem_singleton_iff] at hs
   subst hs
   exact (Subgroup.mem_centralizer_iff.mp hxCj k hk).symm
  have hxCK : x ∈ Subgroup.centralizer (KG : Set G) := by
   rw [Subgroup.mem_centralizer_iff]
   intro h hh
   have h5 := Subgroup.mem_centralizer_iff.mp
    ((hzzq i j hij ▸ sup_le hCi hCj) hh) x (Set.mem_singleton x)
   exact h5.symm
  have h6 : x ∈ VG ⊓ Subgroup.centralizer (KG : Set G) := ⟨hxV, hxCK⟩
  rwa [hzkg] at h6
 have hzks : ∀ i : {Ki : Subgroup G // Pfam Ki}, ∀ b ∈ KG, ∀ x ∈ Vfam i,
   b * x * b⁻¹ ∈ Vfam i := by
  intro i b hb x hx
  obtain ⟨hxV, hxC⟩ := hx
  refine Subgroup.mem_inf.mpr ⟨hzjg.conj_mem _ hxV _, ?_⟩
  rw [Subgroup.mem_centralizer_iff]
  intro s hs
  have hsb : s * b = b * s := hzzp s (hKi_le i hs) b hb
  have hxs : s * x = x * s := Subgroup.mem_centralizer_iff.mp hxC s hs
  calc
   s * (b * x * b⁻¹) = (s * b) * x * b⁻¹ := by group
   _ = b * (s * x) * b⁻¹ := by rw [hsb]; group
   _ = b * (x * s) * b⁻¹ := by rw [hxs]
   _ = (b * x * b⁻¹) * (b * s * b⁻¹) := by group
   _ = (b * x * b⁻¹) * ((s * b) * b⁻¹) := by rw [← hsb]
   _ = (b * x * b⁻¹) * s := by group
 have instSubFT : ∀ X : Subgroup G, Fintype ↥X := fun _ => Fintype.ofFinite _
 set efam : {Ki : Subgroup G // Pfam Ki} → (↥VG →* ↥VG) := fun i =>
  avgConj (i : Subgroup G) VG with hefamdef
 have hefam_cent : ∀ (i : {Ki : Subgroup G // Pfam Ki}) (v : ↥VG),
   ((efam i v : ↥VG) : G) ∈ Subgroup.centralizer (((i : Subgroup G)) : Set G) := by
  intro i v
  simp only [hefamdef]
  exact zea _ _ v
 have hefam_mem : ∀ (i j : {Ki : Subgroup G // Pfam Ki}) (v : ↥VG), (v : G) ∈ Vfam j →
   ((efam i v : ↥VG) : G) ∈ Vfam j := by
  intro i j v hv
  simp only [hefamdef]
  exact zif _ _ (fun b hb x hx => hzks j b (hKi_le i hb) x hx) hv
 have hefam_kill : ∀ (i j : {Ki : Subgroup G // Pfam Ki}), i ≠ j → ∀ v : ↥VG,
   (v : G) ∈ Vfam j → efam i v = 1 := by
  intro i j hij v hv
  have h1 : ((efam i v : ↥VG) : G) ∈ Vfam i :=
   Subgroup.mem_inf.mpr ⟨(efam i v).2, hefam_cent i v⟩
  have h3 : ((efam i v : ↥VG) : G) ∈ Vfam i ⊓ Vfam j :=
   Subgroup.mem_inf.mpr ⟨h1, hefam_mem i j v hv⟩
  rw [hzni i j hij, Subgroup.mem_bot] at h3
  refine Subtype.ext ?_
  rw [Subgroup.coe_one]
  exact h3
 have hefam_fix : ∀ (i : {Ki : Subgroup G // Pfam Ki}) (v : ↥VG), (v : G) ∈ Vfam i →
   efam i v = v ^ q ^ (kK - 1) := by
  intro i v hv
  simp only [hefamdef]
  rw [← hzlm i]
  exact zfm _ _ (Subgroup.mem_inf.mp hv).2
 have hzbby : IsMulCommutative ↥KG := ⟨⟨hKcomm⟩⟩
 have hztf : KG ≤ Subgroup.normalizer (VG : Set G) := by
  rw [Subgroup.normalizer_eq_top]
  exact le_top
 set φV : ↥KG →* MulAut ↥VG :=
  VG.normalizerMonoidHom.comp (Subgroup.inclusion hztf) with hφVdef
 have hφV_val : ∀ (k : ↥KG) (v : ↥VG), ((φV k v : ↥VG) : G) = (k : G) * v * (k : G)⁻¹ :=
  fun _ _ => rfl
 have hzny : ¬ IsCyclic ↥KG := by
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have h1 : Nat.card ↥KG = orderOf g := (orderOf_eq_card_of_forall_mem_zpowers hg).symm
  have h2 : orderOf g ∣ q := by
   rw [← hK_exp]
   exact Monoid.order_dvd_exponent g
  have h3 : Nat.card ↥KG ≤ q := h1 ▸ Nat.le_of_dvd hq_prime.pos h2
  have h4 : q < q ^ 2 := by
   have h5 := hq_prime.one_lt
   calc
    q = q * 1 := (mul_one q).symm
    _ < q * q := (Nat.mul_lt_mul_left hq_prime.pos).mpr h5
    _ = q ^ 2 := (sq q).symm
  omega
 have hcopKV : Nat.Coprime (Nat.card ↥KG) (Nat.card ↥VG) := by
  obtain ⟨b, hb⟩ := hzip.isPGroup.exists_card_eq
  rw [hkK, hb]
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hq_prime hp).mpr hq_ne_p)
 have hspanRaw := Od.BG.Ch1.S01.zde
  φV hcopKV hzny
 have hspan : (⨆ i : {Ki : Subgroup G // Pfam Ki}, (Vfam i).subgroupOf VG) = ⊤ := by
  rw [eq_top_iff, ← hspanRaw]
  change Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro v ⟨Y, ⟨a, hYa⟩, hYfix⟩
  have hYnorm : Y.Normal := ⟨fun y hy g => by
   have h5 : g * y * g⁻¹ = y := by
    rw [hKcomm g y]
    group
   rw [h5]
   exact hy⟩
  have hYidx : Y.index = 1 ∨ Y.index = q := by
   have hgen : ∀ z : ↥KG ⧸ Y, z ∈ Subgroup.zpowers ((QuotientGroup.mk' Y) a) := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Y z
    have hxmem : x ∈ ((Y : Set ↥KG) * (Subgroup.zpowers a : Set ↥KG)) := by
     rw [← Subgroup.normal_mul, hYa, Subgroup.coe_top]
     exact Set.mem_univ x
    rw [Set.mem_mul] at hxmem
    obtain ⟨y, hy, z', hz', hxeq⟩ := hxmem
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz'
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    have hy1 : (QuotientGroup.mk' Y) y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    rw [← hxeq, map_mul, hy1, one_mul, map_zpow]
   have hcyc_card : Nat.card (↥KG ⧸ Y) = orderOf ((QuotientGroup.mk' Y) a) :=
    (orderOf_eq_card_of_forall_mem_zpowers hgen).symm
   have hdvd : orderOf ((QuotientGroup.mk' Y) a) ∣ q := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow]
    have ha_q : a ^ q = 1 := by
     rw [← hK_exp]
     exact Monoid.pow_exponent_eq_one a
    rw [ha_q, map_one]
   rw [Subgroup.index_eq_card, hcyc_card]
   exact hq_prime.eq_one_or_self_of_dvd _ hdvd
  rcases hYidx with hY1 | hYq
  ·
   have hYtop : Y = ⊤ := Subgroup.index_eq_one.mp hY1
   have hvC : (v : G) ∈ Subgroup.centralizer (KG : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    have h7 := hYfix ⟨g, hg⟩ (hYtop ▸ Subgroup.mem_top _)
    have h8 : g * (v : G) * g⁻¹ = (v : G) := by
     have h9 := congrArg Subtype.val h7
     rwa [hφV_val] at h9
    calc
     g * (v : G) = (g * (v : G) * g⁻¹) * g := by group
     _ = (v : G) * g := by rw [h8]
   have h9 : (v : G) ∈ VG ⊓ Subgroup.centralizer (KG : Set G) := ⟨v.2, hvC⟩
   rw [hzkg, Subgroup.mem_bot] at h9
   have h10 : v = 1 := Subtype.ext (by rw [Subgroup.coe_one]; exact h9)
   rw [h10]
   exact SetLike.mem_coe.mpr (Subgroup.one_mem _)
  ·
   set YG : Subgroup G := Y.map KG.subtype with hYGdef
   have hYG_le : YG ≤ KG := Subgroup.map_subtype_le Y
   have hzzr : YG.relIndex KG = q := by
    change ((Y.map KG.subtype).comap KG.subtype).index = q
    rw [Subgroup.comap_map_eq_self_of_injective KG.subtype_injective]
    exact hYq
   have hvfix : (v : G) ∈ Subgroup.centralizer (YG : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    rintro g ⟨y, hy, rfl⟩
    have h7 := hYfix y hy
    have h8 : (y : G) * (v : G) * (y : G)⁻¹ = (v : G) := by
     have h9 := congrArg Subtype.val h7
     rwa [hφV_val] at h9
    calc
     (KG.subtype y) * (v : G)
      = ((y : G) * (v : G) * (y : G)⁻¹) * (y : G) := by
       rw [Subgroup.coe_subtype]
       group
     _ = (v : G) * (KG.subtype y) := by rw [h8, Subgroup.coe_subtype]
   by_cases hVbot : VG ⊓ Subgroup.centralizer (YG : Set G) = ⊥
   ·
    have h9 : (v : G) ∈ VG ⊓ Subgroup.centralizer (YG : Set G) := ⟨v.2, hvfix⟩
    rw [hVbot, Subgroup.mem_bot] at h9
    have h10 : v = 1 := Subtype.ext (by rw [Subgroup.coe_one]; exact h9)
    rw [h10]
    exact SetLike.mem_coe.mpr (Subgroup.one_mem _)
   ·
    have hPYG : Pfam YG := ⟨hYG_le, hzzr, hVbot⟩
    have h10 : v ∈ (Vfam ⟨YG, hPYG⟩).subgroupOf VG := by
     rw [Subgroup.mem_subgroupOf]
     exact Subgroup.mem_inf.mpr ⟨v.2, hvfix⟩
    have h11 : ((Vfam ⟨YG, hPYG⟩).subgroupOf VG : Subgroup ↥VG)
      ≤ ⨆ i : {Ki : Subgroup G // Pfam Ki}, (Vfam i).subgroupOf VG :=
     le_iSup (fun i : {Ki : Subgroup G // Pfam Ki} => (Vfam i).subgroupOf VG)
      ⟨YG, hPYG⟩
    exact h11 h10
 have hι_fin : Finite {Ki : Subgroup G // Pfam Ki} := by
  have : Finite (Subgroup G) :=
   Finite.of_injective (fun X => (X : Set G)) SetLike.coe_injective
  exact Subtype.finite
 have := Fintype.ofFinite {Ki : Subgroup G // Pfam Ki}
 have hzxd : ∀ a ∈ VG, ∀ b ∈ VG, a * b = b * a := by
  intro a ha b hb
  exact congrArg Subtype.val (hzip.1 ⟨a, ha⟩ ⟨b, hb⟩)
 have hzme : ∀ a : ↥A, VG.map (MulAut.conj ((a : G))).toMonoidHom = VG :=
  fun a => zc (by
   rw [Subgroup.normalizer_eq_top]
   exact Subgroup.mem_top _)
 have hztg : ∀ (a : ↥A) (X : Subgroup G), Pfam X →
   Pfam (X.map (MulAut.conj (a : G)).toMonoidHom) := by
  intro a X hPX
  simp only [hzxb] at hPX ⊢
  obtain ⟨hXle, hXrel, hXne⟩ := hPX
  have hKGfix : KG.map (MulAut.conj (a : G)).toMonoidHom = KG :=
   zc (hzju a.2)
  refine ⟨?_, ?_, ?_⟩
  ·
   rw [← hKGfix]
   exact Subgroup.map_mono hXle
  ·
   rw [← hKGfix, Subgroup.relIndex_map_map_of_injective X KG (MulEquiv.injective _)]
   exact hXrel
  ·
   rw [zgc]
   intro hbot
   apply hXne
   have h7 : (VG ⊓ Subgroup.centralizer (X : Set G)).map (MulAut.conj (a : G)).toMonoidHom
     = (⊥ : Subgroup G).map (MulAut.conj (a : G)).toMonoidHom := by
    rw [Subgroup.map_bot, ← hbot,
     Subgroup.map_inf _ _ _ (MulEquiv.injective _), hzme a]
   exact Subgroup.map_injective (MulEquiv.injective _) h7
 let actF : MulAction ↥A {Ki : Subgroup G // Pfam Ki} :=
  conjSubtypeMulAction A Pfam hztg
 have hsmul_val : ∀ (a : ↥A) (i : {Ki : Subgroup G // Pfam Ki}),
   ((a • i : {Ki : Subgroup G // Pfam Ki}) : Subgroup G)
    = ((i : Subgroup G)).map (MulAut.conj (a : G)).toMonoidHom := fun _ _ => rfl
 have hziw : ∀ (a : ↥A) (i : {Ki : Subgroup G // Pfam Ki}),
   Vfam (a • i) = (Vfam i).map (MulAut.conj (a : G)).toMonoidHom := by
  intro a i
  simp only [hzxc]
  rw [hsmul_val a i]
  calc
   VG ⊓ Subgroup.centralizer
     ((((i : Subgroup G)).map (MulAut.conj (a : G)).toMonoidHom : Subgroup G) : Set G)
    = VG.map (MulAut.conj (a : G)).toMonoidHom
     ⊓ (Subgroup.centralizer (((i : Subgroup G)) : Set G)).map
       (MulAut.conj (a : G)).toMonoidHom := by
     rw [zgc, hzme a]
   _ = (VG ⊓ Subgroup.centralizer (((i : Subgroup G)) : Set G)).map
      (MulAut.conj (a : G)).toMonoidHom :=
     (Subgroup.map_inf _ _ _ (MulEquiv.injective _)).symm
 have hzjf : ∀ (j : {Ki : Subgroup G // Pfam Ki}) (k : G), k ∈ KG →
   (Vfam j).map (MulAut.conj k).toMonoidHom = Vfam j := by
  intro j k hk
  apply le_antisymm
  ·
   rintro _ ⟨x, hx, rfl⟩
   exact hzks j k hk x hx
  ·
   intro x hx
   refine ⟨k⁻¹ * x * k, ?_, by
    change k * (k⁻¹ * x * k) * k⁻¹ = x
    group⟩
   have h7 := hzks j k⁻¹ (KG.inv_mem hk) x hx
   rwa [inv_inv] at h7
 have hzix : ∀ v ∈ VG, ∀ z ∈ VG, v * z * v⁻¹ = z := by
  intro v hv z hz
  rw [hzxd v hv z hz]
  group
 have horbitSup_normal : ∀ i₀ : {Ki : Subgroup G // Pfam Ki},
   Subgroup.normalizer
    (((⨆ j ∈ MulAction.orbit (↥A) i₀, Vfam j : Subgroup G)) : Set G) = ⊤ := by
  intro i₀
  set S : Subgroup G := ⨆ j ∈ MulAction.orbit (↥A) i₀, Vfam j with hSdef
  have hzps : S ≤ VG := iSup₂_le fun j _ => hzik j
  rw [eq_top_iff, ← h323G]
  have hmapS : ∀ f : G →* G, S.map f = ⨆ j ∈ MulAction.orbit (↥A) i₀, (Vfam j).map f := by
   intro f
   rw [hSdef, Subgroup.map_iSup]
   exact iSup_congr fun j => Subgroup.map_iSup _ _
  have hApart : ∀ g : G, g ∈ A → g ∈ Subgroup.normalizer (S : Set G) := by
   intro g hgA
   apply zb
   rw [hmapS]
   apply le_antisymm
   ·
    refine iSup₂_le fun j hj => ?_
    rw [← hziw ⟨g, hgA⟩ j, hSdef]
    obtain ⟨b, hb⟩ := hj
    have hb' : b • i₀ = j := hb
    refine le_iSup₂ (f := fun j' (_ : j' ∈ MulAction.orbit (↥A) i₀) => Vfam j')
     ((⟨g, hgA⟩ : ↥A) • j) ⟨⟨g, hgA⟩ * b, ?_⟩
    change (⟨g, hgA⟩ * b : ↥A) • i₀ = (⟨g, hgA⟩ : ↥A) • j
    rw [mul_smul, hb']
   ·
    rw [hSdef]
    refine iSup₂_le fun j hj => ?_
    have h7 : Vfam j = (Vfam ((⟨g, hgA⟩ : ↥A)⁻¹ • j)).map
      (MulAut.conj (g : G)).toMonoidHom := by
     rw [← hziw ⟨g, hgA⟩ ((⟨g, hgA⟩ : ↥A)⁻¹ • j), smul_inv_smul]
    rw [h7]
    obtain ⟨b, hb⟩ := hj
    have hb' : b • i₀ = j := hb
    refine le_iSup₂
     (f := fun j' (_ : j' ∈ MulAction.orbit (↥A) i₀) =>
      (Vfam j').map (MulAut.conj (g : G)).toMonoidHom)
     ((⟨g, hgA⟩ : ↥A)⁻¹ • j) ⟨(⟨g, hgA⟩ : ↥A)⁻¹ * b, ?_⟩
    change ((⟨g, hgA⟩ : ↥A)⁻¹ * b) • i₀ = (⟨g, hgA⟩ : ↥A)⁻¹ • j
    rw [mul_smul, hb']
  refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
  ·
   intro v hv
   rw [Subgroup.mem_normalizer_iff]
   intro z
   constructor
   ·
    intro hz
    rw [hzix v hv z (hzps hz)]
    exact hz
   ·
    intro hz
    have hzVG : z ∈ VG := by
     have h8 : v⁻¹ * (v * z * v⁻¹) * v = z := by group
     have h9 := hzjg.conj_mem _ (hzps hz) v⁻¹
     rw [inv_inv] at h9
     rw [← h8]
     exact h9
    rwa [hzix v hv z hzVG] at hz
  ·
   intro k hk
   apply zb
   rw [hmapS]
   refine le_antisymm (iSup₂_le fun j hj => ?_) ?_
   ·
    rw [hzjf j k hk, hSdef]
    exact le_iSup₂ (f := fun j' (_ : j' ∈ MulAction.orbit (↥A) i₀) => Vfam j') j hj
   ·
    rw [hSdef]
    refine iSup₂_le fun j hj => ?_
    rw [← hzjf j k hk]
    exact le_iSup₂
     (f := fun j' (_ : j' ∈ MulAction.orbit (↥A) i₀) =>
      (Vfam j').map (MulAut.conj k).toMonoidHom) j hj
  ·
   intro g hg
   refine hApart g ?_
   rw [hAdef]
   exact Subgroup.mem_sup_left hg
  ·
   intro g hg
   refine hApart g ?_
   rw [hAdef]
   exact Subgroup.mem_sup_right hg
 have htrans : ∀ i j : {Ki : Subgroup G // Pfam Ki}, j ∈ MulAction.orbit (↥A) i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, j₀, hj₀⟩ := hcon
  set S₁ : Subgroup G := ⨆ j ∈ MulAction.orbit (↥A) i₀, Vfam j with hS₁def
  set S₂ : Subgroup G := ⨆ j ∈ MulAction.orbit (↥A) j₀, Vfam j with hS₂def
  have hzro : S₁.Normal := Subgroup.normalizer_eq_top_iff.mp (horbitSup_normal i₀)
  have hzbcn : S₂.Normal := Subgroup.normalizer_eq_top_iff.mp (horbitSup_normal j₀)
  have horb_disj : ∀ j, j ∈ MulAction.orbit (↥A) i₀ → j ∉ MulAction.orbit (↥A) j₀ := by
   intro j hj1 hj2
   apply hj₀
   obtain ⟨g, hg⟩ := hj1
   obtain ⟨g', hg'⟩ := hj2
   have hg2 : g • i₀ = j := hg
   have hg'2 : g' • j₀ = j := hg'
   refine ⟨g'⁻¹ * g, ?_⟩
   change (g'⁻¹ * g) • i₀ = j₀
   rw [mul_smul, hg2, ← hg'2, inv_smul_smul]
  have hzuy : S₁ ⊓ S₂ = ⊥ := by
   set s₁ : Finset {Ki : Subgroup G // Pfam Ki} :=
    Finset.univ.filter (· ∈ MulAction.orbit (↥A) i₀) with hs₁def
   set s₂ : Finset {Ki : Subgroup G // Pfam Ki} :=
    Finset.univ.filter (· ∈ MulAction.orbit (↥A) j₀) with hs₂def
   have hmem₁ : ∀ j, j ∈ s₁ ↔ j ∈ MulAction.orbit (↥A) i₀ := by
    intro j
    rw [hs₁def, Finset.mem_filter]
    simp
   have hmem₂ : ∀ j, j ∈ s₂ ↔ j ∈ MulAction.orbit (↥A) j₀ := by
    intro j
    rw [hs₂def, Finset.mem_filter]
    simp
   have hst : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact horb_disj j ((hmem₁ j).mp hj1) ((hmem₂ j).mp hj2)
   have hdisj := zgj
    (fun i : {Ki : Subgroup G // Pfam Ki} => (Vfam i).subgroupOf VG) efam
    (fun i v hv => hefam_fix i v (Subgroup.mem_subgroupOf.mp hv))
    (fun i j hij v hv => hefam_kill i j hij v (Subgroup.mem_subgroupOf.mp hv))
    (hzkr (kK - 1)) s₁ s₂ hst
   have hSmap : ∀ (i₀' : {Ki : Subgroup G // Pfam Ki})
     (s : Finset {Ki : Subgroup G // Pfam Ki}),
     (∀ j, j ∈ s ↔ j ∈ MulAction.orbit (↥A) i₀') →
     (⨆ j ∈ MulAction.orbit (↥A) i₀', Vfam j : Subgroup G)
      = (⨆ j ∈ s, (Vfam j).subgroupOf VG).map VG.subtype := by
    intro i₀' s hmem
    have h8 : ((⨆ j ∈ s, (Vfam j).subgroupOf VG : Subgroup ↥VG)).map VG.subtype
      = ⨆ j ∈ s, ((Vfam j).subgroupOf VG).map VG.subtype := by
     rw [Subgroup.map_iSup]
     exact iSup_congr fun j => Subgroup.map_iSup _ _
    rw [h8]
    have h9 : ∀ j : {Ki : Subgroup G // Pfam Ki},
      ((Vfam j).subgroupOf VG).map VG.subtype = Vfam j := by
     intro j
     rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr (hzik j)]
    refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun j hj => ?_)
    ·
     rw [← h9 j]
     exact le_iSup₂
      (f := fun j' (_ : j' ∈ s) => ((Vfam j').subgroupOf VG).map VG.subtype) j
      ((hmem j).mpr hj)
    ·
     rw [h9 j]
     exact le_iSup₂ (f := fun j' (_ : j' ∈ MulAction.orbit (↥A) i₀') => Vfam j') j
      ((hmem j).mp hj)
   rw [hS₁def, hS₂def, hSmap i₀ s₁ hmem₁, hSmap j₀ s₂ hmem₂,
    ← Subgroup.map_inf _ _ _ VG.subtype_injective, (disjoint_iff.mp hdisj),
    Subgroup.map_bot]
  have hzxe : S₁ ≤ H :=
   (iSup₂_le fun j _ => hzik j).trans hzll
  have hzxf : S₂ ≤ H :=
   (iSup₂_le fun j _ => hzik j).trans hzll
  rcases h311 S₁ S₂ hzxe hzxf hzuy with h7 | h7
  ·
   refine hzji i₀ (le_bot_iff.mp (le_trans ?_ (le_of_eq h7)))
   rw [hS₁def]
   exact le_iSup₂ (f := fun j' (_ : j' ∈ MulAction.orbit (↥A) i₀) => Vfam j') i₀
    (MulAction.mem_orbit_self i₀)
  ·
   refine hzji j₀ (le_bot_iff.mp (le_trans ?_ (le_of_eq h7)))
   rw [hS₂def]
   exact le_iSup₂ (f := fun j' (_ : j' ∈ MulAction.orbit (↥A) j₀) => Vfam j') j₀
    (MulAction.mem_orbit_self j₀)
 have hzbay : Nontrivial ↥R₀ := by
  rw [← Finite.one_lt_card_iff_nontrivial, hr_card]
  exact hr_prime.one_lt
 obtain ⟨x₀, hx₀_ne⟩ := exists_ne (1 : ↥R₀)
 set xG : G := (x₀ : G) with hxGdef
 have hxR₀ : xG ∈ R₀ := x₀.2
 have hxG_ne : xG ≠ 1 := by
  intro h7
  exact hx₀_ne (Subtype.ext h7)
 have hxG_ord : orderOf xG = r := by
  have h1 : orderOf xG ∣ r := by
   rw [← hr_card]
   have h0 : orderOf xG = orderOf x₀ :=
    orderOf_injective R₀.subtype R₀.subtype_injective x₀
   rw [h0]
   exact orderOf_dvd_natCard x₀
  rcases (Nat.Prime.eq_one_or_self_of_dvd hr_prime _ h1) with h2 | h2
  ·
   exact absurd (orderOf_eq_one_iff.mp h2) hxG_ne
  ·
   exact h2
 have hzpow : Subgroup.zpowers xG = R₀ := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxR₀)
  rw [Nat.card_zpowers, hr_card, hxG_ord]
 have hxA_mem : xG ∈ A := by
  rw [hAdef]
  exact Subgroup.mem_sup_right hxR₀
 set xA : ↥A := ⟨xG, hxA_mem⟩ with hxAdef
 set permF : ↥A →* Equiv.Perm {Ki : Subgroup G // Pfam Ki} :=
  MulAction.toPermHom (↥A) {Ki : Subgroup G // Pfam Ki} with hpermFdef
 have hperm_apply : ∀ (a : ↥A) (i : {Ki : Subgroup G // Pfam Ki}),
   permF a i = a • i := fun _ _ => rfl
 have hzki : (P.map H.subtype : Subgroup G) ≤ A := by
  rw [hAdef]
  exact le_sup_left
 have hzjd : R₀ ≤ A := by
  rw [hAdef]
  exact le_sup_right
 have hzqy : KG ⊓ Subgroup.centralizer (VG : Set G) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxK, hxC⟩
  rw [hKG] at hxK
  obtain ⟨k, hk, rfl⟩ := hxK
  have hkC : k ∈ Subgroup.centralizer ((V : Subgroup ↥H) : Set ↥H) := by
   rw [Subgroup.mem_centralizer_iff]
   intro w hw
   have h8 := Subgroup.mem_centralizer_iff.mp hxC (H.subtype w) (by
    rw [hVG]
    exact ⟨w, hw, rfl⟩)
   exact Subtype.ext (by simpa using h8)
  have h9 : k ∈ V ⊓ K := ⟨hCHV ▸ hkC, hk⟩
  rw [hzir, Subgroup.mem_bot] at h9
  rw [Subgroup.mem_bot, h9, map_one]
 have hnotallfix : ¬ ∀ i : {Ki : Subgroup G // Pfam Ki}, xA • i = i := by
  intro hallfix
  have hDnorm : (permF.ker).Normal := MonoidHom.normal_ker permF
  have hzok : R₀.subgroupOf A ≤ permF.ker := by
   intro z hz
   have hzR₀ : (z : G) ∈ R₀ := Subgroup.mem_subgroupOf.mp hz
   rw [← hzpow] at hzR₀
   obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hzR₀
   have hzA : z = xA ^ k := by
    refine Subtype.ext ?_
    rw [← hk]
    rfl
   rw [MonoidHom.mem_ker, hzA, map_zpow]
   have hx1 : permF xA = 1 := by
    refine Equiv.ext fun i => ?_
    rw [hperm_apply, Equiv.Perm.one_apply]
    exact hallfix i
   rw [hx1, one_zpow]
  have hzuz : (P.map H.subtype : Subgroup G).subgroupOf A ≤ permF.ker := by
   have hcommA : (⁅(P.map H.subtype : Subgroup G).subgroupOf A, R₀.subgroupOf A⁆
     : Subgroup ↥A) = (P.map H.subtype : Subgroup G).subgroupOf A := by
    apply Subgroup.map_injective (Subgroup.subtype_injective A)
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
     Subgroup.subgroupOf_map_subtype,
     inf_eq_left.mpr hzki, inf_eq_left.mpr hzjd, h321G]
   calc
    (P.map H.subtype : Subgroup G).subgroupOf A
     = ⁅(P.map H.subtype : Subgroup G).subgroupOf A, R₀.subgroupOf A⁆ := hcommA.symm
    _ ≤ ⁅(P.map H.subtype : Subgroup G).subgroupOf A, permF.ker⁆ :=
      Subgroup.commutator_mono le_rfl hzok
    _ ≤ permF.ker := Subgroup.commutator_le_right _ _
  have hD_top : permF.ker = ⊤ := by
   rw [eq_top_iff]
   have h7 : ((P.map H.subtype : Subgroup G) ⊔ R₀).subgroupOf A ≤ permF.ker := by
    rw [Subgroup.subgroupOf_sup hzki hzjd]
    exact sup_le hzuz hzok
   rw [← hAdef, Subgroup.subgroupOf_self] at h7
   exact h7
  have hznj : ∀ i : {Ki : Subgroup G // Pfam Ki},
    Subgroup.normalizer ((Vfam i : Subgroup G) : Set G) = ⊤ := by
   intro i
   rw [eq_top_iff, ← h323G]
   have hApart : ∀ g : G, g ∈ A →
     g ∈ Subgroup.normalizer ((Vfam i : Subgroup G) : Set G) := by
    intro g hgA
    apply zb
    rw [← hziw ⟨g, hgA⟩ i]
    have h8 : (⟨g, hgA⟩ : ↥A) • i = i := by
     have h9 : (⟨g, hgA⟩ : ↥A) ∈ permF.ker := by
      rw [hD_top]
      exact Subgroup.mem_top _
     rw [MonoidHom.mem_ker] at h9
     have h10 := congrArg (fun σ : Equiv.Perm {Ki : Subgroup G // Pfam Ki} => σ i) h9
     simpa [hperm_apply] using h10
    rw [h8]
   refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
   ·
    intro v hv
    rw [Subgroup.mem_normalizer_iff]
    intro z
    constructor
    ·
     intro hz
     rw [hzix v hv z (hzik i hz)]
     exact hz
    ·
     intro hz
     have hzVG : z ∈ VG := by
      have h8 : v⁻¹ * (v * z * v⁻¹) * v = z := by group
      have h9 := hzjg.conj_mem _ (hzik i hz) v⁻¹
      rw [inv_inv] at h9
      rw [← h8]
      exact h9
     rwa [hzix v hv z hzVG] at hz
   ·
    intro k hk
    exact zb (hzjf i k hk)
   ·
    intro g hg
    exact hApart g (hzki hg)
   ·
    intro g hg
    exact hApart g (hzjd hg)
  have hsub : Subsingleton {Ki : Subgroup G // Pfam Ki} := by
   refine ⟨fun i j => ?_⟩
   by_contra hij
   have := Subgroup.normalizer_eq_top_iff.mp (hznj i)
   have := Subgroup.normalizer_eq_top_iff.mp (hznj j)
   rcases h311 (Vfam i) (Vfam j) ((hzik i).trans hzll)
    ((hzik j).trans hzll) (hzni i j hij) with h7 | h7
   ·
    exact hzji i h7
   ·
    exact hzji j h7
  have hne_ι : Nonempty {Ki : Subgroup G // Pfam Ki} := by
   by_contra hempty
   rw [not_nonempty_iff] at hempty
   rw [iSup_of_empty] at hspan
   apply hzte
   rw [eq_bot_iff]
   intro v hv
   have h8 : (⟨v, hv⟩ : ↥VG) ∈ (⊥ : Subgroup ↥VG) := by
    rw [hspan]
    exact Subgroup.mem_top _
   rw [Subgroup.mem_bot] at h8
   rw [Subgroup.mem_bot]
   exact congrArg Subtype.val h8
  obtain ⟨i₀⟩ := hne_ι
  have hzva : (Vfam i₀).subgroupOf VG = ⊤ := by
   rw [← hspan]
   apply le_antisymm (le_iSup _ i₀)
   refine iSup_le fun j => ?_
   rw [Subsingleton.elim j i₀]
  have hzxg : VG ≤ Subgroup.centralizer (((i₀ : Subgroup G)) : Set G) := by
   intro w hw
   have h8 : (⟨w, hw⟩ : ↥VG) ∈ (Vfam i₀).subgroupOf VG := by
    rw [hzva]
    exact Subgroup.mem_top _
   rw [Subgroup.mem_subgroupOf] at h8
   exact (Subgroup.mem_inf.mp h8).2
  have hzxh : (i₀ : Subgroup G) = ⊥ := by
   rw [eq_bot_iff]
   intro k hk
   have hkC : k ∈ Subgroup.centralizer (VG : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro w hwVG
    exact (Subgroup.mem_centralizer_iff.mp (hzxg hwVG) k hk).symm
   have h9 : k ∈ KG ⊓ Subgroup.centralizer (VG : Set G) := ⟨hKi_le i₀ hk, hkC⟩
   rwa [hzqy] at h9
  have h10 := hzmj i₀
  rw [hzxh, Subgroup.relIndex_bot_left] at h10
  nlinarith [h337, h10, hq_prime.one_lt, sq q]
 obtain ⟨i₁, hi₁⟩ := not_forall.mp hnotallfix
 set normR : ↥VG →* ↥VG := avgConj R₀ VG with hnormRdef
 have hfix_only : ∀ (j : {Ki : Subgroup G // Pfam Ki}), xA • j ≠ j →
   ∀ b : ↥A, (b : G) ∈ R₀ → b • j = j → (b : G) = 1 := by
  intro j hj b hbR₀ hbfix
  by_contra hbne
  have hbord : orderOf (b : G) = r := by
   have h1 : orderOf (b : G) ∣ r := by
    rw [← hr_card]
    have h0 : orderOf ((b : G)) = orderOf (⟨(b : G), hbR₀⟩ : ↥R₀) :=
     orderOf_injective R₀.subtype R₀.subtype_injective ⟨(b : G), hbR₀⟩
    rw [h0]
    exact orderOf_dvd_natCard _
   rcases Nat.Prime.eq_one_or_self_of_dvd hr_prime _ h1 with h2 | h2
   ·
    exact absurd (orderOf_eq_one_iff.mp h2) hbne
   ·
    exact h2
  have hzb : Subgroup.zpowers (b : G) = R₀ := by
   apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hbR₀)
   rw [Nat.card_zpowers, hr_card, hbord]
  have hxz : xG ∈ Subgroup.zpowers (b : G) := by
   rw [hzb]
   exact hxR₀
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hxz
  apply hj
  have hxAm : xA = b ^ m := by
   refine Subtype.ext ?_
   change xG = ((b ^ m : ↥A) : G)
   rw [← hm]
   rfl
  rw [hxAm]
  exact Subgroup.zpow_mem (MulAction.stabilizer (↥A) j) hbfix m
 have hnorm_proj : ∀ (j : {Ki : Subgroup G // Pfam Ki}), xA • j ≠ j →
   ∀ v : ↥VG, (v : G) ∈ Vfam j → efam j (normR v) = v ^ q ^ (kK - 1) := by
  intro j hj v hv
  have h1 : efam j (normR v) = ∏ b : ↥R₀, efam j (avgFactor R₀ VG v b) := by
   rw [show normR v = ∏ b : ↥R₀, avgFactor R₀ VG v b from zdd R₀ VG v,
    map_prod]
  rw [h1]
  have h2 : ∀ b : ↥R₀, b ≠ 1 → efam j (avgFactor R₀ VG v b) = 1 := by
   intro b hbne
   set bA : ↥A := ⟨(b : G), hzjd b.2⟩ with hbAdef
   have hbA_ne : bA • j ≠ j := by
    intro hfixb
    apply hbne
    have h3 := hfix_only j hj bA b.2 hfixb
    exact Subtype.ext h3
   have h4 : ((avgFactor R₀ VG v b : ↥VG) : G) ∈ Vfam (bA • j) := by
    rw [hziw bA j]
    refine ⟨(v : G), hv, ?_⟩
    rw [zbm]
    rfl
   exact hefam_kill j (bA • j) (Ne.symm hbA_ne) _ h4
  rw [Finset.prod_eq_single (1 : ↥R₀) (fun b _ hbne => h2 b hbne)
   (fun h => absurd (Finset.mem_univ _) h)]
  have h5 : avgFactor R₀ VG v (1 : ↥R₀) = v := by
   refine Subtype.ext ?_
   rw [zbm]
   simp
  rw [h5]
  exact hefam_fix j v hv
 have hnorm_inj : ∀ (j : {Ki : Subgroup G // Pfam Ki}), xA • j ≠ j →
   ∀ v w : ↥VG, (v : G) ∈ Vfam j → (w : G) ∈ Vfam j → normR v = normR w → v = w := by
  intro j hj v w hv hw heq
  have h1 : v ^ q ^ (kK - 1) = w ^ q ^ (kK - 1) := by
   rw [← hnorm_proj j hj v hv, ← hnorm_proj j hj w hw, heq]
  have h2 : (v⁻¹ * w) ^ q ^ (kK - 1) = 1 := by
   rw [mul_pow, inv_pow, h1, inv_mul_cancel]
  have h3 := hzkr (kK - 1) _ h2
  rwa [inv_mul_eq_one] at h3
 have hnorm_mem_C : ∀ v : ↥VG,
   ((normR v : ↥VG) : G) ∈ VG ⊓ Subgroup.centralizer (R₀ : Set G) := by
  intro v
  refine Subgroup.mem_inf.mpr ⟨(normR v).2, ?_⟩
  rw [hnormRdef]
  exact zea _ _ v
 have hzol : Nat.card ↥(Vfam i₁) = p := by
  have hle : Nat.card ↥(Vfam i₁) ≤ p := by
   rw [← h319]
   have hinj : Function.Injective (fun v : ↥(Vfam i₁) =>
     (⟨((normR ⟨(v : G), hzik i₁ v.2⟩ : ↥VG) : G), hnorm_mem_C _⟩
      : ↥(VG ⊓ Subgroup.centralizer (R₀ : Set G)))) := by
    intro v w hvw
    have h0' := Subtype.ext_iff.mp hvw
    have h0 : ((normR ⟨(v : G), hzik i₁ v.2⟩ : ↥VG) : G)
      = ((normR ⟨(w : G), hzik i₁ w.2⟩ : ↥VG) : G) := h0'
    have h1 : normR ⟨(v : G), hzik i₁ v.2⟩ = normR ⟨(w : G), hzik i₁ w.2⟩ :=
     Subtype.ext h0
    have h2 := hnorm_inj i₁ hi₁ _ _ v.2 w.2 h1
    have h3' := Subtype.ext_iff.mp h2
    have h3 : (v : G) = (w : G) := h3'
    exact Subtype.ext h3
   exact Nat.card_le_card_of_injective _ hinj
  have hpg : IsPGroup p ↥(Vfam i₁) := fun g => ⟨1, by
   refine Subtype.ext ?_
   rw [pow_one]
   have h7 := hzip.2 ⟨(g : G), hzik i₁ g.2⟩
   have h8 := congrArg Subtype.val h7
   simpa using h8⟩
  obtain ⟨c, hc⟩ := hpg.exists_card_eq
  have h2 : Nat.card ↥(Vfam i₁) ≠ 1 := fun h =>
   hzji i₁ (Subgroup.eq_bot_of_card_eq _ h)
  rw [hc] at hle h2 ⊢
  rcases c with _ | c'
  ·
   rw [pow_zero] at h2
   exact absurd rfl h2
  ·
   rcases c' with _ | c''
   ·
    rw [pow_one]
   ·
    exfalso
    have h3 : p ^ 2 ≤ p ^ (c'' + 1 + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have h4 : p < p ^ 2 := by nlinarith [hp.one_lt]
    omega
 have hznk : ∀ j : {Ki : Subgroup G // Pfam Ki}, Nat.card ↥(Vfam j) = p := by
  intro j
  obtain ⟨a, ha⟩ := htrans i₁ j
  rw [← ha, hziw]
  rw [← Nat.card_congr
   (Subgroup.equivMapOfInjective (Vfam i₁) _ (MulEquiv.injective _)).toEquiv]
  exact hzol
 have hzis : (⁅KG, R₀⁆ : Subgroup G) ≤ KG := by
  rw [Subgroup.commutator_le]
  intro g₁ hg₁ g₂ hg₂
  have h7 : g₂ ∈ Subgroup.normalizer (KG : Set G) := hzju (hzjd hg₂)
  have h8 : g₂ * g₁ * g₂⁻¹ ∈ KG := (Subgroup.mem_normalizer_iff.mp h7 g₁).mp hg₁
  have h9 : g₁ * (g₂ * g₁⁻¹ * g₂⁻¹) ∈ KG := by
   refine KG.mul_mem hg₁ ?_
   have h10 := KG.inv_mem h8
   simpa [mul_assoc] using h10
  have h11 : ⁅g₁, g₂⁆ = g₁ * (g₂ * g₁⁻¹ * g₂⁻¹) := by
   rw [commutatorElement_def]
   group
  rw [h11]
  exact h9
 have hfix_eq : ∀ j : {Ki : Subgroup G // Pfam Ki}, xA • j = j →
   (j : Subgroup G) = (⁅KG, R₀⁆ : Subgroup G) := by
  intro j hjfix
  have : Fact p.Prime := ⟨hp⟩
  have hzbco : IsCyclic ↥(Vfam j) := isCyclic_of_prime_card (hznk j)
  have hzvb : KG ≤ Subgroup.normalizer ((Vfam j : Subgroup G) : Set G) := fun k hk =>
   zb (hzjf j k hk)
  have hzvc : R₀ ≤ Subgroup.normalizer ((Vfam j : Subgroup G) : Set G) := by
   intro g hg
   have hgA : g ∈ A := hzjd hg
   have hsmulfix : (⟨g, hgA⟩ : ↥A) • j = j := by
    have hgz : g ∈ Subgroup.zpowers xG := by
     rw [hzpow]
     exact hg
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgz
    have h7 : (⟨g, hgA⟩ : ↥A) = xA ^ k := by
     refine Subtype.ext ?_
     change g = ((xA ^ k : ↥A) : G)
     rw [← hk]
     rfl
    rw [h7]
    exact Subgroup.zpow_mem (MulAction.stabilizer (↥A) j) hjfix k
   apply zb
   rw [← hziw ⟨g, hgA⟩ j, hsmulfix]
  have hcomm_le : (⁅KG, R₀⁆ : Subgroup G)
    ≤ KG ⊓ Subgroup.centralizer ((Vfam j : Subgroup G) : Set G) := by
   refine le_inf hzis ?_
   rw [Subgroup.commutator_le]
   intro g₁ hg₁ g₂ hg₂
   exact zbw (hzvb hg₁) (hzvc hg₂)
  have hC_eq : KG ⊓ Subgroup.centralizer ((Vfam j : Subgroup G) : Set G)
    = (j : Subgroup G) := by
   have hj_le : (j : Subgroup G)
     ≤ KG ⊓ Subgroup.centralizer ((Vfam j : Subgroup G) : Set G) := by
    refine le_inf (hKi_le j) ?_
    intro k hk
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    have h7 := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hw).2 k hk
    exact h7.symm
   have hC_ne : KG ⊓ Subgroup.centralizer ((Vfam j : Subgroup G) : Set G) ≠ KG := by
    intro heq
    have h7 : Vfam j ≤ VG ⊓ Subgroup.centralizer (KG : Set G) := by
     intro w hw
     refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp hw).1, ?_⟩
     rw [Subgroup.mem_centralizer_iff]
     intro k hk
     have h8 : k ∈ KG ⊓ Subgroup.centralizer ((Vfam j : Subgroup G) : Set G) := by
      rw [heq]
      exact hk
     exact (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp h8).2 w hw).symm
    rw [hzkg, le_bot_iff] at h7
    exact hzji j h7
   set X : Subgroup G := KG ⊓ Subgroup.centralizer ((Vfam j : Subgroup G) : Set G)
    with hXdef
   have hX_le : X ≤ KG := inf_le_left
   have h1 : ((j : Subgroup G)).relIndex X * X.relIndex KG = q := by
    rw [← hzmj j]
    exact Subgroup.relIndex_mul_relIndex _ _ _ hj_le hX_le
   rcases hq_prime.eq_one_or_self_of_dvd _ (Dvd.intro_left _ h1) with h2 | h2
   ·
    exfalso
    apply hC_ne
    have h3 : KG ≤ X := by
     rw [← Subgroup.subgroupOf_eq_top, ← Subgroup.index_eq_one]
     exact h2
    exact le_antisymm hX_le h3
   ·
    rw [h2] at h1
    have h3 : ((j : Subgroup G)).relIndex X = 1 :=
     Nat.eq_of_mul_eq_mul_right hq_prime.pos (h1.trans (one_mul q).symm)
    have h4 : X ≤ (j : Subgroup G) := by
     rw [← Subgroup.subgroupOf_eq_top, ← Subgroup.index_eq_one]
     exact h3
    exact le_antisymm h4 hj_le
  have hzxi : Nat.card ↥(⁅KG, R₀⁆ : Subgroup G) = q ^ (kK - 1) := by
   have h1 := Subgroup.card_mul_index ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
   rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzis).toEquiv, hzjk,
    hkK] at h1
   have h2 : q ^ (kK - 1) * q = q ^ kK := by
    rw [← pow_succ]
    congr 1
    omega
   rw [← h2] at h1
   exact Nat.eq_of_mul_eq_mul_right hq_prime.pos h1
  have hle : (⁅KG, R₀⁆ : Subgroup G) ≤ (j : Subgroup G) := hC_eq ▸ hcomm_le
  have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [hzxi, hzlm j])
  exact heq.symm
 have hnorm_surj : ∀ w : ↥VG, (w : G) ∈ VG ⊓ Subgroup.centralizer (R₀ : Set G) →
   ∃ v : ↥VG, (v : G) ∈ Vfam i₁ ∧ normR v = w := by
  have hfinj : Function.Injective (fun v : ↥(Vfam i₁) =>
    (⟨((normR ⟨(v : G), hzik i₁ v.2⟩ : ↥VG) : G), hnorm_mem_C _⟩
     : ↥(VG ⊓ Subgroup.centralizer (R₀ : Set G)))) := by
   intro v w hvw
   have h0' := Subtype.ext_iff.mp hvw
   have h0 : ((normR ⟨(v : G), hzik i₁ v.2⟩ : ↥VG) : G)
     = ((normR ⟨(w : G), hzik i₁ w.2⟩ : ↥VG) : G) := h0'
   have h1 : normR ⟨(v : G), hzik i₁ v.2⟩ = normR ⟨(w : G), hzik i₁ w.2⟩ :=
    Subtype.ext h0
   have h2 := hnorm_inj i₁ hi₁ _ _ v.2 w.2 h1
   have h3' := Subtype.ext_iff.mp h2
   have h3 : (v : G) = (w : G) := h3'
   exact Subtype.ext h3
  have hfbij : Function.Bijective (fun v : ↥(Vfam i₁) =>
    (⟨((normR ⟨(v : G), hzik i₁ v.2⟩ : ↥VG) : G), hnorm_mem_C _⟩
     : ↥(VG ⊓ Subgroup.centralizer (R₀ : Set G)))) := by
   rw [Nat.bijective_iff_injective_and_card]
   exact ⟨hfinj, by rw [hzol, h319]⟩
  intro w hw
  obtain ⟨v, hv⟩ := hfbij.2 ⟨(w : G), hw⟩
  refine ⟨⟨(v : G), hzik i₁ v.2⟩, v.2, ?_⟩
  have h5' := Subtype.ext_iff.mp hv
  have h5 : ((normR ⟨(v : G), hzik i₁ v.2⟩ : ↥VG) : G) = (w : G) := h5'
  exact Subtype.ext h5
 have hnonfix_in_orbit : ∀ j : {Ki : Subgroup G // Pfam Ki}, xA • j ≠ j →
   ∃ b : ↥A, (b : G) ∈ R₀ ∧ b • i₁ = j := by
  intro j hj
  by_contra hnotin
  push Not at hnotin
  rcases (Vfam j).bot_or_exists_ne_one with h1 | ⟨g, hg, hgne⟩
  ·
   exact hzji j h1
  set vj : ↥VG := ⟨g, hzik j hg⟩ with hvjdef
  have h2 : efam j (normR vj) = vj ^ q ^ (kK - 1) := hnorm_proj j hj vj hg
  have h3 : vj ^ q ^ (kK - 1) ≠ 1 := by
   intro h4
   apply hgne
   exact congrArg Subtype.val (hzkr (kK - 1) vj h4)
  obtain ⟨v, hv, hveq⟩ := hnorm_surj (normR vj) (hnorm_mem_C vj)
  have h6 : efam j (normR v) = 1 := by
   have h7 : efam j (normR v) = ∏ b : ↥R₀, efam j (avgFactor R₀ VG v b) := by
    rw [show normR v = ∏ b : ↥R₀, avgFactor R₀ VG v b from zdd R₀ VG v,
     map_prod]
   rw [h7]
   refine Finset.prod_eq_one fun b _ => ?_
   set bA : ↥A := ⟨(b : G), hzjd b.2⟩ with hbAdef
   have h8 : ((avgFactor R₀ VG v b : ↥VG) : G) ∈ Vfam (bA • i₁) := by
    rw [hziw bA i₁]
    refine ⟨(v : G), hv, ?_⟩
    rw [zbm]
    rfl
   exact hefam_kill j (bA • i₁) (fun h9 => hnotin bA b.2 h9.symm) _ h8
  rw [hveq] at h6
  rw [h6] at h2
  exact h3 h2.symm
 have horbit_card : (MulAction.orbit (↥(R₀.subgroupOf A)) i₁).ncard = r := by
  rw [← Nat.card_coe_set_eq,
   Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (↥(R₀.subgroupOf A)) i₁),
   ← Subgroup.index_eq_card]
  have hstab : MulAction.stabilizer (↥(R₀.subgroupOf A)) i₁ = ⊥ := by
   rw [eq_bot_iff]
   intro s hs
   rw [MulAction.mem_stabilizer_iff] at hs
   have h7 : ((s : ↥A) : G) = 1 :=
    hfix_only i₁ hi₁ (s : ↥A) (Subgroup.mem_subgroupOf.mp s.2) hs
   rw [Subgroup.mem_bot]
   exact Subtype.ext (Subtype.ext h7)
  rw [hstab, Subgroup.index_bot,
   Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzjd).toEquiv]
  exact hr_card
 have horbit_mem : ∀ j : {Ki : Subgroup G // Pfam Ki},
   j ∈ MulAction.orbit (↥(R₀.subgroupOf A)) i₁ ↔
    ∃ b : ↥A, (b : G) ∈ R₀ ∧ b • i₁ = j := by
  intro j
  constructor
  ·
   rintro ⟨s, rfl⟩
   exact ⟨(s : ↥A), Subgroup.mem_subgroupOf.mp s.2, rfl⟩
  ·
   rintro ⟨b, hb, rfl⟩
   exact ⟨⟨b, Subgroup.mem_subgroupOf.mpr hb⟩, rfl⟩
 by_cases hexfix : ∃ jstar : {Ki : Subgroup G // Pfam Ki}, xA • jstar = jstar
 ·
  obtain ⟨jstar, hjstar⟩ := hexfix
  have huniv : (Set.univ : Set {Ki : Subgroup G // Pfam Ki})
    = MulAction.orbit (↥(R₀.subgroupOf A)) i₁ ∪ {jstar} := by
   apply Set.eq_of_subset_of_subset
   ·
    intro j _
    by_cases hjfix : xA • j = j
    ·
     right
     rw [Set.mem_singleton_iff]
     exact Subtype.ext ((hfix_eq j hjfix).trans (hfix_eq jstar hjstar).symm)
    ·
     left
     rw [horbit_mem j]
     exact hnonfix_in_orbit j hjfix
   ·
    exact fun j _ => Set.mem_univ j
  have hdisj : Disjoint (MulAction.orbit (↥(R₀.subgroupOf A)) i₁)
    ({jstar} : Set {Ki : Subgroup G // Pfam Ki}) := by
   rw [Set.disjoint_singleton_right]
   intro hmem
   rw [horbit_mem jstar] at hmem
   obtain ⟨b, hbR₀, hbij⟩ := hmem
   have h7 : (b⁻¹ * xA * b) • i₁ = i₁ := by
    rw [mul_smul, mul_smul, hbij, hjstar, ← hbij, inv_smul_smul]
   have h8 : ((b⁻¹ * xA * b : ↥A) : G) ∈ R₀ :=
    R₀.mul_mem (R₀.mul_mem (R₀.inv_mem hbR₀) hxR₀) hbR₀
   have h9 := hfix_only i₁ hi₁ _ h8 h7
   apply hxG_ne
   have h10 : (b : G)⁻¹ * xG * (b : G) = 1 := h9
   calc
    xG = (b : G) * ((b : G)⁻¹ * xG * (b : G)) * (b : G)⁻¹ := by group
    _ = 1 := by rw [h10]; group
  have hn_card : Nat.card {Ki : Subgroup G // Pfam Ki} = r + 1 := by
   rw [← Set.ncard_univ, huniv,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), horbit_card,
    Set.ncard_singleton]
  have hr_odd : Odd r := by
   refine hodd.of_dvd_nat ?_
   rw [← hr_card]
   exact Subgroup.card_subgroup_dvd_card R₀
  have hn_dvd : Nat.card {Ki : Subgroup G // Pfam Ki} ∣ Nat.card G := by
   have huniv2 : MulAction.orbit (↥A) i₁ = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    exact htrans i₁
   have h7 : Nat.card {Ki : Subgroup G // Pfam Ki}
     = (MulAction.stabilizer (↥A) i₁).index := by
    calc
     Nat.card {Ki : Subgroup G // Pfam Ki}
      = Nat.card ↥(Set.univ : Set {Ki : Subgroup G // Pfam Ki}) :=
       (Nat.card_congr (Equiv.Set.univ _)).symm
     _ = Nat.card ↥(MulAction.orbit (↥A) i₁) := by rw [huniv2]
     _ = Nat.card (↥A ⧸ MulAction.stabilizer (↥A) i₁) :=
       Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (↥A) i₁)
     _ = (MulAction.stabilizer (↥A) i₁).index := (Subgroup.index_eq_card _).symm
   rw [h7]
   exact (Subgroup.index_dvd_card _).trans (Subgroup.card_subgroup_dvd_card A)
  have hn_odd : Odd (Nat.card {Ki : Subgroup G // Pfam Ki}) := hodd.of_dvd_nat hn_dvd
  rw [hn_card] at hn_odd
  exact (Nat.not_odd_iff_even.mpr (Odd.add_one hr_odd)) hn_odd
 ·
  push Not at hexfix
  have huniv : MulAction.orbit (↥(R₀.subgroupOf A)) i₁ = Set.univ := by
   rw [Set.eq_univ_iff_forall]
   intro j
   rw [horbit_mem j]
   exact hnonfix_in_orbit j (hexfix j)
  have hn_r : Nat.card {Ki : Subgroup G // Pfam Ki} = r := by
   rw [← Set.ncard_univ, ← huniv, horbit_card]
  have hp_ndvd_n : ¬ p ∣ Nat.card {Ki : Subgroup G // Pfam Ki} := by
   rw [hn_r]
   intro hdvd
   exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hdvd)
  have hPG'_p : IsPGroup p ↥((P.map H.subtype : Subgroup G).subgroupOf A) :=
   (hPp.map H.subtype).of_equiv (Subgroup.subgroupOfEquivOfLe hzki).symm
  obtain ⟨jP, hjP⟩ := hPG'_p.nonempty_fixed_point_of_prime_not_dvd_card
   {Ki : Subgroup G // Pfam Ki} hp_ndvd_n
  have hzbbz : IsCyclic ↥(Vfam jP) := isCyclic_of_prime_card (hznk jP)
  have hzth : KG ≤ Subgroup.normalizer ((Vfam jP : Subgroup G) : Set G) :=
   fun k hk => zb (hzjf jP k hk)
  have hzti : (P.map H.subtype : Subgroup G)
    ≤ Subgroup.normalizer ((Vfam jP : Subgroup G) : Set G) := by
   intro g hg
   have hgA : g ∈ A := hzki hg
   have hsfix : (⟨g, hgA⟩ : ↥A) • jP = jP :=
    hjP ⟨⟨g, hgA⟩, Subgroup.mem_subgroupOf.mpr hg⟩
   apply zb
   rw [← hziw ⟨g, hgA⟩ jP, hsfix]
  have hcommKP_le : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G)
    ≤ Subgroup.centralizer ((Vfam jP : Subgroup G) : Set G) := by
   rw [Subgroup.commutator_le]
   intro g₁ hg₁ g₂ hg₂
   exact zbw (hzth hg₁) (hzti hg₂)
  rw [h324] at hcommKP_le
  have h7 : Vfam jP ≤ VG ⊓ Subgroup.centralizer (KG : Set G) := by
   intro w hw
   refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_inf.mp hw).1, ?_⟩
   rw [Subgroup.mem_centralizer_iff]
   intro k hk
   exact (Subgroup.mem_centralizer_iff.mp (hcommKP_le hk) w hw).symm
  rw [hzkg, le_bot_iff] at h7
  exact hzji jP h7
end Od.BG.Ch1.S03f
end
section
open scoped IsMulCommutative
namespace Od.BG.Ch1_Preliminary
open Od.GroupTheory Od.Is.Ch03 Od.Is.Ch04
variable {p : ℕ}
theorem zbf {Q : Type} [Group Q]
  (hQ : ∀ x y : Q, x * y = y * x) {g : Q} (hg : g ∈ Omega Q p 1) : g ^ p = 1 := by
 induction hg using Subgroup.closure_induction with
 | mem x hx => simpa only [Set.mem_ofPred_eq, pow_one] using hx
 | one => exact one_pow p
 | mul a b _ _ ha hb =>
   have hab : Commute a b := hQ a b
   rw [hab.mul_pow, ha, hb, mul_one]
 | inv a _ ha => rw [inv_pow, ha, inv_one]
theorem zet {Q : Type} [Group Q]
  (hQ : ∀ x y : Q, x * y = y * x) :
  IsElementaryAbelian p ↥(Omega Q p 1) := by
 refine ⟨fun x y => ?_, fun x => ?_⟩
 ·
  exact Subtype.ext (hQ x.val y.val)
 ·
  refine Subtype.ext ?_
  rw [Subgroup.coe_pow, OneMemClass.coe_one]
  exact zbf hQ x.property
theorem zgb {p nA nR : ℕ} [Fact p.Prime]
  (hcop : Nat.Coprime nA nR) (hpR : p ∣ nR) : NeZero ((nA : ZMod p)) := by
 refine ⟨?_⟩
 rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
 intro hpA
 have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpA hpR
 exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hp1)
variable {R : Type} [Group R] {A : Type} [Group A] {φ : A →* MulAut R}
open Od.Is.Ch03.IsAInvariant
 (quotientMulAutHom zk) in
theorem zcp {S : Subgroup R} [S.Normal] (hS : IsAInvariant φ S)
  {H : Subgroup R} (hH : IsAInvariant φ H) :
  IsAInvariant (quotientMulAutHom hS) (H.map (QuotientGroup.mk' S)) := by
 rw [zf]
 intro a q hq
 rw [Subgroup.mem_map] at hq ⊢
 obtain ⟨g, hg, rfl⟩ := hq
 exact ⟨(φ a) g, hH.smul_mem a hg, by rw [zk]⟩
open Od.Is.Ch03.IsAInvariant
 (quotientMulAutHom zk) in
theorem zdi {S : Subgroup R} [S.Normal] (hS : IsAInvariant φ S)
  {Y : Subgroup (R ⧸ S)} (hY : IsAInvariant (quotientMulAutHom hS) Y) :
  IsAInvariant φ (Y.comap (QuotientGroup.mk' S)) := by
 rw [zf]
 intro a r hr
 rw [Subgroup.mem_comap] at hr ⊢
 rw [← zk]
 exact hY.smul_mem a hr
theorem zfo {K : Subgroup R} (hK : IsAInvariant φ K)
  {H : Subgroup R} (hH : IsAInvariant φ H) :
  IsAInvariant hK.restrict (H.subgroupOf K) := by
 rw [zf]
 intro a h hh
 rw [Subgroup.mem_subgroupOf] at hh ⊢
 rw [IsAInvariant.zt]
 exact hH.smul_mem a hh
theorem ze {K : Subgroup R} (hK : IsAInvariant φ K)
  {H : Subgroup ↥K} (hH : IsAInvariant hK.restrict H) :
  IsAInvariant φ (H.map K.subtype) := by
 rw [zf]
 intro a q hq
 rw [Subgroup.mem_map] at hq ⊢
 obtain ⟨h, hh, rfl⟩ := hq
 exact ⟨(hK.restrict a) h, hH.smul_mem a hh, IsAInvariant.zt hK a h⟩
noncomputable def mulAutToEnd (W : Type) [Group W] [IsMulCommutative W] (p : ℕ)
  [Module (ZMod p) (Additive W)] :
  MulAut W →* Module.End (ZMod p) (Additive W) where
 toFun φ := ((MulEquiv.toAdditive φ).toLinearEquiv
   (fun c x => ZMod.map_smul (MulEquiv.toAdditive φ).toAddMonoidHom c x)).toLinearMap
 map_one' := by ext x; rfl
 map_mul' φ ψ := by ext x; rfl
open Od.Is.Ch03.IsAInvariant (quotientMulAutHom) in
theorem zbe
  {R : Type} [Group R] [Finite R] {p : ℕ} [Fact p.Prime] (hpR : p ∣ Nat.card R)
  {A : Type} [Group A] [Finite A] {φ : A →* MulAut R}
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
  zet hQab
 have hEcomm : IsMulCommutative ↥(Omega (R ⧸ S) p 1) := ⟨⟨fun a b => hEea.comm a b⟩⟩
 have hpsmul : ∀ x : Additive ↥(Omega (R ⧸ S) p 1), (p : ℕ) • x = 0 := by
  intro x
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero]
  exact hEea.pow_eq_one x.toMul
 have : Module (ZMod p) (Additive ↥(Omega (R ⧸ S) p 1)) := AddCommGroup.zmodModule hpsmul
 have : NeZero ((Nat.card A : ZMod p)) := zgb hcop hpR
 have hEinv : IsAInvariant (quotientMulAutHom hS) (Omega (R ⧸ S) p 1) :=
  IsAInvariant.zm _
 set ρ : Representation (ZMod p) A (Additive ↥(Omega (R ⧸ S) p 1)) :=
  (mulAutToEnd ↥(Omega (R ⧸ S) p 1) p).comp hEinv.restrict with hρ_def
 have key_rho : ∀ (a : A) (v : Additive ↥(Omega (R ⧸ S) p 1)),
   Additive.toMul (ρ a v) = (hEinv.restrict a) (Additive.toMul v) := fun _ _ => rfl
 set W' := W₀.map (QuotientGroup.mk' S) with hzbcp
 have hW'inv : IsAInvariant (quotientMulAutHom hS) W' := zcp hS hWinv
 set pWg : Subgroup ↥(Omega (R ⧸ S) p 1) := W'.subgroupOf (Omega (R ⧸ S) p 1) with hpWg_def
 have hpWg : IsAInvariant hEinv.restrict pWg := zfo hEinv hW'inv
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
 set Hc : Subgroup ↥(Omega (R ⧸ S) p 1) := Φ qc with hznz
 have hΦpW : Φ pW = pWg := by
  have h1 : (AddSubgroup.toZModSubmodule (n := p)).symm pW = Subgroup.toAddSubgroup pWg := by
   rw [hpW_def, OrderIso.symm_apply_apply]
  simp only [Φ, OrderIso.trans_apply, h1]
  exact Subgroup.toAddSubgroup.symm_apply_apply pWg
 have hmem_Hc : ∀ h : ↥(Omega (R ⧸ S) p 1), h ∈ Hc ↔ (Additive.ofMul h) ∈ qc := by
  intro h
  rw [hznz]
  simp only [Φ, OrderIso.trans_apply, AddSubgroup.mem_toSubgroup',
   AddSubgroup.toZModSubmodule_symm, Submodule.mem_toAddSubgroup]
 have hzzs : IsAInvariant hEinv.restrict Hc := by
  rw [zf]
  intro a h hh
  rw [hmem_Hc] at hh ⊢
  have hmem := ρ.mem_invtSubmodule.mp hqc_invt a
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hmem
  exact hmem _ hh
 have hinf_g : pWg ⊓ Hc = ⊥ := by
  have h := congrArg Φ hinf; rwa [Φ.map_inf, Φ.map_bot, hΦpW, ← hznz] at h
 have hsup_g : pWg ⊔ Hc = ⊤ := by
  have h := congrArg Φ hsup; rwa [Φ.map_sup, Φ.map_top, hΦpW, ← hznz] at h
 set Y : Subgroup (R ⧸ S) := Hc.map (Omega (R ⧸ S) p 1).subtype with hY_def
 have hY_le : Y ≤ Omega (R ⧸ S) p 1 := by rw [hY_def]; exact Subgroup.map_subtype_le _
 have hYinv : IsAInvariant (quotientMulAutHom hS) Y :=
  ze hEinv hzzs
 have hpWg_map : pWg.map (Omega (R ⧸ S) p 1).subtype = W' := by
  rw [hpWg_def, Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype,
   inf_eq_right.mpr hWΩ]
 have hzzt : Y ⊓ W' = ⊥ := by
  rw [hY_def, ← hpWg_map,
   ← Subgroup.map_inf _ _ _ (Omega (R ⧸ S) p 1).subtype_injective,
   inf_comm, hinf_g, Subgroup.map_bot]
 have hzzu : Y ⊔ W' = Omega (R ⧸ S) p 1 := by
  rw [hY_def, ← hpWg_map, ← Subgroup.map_sup, sup_comm, hsup_g, ← MonoidHom.range_eq_map,
   Subgroup.range_subtype]
 refine ⟨Y.comap (QuotientGroup.mk' S), ?_, zdi hS hYinv, ?_, ?_, ?_⟩
 ·
  intro s hs
  rw [Subgroup.mem_comap, QuotientGroup.coe_mk', (QuotientGroup.eq_one_iff s).mpr hs]
  exact Y.one_mem
 ·
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective S)]; exact hY_le
 ·
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective S)]; exact hzzt
 ·
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective S)]; exact hzzu
end Od.BG.Ch1_Preliminary
end
section
open scoped Pointwise commutatorElement
namespace Od.BG.Ch1.OperatorQuotientAction
open Od.Is.Ch03 (IsAInvariant)
open Od.Is.Ch04
section RestrictSelf
theorem zcr
  {A G : Type} [Group A] [Group G] {φ : A →* MulAut G}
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
 rw [zbc ψ]
 rw [Subgroup.map_commutator]
 congr 1
 ·
  ext x
  constructor
  ·
   rintro ⟨_, ⟨h, rfl⟩, rfl⟩
   exact ⟨h, by simp [F, SemidirectProduct.map_inl]⟩
  ·
   rintro ⟨h, rfl⟩
   exact ⟨(SemidirectProduct.inl : H →* H ⋊[ψ] A) h, ⟨h, rfl⟩, by
    simp [F, SemidirectProduct.map_inl]⟩
 ·
  ext x
  constructor
  ·
   rintro ⟨_, ⟨a, rfl⟩, rfl⟩
   exact ⟨a, by simp [F, SemidirectProduct.map_inr]⟩
  ·
   rintro ⟨a, rfl⟩
   exact ⟨(SemidirectProduct.inr : A →* H ⋊[ψ] A) a, ⟨a, rfl⟩, by
    simp [F, SemidirectProduct.map_inr]⟩
theorem zu
  {A G : Type} [Group A] [Group G] [Finite A] [Finite G]
  {φ : A →* MulAut G}
  (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) :
  (actionCommutator (IsAInvariant.actionCommutator φ).toMulAutHom).map
    (actionCommutator φ).subtype = actionCommutator φ := by
 set N : Subgroup G := actionCommutator φ with hN_def
 have hN_inv : IsAInvariant φ N := IsAInvariant.actionCommutator φ
 apply Subgroup.map_injective (f := (SemidirectProduct.inl : G →* G ⋊[φ] A))
  SemidirectProduct.inl_injective
 rw [zcr hN_inv]
 have hN_inl : ((SemidirectProduct.inl : G →* G ⋊[φ] A).comp N.subtype).range
   = ⁅(SemidirectProduct.inl : G →* G ⋊[φ] A).range,
     (SemidirectProduct.inr : A →* G ⋊[φ] A).range⁆ := by
  rw [MonoidHom.range_comp, N.range_subtype, hN_def]
  exact zbc φ
 rw [hN_inl]
 rw [zbc φ]
 have h16b := zfj (φ := φ) hCop hSolv
 simpa only [zeo, zgg] using h16b
end RestrictSelf
section CentralizerOfCyclicAInvariant
theorem zbx
  {A G : Type} [Group A] [Group G] {φ : A →* MulAut G}
  {S : Subgroup G} [IsCyclic ↥S] (hzzv : S.Normal) (hS_inv : IsAInvariant φ S) :
  actionCommutator φ ≤ Subgroup.centralizer (S : Set G) := by
 have hconj : IsAInvariant (MulAut.conj : G →* MulAut G) S := by
  rw [Od.Is.Ch03.zf]
  intro r s hs
  simpa using hzzv.conj_mem s hs r
 have hcomm : ∀ x y : MulAut ↥S, x * y = y * x := by
  intro x y
  apply (IsCyclic.mulAutMulEquiv (G := ↥S)).injective
  rw [map_mul, map_mul]
  exact mul_comm _ _
 set α : G →* MulAut ↥S := hconj.toMulAutHom
 set ρ : A →* MulAut ↥S := hS_inv.toMulAutHom
 have hint : ∀ (a : A) (g : G), ρ a * α g = α ((φ a) g) * ρ a := by
  intro a g
  ext s
  change (φ a) (g * (s : G) * g⁻¹) = (φ a) g * (φ a) (s : G) * ((φ a) g)⁻¹
  rw [map_mul, map_mul, map_inv]
 have heq : ∀ (a : A) (g : G), α ((φ a) g) = α g := by
  intro a g
  have hi := hint a g
  rw [hcomm (α ((φ a) g)) (ρ a)] at hi
  exact (mul_left_cancel hi).symm
 rw [actionCommutator, Subgroup.closure_le]
 rintro x ⟨g, a, rfl⟩
 have hx1 : α (g * (φ a) g⁻¹) = 1 := by
  rw [map_mul, heq a g⁻¹, map_inv]
  exact mul_inv_cancel (α g)
 rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
 intro s hs
 have h : (α (g * (φ a) g⁻¹)) ⟨s, hs⟩ = ⟨s, hs⟩ := by rw [hx1]; simp
 have hval : (g * (φ a) g⁻¹) * s * (g * (φ a) g⁻¹)⁻¹ = s := congrArg Subtype.val h
 exact (mul_inv_eq_iff_eq_mul.mp hval).symm
end CentralizerOfCyclicAInvariant
section ConjNormalBridge
theorem zy {G : Type} [Group G] (H R : Subgroup G)
  [H.Normal] :
  (actionCommutator ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype)).map H.subtype
   = ⁅H, R⁆ := by
 set φ : ↥R →* MulAut ↥H := (MulAut.conjNormal (G := G) (H := H)).comp R.subtype with hφ
 have hval : ∀ (hA : ↥H) (rB : ↥R),
   ((hA * (φ rB) hA⁻¹ : ↥H) : G) = ⁅(hA : G), (rB : G)⁆ := by
  intro hA rB
  have he : (φ rB) hA⁻¹ = MulAut.conjNormal (rB : G) hA⁻¹ := by
   simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype]
  rw [Subgroup.coe_mul, he, MulAut.conjNormal_apply, Subgroup.coe_inv, commutatorElement_def]
  group
 apply le_antisymm
 ·
  rw [Subgroup.map_le_iff_le_comap]
  unfold actionCommutator
  rw [Subgroup.closure_le]
  rintro x ⟨h, r, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.coe_subtype, hval]
  exact Subgroup.commutator_mem_commutator h.2 r.2
 ·
  rw [Subgroup.commutator_le]
  intro a ha b hb
  refine ⟨(⟨a, ha⟩ : ↥H) * (φ ⟨b, hb⟩) (⟨a, ha⟩)⁻¹,
   Subgroup.subset_closure ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩, ?_⟩
  rw [Subgroup.coe_subtype, hval]
theorem zdf {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
  (H R : Subgroup G) [H.Normal] (hCop : Nat.Coprime (Nat.card ↥H) (Nat.card ↥R)) :
  ⁅⁅H, R⁆, R⁆ = ⁅H, R⁆ := by
 set φ : ↥R →* MulAut ↥H := (MulAut.conjNormal (G := G) (H := H)).comp R.subtype with hφ
 set N : Subgroup ↥H := actionCommutator φ with hN
 set ψ : ↥R →* MulAut ↥N := (IsAInvariant.actionCommutator φ).toMulAutHom with hψ
 have hb : N.map H.subtype = ⁅H, R⁆ := zy H R
 have hself : (actionCommutator ψ).map N.subtype = N :=
  zu (φ := φ) hCop.symm (Or.inr inferInstance)
 have hval2 : ∀ (nN : ↥N) (rB : ↥R),
   (((nN * (ψ rB) nN⁻¹ : ↥N) : ↥H) : G) = ⁅(((nN : ↥H) : G)), (rB : G)⁆ := by
  intro nN rB
  have hφr : φ rB = MulAut.conjNormal (rB : G) := by rw [hφ]; rfl
  have hval : ((((ψ rB) nN⁻¹ : ↥N) : ↥H) : G) = (rB : G) * ((nN : ↥H) : G)⁻¹ * (rB : G)⁻¹ := by
   rw [hψ]
   change ((φ rB) ((nN⁻¹ : ↥N) : ↥H) : G) = _
   rw [hφr]
   simp [MulAut.conjNormal_apply, mul_assoc]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, hval, commutatorElement_def]
  group
 have hnest : ((actionCommutator ψ).map N.subtype).map H.subtype = ⁅⁅H, R⁆, R⁆ := by
  rw [Subgroup.map_map]
  apply le_antisymm
  ·
   rw [Subgroup.map_le_iff_le_comap]
   unfold actionCommutator
   rw [Subgroup.closure_le]
   rintro x ⟨nN, rB, rfl⟩
   rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Subgroup.coe_subtype, hval2]
   have hmem : (((nN : ↥H) : G)) ∈ ⁅H, R⁆ := hb ▸ ⟨(nN : ↥H), nN.2, rfl⟩
   exact Subgroup.commutator_mem_commutator hmem rB.2
  ·
   rw [Subgroup.commutator_le]
   intro c hc r hr
   rw [← hb] at hc
   obtain ⟨nH, hnH, rfl⟩ := hc
   refine ⟨(⟨nH, hnH⟩ : ↥N) * (ψ ⟨r, hr⟩) (⟨nH, hnH⟩ : ↥N)⁻¹,
    Subgroup.subset_closure ⟨(⟨nH, hnH⟩ : ↥N), ⟨r, hr⟩, rfl⟩, ?_⟩
   rw [MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_subtype, hval2]
 rw [← hnest, hself, hb]
end ConjNormalBridge
end Od.BG.Ch1.OperatorQuotientAction
end
section
namespace Od.GroupTheory
open Od.Is.Ch04
variable {A G : Type} [Group A]
theorem zcu
  [CommGroup G] [Finite A] [Finite G] {p : ℕ} [Fact p.Prime]
  (φ : A →* MulAut G) (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
  (hG : IsPGroup p G)
  (htriv : Omega G p 1 ≤ Subgroup.fixedPointsOfMulAut φ) :
  actionCommutator φ = ⊥ := by
 classical
 have hinf : Subgroup.fixedPointsOfMulAut φ ⊓ actionCommutator φ = ⊥ :=
  zba φ hCop
 by_contra hH
 have hHne : Nontrivial (actionCommutator φ) :=
  (Subgroup.nontrivial_iff_ne_bot _).mpr hH
 have hHp : IsPGroup p (actionCommutator φ) := hG.to_subgroup _
 have : Fintype (actionCommutator φ) := Fintype.ofFinite _
 have hpH : p ∣ Nat.card (actionCommutator φ) := by
  rcases hHp.card_eq_or_dvd with h1 | hd
  ·
   exact absurd h1 (by simpa using (Finite.one_lt_card (α := actionCommutator φ)).ne')
  ·
   exact hd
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
end Od.GroupTheory
end
section
open scoped commutatorElement
namespace Od.GroupTheory
def IsSpecial (p : ℕ) (G : Type) [Group G] : Prop :=
 IsPGroup p G ∧
  (IsElementaryAbelian p G ∨
   (commutator G = Subgroup.center G ∧ frattini G = Subgroup.center G ∧
    (Subgroup.center G).IsElementaryAbelian p))
namespace IsSpecial
variable {p : ℕ} {G : Type} [Group G]
theorem of_mulEquiv {H : Type} [Group H] (e : G ≃* H) (h : IsSpecial p G) : IsSpecial p H := by
 obtain ⟨hpg, hcase⟩ := h
 refine ⟨hpg.of_injective e.symm.toMonoidHom e.symm.injective, ?_⟩
 rcases hcase with hEA | ⟨hcomm, hfrat, hZEA⟩
 ·
  exact Or.inl (IsElementaryAbelian.of_mulEquiv e hEA)
 refine Or.inr ?_
 have hcenter : (Subgroup.center G).map e.toMonoidHom = Subgroup.center H := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  ·
   rintro ⟨z, hz, rfl⟩
   rw [Subgroup.mem_center_iff] at hz ⊢
   intro g
   calc
    g * e z = e (e.symm g * z) := by rw [map_mul, e.apply_symm_apply]
    _ = e (z * e.symm g) := by rw [hz (e.symm g)]
    _ = e z * g := by rw [map_mul, e.apply_symm_apply]
  ·
   intro hx
   refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
   rw [Subgroup.mem_center_iff] at hx ⊢
   intro g
   apply e.injective
   rw [map_mul, map_mul, e.apply_symm_apply]
   exact hx (e g)
 have hcommutator : (commutator G).map e.toMonoidHom = commutator H := by
  rw [commutator_def, commutator_def, Subgroup.map_commutator,
   Subgroup.map_top_of_surjective _ e.surjective]
 have hfrattini : (frattini G).map e.toMonoidHom = frattini H := by
  refine le_antisymm ?_ ?_
  ·
   rw [Subgroup.map_le_iff_le_comap]
   exact frattini_le_comap_frattini_of_surjective e.surjective
  ·
   have h2 := frattini_le_comap_frattini_of_surjective
    (φ := e.symm.toMonoidHom) e.symm.surjective
   rwa [Subgroup.map_equiv_eq_comap_symm']
 refine ⟨?_, ?_, ?_⟩
 ·
  rw [← hcommutator, hcomm]
  exact hcenter
 ·
  rw [← hfrattini, hfrat]
  exact hcenter
 ·
  rw [← hcenter]
  exact Subgroup.IsElementaryAbelian.map e.injective hZEA
end IsSpecial
end Od.GroupTheory
end
section
namespace Od.BG.Ch1.S02
open scoped Pointwise
theorem zgh
  {F : Type} [Field F] {G : Type} [Group G] [Finite G]
  (hodd : Odd (Nat.card G))
  {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
  (hdim : Module.finrank F V = 2) (ρ : Representation F G V)
  (hfaithful : Function.Injective ρ)
  (hchar : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → ¬ CharP F q) :
  Std.Commutative (· * · : G → G → G) :=
 ⟨OMAH.k1 F G V ρ hodd hdim hfaithful hchar⟩
end Od.BG.Ch1.S02
end
section
namespace Od.BG.Ch1.S04
open Od.BG.Ch1.S02
section CommutatorPowerIdentities
open scoped commutatorElement
variable {K : Type} [Group K]
private theorem zdw {x y : K}
  (hz : ⁅x, y⁆ ∈ Subgroup.center K) (n : ℕ) :
  x ^ n * y * (x⁻¹) ^ n = ⁅x, y⁆ ^ n * y := by
 have hbase : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
 have hcomm_x : Commute x ⁅x, y⁆ := Subgroup.mem_center_iff.mp hz x
 set z := ⁅x, y⁆ with hz_def
 induction n with
 | zero => simp
 | succ k ih =>
  have hxk : x * z ^ k = z ^ k * x := (hcomm_x.pow_right k).eq
  calc
   x ^ (k + 1) * y * (x⁻¹) ^ (k + 1)
    = x * (x ^ k * y * (x⁻¹) ^ k) * x⁻¹ := by
     rw [pow_succ', pow_succ]; simp only [mul_assoc]
   _ = x * (z ^ k * y) * x⁻¹ := by rw [ih]
   _ = (x * z ^ k) * (y * x⁻¹) := by rw [mul_assoc, mul_assoc, mul_assoc]
   _ = (z ^ k * x) * (y * x⁻¹) := by rw [hxk]
   _ = z ^ k * (x * y * x⁻¹) := by rw [mul_assoc, mul_assoc]
   _ = z ^ k * (z * y) := by rw [hbase]
   _ = z ^ (k + 1) * y := by rw [pow_succ]; rw [mul_assoc]
theorem zbz {x y : K}
  (hz : ⁅x, y⁆ ∈ Subgroup.center K) (n : ℕ) :
  ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
 rw [commutatorElement_def, ← inv_pow, mul_assoc (x ^ n) y,
  show x ^ n * (y * (x⁻¹) ^ n) = x ^ n * y * (x⁻¹) ^ n by group,
  zdw hz n]
 group
theorem zeq {x y : K}
  (hz : ⁅x, y⁆ ∈ Subgroup.center K) (n : ℕ) :
  ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
 have hz' : ⁅y, x⁆ ∈ Subgroup.center K := by
  rw [← commutatorElement_inv]; exact (Subgroup.center K).inv_mem hz
 have h := zbz hz' n
 rw [← commutatorElement_inv, h, ← commutatorElement_inv, inv_pow, inv_inv]
end CommutatorPowerIdentities
end Od.BG.Ch1.S04
end
section
open scoped Pointwise commutatorElement
namespace Od.BG.Ch1.S04
open Od.Is.Ch03 (IsAInvariant)
open Od.Is.Ch04
open Od.GroupTheory
open Od.Is.Ch03.IsAInvariant
 (quotientMulAutHom zk zz)
open Od.BG.Ch1.S01 (zbl)
open Od.BG.Ch1.OperatorQuotientAction (zu)
open Od.BG.Ch1_Preliminary (zdi zcp
 zbf zbe
 ze)
private theorem zcv {G : Type} [Group G] {p : ℕ}
  (hp_odd : Odd p) (hcl : _root_.commutator G ≤ Subgroup.center G)
  (hZ : ∀ g : G, g ^ p ∈ Subgroup.center G) (x y : G) :
  (x * y) ^ p = x ^ p * y ^ p := by
 have hcen : ⁅y, x⁆ ∈ Subgroup.center G :=
  hcl (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
 have hyp : ⁅y, x⁆ ^ p = 1 := by
  rw [← zbz hcen p, commutatorElement_eq_one_iff_commute]
  exact (Subgroup.mem_center_iff.mp (hZ y) x).symm
 have hdvd : p ∣ p * (p - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hp_odd
  rw [show 2 * k + 1 - 1 = 2 * k by omega,
   Nat.mul_div_assoc _ (Dvd.intro k rfl : 2 ∣ 2 * k), Nat.mul_div_cancel_left k two_pos]
  exact Dvd.intro k rfl
 obtain ⟨m, hm⟩ := hdvd
 rw [zhf hcl, hm, pow_mul, hyp, one_pow, mul_one]
variable {A P : Type} [Group A] [Group P] [Finite A] [Finite P] {p : ℕ} [Fact p.Prime]
private def fixerSubgroup (φ : A →* MulAut P) {N : Subgroup P} (hN : IsAInvariant φ N) :
  Subgroup A where
 carrier := {a : A | ∀ n ∈ N, (φ a) n = n}
 one_mem' := fun n _ => by rw [map_one]; rfl
 mul_mem' := fun {a b} ha hb n hn => by
  rw [map_mul, MulAut.mul_apply, hb n hn]; exact ha n hn
 inv_mem' := fun {a} ha n hn => by
  have h := ha ((φ a)⁻¹ n) (hN.zcc a hn)
  rw [MulAut.apply_inv_self] at h
  rw [map_inv]; exact h.symm
omit [Finite A] [Finite P] in
private theorem zhs (φ : A →* MulAut P) {N : Subgroup P}
  (hN : IsAInvariant φ N) : (fixerSubgroup φ hN).Normal where
 conj_mem := by
  intro x hx c n hn
  rw [map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply,
   hx ((φ c)⁻¹ n) (hN.zcc c hn), MulAut.apply_inv_self]
omit [Finite A] [Finite P] in
private theorem zfi (φ : A →* MulAut P) {B : Subgroup A}
  [hBN : B.Normal] : IsAInvariant φ (actionCommutator (φ.comp B.subtype)) := by
 apply IsAInvariant.zeu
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
theorem zbk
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
  rw [MulAut.one_apply, zz, QuotientGroup.eq_iff_div_mem,
   div_eq_mul_inv]
  exact hquot g
 have hC_ker : C ≤ (quotientMulAutHom hN).ker := by
  rw [hC_def, Subgroup.zpowers_le]; exact hψ_ker
 have hconc : ∀ c : C, ∀ g : P, (φC c) g = g :=
  zbl hCcop (Or.inr ‹Group.IsSolvable P›) hN_C
   (fun c n hn => hC_fix c.2 n hn)
   (fun c g => by
    have hck := hC_ker c.2
    rw [MonoidHom.mem_ker] at hck
    have happ := congrArg (fun (f : MulAut (P ⧸ N)) => f (g : P ⧸ N)) hck
    simp only [zz, MulAut.one_apply] at happ
    refine ⟨g⁻¹ * (φ (c : A)) g, ?_, by change (φ (c : A)) g = g * (g⁻¹ * (φ (c : A)) g); group⟩
    rw [← QuotientGroup.eq]
    exact happ.symm)
 exact fun g => hconc ⟨ψ, hψC⟩ g
theorem zdv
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
  have hzbcq : Nontrivial P := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hψ_ntriv fun g => Subsingleton.elim _ _
  have hziu : IsAInvariant φ (commutator P) := IsAInvariant.zhj φ
  have hztj : commutator P ≠ ⊤ :=
    (zbr (E := ⊤) (F := ⊤) bot_lt_top.ne').ne
  have hψP' : ∀ n ∈ commutator P, (φ ψ) n = n :=
    hψ_proper (commutator P) inferInstance hziu hztj
  have hψ_ntriv_bar : ∃ g : P, (φ ψ) g * g⁻¹ ∉ commutator P := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hψ_ntriv (zbk φ hP hCop hziu hψP' h)
  have hztk : (commutator P).Normal := inferInstance
  have hzkm : ∀ x y : P ⧸ commutator P, x * y = y * x :=
    isMulCommutative_iff.mp
      ((Subgroup.Normal.quotient_commutative_iff_commutator_le
        (N := commutator P)).mpr le_rfl)
  let hzbca : CommGroup (P ⧸ commutator P) :=
    { (inferInstance : Group (P ⧸ commutator P)) with mul_comm := hzkm }
  have hzpt : IsPGroup p (P ⧸ commutator P) := hP.to_quotient _
  set φbar : A →* MulAut (P ⧸ commutator P) := quotientMulAutHom hziu with hφbar_def
  have hψbar_ntriv : ¬ ∀ q : P ⧸ commutator P, (φbar ψ) q = q := by
    intro h
    obtain ⟨g, hg⟩ := hψ_ntriv_bar
    refine hg ?_
    have hgq := h (g : P ⧸ commutator P)
    rw [hφbar_def, zz] at hgq
    rwa [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv] at hgq
  have hψ_triv_proper_bar : ∀ Y : Subgroup (P ⧸ commutator P), IsAInvariant φbar Y → Y ≠ ⊤ →
      ∀ q ∈ Y, (φbar ψ) q = q := by
    intro Y hY hYne q hq
    set Q := Y.comap (QuotientGroup.mk' (commutator P)) with hQ_def
    have hQinv : IsAInvariant φ Q := zdi hziu hY
    have : Y.Normal := inferInstance
    have : Q.Normal := inferInstance
    have hsurj := QuotientGroup.mk'_surjective (commutator P)
    have hQne : Q ≠ ⊤ := by
      intro hQtop
      exact hYne (Subgroup.comap_injective hsurj (hQtop.trans (Subgroup.comap_top _).symm))
    have hψQ := hψ_proper Q ‹Q.Normal› hQinv hQne
    obtain ⟨g, rfl⟩ := hsurj q
    have hgQ : g ∈ Q := by rw [hQ_def, Subgroup.mem_comap]; exact hq
    rw [hφbar_def, zk, hψQ g hgQ]
  have : Group.IsSolvable P := inferInstance
  have hzjv : IsElementaryAbelian p (P ⧸ commutator P) := by
    have hzjl : Omega (P ⧸ commutator P) p 1 = ⊤ := by
      by_contra hne
      have hzjw : IsAInvariant φbar (Omega (P ⧸ commutator P) p 1) :=
        IsAInvariant.zm φbar
      have hψ_triv_omega : ∀ q ∈ Omega (P ⧸ commutator P) p 1, (φbar ψ) q = q :=
        hψ_triv_proper_bar _ hzjw hne
      set C : Subgroup A := Subgroup.zpowers ψ with hC_def
      set φbarC : C →* MulAut (P ⧸ commutator P) := φbar.comp C.subtype with hφbarC_def
      have hCcop : Nat.Coprime (Nat.card C) (Nat.card (P ⧸ commutator P)) :=
        (hCop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card C)).coprime_dvd_right
          (Subgroup.card_quotient_dvd_card _)
      have htriv : Omega (P ⧸ commutator P) p 1 ≤ Subgroup.fixedPointsOfMulAut φbarC := by
        have hC_fix : C ≤ fixerSubgroup φbar hzjw := by
          rw [hC_def, Subgroup.zpowers_le]; exact hψ_triv_omega
        intro q hq
        rw [Subgroup.zq]
        exact fun c => hC_fix c.2 q hq
      have hbot : actionCommutator φbarC = ⊥ :=
        zcu φbarC hCcop hzpt htriv
      rw [zw] at hbot
      exact hψbar_ntriv fun q => hbot ⟨ψ, Subgroup.mem_zpowers ψ⟩ q
    refine ⟨hzkm, fun x => ?_⟩
    apply zbf hzkm
    rw [hzjl]; exact Subgroup.mem_top x
  have hzjl : Omega (P ⧸ commutator P) p 1 = ⊤ := by
    rw [eq_top_iff]
    intro q _
    exact Omega.mem_of_pow_eq_one (by simpa using hzjv.pow_eq_one q)
  have hztl : ∀ W₁ W₂ : Subgroup (P ⧸ commutator P),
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
  have hzmk : ∀ N : Subgroup P, IsAInvariant φ N → commutator P ≤ N →
      N = commutator P ∨ N = ⊤ := by
    intro N hN_inv hzpu
    have hpP : p ∣ Nat.card P := by
      rcases hP.card_eq_or_dvd with h1 | hd
      · exact absurd h1 (by simpa using (Finite.one_lt_card (α := P)).ne')
      · exact hd
    set Nbar := N.map (QuotientGroup.mk' (commutator P)) with hzbbn
    have hzvd : IsAInvariant φbar Nbar := zcp hziu hN_inv
    have hNΩ : Nbar ≤ Omega (P ⧸ commutator P) p 1 := by rw [hzjl]; exact le_top
    obtain ⟨X, _hP'X, hXinv, _hXΩ, hXinf, hXsup⟩ :=
      zbe hpP hCop hziu hzkm hN_inv hNΩ
    set Xbar := X.map (QuotientGroup.mk' (commutator P)) with hzbbo
    have hzve : IsAInvariant φbar Xbar := zcp hziu hXinv
    have hinf : Nbar ⊓ Xbar = ⊥ := by rw [inf_comm]; exact hXinf
    have hsup : Nbar ⊔ Xbar = ⊤ := by rw [sup_comm, hXsup, hzjl]
    rcases hztl Nbar Xbar hzvd hzve hinf hsup with hNbot | hXbot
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
      exact le_antisymm hle hzpu
    ·
      right
      have hzvf : Nbar = ⊤ := by rw [← hsup, hXbot, sup_bot_eq]
      rw [eq_top_iff]
      intro g _
      have hg : (g : P ⧸ commutator P) ∈ Nbar := hzvf ▸ Subgroup.mem_top _
      obtain ⟨n, hnN, hn⟩ := hg
      have hng : n⁻¹ * g ∈ commutator P := by
        rw [← QuotientGroup.eq]; exact hn
      have hgeq : g = n * (n⁻¹ * g) := by group
      rw [hgeq]
      exact N.mul_mem hnN (hzpu hng)
  have h_i : commutator P ≤ Subgroup.center P := by
    set B : Subgroup A := fixerSubgroup φ hziu with hB_def
    have hzbbp : B.Normal := zhs φ hziu
    have hψB : ψ ∈ B := hψP'
    set φB : B →* MulAut P := φ.comp B.subtype with hφB_def
    have hzzw : actionCommutator φB = ⊤ := by
      have hH_inv : IsAInvariant φ (actionCommutator φB) := zfi φ
      have hzvg : (actionCommutator φB).Normal := actionCommutator.normal φB
      by_contra hHne
      by_cases hHP' : actionCommutator φB ≤ commutator P
      ·
        have hBcop : Nat.Coprime (Nat.card B) (Nat.card P) :=
          hCop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card B)
        have hztm :
            actionCommutator (IsAInvariant.actionCommutator φB).toMulAutHom = ⊥ := by
          rw [zw]
          intro b h
          apply Subtype.ext
          change (φ ↑b) (h : P) = (h : P)
          exact b.2 (h : P) (hHP' h.2)
        have hHbot : actionCommutator φB = ⊥ := by
          have h36 := zu (φ := φB) hBcop
            (Or.inr ‹Group.IsSolvable P›)
          rw [hztm, Subgroup.map_bot] at h36
          exact h36.symm
        rw [zw] at hHbot
        exact hψ_ntriv fun g => hHbot ⟨ψ, hψB⟩ g
      ·
        set N := actionCommutator φB ⊔ commutator P with hN_def
        have hN_inv : IsAInvariant φ N := hH_inv.sup hziu
        rcases hzmk N hN_inv le_sup_right with hNP' | hNtop
        · exact hHP' (le_trans le_sup_left hNP'.le)
        · have hψH : ∀ n ∈ actionCommutator φB, (φ ψ) n = n :=
            hψ_proper _ hzvg hH_inv hHne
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
    set H₁ : Subgroup (P ⋊[φ] A) := (SemidirectProduct.inl : P →* P ⋊[φ] A).range with hzrp
    set H₂ : Subgroup (P ⋊[φ] A) := B.map (SemidirectProduct.inr : A →* P ⋊[φ] A) with hzrq
    set H₃ : Subgroup (P ⋊[φ] A) :=
      (commutator P).map (SemidirectProduct.inl : P →* P ⋊[φ] A) with hzrr
    have hbot23 : ⁅H₂, H₃⁆ ≤ ⊥ := by
      rw [Subgroup.commutator_le]
      rintro x hx y hy
      rw [hzrq, Subgroup.mem_map] at hx
      rw [hzrr, Subgroup.mem_map] at hy
      obtain ⟨a, haB, rfl⟩ := hx
      obtain ⟨z, hzP', rfl⟩ := hy
      rw [Subgroup.mem_bot]
      have hfix : (φ a) z⁻¹ = z⁻¹ := haB z⁻¹ ((commutator P).inv_mem hzP')
      have hcomm : ⁅(SemidirectProduct.inl z : P ⋊[φ] A), (SemidirectProduct.inr a : P ⋊[φ] A)⁆
          = 1 := by
        rw [SemidirectProduct.zce, hfix, mul_inv_cancel, map_one]
      rw [← commutatorElement_inv, hcomm, inv_one]
    have hzpv : ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ commutator P := by
      rw [Subgroup.commutator_le]
      intro x hx y _
      have : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
      rw [this]
      exact (commutator P).mul_mem hx
        (hztk.conj_mem x⁻¹ ((commutator P).inv_mem hx) y)
    have h31_le : ⁅H₃, H₁⁆ ≤ H₃ := by
      rw [hzrr, hzrp, MonoidHom.range_eq_map, ← Subgroup.map_commutator]
      exact Subgroup.map_mono hzpv
    have hH1H2 : ⁅H₁, H₂⁆ = H₁ := by
      have h := zgf φ B.subtype
      rw [hzzw, ← MonoidHom.range_eq_map] at h
      rw [hzrp, hzrq, ← B.range_subtype, ← MonoidHom.range_comp]
      exact h.symm
    have h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ ⊥ :=
      le_trans (Subgroup.commutator_mono hbot23 le_rfl) (Subgroup.commutator_bot_left H₁).le
    have h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ ⊥ := by
      refine le_trans (Subgroup.commutator_mono h31_le le_rfl) ?_
      rw [Subgroup.commutator_comm]; exact hbot23
    have hrot := zfh (N := (⊥ : Subgroup (P ⋊[φ] A))) h1 h2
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
  have hzvh : IsSpecial p P := by
    refine ⟨hP, ?_⟩
    by_cases hPea : IsElementaryAbelian p P
    · exact Or.inl hPea
    · right
      have ha : commutator P = Subgroup.center P := by
        refine le_antisymm h_i ?_
        rcases hzmk (Subgroup.center P ⊔ commutator P)
            ((IsAInvariant.center φ).sup hziu) le_sup_right with hN | hN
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
          have h := hzjv.pow_eq_one (QuotientGroup.mk' (commutator P) x)
          rw [← map_pow] at h
          have hxmem : x ^ p ∈ commutator P := (QuotientGroup.eq_one_iff _).mp h
          rw [hcomm_bot, Subgroup.mem_bot] at hxmem
          exact hxmem
      have hkey : ∀ u v : P, ⁅u, v⁆ ^ p = 1 := by
        intro u v
        have hcen : ⁅u, v⁆ ∈ Subgroup.center P :=
          h_i (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
        have hvp : v ^ p ∈ commutator P := by
          have h := hzjv.pow_eq_one (QuotientGroup.mk' (commutator P) v)
          rw [← map_pow] at h
          exact (QuotientGroup.eq_one_iff _).mp h
        have h1 : ⁅u, v ^ p⁆ = 1 := by
          rw [commutatorElement_eq_one_iff_commute]
          exact Subgroup.mem_center_iff.mp (h_i hvp) u
        rw [← zeq hcen p]; exact h1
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
        rcases hzmk (frattini P) (IsAInvariant.frattini φ)
            (zbn hP) with hf | hf
        · rw [hf]; exact ha
        · exact absurd hf hfrat_ne_top
      have hc : (Subgroup.center P).IsElementaryAbelian p := by
        rw [← ha]
        refine ⟨fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (h_i x.2) y.1).symm,
          fun x => Subtype.ext ?_⟩
        rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        exact hcomm_pow x.1 x.2
      exact ⟨ha, hb, hc⟩
  exact ⟨h_i, hzjv, hzmk, hψ_ntriv_bar, hzvh⟩
theorem zcm
  (φ : A →* MulAut P) (hP : IsPGroup p P)
  (hCop : Nat.Coprime (Nat.card A) (Nat.card P))
  {ψ : A} (hψ_ntriv : ¬ ∀ g : P, (φ ψ) g = g) :
  ∃ Q : Subgroup P, IsAInvariant φ Q ∧ (∃ g ∈ Q, (φ ψ) g ≠ g) ∧ IsSpecial p ↥Q ∧
   ∀ N : Subgroup P, IsAInvariant φ N → N ≤ Q → (∃ g ∈ N, (φ ψ) g ≠ g) → N = Q := by
 classical
 set S : Set (Subgroup P) := {Q | IsAInvariant φ Q ∧ ∃ g ∈ Q, (φ ψ) g ≠ g} with hS_def
 have hS_ne : S.Nonempty := by
  obtain ⟨g, hg⟩ := not_forall.mp hψ_ntriv
  exact ⟨⊤, IsAInvariant.top φ, g, Subgroup.mem_top g, hg⟩
 obtain ⟨Q, ⟨hQ_inv, hψ_nt⟩, hQ_min⟩ := (Set.toFinite S).exists_minimal hS_ne
 have hmin : ∀ N : Subgroup P, IsAInvariant φ N → N ≤ Q → (∃ g ∈ N, (φ ψ) g ≠ g) → N = Q :=
  fun N hN_inv hN_le hN_nt => le_antisymm hN_le (hQ_min ⟨hN_inv, hN_nt⟩ hN_le)
 refine ⟨Q, hQ_inv, hψ_nt, ?_, hmin⟩
 have : Finite ↥Q := inferInstance
 have hzkz : IsPGroup p ↥Q := hP.to_subgroup Q
 have hQ_cop : Nat.Coprime (Nat.card A) (Nat.card ↥Q) :=
  hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card Q)
 have hψ_nt_Q : ¬ ∀ x : ↥Q, (hQ_inv.restrict ψ) x = x := by
  intro h
  obtain ⟨g, hgQ, hg⟩ := hψ_nt
  apply hg
  have hgg := h ⟨g, hgQ⟩
  rwa [Subtype.ext_iff, IsAInvariant.zt] at hgg
 have hψ_proper_Q : ∀ N' : Subgroup ↥Q, N'.Normal → IsAInvariant hQ_inv.restrict N' → N' ≠ ⊤ →
   ∀ n ∈ N', (hQ_inv.restrict ψ) n = n := by
  intro N' _ hzzx hN'_ne n hn
  set N := N'.map Q.subtype with hN_def
  have hN_inv : IsAInvariant φ N := ze hQ_inv hzzx
  have hN_le : N ≤ Q := Subgroup.map_subtype_le N'
  have hN_ne : N ≠ Q := by
   intro hNQ
   apply hN'_ne
   have hQtop : Q = (⊤ : Subgroup ↥Q).map Q.subtype := by
    rw [← MonoidHom.range_eq_map, Q.range_subtype]
   exact Subgroup.map_injective Q.subtype_injective (hN_def ▸ hNQ.trans hQtop)
  have hψ_triv_N : ∀ m ∈ N, (φ ψ) m = m := by
   intro m hm
   by_contra hmne
   exact hN_ne (hmin N hN_inv hN_le ⟨m, hm, hmne⟩)
  apply Subtype.ext
  rw [IsAInvariant.zt]
  exact hψ_triv_N (n : P) (Subgroup.mem_map_of_mem _ hn)
 exact (zdv hQ_inv.restrict hzkz hQ_cop
  hψ_nt_Q hψ_proper_Q).2.2.2.2
theorem zbd
  (hp_odd : Odd p)
  (φ : A →* MulAut P) (hP : IsPGroup p P)
  (hCop : Nat.Coprime (Nat.card A) (Nat.card P))
  {ψ : A} (hψ_ntriv : ¬ ∀ g : P, (φ ψ) g = g) :
  ∃ Q : Subgroup P, IsAInvariant φ Q ∧ (∃ g ∈ Q, (φ ψ) g ≠ g) ∧
   IsSpecial p ↥Q ∧ Monoid.exponent ↥Q = p ∧
    ∀ N : Subgroup P, IsAInvariant φ N → N ≤ Q →
     (∃ g ∈ N, (φ ψ) g ≠ g) → N = Q := by
 obtain ⟨Q, hQ_inv, hψ_nt, hzjm, hmin⟩ :=
  zcm φ hP hCop hψ_ntriv
 refine ⟨Q, hQ_inv, hψ_nt, hzjm, ?_, hmin⟩
 set φQ : A →* MulAut ↥Q := hQ_inv.restrict with hφQ_def
 have : Finite ↥Q := inferInstance
 have hzkz : IsPGroup p ↥Q := hP.to_subgroup Q
 have hzbcr : Group.IsNilpotent ↥Q := hzkz.isNilpotent
 have hQ_cop : Nat.Coprime (Nat.card A) (Nat.card ↥Q) :=
  hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card Q)
 have hQ_nt : Nontrivial ↥Q := by
  obtain ⟨g, hgQ, hg⟩ := hψ_nt
  have hg1 : g ≠ 1 := fun h => hg (by rw [h, map_one])
  exact ⟨⟨g, hgQ⟩, 1, fun h => hg1 (congrArg Subtype.val h)⟩
 have hψ_nt_Q : ¬ ∀ x : ↥Q, (φQ ψ) x = x := by
  intro h
  obtain ⟨g, hgQ, hg⟩ := hψ_nt
  apply hg
  have hgg := h ⟨g, hgQ⟩
  rwa [Subtype.ext_iff, IsAInvariant.zt] at hgg
 have hψ_triv_proper : ∀ K : Subgroup ↥Q, IsAInvariant φQ K → K ≠ ⊤ →
   ∀ z ∈ K, (φQ ψ) z = z := by
  intro K hK_inv hK_ne z hz
  set N := K.map Q.subtype with hN_def
  have hN_inv : IsAInvariant φ N := ze hQ_inv hK_inv
  have hN_ne : N ≠ Q := by
   intro hNQ
   apply hK_ne
   have hQtop : Q = (⊤ : Subgroup ↥Q).map Q.subtype := by
    rw [← MonoidHom.range_eq_map, Q.range_subtype]
   exact Subgroup.map_injective Q.subtype_injective (hN_def ▸ hNQ.trans hQtop)
  have hψ_triv_N : ∀ m ∈ N, (φ ψ) m = m := fun m hm => by
   by_contra hmne
   exact hN_ne (hmin N hN_inv (Subgroup.map_subtype_le K) ⟨m, hm, hmne⟩)
  apply Subtype.ext
  rw [IsAInvariant.zt]
  exact hψ_triv_N (z : P) (Subgroup.mem_map_of_mem _ hz)
 have hcl : _root_.commutator ↥Q ≤ Subgroup.center ↥Q := by
  rcases hzjm.2 with hea | ⟨hcomm, _, _⟩
  ·
   exact fun x _ => Subgroup.mem_center_iff.mpr fun g => hea.comm g x
  ·
   exact le_of_eq hcomm
 have hZcomm : ∀ g : ↥Q, g ^ p ∈ _root_.commutator ↥Q := by
  intro g
  rcases hzjm.2 with hea | ⟨hcomm, hfrat, _⟩
  ·
   rw [hea.pow_eq_one g]; exact one_mem _
  ·
   rw [hcomm, ← hfrat]; exact hzjm.1.zgz g
 have hZ : ∀ g : ↥Q, g ^ p ∈ Subgroup.center ↥Q := fun g => hcl (hZcomm g)
 have hψ_triv_comm : ∀ z ∈ _root_.commutator ↥Q, (φQ ψ) z = z :=
  hψ_triv_proper _ (IsAInvariant.zhj φQ)
   (zbr (E := ⊤) (F := ⊤) bot_lt_top.ne').ne
 have hquot : ∀ x : ↥Q, (φQ ψ) x * x⁻¹ ∈ Omega ↥Q p 1 := by
  intro x
  refine Omega.mem_of_pow_eq_one (n := 1) ?_
  rw [pow_one, zcv hp_odd hcl hZ,
   ← map_pow, inv_pow, hψ_triv_comm (x ^ p) (hZcomm x), mul_inv_cancel]
 have hzjl : Omega ↥Q p 1 = ⊤ := by
  by_contra hne
  have hzjw : IsAInvariant φQ (Omega ↥Q p 1) := IsAInvariant.zm φQ
  have : (Omega ↥Q p 1).Normal := inferInstance
  exact hψ_nt_Q (zbk φQ hzkz hQ_cop
   hzjw (hψ_triv_proper _ hzjw hne) hquot)
 rw [Monoid.exponent_eq_prime_iff Fact.out]
 exact fun g hg => orderOf_eq_prime
  (Omega.zgv hp_odd hcl (hzjl ▸ Subgroup.mem_top g)) hg
end Od.BG.Ch1.S04
end
section
namespace Od.BG.Ch1.S03d
open Od.Is.Ch03 Od.Is.Ch04 Od.Is.Ch06
open scoped Pointwise commutatorElement
theorem zhc {G : Type} [Group G] [Finite G] {R : Subgroup G}
  (hp : (Nat.card ↥R).Prime) {r : G} (hr : r ∈ R) (hr1 : r ≠ 1) :
  Subgroup.zpowers r = R := by
 have hle : Subgroup.zpowers r ≤ R := (Subgroup.zpowers_le).mpr hr
 have hord : orderOf r = Nat.card ↥R := by
  rcases (Nat.dvd_prime hp).mp (R.orderOf_dvd_natCard hr) with h1 | h
  ·
   exact absurd (orderOf_eq_one_iff.mp h1) hr1
  ·
   exact h
 exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq (by rw [Nat.card_zpowers, hord]))
lemma zdb
  {G : Type} [Group G] [Finite G] {K R : Subgroup G} [K.Normal]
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
  have hgen : Subgroup.zpowers a = R := zhc hp haR ha
  rw [← hgen, Subgroup.mem_zpowers_iff] at hrR
  obtain ⟨j, rfl⟩ := hrR
  rw [(hcomm.zpow_left j).eq, mul_inv_cancel_right]
open Od.RepresentationTheory in
theorem thm34
  {F : Type} [Field F]
  {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
  {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (ρ : Representation F G V) (K R : Subgroup G) [K.Normal]
  (hcompl : Subgroup.IsComplement' K R)
  (hHall : Nat.Coprime (Nat.card ↥K) (Nat.card ↥R))
  (hRp : ∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p)
  (hodd : Odd (Nat.card G))
  (hchar : (Nat.card G : F) ≠ 0)
  (hCV : ∀ v : V, (∀ r : ↥R, ρ (r : G) v = v) → v = 0) :
  ∀ g ∈ ⁅R, K⁆, ρ g = 1 :=
 let ⟨_, hp, hr⟩ := hRp
 OMAH.k3 F G V ρ K R inferInstance hodd inferInstance hcompl hHall (hr ▸ hp) hchar
  (fun v h => hCV v (fun r => h r r.2))
end Od.BG.Ch1.S03d
end
section
namespace Od.BG.Ch1.S03e
open Od.Is.Ch06 (IsFrobeniusGroup)
open scoped commutatorElement
section Step9
variable {F : Type} [Field F] {G : Type} [Group G]
variable {W : Type} [AddCommGroup W] [Module F W]
theorem zee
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
 calc
  ρ a * ρ b * ρ a⁻¹ * ρ b⁻¹
   = ρ a * (ρ b * ρ a⁻¹) * ρ b⁻¹ := by rw [mul_assoc (ρ a)]
  _ = ρ a * (ρ a⁻¹ * ρ b) * ρ b⁻¹ := by rw [hcomm b a⁻¹]
  _ = (ρ a * ρ a⁻¹) * (ρ b * ρ b⁻¹) := by simp only [mul_assoc]
  _ = ρ (a * a⁻¹) * ρ (b * b⁻¹) := by rw [← map_mul, ← map_mul]
  _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, map_one, mul_one]
end Step9
end Od.BG.Ch1.S03e
end
section
namespace Od.BG.Ch1.S03e
open Od.Is.Ch06 (IsFrobeniusGroup)
open scoped commutatorElement
open Od.RepresentationTheory in
theorem thm35
  {F : Type} [Field F]
  {G : Type} [Group G] [Finite G]
  {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  (ρ : Representation F G V) (K R : Subgroup G)
  (hFrob : IsFrobeniusGroup G K R) (hKsolv : Group.IsSolvable ↥K)
  (hRp : ∃ p : ℕ, p.Prime ∧ Nat.card ↥R = p)
  (hchar : (Nat.card G : F) ≠ 0)
  (hCV1 : Module.finrank F (Representation.invariants (ρ.comp R.subtype)) = 1) :
  ∀ g ∈ ⁅K, K⁆, ρ g = 1 :=
 let ⟨_, hp, hr⟩ := hRp
 OMAH.k4 F G V ρ K R hKsolv hFrob.isNormal hFrob.isComplement hFrob.ne_bot_kernel (hr ▸ hp)
  (fun a ha h1 n hn h => by_contra fun hn1 => hFrob.conj_frobenius a ha h1 n hn hn1
   (mul_inv_eq_iff_eq_mul.mpr h)) hchar hCV1
end Od.BG.Ch1.S03e
end
section
namespace Od.GroupTheory
def IsZGroup (G : Type) [Group G] : Prop :=
 ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, IsCyclic ↥(P : Subgroup G)
theorem zn {G : Type} [Group G] :
  IsZGroup G ↔ _root_.IsZGroup G :=
 ⟨fun h => (isZGroup_iff G).mpr h, fun h => (isZGroup_iff G).mp h⟩
theorem zej {G : Type} [Group G] [Finite G] [_root_.IsZGroup G]
  [Nontrivial G] {p : ℕ} (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) :
  Nat.card G = p := by
 have hdvd : Nat.card G ∣ p := by
  rw [← IsZGroup.exponent_eq_card]
  exact Monoid.exponent_dvd_of_forall_pow_eq_one hexp
 rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
 ·
  exact absurd h1 (Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial G›).ne'
 ·
  exact hp'
theorem zdr {G : Type} [Group G] [Finite G] {Z : Subgroup G}
  (hZ : IsZGroup ↥Z) {A : Subgroup G} (hAZ : A ≤ Z) {p : ℕ} (hp : p.Prime)
  (hexp : ∀ a ∈ A, a ^ p = 1) (hA : A ≠ ⊥) :
  Nat.card ↥A = p := by
 have : _root_.IsZGroup ↥Z := zn.mp hZ
 have : _root_.IsZGroup ↥A := IsZGroup.of_injective (Subgroup.inclusion_injective hAZ)
 have : Nontrivial ↥A := (Subgroup.nontrivial_iff_ne_bot A).mpr hA
 have hexp' : ∀ a : ↥A, a ^ p = 1 := fun a =>
  Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one]; exact hexp (a : G) a.2)
 exact zej hp hexp'
end Od.GroupTheory
end
section
namespace Od.BG.Ch1.S03f
open scoped commutatorElement Pointwise IsMulCommutative
open Od.GroupTheory Od.Is.Ch04 Od.BG.Ch1.OperatorQuotientAction
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem zhp
  {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
  {p q r : ℕ} (hp : p.Prime) (hq_prime : q.Prime) (hr_prime : r.Prime)
  (hq_ne_p : q ≠ p) (hq_ne_r : q ≠ r) (hpr : p ≠ r) (hodd : Odd (Nat.card G))
  {H : Subgroup G} {V K P : Subgroup ↥H} {R₀ VG KG S₁ A : Subgroup G}
  (hVG : VG = V.map H.subtype) (hKG : KG = K.map H.subtype)
  [hzjg : VG.Normal]
  (hZ : Od.GroupTheory.IsZGroup ↥(H ⊓ Subgroup.centralizer (R₀ : Set G)))
  (hzip : IsElementaryAbelian p ↥VG)
  (hzjc : V ≠ ⊥)
  (hzir : V ⊓ K = ⊥)
  (h314C : V ⊓ Subgroup.centralizer (K : Set ↥H) = ⊥)
  (hCHV : Subgroup.centralizer ((V : Subgroup ↥H) : Set ↥H) = V)
  (hPp : IsPGroup p ↥P)
  (hr_card : Nat.card ↥R₀ = r)
  (hKGq : IsPGroup q ↥KG)
  (hzkn : IsSpecial q ↥KG)
  (hK_exp : Monoid.exponent ↥KG = q)
  (hAdef : A = (P.map H.subtype : Subgroup G) ⊔ R₀)
  (φA : ↥A →* MulAut ↥KG)
  (hφA_val : ∀ (a : ↥A) (k : ↥KG),
   ((φA a k : ↥KG) : G) = (a : G) * (k : G) * (a : G)⁻¹)
  (hAcard : Nat.card ↥A
   = Nat.card ↥(P.map H.subtype : Subgroup G) * Nat.card ↥R₀)
  (hzju : A ≤ Subgroup.normalizer (KG : Set G))
  (h311 : ∀ (A' B' : Subgroup G) [A'.Normal] [B'.Normal], A' ≤ H → B' ≤ H →
   A' ⊓ B' = ⊥ → A' = ⊥ ∨ B' = ⊥)
  (h313G : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) ≠ ⊥)
  (h317 : ¬ (KG ≤ Subgroup.centralizer (R₀ : Set G)))
  (hzit : KG ≤ S₁) (hziq : R₀ ≤ S₁)
  (hdisjKR : Disjoint KG R₀)
  (h318 : S₁ ⊓ Subgroup.centralizer (VG : Set G) = ⊥)
  (h319 : Nat.card ↥(VG ⊓ Subgroup.centralizer (R₀ : Set G)) = p)
  (h321G : (⁅(P.map H.subtype : Subgroup G), R₀⁆ : Subgroup G) = P.map H.subtype)
  (h322' : ∀ X : Subgroup G, X ≤ KG → X ≠ KG →
   R₀ ≤ Subgroup.normalizer (X : Set G) →
   (P.map H.subtype : Subgroup G) ≤ Subgroup.normalizer (X : Set G) →
   (⁅X, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) = ⊥)
  (h323G : VG ⊔ KG ⊔ (P.map H.subtype) ⊔ R₀ = ⊤)
  (h324 : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) = KG)
  (h328 : A ⊓ Subgroup.centralizer (KG : Set G) = ⊥)
  (hzim : R₀ ≤ Subgroup.normalizer (KG : Set G))
  (hzin : (P.map H.subtype : Subgroup G) ≤ Subgroup.normalizer (KG : Set G))
  (hzln : R₀ ≤ Subgroup.normalizer ((P.map H.subtype : Subgroup G) : Set G))
  (hdisjPR : Disjoint (P.map H.subtype : Subgroup G) R₀) :
  False := by
  have : Fact p.Prime := ⟨hp⟩
  have hzjq : KG ≤ H := hKG ▸ Subgroup.map_subtype_le K
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_ndvd_A : ¬ q ∣ Nat.card ↥A := by
   rw [hAcard]
   intro hdvd
   rcases (Nat.Prime.dvd_mul hq_prime).mp hdvd with h4 | h4
   ·
    obtain ⟨k, hk⟩ := (hPp.map H.subtype).exists_card_eq
    rw [hk] at h4
    exact hq_ne_p
     ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow h4))
   ·
    rw [hr_card] at h4
    exact hq_ne_r ((Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp h4)
  have hK'Φ : commutator ↥KG = _root_.frattini ↥KG := by
   rcases hzkn.2 with hEA | ⟨hcomm, hfrat, _⟩
   ·
    have hc : commutator ↥KG = ⊥ := by
     rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
     intro x _
     rw [Subgroup.mem_centralizer_iff]
     intro m _
     exact hEA.1 m x
    have hf : _root_.frattini ↥KG = ⊥ :=
     (Od.BG.Ch1.S01.zbt hKGq).mpr hEA
    rw [hc, hf]
   ·
    rw [hcomm, hfrat]
  have hzbcs : (commutator ↥KG).Normal := inferInstance
  have hzoa : Od.Is.Ch03.IsAInvariant φA (commutator ↥KG) :=
   Od.Is.Ch03.IsAInvariant.zm φA
  set φAQ : ↥A →* MulAut (↥KG ⧸ commutator ↥KG) :=
   Od.Is.Ch03.IsAInvariant.quotientMulAutHom hzoa
   with hφAQ
  have h329 : ∀ a : ↥A,
    (∀ kq : ↥KG ⧸ commutator ↥KG, φAQ a kq = kq) → a = 1 := by
   intro a ha
   have ha1 : φAQ a = 1 := by
    ext kq
    exact ha kq
   have hcop : Nat.Coprime (orderOf (φA a)) q := by
    have h1 : orderOf (φA a) ∣ Nat.card ↥A :=
     (orderOf_map_dvd φA a).trans (orderOf_dvd_natCard a)
    exact (hq_prime.coprime_iff_not_dvd.mpr fun hdvd => hq_ndvd_A (hdvd.trans h1)).symm
   have htriv : ∀ z : ℤ, ∀ k : ↥KG,
     ∃ x ∈ _root_.frattini ↥KG, ((φA a) ^ z) k = k * x := by
    intro z k
    have h1 : φAQ (a ^ z) = 1 := by rw [map_zpow, ha1, one_zpow]
    have h2 : ((φA (a ^ z) k : ↥KG) : ↥KG ⧸ commutator ↥KG)
      = ((k : ↥KG) : ↥KG ⧸ commutator ↥KG) := by
     have h3 := DFunLike.congr_fun h1 ((k : ↥KG) : ↥KG ⧸ commutator ↥KG)
     rw [MulAut.one_apply, hφAQ,
      Od.Is.Ch03.IsAInvariant.zz] at h3
     exact h3
    have h4 : k⁻¹ * (φA (a ^ z)) k ∈ commutator ↥KG := QuotientGroup.eq.mp h2.symm
    refine ⟨k⁻¹ * (φA (a ^ z)) k, hK'Φ ▸ h4, ?_⟩
    rw [← map_zpow]
    exact (mul_inv_cancel_left _ _).symm
   have hφA1 : φA a = 1 :=
    Od.BG.Ch1.S01.zbj hKGq (φA a)
     hcop htriv
   have haC : (a : G) ∈ Subgroup.centralizer (KG : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    have h1 := DFunLike.congr_fun hφA1 ⟨m, hm⟩
    rw [MulAut.one_apply] at h1
    have h2 : (a : G) * m * (a : G)⁻¹ = m :=
     (hφA_val a ⟨m, hm⟩).symm.trans (congrArg Subtype.val h1)
    exact (mul_inv_eq_iff_eq_mul.mp h2).symm
   have habot : (a : G) ∈ A ⊓ Subgroup.centralizer (KG : Set G) := ⟨a.2, haC⟩
   rw [h328, Subgroup.mem_bot] at habot
   exact Subtype.ext habot
  have hziz : (P.map H.subtype : Subgroup G) ≤ A := by
   rw [hAdef]; exact le_sup_left
  have hzio : R₀ ≤ A := by
   rw [hAdef]; exact le_sup_right
  have hzkt : Nat.card ↥(R₀.subgroupOf A) = r :=
   (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzio).toEquiv).trans hr_card
  have hzjn : ∀ a b : ↥KG ⧸ commutator ↥KG, a * b = b * a := by
   intro a b
   refine QuotientGroup.induction_on a fun x => ?_
   refine QuotientGroup.induction_on b fun y => ?_
   rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
   have hc : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
    rw [commutatorElement_def, mul_inv_rev, inv_inv, inv_inv]
    exact (mul_assoc _ y x).symm
   rw [hc, commutator_def]
   exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h330 : ¬ ((KG ⊓ Subgroup.centralizer (R₀ : Set G)) ≤ ⁅KG, KG⁆) := by
   intro hsub
   have hzbbd : IsMulCommutative (↥KG ⧸ commutator ↥KG) := ⟨⟨hzjn⟩⟩
   have hexpQ : ∀ g : ↥KG ⧸ commutator ↥KG, g ^ q = 1 := by
    intro g
    refine QuotientGroup.induction_on g fun k => ?_
    have hk : k ^ q = 1 := by
     rw [← hK_exp]
     exact Monoid.pow_exponent_eq_one k
    rw [← QuotientGroup.mk_pow, hk, QuotientGroup.mk_one]
   have hqsmul : ∀ x : Additive (↥KG ⧸ commutator ↥KG), (q : ℕ) • x = 0 := by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hexpQ x.toMul
   have hQmod : Module (ZMod q) (Additive (↥KG ⧸ commutator ↥KG)) :=
    AddCommGroup.zmodModule hqsmul
   have : Module.Finite (ZMod q) (Additive (↥KG ⧸ commutator ↥KG)) :=
    Module.Finite.of_finite
   set ρ : Representation (ZMod q) ↥A (Additive (↥KG ⧸ commutator ↥KG)) :=
    (Od.BG.Ch1_Preliminary.mulAutToEnd (↥KG ⧸ commutator ↥KG) q).comp φAQ
    with hρdef
   have hρ_apply : ∀ (g : ↥A) (x : Additive (↥KG ⧸ commutator ↥KG)),
     ρ g x = Additive.ofMul (φAQ g (Additive.toMul x)) := by
    intro g x
    rfl
   have hzmf : A ≤ Subgroup.normalizer
     ((P.map H.subtype : Subgroup G) : Set G) := by
    rw [hAdef]
    exact sup_le Subgroup.le_normalizer
     (fun _g hg => hzln hg)
   have hzxj : (((P.map H.subtype).subgroupOf A) : Subgroup ↥A).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hzmf
   have hzxk : Nat.card ↥((P.map H.subtype).subgroupOf A)
     = Nat.card ↥(P.map H.subtype : Subgroup G) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hziz).toEquiv
   have hcomplA : Subgroup.IsComplement'
     ((P.map H.subtype).subgroupOf A) (R₀.subgroupOf A) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    ·
     refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
     rw [Subgroup.mem_inf] at hx
     simp only [Subgroup.mem_subgroupOf] at hx
     have hmem : (x : G) ∈ (P.map H.subtype : Subgroup G) ⊓ R₀ := ⟨hx.1, hx.2⟩
     rw [hdisjPR.eq_bot, Subgroup.mem_bot] at hmem
     rw [Subgroup.mem_bot]
     exact Subtype.ext (by simpa using hmem)
    ·
     have hsup : (((P.map H.subtype).subgroupOf A) : Subgroup ↥A)
       ⊔ (R₀.subgroupOf A) = ⊤ := by
      rw [← Subgroup.subgroupOf_sup hziz hzio, ← hAdef,
       Subgroup.subgroupOf_self]
     have hmul := Subgroup.normal_mul
      (((P.map H.subtype).subgroupOf A) : Subgroup ↥A) (R₀.subgroupOf A)
     rw [hsup, Subgroup.coe_top] at hmul
     exact hmul.symm
   have hHallA : Nat.Coprime (Nat.card ↥((P.map H.subtype).subgroupOf A))
     (Nat.card ↥(R₀.subgroupOf A)) := by
    rw [hzxk, hzkt]
    obtain ⟨k, hk⟩ := (hPp.map H.subtype).exists_card_eq
    rw [hk]
    exact Nat.Coprime.pow_left k ((Nat.coprime_primes hp hr_prime).mpr hpr)
   have hodd_A : Odd (Nat.card ↥A) := by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card A
    rw [hm, Nat.odd_mul] at hodd
    exact hodd.1
   have hcharA : (Nat.card ↥A : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hq_ndvd_A
   have hCV : ∀ v : Additive (↥KG ⧸ commutator ↥KG),
     (∀ rr : ↥(R₀.subgroupOf A), ρ ((rr : ↥A)) v = v) → v = 0 := by
    intro v hv
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    have hfix : ∀ rr : ↥(R₀.subgroupOf A), ∃ n ∈ commutator ↥KG,
      (φA.comp (R₀.subgroupOf A).subtype) rr k = k * n := by
     intro rr
     have h1 := hv rr
     rw [hρ_apply] at h1
     have h2 : φAQ (rr : ↥A) (Additive.toMul v) = Additive.toMul v := by
      have h3 := congrArg Additive.toMul h1
      rwa [toMul_ofMul] at h3
     rw [← hk, hφAQ,
      Od.Is.Ch03.IsAInvariant.zz] at h2
     refine ⟨k⁻¹ * (φA (rr : ↥A)) k, QuotientGroup.eq.mp h2.symm, ?_⟩
     exact (mul_inv_cancel_left _ _).symm
    have hcopRK : Nat.Coprime (Nat.card ↥(R₀.subgroupOf A)) (Nat.card ↥KG) := by
     rw [hzkt]
     obtain ⟨m, hm⟩ := hKGq.exists_card_eq
     rw [hm]
     exact Nat.Coprime.pow_right m
      ((Nat.coprime_primes hr_prime hq_prime).mpr (Ne.symm hq_ne_r))
    have hzzy : Od.Is.Ch03.IsAInvariant
      (φA.comp (R₀.subgroupOf A).subtype) (commutator ↥KG) :=
     Od.Is.Ch03.IsAInvariant.zm _
    obtain ⟨c, hc_fix, n, hn, hceq⟩ :=
     Od.Is.Ch04.zx hcopRK (Or.inr inferInstance)
      hzzy hfix
    have hcC : (c : G) ∈ KG ⊓ Subgroup.centralizer (R₀ : Set G) := by
     refine Subgroup.mem_inf.mpr
      ⟨c.2, Subgroup.mem_centralizer_iff.mpr fun m hm => ?_⟩
     have hmA : m ∈ A := hzio hm
     have h5 := hc_fix ⟨⟨m, hmA⟩, Subgroup.mem_subgroupOf.mpr hm⟩
     have h6 : m * (c : G) * m⁻¹ = (c : G) :=
      (hφA_val ⟨m, hmA⟩ c).symm.trans (congrArg Subtype.val h5)
     exact mul_inv_eq_iff_eq_mul.mp h6
    have hcK' : c ∈ commutator ↥KG := by
     have h7 : (c : G) ∈ ⁅KG, KG⁆ := hsub hcC
     have hKGder : (commutator ↥KG).map KG.subtype = ⁅KG, KG⁆ := by
      rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
       Subgroup.range_subtype]
     have h8 : (c : G) ∈ (commutator ↥KG).map KG.subtype := hKGder.symm ▸ h7
     obtain ⟨c', hc', heq⟩ := h8
     rwa [show c' = c from Subtype.ext heq] at hc'
    have hmkc : ((k : ↥KG) : ↥KG ⧸ commutator ↥KG) = 1 := by
     have h9 : ((k : ↥KG) : ↥KG ⧸ commutator ↥KG)
       = ((c : ↥KG) : ↥KG ⧸ commutator ↥KG) := by
      rw [QuotientGroup.eq, hceq, inv_mul_cancel_left]
      exact hn
     rw [h9, QuotientGroup.eq_one_iff]
     exact hcK'
    rw [← ofMul_toMul v, ← hk, hmkc, ofMul_one]
   have hthm34 := S03d.thm34 ρ ((P.map H.subtype).subgroupOf A) (R₀.subgroupOf A)
    hcomplA hHallA ⟨r, hr_prime, hzkt⟩ hodd_A hcharA hCV
   have hcomm_bot : (⁅R₀, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hsub2 : (⁅R₀, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) ≤ A := by
     rw [Subgroup.commutator_le]
     intro g₁ hg₁ g₂ hg₂
     have h1 : g₁ ∈ A := hzio hg₁
     have h2 : g₂ ∈ A := hziz hg₂
     rw [commutatorElement_def]
     exact A.mul_mem (A.mul_mem (A.mul_mem h1 h2) (A.inv_mem h1)) (A.inv_mem h2)
    have hxA : x ∈ A := hsub2 hx
    have hmapeq : (⁅(R₀.subgroupOf A : Subgroup ↥A), (P.map H.subtype).subgroupOf A⁆
      : Subgroup ↥A).map A.subtype = ⁅R₀, (P.map H.subtype : Subgroup G)⁆ := by
     rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
      Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hzio,
      inf_eq_left.mpr hziz]
    have hx' : (⟨x, hxA⟩ : ↥A) ∈ (⁅(R₀.subgroupOf A : Subgroup ↥A),
      (P.map H.subtype).subgroupOf A⁆ : Subgroup ↥A) := by
     have hmem : x ∈ (⁅(R₀.subgroupOf A : Subgroup ↥A),
       (P.map H.subtype).subgroupOf A⁆ : Subgroup ↥A).map A.subtype :=
      hmapeq.symm ▸ hx
     obtain ⟨z, hz, hzx⟩ := hmem
     rwa [show z = ⟨x, hxA⟩ from Subtype.ext hzx] at hz
    have hρ1 : ρ ⟨x, hxA⟩ = 1 := hthm34 _ hx'
    have hone : (⟨x, hxA⟩ : ↥A) = 1 := by
     refine h329 _ fun kq => ?_
     have h1 := DFunLike.congr_fun hρ1 (Additive.ofMul kq)
     rw [hρ_apply, Module.End.one_apply] at h1
     exact Additive.ofMul.injective h1
    rw [Subgroup.mem_bot]
    have h10 := congrArg Subtype.val hone
    simpa using h10
   have hPGbot : (P.map H.subtype : Subgroup G) = ⊥ := by
    rw [← h321G, Subgroup.commutator_comm]
    exact hcomm_bot
   apply h313G
   rw [hPGbot, Subgroup.commutator_bot_right]
  have hzqz : KG ⊓ Subgroup.centralizer (R₀ : Set G) ≠ ⊥ := by
   intro hbot
   apply h330
   rw [hbot]
   exact bot_le
  have h331a : Nat.card ↥(KG ⊓ Subgroup.centralizer (R₀ : Set G)) = q := by
   refine zdr hZ
    (inf_le_inf_right _ hzjq) hq_prime ?_ hzqz
   intro x hx
   obtain ⟨hxK, _⟩ := Subgroup.mem_inf.mp hx
   have h1 : (⟨x, hxK⟩ : ↥KG) ^ q = 1 := by
    rw [← hK_exp]
    exact Monoid.pow_exponent_eq_one _
   have h2 := congrArg Subtype.val h1
   rwa [Subgroup.coe_pow, Subgroup.coe_one] at h2
  have h331b : (KG ⊓ Subgroup.centralizer (R₀ : Set G)) ⊓ ⁅KG, KG⁆ = ⊥ := by
   by_contra hne
   have hdvd : Nat.card ↥((KG ⊓ Subgroup.centralizer (R₀ : Set G)) ⊓ ⁅KG, KG⁆) ∣ q :=
    h331a ▸ Subgroup.card_dvd_of_le inf_le_left
   rcases (Nat.dvd_prime hq_prime).mp hdvd with h1 | h1
   ·
    exact hne (Subgroup.eq_bot_of_card_eq _ h1)
   ·
    refine h330 ?_
    have heq : (KG ⊓ Subgroup.centralizer (R₀ : Set G)) ⊓ ⁅KG, KG⁆
      = KG ⊓ Subgroup.centralizer (R₀ : Set G) :=
     Subgroup.eq_of_le_of_card_ge inf_le_left (le_of_eq (h331a.trans h1.symm))
    exact heq ▸ inf_le_right
  have hbridge : ∀ x ∈ (⁅KG, R₀⁆ : Subgroup G), ∃ hxK : x ∈ KG,
    ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG) ∈
     Od.Is.Ch04.actionCommutator
      (φAQ.comp (R₀.subgroupOf A).subtype) := by
   intro x hx
   rw [Subgroup.commutator_def] at hx
   induction hx using Subgroup.closure_induction with
   | mem y hy =>
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hy
    have hg₂A : g₂ ∈ A := hzio hg₂
    have hyK : ⁅g₁, g₂⁆ ∈ KG := by
     rw [commutatorElement_def, mul_assoc g₁ g₂ g₁⁻¹, mul_assoc g₁]
     refine KG.mul_mem hg₁ ?_
     exact (Subgroup.mem_normalizer_iff.mp (hzim hg₂) g₁⁻¹).mp (KG.inv_mem hg₁)
    refine ⟨hyK, Subgroup.subset_closure ?_⟩
    refine ⟨((⟨g₁, hg₁⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG),
     ⟨⟨g₂, hg₂A⟩, Subgroup.mem_subgroupOf.mpr hg₂⟩, ?_⟩
    have hval : (⟨⁅g₁, g₂⁆, hyK⟩ : ↥KG)
      = ⟨g₁, hg₁⟩ * φA ⟨g₂, hg₂A⟩ (⟨g₁, hg₁⟩ : ↥KG)⁻¹ := by
     apply Subtype.ext
     have h1 : ((φA ⟨g₂, hg₂A⟩ ((⟨g₁, hg₁⟩ : ↥KG)⁻¹) : ↥KG) : G)
       = g₂ * g₁⁻¹ * g₂⁻¹ := hφA_val _ _
     change ⁅g₁, g₂⁆
      = ((⟨g₁, hg₁⟩ * φA ⟨g₂, hg₂A⟩ (⟨g₁, hg₁⟩ : ↥KG)⁻¹ : ↥KG) : G)
     rw [Subgroup.coe_mul, h1, commutatorElement_def,
      mul_assoc g₁ g₂ g₁⁻¹, mul_assoc g₁]
    rw [hval]
    rfl
   | one =>
    exact ⟨KG.one_mem, by
     rw [show (⟨(1 : G), KG.one_mem⟩ : ↥KG) = 1 from rfl, QuotientGroup.mk_one]
     exact Subgroup.one_mem _⟩
   | mul y z hy hz ihy ihz =>
    obtain ⟨hyK, hyAC⟩ := ihy
    obtain ⟨hzK, hzAC⟩ := ihz
    refine ⟨KG.mul_mem hyK hzK, ?_⟩
    rw [show (⟨y * z, KG.mul_mem hyK hzK⟩ : ↥KG) = ⟨y, hyK⟩ * ⟨z, hzK⟩ from rfl,
     QuotientGroup.mk_mul]
    exact Subgroup.mul_mem _ hyAC hzAC
   | inv y hy ihy =>
    obtain ⟨hyK, hyAC⟩ := ihy
    refine ⟨KG.inv_mem hyK, ?_⟩
    rw [show (⟨y⁻¹, KG.inv_mem hyK⟩ : ↥KG) = (⟨y, hyK⟩ : ↥KG)⁻¹ from rfl,
     QuotientGroup.mk_inv]
    exact Subgroup.inv_mem _ hyAC
  have hCcap : (KG ⊓ Subgroup.centralizer (R₀ : Set G)) ⊓ (⁅KG, R₀⁆ : Subgroup G)
    ≤ ⁅KG, KG⁆ := by
   let : CommGroup (↥KG ⧸ commutator ↥KG) :=
    { (inferInstance : Group (↥KG ⧸ commutator ↥KG)) with mul_comm := hzjn }
   have hCop16 : Nat.Coprime (Nat.card ↥(R₀.subgroupOf A))
     (Nat.card (↥KG ⧸ commutator ↥KG)) := by
    rw [hzkt]
    have hdvd : Nat.card (↥KG ⧸ commutator ↥KG) ∣ Nat.card ↥KG :=
     ⟨Nat.card ↥(commutator ↥KG),
      Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator ↥KG)⟩
    refine Nat.Coprime.coprime_dvd_right hdvd ?_
    obtain ⟨m, hm⟩ := hKGq.exists_card_eq
    rw [hm]
    exact Nat.Coprime.pow_right m
     ((Nat.coprime_primes hr_prime hq_prime).mpr (Ne.symm hq_ne_r))
   have hcompl16 :=
    Od.BG.Ch1.S01.zl
     (φ := φAQ.comp (R₀.subgroupOf A).subtype) hCop16
   intro x hx
   obtain ⟨hxKC, hxKR⟩ := Subgroup.mem_inf.mp hx
   obtain ⟨hxKG, hxC⟩ := Subgroup.mem_inf.mp hxKC
   obtain ⟨hxK, hxAC⟩ := hbridge x hxKR
   have hxFP : ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG)
     ∈ Subgroup.fixedPointsOfMulAut (φAQ.comp (R₀.subgroupOf A).subtype) := by
    rw [Subgroup.zq]
    intro rr
    have h2 := Subgroup.mem_centralizer_iff.mp hxC ((rr : ↥A) : G)
     (Subgroup.mem_subgroupOf.mp rr.2)
    have h1 : φA (rr : ↥A) ⟨x, hxK⟩ = ⟨x, hxK⟩ := by
     apply Subtype.ext
     have h1val : ((φA (rr : ↥A) ⟨x, hxK⟩ : ↥KG) : G)
       = ((rr : ↥A) : G) * x * ((rr : ↥A) : G)⁻¹ := hφA_val _ _
     rw [h1val]
     exact mul_inv_eq_iff_eq_mul.mpr h2
    change ((φA (rr : ↥A) ⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG)
     = ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG)
    rw [h1]
   have h3 : ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG) = 1 := by
    have h4 : ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG)
      ∈ Subgroup.fixedPointsOfMulAut (φAQ.comp (R₀.subgroupOf A).subtype)
       ⊓ Od.Is.Ch04.actionCommutator
        (φAQ.comp (R₀.subgroupOf A).subtype) := ⟨hxFP, hxAC⟩
    rwa [hcompl16.disjoint.eq_bot, Subgroup.mem_bot] at h4
   have hxK' : (⟨x, hxK⟩ : ↥KG) ∈ commutator ↥KG := by
    rwa [QuotientGroup.eq_one_iff] at h3
   have hKGder : (commutator ↥KG).map KG.subtype = ⁅KG, KG⁆ := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
     Subgroup.range_subtype]
   exact hKGder ▸ ⟨⟨x, hxK⟩, hxK', rfl⟩
  have h332 : (⁅KG, R₀⁆ : Subgroup G) ≠ KG := by
   intro heq
   apply h330
   intro x hx
   refine hCcap (Subgroup.mem_inf.mpr ⟨hx, ?_⟩)
   rw [heq]
   exact (Subgroup.mem_inf.mp hx).1
  have h333 : (⁅KG, R₀⁆ : Subgroup G) ⊓ Subgroup.centralizer (R₀ : Set G) = ⊥ := by
   rw [eq_bot_iff]
   intro x hx
   obtain ⟨hxKR, hxC⟩ := Subgroup.mem_inf.mp hx
   obtain ⟨hxK, _⟩ := hbridge x hxKR
   have h1 : x ∈ (KG ⊓ Subgroup.centralizer (R₀ : Set G)) ⊓ ⁅KG, KG⁆ :=
    Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨hxK, hxC⟩,
     hCcap (Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨hxK, hxC⟩, hxKR⟩)⟩
   rwa [h331b] at h1
  have hzis : (⁅KG, R₀⁆ : Subgroup G) ≤ KG := by
   rw [Subgroup.commutator_le]
   intro g₁ hg₁ g₂ hg₂
   rw [commutatorElement_def, mul_assoc g₁ g₂ g₁⁻¹, mul_assoc g₁]
   exact KG.mul_mem hg₁
    ((Subgroup.mem_normalizer_iff.mp (hzim hg₂) g₁⁻¹).mp (KG.inv_mem hg₁))
  set T : Subgroup G := (⁅KG, R₀⁆ : Subgroup G) ⊔ R₀ with hTdef
  have hzku : (⁅KG, R₀⁆ : Subgroup G) ≤ T := le_sup_left
  have hzlo : R₀ ≤ T := le_sup_right
  have hzvi : T ≤ Subgroup.normalizer ((⁅KG, R₀⁆ : Subgroup G) : Set G) := by
   rw [hTdef]
   exact sup_le Subgroup.le_normalizer
    (Od.Is.Ch04.zd KG R₀)
  have hzbcb : ((⁅KG, R₀⁆ : Subgroup G).subgroupOf T).Normal :=
   Subgroup.normal_subgroupOf_of_le_normalizer hzvi
  have hzxl : T ≤ S₁ := by
   rw [hTdef]
   exact sup_le (hzis.trans hzit) hziq
  have hdisjT : Disjoint (⁅KG, R₀⁆ : Subgroup G) R₀ := hdisjKR.mono_left hzis
  have hzpw : Nat.card ↥(R₀.subgroupOf T) = r :=
   (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzlo).toEquiv).trans hr_card
  have hcomplT : Subgroup.IsComplement'
    ((⁅KG, R₀⁆ : Subgroup G).subgroupOf T) (R₀.subgroupOf T) := by
   refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
   ·
    refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
    rw [Subgroup.mem_inf] at hx
    simp only [Subgroup.mem_subgroupOf] at hx
    have hmem : (x : G) ∈ (⁅KG, R₀⁆ : Subgroup G) ⊓ R₀ := ⟨hx.1, hx.2⟩
    rw [hdisjT.eq_bot, Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]
    exact Subtype.ext (by simpa using hmem)
   ·
    have hsup : (((⁅KG, R₀⁆ : Subgroup G).subgroupOf T) : Subgroup ↥T)
      ⊔ (R₀.subgroupOf T) = ⊤ := by
     rw [← Subgroup.subgroupOf_sup hzku hzlo, ← hTdef,
      Subgroup.subgroupOf_self]
    have hmul := Subgroup.normal_mul
     (((⁅KG, R₀⁆ : Subgroup G).subgroupOf T) : Subgroup ↥T) (R₀.subgroupOf T)
    rw [hsup, Subgroup.coe_top] at hmul
    exact hmul.symm
  have hztn : (⁅KG, R₀⁆ : Subgroup G) ≠ ⊥ := by
   intro hbot
   exact h317 (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot)
  have hzra : ((⁅KG, R₀⁆ : Subgroup G).subgroupOf T) ≠ ⊥ := by
   intro hbot
   have h2 : (⁅KG, R₀⁆ : Subgroup G) ⊓ T = ⊥ := by
    rw [← Subgroup.subgroupOf_map_subtype, hbot, Subgroup.map_bot]
   rw [inf_eq_left.mpr hzku] at h2
   exact hztn h2
  have hFixT : ∀ k ∈ ((⁅KG, R₀⁆ : Subgroup G).subgroupOf T),
    (∀ s ∈ R₀.subgroupOf T, s * k * s⁻¹ = k) → k = 1 := by
   intro k hk hfix
   have hkKR : (k : G) ∈ (⁅KG, R₀⁆ : Subgroup G) := Subgroup.mem_subgroupOf.mp hk
   have hkC : (k : G) ∈ Subgroup.centralizer (R₀ : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    have h1 := hfix ⟨m, hzlo hm⟩ (Subgroup.mem_subgroupOf.mpr hm)
    have h2 : m * (k : G) * m⁻¹ = (k : G) := congrArg Subtype.val h1
    exact mul_inv_eq_iff_eq_mul.mp h2
   have h3 : (k : G) ∈ (⁅KG, R₀⁆ : Subgroup G) ⊓ Subgroup.centralizer (R₀ : Set G) :=
    ⟨hkKR, hkC⟩
   rw [h333, Subgroup.mem_bot] at h3
   exact Subtype.ext h3
  have hrTprime : (Nat.card ↥(R₀.subgroupOf T)).Prime := by
   rw [hzpw]
   exact hr_prime
  have hFrobT := S03d.zdb
   hcomplT hrTprime hzra hFixT
  have hzbcc : IsMulCommutative ↥VG := ⟨⟨fun a b => hzip.1 a b⟩⟩
  have hpsmulT : ∀ x : Additive ↥VG, (p : ℕ) • x = 0 := by
   intro x
   apply Additive.toMul.injective
   rw [toMul_nsmul, toMul_zero]
   exact hzip.2 x.toMul
  have hzbct : Module (ZMod p) (Additive ↥VG) := AddCommGroup.zmodModule hpsmulT
  have : Module.Finite (ZMod p) (Additive ↥VG) := Module.Finite.of_finite
  set ρT : Representation (ZMod p) ↥T (Additive ↥VG) :=
   (Od.BG.Ch1_Preliminary.mulAutToEnd ↥VG p).comp
    ((MulAut.conjNormal (G := G) (H := VG)).comp T.subtype) with hρT
  have hρT_apply : ∀ (g : ↥T) (x : Additive ↥VG),
    ρT g x = Additive.ofMul (MulAut.conjNormal (H := VG) (g : G) (Additive.toMul x)) := by
   intro g x
   rfl
  have hmemiffT : ∀ v : Additive ↥VG,
    v ∈ Representation.invariants (ρT.comp (R₀.subgroupOf T).subtype)
     ↔ ((Additive.toMul v : ↥VG) : G) ∈ Subgroup.centralizer (R₀ : Set G) := by
   intro v
   rw [Representation.mem_invariants]
   constructor
   ·
    intro hv
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    have h1 : Additive.ofMul (MulAut.conjNormal (H := VG) m (Additive.toMul v)) = v :=
     hv ⟨⟨m, hzlo hm⟩, Subgroup.mem_subgroupOf.mpr hm⟩
    have h2 := congrArg Additive.toMul h1
    rw [toMul_ofMul] at h2
    have h3 := congrArg Subtype.val h2
    rw [MulAut.conjNormal_apply] at h3
    exact mul_inv_eq_iff_eq_mul.mp h3
   ·
    intro hc rr
    have h2 := Subgroup.mem_centralizer_iff.mp hc ((rr : ↥T) : G)
     (Subgroup.mem_subgroupOf.mp rr.2)
    change ρT ((rr : ↥T)) v = v
    rw [hρT_apply]
    apply Additive.toMul.injective
    rw [toMul_ofMul]
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    exact mul_inv_eq_iff_eq_mul.mpr h2
  have hinv_card : Nat.card
    ↥(Representation.invariants (ρT.comp (R₀.subgroupOf T).subtype)) = p := by
   refine (Nat.card_congr ((Equiv.subtypeEquiv (Additive.toMul (α := ↥VG))
    (q := fun w : ↥VG => (w : G) ∈ Subgroup.centralizer (R₀ : Set G))
    fun v => hmemiffT v).trans ?_)).trans h319
   exact ⟨fun w => ⟨(w.1 : G), Subgroup.mem_inf.mpr ⟨w.1.2, w.2⟩⟩,
    fun z => ⟨⟨(z : G), (Subgroup.mem_inf.mp z.2).1⟩, (Subgroup.mem_inf.mp z.2).2⟩,
    fun w => by apply Subtype.ext; apply Subtype.ext; rfl,
    fun z => by apply Subtype.ext; rfl⟩
  have hCV1T : Module.finrank (ZMod p)
    ↥(Representation.invariants (ρT.comp (R₀.subgroupOf T).subtype)) = 1 := by
   have : Fintype ↥(Representation.invariants (ρT.comp (R₀.subgroupOf T).subtype)) :=
    Fintype.ofFinite _
   have h2 : Nat.card
     ↥(Representation.invariants (ρT.comp (R₀.subgroupOf T).subtype))
     = p ^ Module.finrank (ZMod p)
      ↥(Representation.invariants (ρT.comp (R₀.subgroupOf T).subtype)) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
   rw [hinv_card] at h2
   have h3 : p ^ 1 = p ^ Module.finrank (ZMod p)
     ↥(Representation.invariants (ρT.comp (R₀.subgroupOf T).subtype)) := by
    rw [pow_one]
    exact h2
   exact (Nat.pow_right_injective hp.two_le h3).symm
  have hcharT : (Nat.card ↥T : ZMod p) ≠ 0 := by
   rw [Ne, ZMod.natCast_eq_zero_iff]
   intro hdvd
   have hcardT : Nat.card ↥T
     = Nat.card ↥(⁅KG, R₀⁆ : Subgroup G) * Nat.card ↥R₀ := by
    rw [hTdef]
    exact zh
     (fun g hg =>
      Od.Is.Ch04.zd KG R₀ hg)
     hdisjT
   rw [hcardT, hr_card] at hdvd
   rcases (Nat.Prime.dvd_mul hp).mp hdvd with h4 | h4
   ·
    obtain ⟨m, hm⟩ := hKGq.exists_card_eq
    have h5 : p ∣ q ^ m := by
     rw [← hm]
     exact h4.trans (Subgroup.card_dvd_of_le hzis)
    exact hq_ne_p
     ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow h5)).symm
   ·
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp h4)
  have hthm35 := S03e.thm35 ρT ((⁅KG, R₀⁆ : Subgroup G).subgroupOf T)
   (R₀.subgroupOf T) hFrobT inferInstance ⟨r, hr_prime, hzpw⟩ hcharT hCV1T
  have h334 : (⁅(⁅KG, R₀⁆ : Subgroup G), (⁅KG, R₀⁆ : Subgroup G)⁆ : Subgroup G) = ⊥ := by
   rw [eq_bot_iff]
   intro x hx
   have hsubT : (⁅(⁅KG, R₀⁆ : Subgroup G), (⁅KG, R₀⁆ : Subgroup G)⁆ : Subgroup G)
     ≤ T := by
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    have h1 : g₁ ∈ T := hzku hg₁
    have h2 : g₂ ∈ T := hzku hg₂
    rw [commutatorElement_def]
    exact T.mul_mem (T.mul_mem (T.mul_mem h1 h2) (T.inv_mem h1)) (T.inv_mem h2)
   have hxT : x ∈ T := hsubT hx
   have hmapeqT : (⁅((⁅KG, R₀⁆ : Subgroup G).subgroupOf T : Subgroup ↥T),
     (⁅KG, R₀⁆ : Subgroup G).subgroupOf T⁆ : Subgroup ↥T).map T.subtype
     = ⁅(⁅KG, R₀⁆ : Subgroup G), (⁅KG, R₀⁆ : Subgroup G)⁆ := by
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
     inf_eq_left.mpr hzku]
   have hx' : (⟨x, hxT⟩ : ↥T) ∈ (⁅((⁅KG, R₀⁆ : Subgroup G).subgroupOf T : Subgroup ↥T),
     (⁅KG, R₀⁆ : Subgroup G).subgroupOf T⁆ : Subgroup ↥T) := by
    have hmem : x ∈ (⁅((⁅KG, R₀⁆ : Subgroup G).subgroupOf T : Subgroup ↥T),
      (⁅KG, R₀⁆ : Subgroup G).subgroupOf T⁆ : Subgroup ↥T).map T.subtype :=
     hmapeqT.symm ▸ hx
    obtain ⟨z, hz, hzx⟩ := hmem
    rwa [show z = ⟨x, hxT⟩ from Subtype.ext hzx] at hz
   have hρ1 : ρT ⟨x, hxT⟩ = 1 := hthm35 _ hx'
   have hxc : x ∈ Subgroup.centralizer (VG : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hx1 := DFunLike.congr_fun hρ1 (Additive.ofMul (⟨y, hy⟩ : ↥VG))
    rw [hρT_apply, Module.End.one_apply] at hx1
    have hcoe := congrArg Subtype.val (Additive.ofMul.injective hx1)
    rw [MulAut.conjNormal_apply] at hcoe
    exact (mul_inv_eq_iff_eq_mul.mp hcoe).symm
   have hfin : x ∈ S₁ ⊓ Subgroup.centralizer (VG : Set G) := ⟨hzxl hxT, hxc⟩
   rwa [h318] at hfin
  have h335 : ∃ x ∈ (P.map H.subtype : Subgroup G),
    (⁅KG, R₀⁆ : Subgroup G).map (MulAut.conj x).toMonoidHom ≠ ⁅KG, R₀⁆ := by
   by_contra hcon
   push Not at hcon
   have hzto : (P.map H.subtype : Subgroup G)
     ≤ Subgroup.normalizer ((⁅KG, R₀⁆ : Subgroup G) : Set G) := fun x hx =>
    zb (hcon x hx)
   have hzxm : (⁅(⁅KG, R₀⁆ : Subgroup G), (P.map H.subtype : Subgroup G)⁆
     : Subgroup G) = ⊥ :=
    h322' _ hzis h332
     (fun g hg =>
      Od.Is.Ch04.zd KG R₀ hg)
     hzto
   have hbridgeP : ∀ x ∈ (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G),
     ∃ hxK : x ∈ KG,
     ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG) ∈
      Od.Is.Ch04.actionCommutator
       (φAQ.comp ((P.map H.subtype).subgroupOf A).subtype) := by
    intro x hx
    rw [Subgroup.commutator_def] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
     obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hy
     have hg₂A : g₂ ∈ A := hziz hg₂
     have hyK : ⁅g₁, g₂⁆ ∈ KG := by
      rw [commutatorElement_def, mul_assoc g₁ g₂ g₁⁻¹, mul_assoc g₁]
      refine KG.mul_mem hg₁ ?_
      exact (Subgroup.mem_normalizer_iff.mp (hzin hg₂) g₁⁻¹).mp
       (KG.inv_mem hg₁)
     refine ⟨hyK, Subgroup.subset_closure ?_⟩
     refine ⟨((⟨g₁, hg₁⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG),
      ⟨⟨g₂, hg₂A⟩, Subgroup.mem_subgroupOf.mpr hg₂⟩, ?_⟩
     have hval : (⟨⁅g₁, g₂⁆, hyK⟩ : ↥KG)
       = ⟨g₁, hg₁⟩ * φA ⟨g₂, hg₂A⟩ (⟨g₁, hg₁⟩ : ↥KG)⁻¹ := by
      apply Subtype.ext
      have h1 : ((φA ⟨g₂, hg₂A⟩ ((⟨g₁, hg₁⟩ : ↥KG)⁻¹) : ↥KG) : G)
        = g₂ * g₁⁻¹ * g₂⁻¹ := hφA_val _ _
      change ⁅g₁, g₂⁆
       = ((⟨g₁, hg₁⟩ * φA ⟨g₂, hg₂A⟩ (⟨g₁, hg₁⟩ : ↥KG)⁻¹ : ↥KG) : G)
      rw [Subgroup.coe_mul, h1, commutatorElement_def,
       mul_assoc g₁ g₂ g₁⁻¹, mul_assoc g₁]
     rw [hval]
     rfl
    | one =>
     exact ⟨KG.one_mem, by
      rw [show (⟨(1 : G), KG.one_mem⟩ : ↥KG) = 1 from rfl, QuotientGroup.mk_one]
      exact Subgroup.one_mem _⟩
    | mul y z hy hz ihy ihz =>
     obtain ⟨hyK, hyAC⟩ := ihy
     obtain ⟨hzK, hzAC⟩ := ihz
     refine ⟨KG.mul_mem hyK hzK, ?_⟩
     rw [show (⟨y * z, KG.mul_mem hyK hzK⟩ : ↥KG) = ⟨y, hyK⟩ * ⟨z, hzK⟩ from rfl,
      QuotientGroup.mk_mul]
     exact Subgroup.mul_mem _ hyAC hzAC
    | inv y hy ihy =>
     obtain ⟨hyK, hyAC⟩ := ihy
     refine ⟨KG.inv_mem hyK, ?_⟩
     rw [show (⟨y⁻¹, KG.inv_mem hyK⟩ : ↥KG) = (⟨y, hyK⟩ : ↥KG)⁻¹ from rfl,
      QuotientGroup.mk_inv]
     exact Subgroup.inv_mem _ hyAC
   have hzxn : Od.Is.Ch04.actionCommutator
     (φAQ.comp ((P.map H.subtype).subgroupOf A).subtype) = ⊤ := by
    rw [eq_top_iff]
    intro kq _
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective kq
    have hkKR : (k : G) ∈ (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) := by
     rw [h324]
     exact k.2
    obtain ⟨hxK, hAC⟩ := hbridgeP _ hkKR
    rwa [show (⟨(k : G), hxK⟩ : ↥KG) = k from Subtype.ext rfl] at hAC
   have hzxo : Subgroup.fixedPointsOfMulAut
     (φAQ.comp ((P.map H.subtype).subgroupOf A).subtype) = ⊥ := by
    let : CommGroup (↥KG ⧸ commutator ↥KG) :=
     {
      (inferInstance : Group (↥KG ⧸ commutator ↥KG)) with
      mul_comm := hzjn }
    have hCopP : Nat.Coprime (Nat.card ↥((P.map H.subtype).subgroupOf A))
      (Nat.card (↥KG ⧸ commutator ↥KG)) := by
     have hdvd : Nat.card (↥KG ⧸ commutator ↥KG) ∣ Nat.card ↥KG :=
      ⟨Nat.card ↥(commutator ↥KG),
       Subgroup.card_eq_card_quotient_mul_card_subgroup (commutator ↥KG)⟩
     refine Nat.Coprime.coprime_dvd_right hdvd ?_
     have hzvj : Nat.card ↥((P.map H.subtype).subgroupOf A)
       = Nat.card ↥(P.map H.subtype : Subgroup G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hziz).toEquiv
     obtain ⟨m, hm⟩ := hKGq.exists_card_eq
     obtain ⟨k2, hk2⟩ := (hPp.map H.subtype).exists_card_eq
     rw [hm, hzvj, hk2]
     exact Nat.Coprime.pow_left k2 (Nat.Coprime.pow_right m
      ((Nat.coprime_primes hp hq_prime).mpr (Ne.symm hq_ne_p)))
    have hcomplP :=
     Od.BG.Ch1.S01.zl
      (φ := φAQ.comp ((P.map H.subtype).subgroupOf A).subtype) hCopP
    rw [hzxn] at hcomplP
    exact Subgroup.isComplement'_top_right.mp hcomplP
   have hztp : ∀ x (_ : x ∈ (⁅KG, R₀⁆ : Subgroup G)) (hxK : x ∈ KG),
     ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG) = 1 := by
    intro x hxKR hxK
    have hxcent : x ∈ Subgroup.centralizer
      ((P.map H.subtype : Subgroup G) : Set G) :=
     Subgroup.commutator_eq_bot_iff_le_centralizer.mp hzxm hxKR
    have hxFPP : ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG)
      ∈ Subgroup.fixedPointsOfMulAut
       (φAQ.comp ((P.map H.subtype).subgroupOf A).subtype) := by
     rw [Subgroup.zq]
     intro pp
     have h2 := Subgroup.mem_centralizer_iff.mp hxcent ((pp : ↥A) : G)
      (Subgroup.mem_subgroupOf.mp pp.2)
     have h1 : φA (pp : ↥A) ⟨x, hxK⟩ = ⟨x, hxK⟩ := by
      apply Subtype.ext
      have h1val : ((φA (pp : ↥A) ⟨x, hxK⟩ : ↥KG) : G)
        = ((pp : ↥A) : G) * x * ((pp : ↥A) : G)⁻¹ := hφA_val _ _
      rw [h1val]
      exact mul_inv_eq_iff_eq_mul.mpr h2
     change ((φA (pp : ↥A) ⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG)
      = ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG)
     rw [h1]
    have h3 : ((⟨x, hxK⟩ : ↥KG) : ↥KG ⧸ commutator ↥KG) ∈ (⊥ : Subgroup _) := by
     rw [← hzxo]
     exact hxFPP
    rwa [Subgroup.mem_bot] at h3
   have hR₀bot : R₀ = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    have haA : a ∈ A := hzio ha
    have h1 : (⟨a, haA⟩ : ↥A) = 1 := by
     refine h329 _ fun kq => ?_
     obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective kq
     have hwmem : ((φA ⟨a, haA⟩ k * k⁻¹ : ↥KG) : G) ∈ (⁅KG, R₀⁆ : Subgroup G) := by
      have hval2 : ((φA ⟨a, haA⟩ k * k⁻¹ : ↥KG) : G) = ⁅a, (k : G)⁆ := by
       rw [Subgroup.coe_mul]
       have h4 : ((φA ⟨a, haA⟩ k : ↥KG) : G) = a * (k : G) * a⁻¹ := hφA_val _ _
       rw [h4, Subgroup.coe_inv, commutatorElement_def]
      rw [hval2, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator ha k.2
     have hw_one : ((φA ⟨a, haA⟩ k * k⁻¹ : ↥KG) : ↥KG ⧸ commutator ↥KG) = 1 :=
      hztp _ hwmem (φA ⟨a, haA⟩ k * k⁻¹ : ↥KG).2
     change ((φA ⟨a, haA⟩ k : ↥KG) : ↥KG ⧸ commutator ↥KG)
      = ((k : ↥KG) : ↥KG ⧸ commutator ↥KG)
     calc
      ((φA ⟨a, haA⟩ k : ↥KG) : ↥KG ⧸ commutator ↥KG)
       = (((φA ⟨a, haA⟩ k * k⁻¹) * k : ↥KG) : ↥KG ⧸ commutator ↥KG) := by
        rw [inv_mul_cancel_right]
      _ = ((φA ⟨a, haA⟩ k * k⁻¹ : ↥KG) : ↥KG ⧸ commutator ↥KG)
        * ((k : ↥KG) : ↥KG ⧸ commutator ↥KG) := by rw [QuotientGroup.mk_mul]
      _ = ((k : ↥KG) : ↥KG ⧸ commutator ↥KG) := by rw [hw_one, one_mul]
    exact congrArg Subtype.val h1
   rw [hR₀bot, Subgroup.card_bot] at hr_card
   exact hr_prime.one_lt.ne' hr_card.symm
  obtain ⟨x, hxPG, hx_ne⟩ := h335
  set φAR : ↥(R₀.subgroupOf A) →* MulAut ↥KG := φA.comp (R₀.subgroupOf A).subtype
   with hφARdef
  have hcopRK36 : Nat.Coprime (Nat.card ↥(R₀.subgroupOf A)) (Nat.card ↥KG) := by
   rw [hzkt]
   obtain ⟨m, hm⟩ := hKGq.exists_card_eq
   rw [hm]
   exact Nat.Coprime.pow_right m
    ((Nat.coprime_primes hr_prime hq_prime).mpr (Ne.symm hq_ne_r))
  have hsupK : Subgroup.fixedPointsOfMulAut φAR
    ⊔ Od.Is.Ch04.actionCommutator φAR = ⊤ :=
   Od.Is.Ch04.zo hcopRK36
    (Or.inr inferInstance)
  have hFPval : Subgroup.fixedPointsOfMulAut φAR
    = (KG ⊓ Subgroup.centralizer (R₀ : Set G)).subgroupOf KG := by
   ext w
   rw [Subgroup.zq, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
   constructor
   ·
    intro hw
    refine ⟨w.2, Subgroup.mem_centralizer_iff.mpr fun m hm => ?_⟩
    have hmA : m ∈ A := hzio hm
    have h1 := hw ⟨⟨m, hmA⟩, Subgroup.mem_subgroupOf.mpr hm⟩
    have h2 : m * (w : G) * m⁻¹ = (w : G) :=
     (hφA_val ⟨m, hmA⟩ w).symm.trans (congrArg Subtype.val h1)
    exact mul_inv_eq_iff_eq_mul.mp h2
   ·
    rintro ⟨-, hwC⟩
    intro rr
    have h2 := Subgroup.mem_centralizer_iff.mp hwC ((rr : ↥A) : G)
     (Subgroup.mem_subgroupOf.mp rr.2)
    apply Subtype.ext
    have h1val : ((φAR rr w : ↥KG) : G)
      = ((rr : ↥A) : G) * (w : G) * ((rr : ↥A) : G)⁻¹ := hφA_val _ _
    rw [h1val]
    exact mul_inv_eq_iff_eq_mul.mpr h2
  have hbridgeK : ∀ y ∈ (⁅KG, R₀⁆ : Subgroup G), ∃ hyK : y ∈ KG,
    (⟨y, hyK⟩ : ↥KG) ∈ Od.Is.Ch04.actionCommutator φAR := by
   intro y hy
   rw [Subgroup.commutator_def] at hy
   induction hy using Subgroup.closure_induction with
   | mem z hz =>
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hz
    have hg₂A : g₂ ∈ A := hzio hg₂
    have hzK : ⁅g₁, g₂⁆ ∈ KG := by
     rw [commutatorElement_def, mul_assoc g₁ g₂ g₁⁻¹, mul_assoc g₁]
     refine KG.mul_mem hg₁ ?_
     exact (Subgroup.mem_normalizer_iff.mp (hzim hg₂) g₁⁻¹).mp
      (KG.inv_mem hg₁)
    refine ⟨hzK, Subgroup.subset_closure ?_⟩
    refine ⟨⟨g₁, hg₁⟩, ⟨⟨g₂, hg₂A⟩, Subgroup.mem_subgroupOf.mpr hg₂⟩, ?_⟩
    apply Subtype.ext
    have h1 : ((φA ⟨g₂, hg₂A⟩ ((⟨g₁, hg₁⟩ : ↥KG)⁻¹) : ↥KG) : G)
      = g₂ * g₁⁻¹ * g₂⁻¹ := hφA_val _ _
    change ⁅g₁, g₂⁆
     = ((⟨g₁, hg₁⟩ * φA ⟨g₂, hg₂A⟩ (⟨g₁, hg₁⟩ : ↥KG)⁻¹ : ↥KG) : G)
    rw [Subgroup.coe_mul, h1, commutatorElement_def,
     mul_assoc g₁ g₂ g₁⁻¹, mul_assoc g₁]
   | one =>
    exact ⟨KG.one_mem, by
     rw [show (⟨(1 : G), KG.one_mem⟩ : ↥KG) = 1 from rfl]
     exact Subgroup.one_mem _⟩
   | mul y z hy hz ihy ihz =>
    obtain ⟨hyK, hyAC⟩ := ihy
    obtain ⟨hzK, hzAC⟩ := ihz
    refine ⟨KG.mul_mem hyK hzK, ?_⟩
    rw [show (⟨y * z, KG.mul_mem hyK hzK⟩ : ↥KG) = ⟨y, hyK⟩ * ⟨z, hzK⟩ from rfl]
    exact Subgroup.mul_mem _ hyAC hzAC
   | inv y hy ihy =>
    obtain ⟨hyK, hyAC⟩ := ihy
    refine ⟨KG.inv_mem hyK, ?_⟩
    rw [show (⟨y⁻¹, KG.inv_mem hyK⟩ : ↥KG) = (⟨y, hyK⟩ : ↥KG)⁻¹ from rfl]
    exact Subgroup.inv_mem _ hyAC
  have hACval : Od.Is.Ch04.actionCommutator φAR
    = (⁅KG, R₀⁆ : Subgroup G).subgroupOf KG := by
   apply le_antisymm
   ·
    rw [Od.Is.Ch04.actionCommutator, Subgroup.closure_le]
    rintro _ ⟨g, rr, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
    have hval : ((g * (φAR rr) g⁻¹ : ↥KG) : G)
      = ⁅(g : G), ((rr : ↥A) : G)⁆ := by
     have h1 : (((φAR rr) g⁻¹ : ↥KG) : G)
       = ((rr : ↥A) : G) * (g : G)⁻¹ * ((rr : ↥A) : G)⁻¹ := hφA_val _ _
     rw [Subgroup.coe_mul, h1, commutatorElement_def,
      mul_assoc (g : G) (((rr : ↥A) : G)) (g : G)⁻¹, mul_assoc (g : G)]
    rw [hval]
    exact Subgroup.commutator_mem_commutator g.2 (Subgroup.mem_subgroupOf.mp rr.2)
   ·
    intro w hw
    obtain ⟨hxK, hin⟩ := hbridgeK (w : G) (Subgroup.mem_subgroupOf.mp hw)
    rwa [show (⟨(w : G), hxK⟩ : ↥KG) = w from Subtype.ext rfl] at hin
  rw [hFPval, hACval, sup_comm] at hsupK
  have hdisjCK : Disjoint ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
    ((KG ⊓ Subgroup.centralizer (R₀ : Set G)).subgroupOf KG) := by
   rw [disjoint_iff, eq_bot_iff]
   intro w hw
   rw [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hw
   have h1 : (w : G) ∈ (⁅KG, R₀⁆ : Subgroup G) ⊓ Subgroup.centralizer (R₀ : Set G) :=
    ⟨hw.1, (Subgroup.mem_inf.mp hw.2).2⟩
   rw [h333, Subgroup.mem_bot] at h1
   rw [Subgroup.mem_bot]
   exact Subtype.ext h1
  have hznl : KG ≤ Subgroup.normalizer ((⁅KG, R₀⁆ : Subgroup G) : Set G) :=
   Od.Is.Ch04.zg KG R₀
  have hzbcd : ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG).Normal :=
   Subgroup.normal_subgroupOf_of_le_normalizer hznl
  have hzxp : Nat.card ↥((KG ⊓ Subgroup.centralizer (R₀ : Set G)).subgroupOf KG)
    = q :=
   (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).trans h331a
  have hzom : Nat.card ↥((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
    = Nat.card ↥(⁅KG, R₀⁆ : Subgroup G) :=
   Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzis).toEquiv
  have hzon : Nat.card ↥KG
    = Nat.card ↥((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) * q := by
   have h2 := zh
    (A := (⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
    (B := (KG ⊓ Subgroup.centralizer (R₀ : Set G)).subgroupOf KG)
    (by
     intro g _
     rw [Subgroup.normalizer_eq_top]
     trivial)
    hdisjCK
   rw [hsupK, hzxp] at h2
   calc
    Nat.card ↥KG = Nat.card ↥(⊤ : Subgroup ↥KG) :=
      (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
    _ = _ := h2
  have hzjk : ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG).index = q := by
   have h3 := Subgroup.index_mul_card ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
   rw [hzon, mul_comm (Nat.card ↥((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)) q]
    at h3
   have hpos : 0 < Nat.card ↥((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) := Nat.card_pos
   exact Nat.eq_of_mul_eq_mul_right hpos h3
  set KRx : Subgroup G := (⁅KG, R₀⁆ : Subgroup G).map (MulAut.conj x).toMonoidHom
   with hzld
  have hznm : KRx ≤ KG := by
   rw [hzld]
   have h1 : (⁅KG, R₀⁆ : Subgroup G).map (MulAut.conj x).toMonoidHom
     ≤ KG.map (MulAut.conj x).toMonoidHom := Subgroup.map_mono hzis
   rwa [zc (hzin hxPG)] at h1
  have hzvk : Nat.card ↥KRx = Nat.card ↥(⁅KG, R₀⁆ : Subgroup G) := by
   rw [hzld]
   exact Subgroup.card_map_of_injective (MulAut.conj x).injective
  have h334x : (⁅KRx, KRx⁆ : Subgroup G) = ⊥ := by
   rw [hzld, ← Subgroup.map_commutator, h334, Subgroup.map_bot]
  have hcomp : ∀ a b : G,
    ((⁅KG, R₀⁆ : Subgroup G).map (MulAut.conj b).toMonoidHom).map
     (MulAut.conj a).toMonoidHom
    = (⁅KG, R₀⁆ : Subgroup G).map (MulAut.conj (a * b)).toMonoidHom := by
   intro a b
   rw [Subgroup.map_map]
   congr 1
   ext z
   simp [MulAut.conj_apply, mul_assoc]
  have hzrb : KG ≤ Subgroup.normalizer (KRx : Set G) := by
   intro g hg
   have hy : x⁻¹ * g * x ∈ KG := by
    refine (Subgroup.mem_normalizer_iff.mp (hzin hxPG) (x⁻¹ * g * x)).mpr ?_
    have h2 : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
    rwa [h2]
   refine zb ?_
   have hgx : g * x = x * (x⁻¹ * g * x) := by group
   calc
    KRx.map (MulAut.conj g).toMonoidHom
     = (⁅KG, R₀⁆ : Subgroup G).map (MulAut.conj (g * x)).toMonoidHom := by
      rw [hzld, hcomp]
    _ = ((⁅KG, R₀⁆ : Subgroup G).map
       (MulAut.conj (x⁻¹ * g * x)).toMonoidHom).map (MulAut.conj x).toMonoidHom := by
      rw [hgx, hcomp]
    _ = (⁅KG, R₀⁆ : Subgroup G).map (MulAut.conj x).toMonoidHom := by
      rw [zc (hznl hy)]
    _ = KRx := hzld.symm
  have hzbbq : (KRx.subgroupOf KG).Normal :=
   Subgroup.normal_subgroupOf_of_le_normalizer hzrb
  have hznn : Nat.card ↥(KRx.subgroupOf KG)
    = Nat.card ↥(⁅KG, R₀⁆ : Subgroup G) :=
   (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hznm).toEquiv).trans hzvk
  have hzrc : (KRx.subgroupOf KG).index = q := by
   have h3 := Subgroup.index_mul_card (KRx.subgroupOf KG)
   rw [hznn, ← hzom, hzon,
    mul_comm (Nat.card ↥((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)) q] at h3
   exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h3
  have hzzz : (⁅KG, R₀⁆ : Subgroup G).subgroupOf KG ≠ KRx.subgroupOf KG := by
   intro heq
   apply hx_ne
   have h1 := congrArg (fun S : Subgroup ↥KG => S.map KG.subtype) heq
   simp only [Subgroup.subgroupOf_map_subtype] at h1
   rw [inf_eq_left.mpr hzis, inf_eq_left.mpr hznm] at h1
   exact h1.symm
  have hsupKK : ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) ⊔ (KRx.subgroupOf KG) = ⊤ := by
   by_contra hne
   have hdvd : (((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) ⊔ (KRx.subgroupOf KG)).index
     ∣ q := by
    rw [← hzjk]
    exact Subgroup.index_dvd_of_le le_sup_left
   rcases (Nat.dvd_prime hq_prime).mp hdvd with h1 | h1
   ·
    exact hne (Subgroup.index_eq_one.mp h1)
   ·
    have h2 := Subgroup.index_mul_card (((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
     ⊔ (KRx.subgroupOf KG))
    have h3 := Subgroup.index_mul_card ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
    rw [h1] at h2
    rw [hzjk] at h3
    have h4 : Nat.card ↥(((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
      ⊔ (KRx.subgroupOf KG))
      = Nat.card ↥((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) :=
     Nat.eq_of_mul_eq_mul_left hq_prime.pos (h2.trans h3.symm)
    have h5 : (⁅KG, R₀⁆ : Subgroup G).subgroupOf KG
      = ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) ⊔ (KRx.subgroupOf KG) :=
     Subgroup.eq_of_le_of_card_ge le_sup_left (le_of_eq h4)
    have h6 : KRx.subgroupOf KG ≤ (⁅KG, R₀⁆ : Subgroup G).subgroupOf KG := by
     rw [h5]
     exact le_sup_right
    have h7 : KRx.subgroupOf KG = (⁅KG, R₀⁆ : Subgroup G).subgroupOf KG :=
     Subgroup.eq_of_le_of_card_ge h6 (le_of_eq (hzom.trans hznn.symm))
    exact hzzz h7.symm
  have hZle : ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) ⊓ (KRx.subgroupOf KG)
    ≤ Subgroup.center ↥KG := by
   intro z hz
   rw [Subgroup.mem_center_iff]
   intro k
   have hk : k ∈ ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) ⊔ (KRx.subgroupOf KG) := by
    rw [hsupKK]
    trivial
   have hmul := Subgroup.normal_mul ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
    (KRx.subgroupOf KG)
   have hkset : k ∈ (((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG : Subgroup ↥KG) : Set ↥KG)
     * ((KRx.subgroupOf KG : Subgroup ↥KG) : Set ↥KG) := by
    rw [← hmul]
    exact hk
   obtain ⟨k₁, hk₁, k₂, hk₂, hkeq⟩ := hkset
   simp only at hkeq
   have hcomm1 : (z : ↥KG) * k₁ = k₁ * z := by
    have h8 : ⁅(z : G), (k₁ : G)⁆ = 1 := by
     have h9 : ⁅(z : G), (k₁ : G)⁆ ∈ (⁅(⁅KG, R₀⁆ : Subgroup G),
       (⁅KG, R₀⁆ : Subgroup G)⁆ : Subgroup G) :=
      Subgroup.commutator_mem_commutator
       (Subgroup.mem_subgroupOf.mp (Subgroup.mem_inf.mp hz).1)
       (Subgroup.mem_subgroupOf.mp hk₁)
     rwa [h334, Subgroup.mem_bot] at h9
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp h8)
   have hcomm2 : (z : ↥KG) * k₂ = k₂ * z := by
    have h8 : ⁅(z : G), (k₂ : G)⁆ = 1 := by
     have h9 : ⁅(z : G), (k₂ : G)⁆ ∈ (⁅KRx, KRx⁆ : Subgroup G) :=
      Subgroup.commutator_mem_commutator
       (Subgroup.mem_subgroupOf.mp (Subgroup.mem_inf.mp hz).2)
       (Subgroup.mem_subgroupOf.mp hk₂)
     rwa [h334x, Subgroup.mem_bot] at h9
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp h8)
   calc
    k * z = (k₁ * k₂) * z := by rw [hkeq]
    _ = k₁ * (k₂ * z) := mul_assoc _ _ _
    _ = k₁ * (z * k₂) := by rw [← hcomm2]
    _ = (k₁ * z) * k₂ := (mul_assoc _ _ _).symm
    _ = (z * k₁) * k₂ := by rw [← hcomm1]
    _ = z * (k₁ * k₂) := mul_assoc _ _ _
    _ = z * k := by rw [hkeq]
  have hzxq : (Subgroup.center ↥KG).index ≤ q * q := by
   have hpos : 0 < (((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
     ⊓ (KRx.subgroupOf KG)).index := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h1 := Subgroup.index_mul_card (((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG)
     ⊓ (KRx.subgroupOf KG))
    rw [h0, zero_mul] at h1
    exact Nat.card_pos.ne' h1.symm
   calc
    (Subgroup.center ↥KG).index
     ≤ (((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG) ⊓ (KRx.subgroupOf KG)).index :=
      Nat.le_of_dvd hpos (Subgroup.index_dvd_of_le hZle)
    _ ≤ ((⁅KG, R₀⁆ : Subgroup G).subgroupOf KG).index * (KRx.subgroupOf KG).index :=
      Subgroup.index_inf_le
    _ = q * q := by rw [hzjk, hzrc]
  obtain ⟨j, hjle2, hj⟩ : ∃ j ≤ 2, (Subgroup.center ↥KG).index = q ^ j := by
   obtain ⟨m, hm⟩ := hKGq.exists_card_eq
   obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hq_prime).mp
    (show (Subgroup.center ↥KG).index ∣ q ^ m by
     rw [← hm]
     exact Subgroup.index_dvd_card _)
   refine ⟨j, ?_, hj⟩
   by_contra hgt
   push Not at hgt
   have h1 : q ^ 3 ≤ q ^ j := Nat.pow_le_pow_right hq_prime.pos (by omega)
   have h2 : q * q < q ^ 3 := by
    have h3 : q * q = q ^ 2 := (pow_two q).symm
    have h4 : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq_prime.one_lt (by omega)
    omega
   rw [hj] at hzxq
   omega
  have hj2 : j = 2 → False := by
   intro hj2
   have hZne : Subgroup.center ↥KG ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top, hj2] at hj
    have h3 : 2 ^ 2 ≤ q ^ 2 :=
     Nat.pow_le_pow_left (Nat.succ_le_of_lt hq_prime.one_lt) 2
    omega
   have hcomm_eq : commutator ↥KG = Subgroup.center ↥KG := by
    rcases hzkn.2 with hEA | ⟨hc, _, _⟩
    ·
     exfalso
     apply hZne
     rw [eq_top_iff]
     intro a _
     rw [Subgroup.mem_center_iff]
     intro b
     exact hEA.1 b a
    ·
     exact hc
   have hQcard : Nat.card (↥KG ⧸ commutator ↥KG) = q ^ 2 := by
    rw [← Subgroup.index_eq_card, hcomm_eq, hj, hj2]
   have hzbav : IsMulCommutative (↥KG ⧸ commutator ↥KG) := ⟨⟨hzjn⟩⟩
   have hexpQ36 : ∀ g : ↥KG ⧸ commutator ↥KG, g ^ q = 1 := by
    intro g
    refine QuotientGroup.induction_on g fun k => ?_
    have hk : k ^ q = 1 := by
     rw [← hK_exp]
     exact Monoid.pow_exponent_eq_one k
    rw [← QuotientGroup.mk_pow, hk, QuotientGroup.mk_one]
   have hqsmul36 : ∀ v : Additive (↥KG ⧸ commutator ↥KG), (q : ℕ) • v = 0 := by
    intro v
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hexpQ36 v.toMul
   have hzbcu : Module (ZMod q) (Additive (↥KG ⧸ commutator ↥KG)) :=
    AddCommGroup.zmodModule hqsmul36
   have : Module.Finite (ZMod q) (Additive (↥KG ⧸ commutator ↥KG)) :=
    Module.Finite.of_finite
   have hdim2 : Module.finrank (ZMod q) (Additive (↥KG ⧸ commutator ↥KG)) = 2 := by
    have : Fintype (Additive (↥KG ⧸ commutator ↥KG)) := Fintype.ofFinite _
    have h2 : Nat.card (Additive (↥KG ⧸ commutator ↥KG))
      = q ^ Module.finrank (ZMod q) (Additive (↥KG ⧸ commutator ↥KG)) := by
     rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q),
      ZMod.card]
    have h3 : Nat.card (Additive (↥KG ⧸ commutator ↥KG))
      = Nat.card (↥KG ⧸ commutator ↥KG) := rfl
    rw [h3, hQcard] at h2
    exact Nat.pow_right_injective hq_prime.two_le h2.symm
   set ρ2 : Representation (ZMod q) ↥A (Additive (↥KG ⧸ commutator ↥KG)) :=
    (Od.BG.Ch1_Preliminary.mulAutToEnd (↥KG ⧸ commutator ↥KG) q).comp φAQ
    with hρ2
   have hρ2_apply : ∀ (g : ↥A) (v : Additive (↥KG ⧸ commutator ↥KG)),
     ρ2 g v = Additive.ofMul (φAQ g (Additive.toMul v)) := fun g v => rfl
   have hfaith2 : Function.Injective ρ2 := by
    intro a b hab
    have h1 : ρ2 (a * b⁻¹) = 1 := by
     rw [map_mul, hab, ← map_mul, mul_inv_cancel, map_one]
    have h2 : a * b⁻¹ = 1 := by
     refine h329 _ fun kq => ?_
     have h3 := DFunLike.congr_fun h1 (Additive.ofMul kq)
     rw [hρ2_apply, Module.End.one_apply] at h3
     exact Additive.ofMul.injective h3
    exact mul_inv_eq_one.mp h2
   have hodd_A36 : Odd (Nat.card ↥A) := by
    obtain ⟨m2, hm2⟩ := Subgroup.card_subgroup_dvd_card A
    rw [hm2, Nat.odd_mul] at hodd
    exact hodd.1
   have hchar36 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card ↥A → ¬ CharP (ZMod q) ℓ := by
    intro ℓ hℓ hdvd hcharP
    have hℓq : ℓ = q := CharP.eq (ZMod q) hcharP (ZMod.charP q)
    have hℓpr : ℓ = p ∨ ℓ = r := by
     have h3 : ℓ ∣ Nat.card ↥(P.map H.subtype : Subgroup G) * Nat.card ↥R₀ := by
      rw [← hAcard]
      exact hdvd
     rcases (Nat.Prime.dvd_mul hℓ).mp h3 with h4 | h4
     ·
      left
      obtain ⟨k2, hk2⟩ := (hPp.map H.subtype).exists_card_eq
      rw [hk2] at h4
      exact (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h4)
     ·
      right
      rw [hr_card] at h4
      exact (Nat.prime_dvd_prime_iff_eq hℓ hr_prime).mp h4
    rcases hℓpr with h5 | h5
    ·
     exact hq_ne_p (by rw [← hℓq]; exact h5)
    ·
     exact hq_ne_r (by rw [← hℓq]; exact h5)
   have hAcomm := Od.BG.Ch1.S02.zgh hodd_A36 hdim2 ρ2
    hfaith2 hchar36
   have hzxr : (⁅(P.map H.subtype : Subgroup G), R₀⁆ : Subgroup G) = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    have h6 := hAcomm.comm (⟨g₁, hziz hg₁⟩ : ↥A) ⟨g₂, hzio hg₂⟩
    have h7 : g₁ * g₂ = g₂ * g₁ := congrArg Subtype.val h6
    rw [Subgroup.mem_bot]
    exact commutatorElement_eq_one_iff_mul_comm.mpr h7
   have hzxs : (P.map H.subtype : Subgroup G) = ⊥ := h321G ▸ hzxr
   apply h313G
   rw [hzxs, Subgroup.commutator_bot_right]
  have hj01 : Nat.card (↥KG ⧸ Subgroup.center ↥KG) = q ^ j := by
   rw [← Subgroup.index_eq_card, hj]
  have hcyc : IsCyclic (↥KG ⧸ Subgroup.center ↥KG) := by
   rcases j with _ | _ | _ | j4
   ·
    have : Subsingleton (↥KG ⧸ Subgroup.center ↥KG) := by
     rw [pow_zero] at hj01
     exact (Nat.card_eq_one_iff_unique.mp hj01).1
    exact isCyclic_of_subsingleton
   ·
    rw [pow_one] at hj01
    exact isCyclic_of_prime_card hj01
   ·
    exact absurd rfl (fun h => hj2 h)
   ·
    exact absurd hjle2 (by omega)
  have hKcomm : ∀ a b : ↥KG, a * b = b * a := by
   exact (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
    (QuotientGroup.mk' (Subgroup.center ↥KG)) (by
     rw [QuotientGroup.ker_mk'])).is_comm.comm
  have h336 : (⁅KG, KG⁆ : Subgroup G) = ⊥ := by
   have hc : commutator ↥KG = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a _
    rw [Subgroup.mem_centralizer_iff]
    intro b _
    exact hKcomm b a
   have hzxt : (commutator ↥KG).map KG.subtype = ⁅KG, KG⁆ := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
     Subgroup.range_subtype]
   rw [← hzxt, hc, Subgroup.map_bot]
  have h336ea : Od.GroupTheory.IsElementaryAbelian q ↥KG :=
   ⟨hKcomm, fun k => by rw [← hK_exp]; exact Monoid.pow_exponent_eq_one k⟩
  have h337 : q ^ 2 < Nat.card ↥KG := by
   by_contra hle
   push Not at hle
   have hzbce : IsMulCommutative ↥KG := ⟨⟨hKcomm⟩⟩
   have hqsmulK : ∀ v : Additive ↥KG, (q : ℕ) • v = 0 := by
    intro v
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact h336ea.2 v.toMul
   have hKmod : Module (ZMod q) (Additive ↥KG) := AddCommGroup.zmodModule hqsmulK
   have : Module.Finite (ZMod q) (Additive ↥KG) := Module.Finite.of_finite
   set ρ3 : Representation (ZMod q) ↥A (Additive ↥KG) :=
    (Od.BG.Ch1_Preliminary.mulAutToEnd ↥KG q).comp φA with hρ3
   have hρ3_apply : ∀ (g : ↥A) (v : Additive ↥KG),
     ρ3 g v = Additive.ofMul (φA g (Additive.toMul v)) := fun g v => rfl
   have hker3 : ∀ a : ↥A, ρ3 a = 1 → a = 1 := by
    intro a ha
    have haC : (a : G) ∈ Subgroup.centralizer (KG : Set G) := by
     rw [Subgroup.mem_centralizer_iff]
     intro m hm
     have h1 := DFunLike.congr_fun ha (Additive.ofMul (⟨m, hm⟩ : ↥KG))
     rw [hρ3_apply, Module.End.one_apply] at h1
     have h2 : (a : G) * m * (a : G)⁻¹ = m :=
      (hφA_val a ⟨m, hm⟩).symm.trans
       (congrArg Subtype.val (Additive.ofMul.injective h1))
     exact (mul_inv_eq_iff_eq_mul.mp h2).symm
    have habot : (a : G) ∈ A ⊓ Subgroup.centralizer (KG : Set G) := ⟨a.2, haC⟩
    rw [h328, Subgroup.mem_bot] at habot
    exact Subtype.ext habot
   have hzpx : KG ≠ ⊥ := by
    intro hbot
    apply h313G
    rw [hbot, Subgroup.commutator_bot_left]
   have hzxu : ∀ a b : ↥A, a * b = b * a := by
    have : Fintype (Additive ↥KG) := Fintype.ofFinite _
    have hcardK : Nat.card (Additive ↥KG)
      = q ^ Module.finrank (ZMod q) (Additive ↥KG) := by
     rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q),
      ZMod.card]
    have hcardK' : Nat.card (Additive ↥KG) = Nat.card ↥KG := rfl
    have hfrle : Module.finrank (ZMod q) (Additive ↥KG) ≤ 2 := by
     by_contra hgt
     push Not at hgt
     have h1 : q ^ 3 ≤ q ^ Module.finrank (ZMod q) (Additive ↥KG) :=
      Nat.pow_le_pow_right hq_prime.pos (by omega)
     have h3 : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq_prime.one_lt (by omega)
     omega
    rcases hfr : Module.finrank (ZMod q) (Additive ↥KG) with _ | _ | _ | fr4
    ·
     exfalso
     rw [hfr, pow_zero] at hcardK
     exact hzpx (Subgroup.eq_bot_of_card_eq _ (hcardK'.symm.trans hcardK))
    ·
     intro a b
     have htriv := S03e.zee ρ3
      (by rw [hfr]) (⊤ : Subgroup ↥A)
     have h1 : ρ3 ⁅a, b⁆ = 1 := htriv _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
     have h2 : ⁅a, b⁆ = 1 := hker3 _ h1
     exact commutatorElement_eq_one_iff_mul_comm.mp h2
    ·
     have hfaith3 : Function.Injective ρ3 := by
      intro a b hab
      have h1 : ρ3 (a * b⁻¹) = 1 := by
       rw [map_mul, hab, ← map_mul, mul_inv_cancel, map_one]
      exact mul_inv_eq_one.mp (hker3 _ h1)
     have hodd_A37 : Odd (Nat.card ↥A) := by
      obtain ⟨m2, hm2⟩ := Subgroup.card_subgroup_dvd_card A
      rw [hm2, Nat.odd_mul] at hodd
      exact hodd.1
     have hchar37 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card ↥A → ¬ CharP (ZMod q) ℓ := by
      intro ℓ hℓ hdvd hcharP
      have hℓq : ℓ = q := CharP.eq (ZMod q) hcharP (ZMod.charP q)
      have hℓpr : ℓ = p ∨ ℓ = r := by
       have h3 : ℓ ∣ Nat.card ↥(P.map H.subtype : Subgroup G) * Nat.card ↥R₀ := by
        rw [← hAcard]
        exact hdvd
       rcases (Nat.Prime.dvd_mul hℓ).mp h3 with h4 | h4
       ·
        left
        obtain ⟨k2, hk2⟩ := (hPp.map H.subtype).exists_card_eq
        rw [hk2] at h4
        exact (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow h4)
       ·
        right
        rw [hr_card] at h4
        exact (Nat.prime_dvd_prime_iff_eq hℓ hr_prime).mp h4
      rcases hℓpr with h5 | h5
      ·
       exact hq_ne_p (by rw [← hℓq]; exact h5)
      ·
       exact hq_ne_r (by rw [← hℓq]; exact h5)
     have hAcomm := Od.BG.Ch1.S02.zgh hodd_A37
      (by rw [hfr]) ρ3 hfaith3 hchar37
     exact hAcomm.comm
    ·
     exact absurd hfrle (by omega)
   have hztq : (⁅(P.map H.subtype : Subgroup G), R₀⁆ : Subgroup G) = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    have h6 := hzxu (⟨g₁, hziz hg₁⟩ : ↥A) ⟨g₂, hzio hg₂⟩
    have h7 : g₁ * g₂ = g₂ * g₁ := congrArg Subtype.val h6
    rw [Subgroup.mem_bot]
    exact commutatorElement_eq_one_iff_mul_comm.mpr h7
   have hzxv : (P.map H.subtype : Subgroup G) = ⊥ := h321G ▸ hztq
   apply h313G
   rw [hzxv, Subgroup.commutator_bot_right]
  exact zgx hp hq_prime hr_prime hq_ne_p hpr hodd hVG hKG
   hzip hzjc hKcomm hK_exp hKGq h337 h314C hzir hCHV hPp hr_card hAdef
   hzju h311 h313G h319 h321G h323G h324 hzjk
end Od.BG.Ch1.S03f
end
section
namespace Od.BG.Ch1.S03f
open scoped commutatorElement Pointwise IsMulCommutative
open Od.GroupTheory Od.Is.Ch04 Od.BG.Ch1.OperatorQuotientAction
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem zie
  {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
  {p r a : ℕ} (hp : p.Prime) (hr_prime : r.Prime)
  {H R R₀ : Subgroup G} [H.Normal]
  (hcompl : Subgroup.IsComplement' H R)
  (hHall : Nat.Coprime (Nat.card ↥H) (Nat.card ↥R))
  (hR₀R : R₀ ≤ R)
  (hr_card : Nat.card ↥R₀ = r)
  (hZ : Od.GroupTheory.IsZGroup ↥(H ⊓ Subgroup.centralizer (R₀ : Set G)))
  (hcounter : ¬ hasPLengthOne p ↥(⁅H, R⁆ : Subgroup G))
  (h36 : (⁅H, R⁆ : Subgroup G) = H)
  {V K N P : Subgroup ↥H}
  (hVdef : V = Od.Is.Ch01.fitting ↥H)
  [hVnorm : V.Normal] [hVchar : V.Characteristic]
  (hVelem : IsElementaryAbelian p ↥V)
  (hCHV : Subgroup.centralizer ((V : Subgroup ↥H) : Set ↥H) = V)
  (hVa : Nat.card ↥V = p ^ a)
  (hp_ndvd : ¬ p ∣ Nat.card ↥(Od.Is.Ch01.fitting (↥H ⧸ V)))
  (hfalse_of_pndvd : ¬ p ∣ Nat.card (↥H ⧸ V) → False)
  (hKmap : K.map (QuotientGroup.mk' V) = Od.Is.Ch01.fitting (↥H ⧸ V))
  (hzjj : ¬ p ∣ Nat.card ↥K)
  (hzir : V ⊓ K = ⊥)
  (hK_inv : Od.Is.Ch03.IsAInvariant
   ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) K)
  (hV_inv : Od.Is.Ch03.IsAInvariant
   ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) V)
  (hP_inv : Od.Is.Ch03.IsAInvariant
   ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) P)
  (hzja : K ≤ N) (hzjz : P ≤ N)
  (hzka : V ⊓ N = ⊥)
  (hzjo : K.subgroupOf N = Od.Is.Ch01.fitting ↥N)
  (hPp : IsPGroup p ↥P) :
  ¬ ((K.map H.subtype : Subgroup G) ≤ Subgroup.centralizer (R₀ : Set G)) ∧
  ¬ r ∣ Nat.card ↥K ∧
  (V.map H.subtype : Subgroup G).Normal ∧
  ((K.map H.subtype : Subgroup G) ⊔ R₀)
   ⊓ Subgroup.centralizer ((V.map H.subtype : Subgroup G) : Set G) = ⊥ ∧
  V ≠ ⊥ ∧ p ≠ r ∧
  IsElementaryAbelian p ↥(V.map H.subtype : Subgroup G) ∧
  Nat.card ↥((V.map H.subtype : Subgroup G) ⊓ Subgroup.centralizer (R₀ : Set G)) = p ∧
  (⁅(P.map H.subtype : Subgroup G), R₀⁆ : Subgroup G) = P.map H.subtype := by
  have : Fact p.Prime := ⟨hp⟩
  set φ : ↥R →* MulAut ↥H := (MulAut.conjNormal (G := G) (H := H)).comp R.subtype with hφ
  have h317 : ¬ ((K.map H.subtype : Subgroup G) ≤ Subgroup.centralizer (R₀ : Set G)) := by
   intro hKcent
   have hKG_Z : _root_.IsZGroup ↥(K.map H.subtype) := by
    have hle : K.map H.subtype ≤ H ⊓ Subgroup.centralizer (R₀ : Set G) :=
     le_inf (Subgroup.map_subtype_le K) hKcent
    have := zn.mp hZ
    exact IsZGroup.of_injective (Subgroup.inclusion_injective hle)
   have hzbcv : Group.IsNilpotent ↥(K.map H.subtype) := by
    have e1 := Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
    have e2 := Subgroup.subgroupOfEquivOfLe hzja
    have : Group.IsNilpotent ↥(K.subgroupOf N) := by
     rw [hzjo]
     infer_instance
    refine Group.nilpotent_of_surjective (e1.toMonoidHom.comp e2.toMonoidHom) ?_
    rw [MonoidHom.coe_comp]
    exact e1.surjective.comp e2.surjective
   have hzbcw : IsCyclic ↥(K.map H.subtype) := inferInstance
   have hK_cyc : IsCyclic ↥K := by
    have e1 := Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
    exact isCyclic_of_surjective e1.symm e1.symm.surjective
   have hzbcx : IsCyclic ↥(Od.Is.Ch01.fitting (↥H ⧸ V)) := by
    have hinj : Function.Injective ((QuotientGroup.mk' V).comp K.subtype) := by
     rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
     intro x hx
     rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
     have hxm : (x : ↥H) ∈ V ⊓ K := ⟨hx, x.2⟩
     rw [hzir, Subgroup.mem_bot] at hxm
     rw [Subgroup.mem_bot]
     exact Subtype.ext hxm
    have hrange : ((QuotientGroup.mk' V).comp K.subtype).range
      = K.map (QuotientGroup.mk' V) := by
     rw [MonoidHom.range_comp, K.range_subtype]
    have e3 : ↥K ≃* ↥(Od.Is.Ch01.fitting (↥H ⧸ V)) :=
     (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr (hrange.trans hKmap))
    exact isCyclic_of_surjective e3 e3.surjective
   set φQ : ↥R →* MulAut (↥H ⧸ V) :=
    Od.Is.Ch03.IsAInvariant.quotientMulAutHom hV_inv with hφQ
   have hACH : Od.Is.Ch04.actionCommutator φ = ⊤ := by
    have hb := zy H R
    rw [h36] at hb
    rw [eq_top_iff]
    intro x _
    have hx : (x : G) ∈ (Od.Is.Ch04.actionCommutator φ).map H.subtype := by
     rw [hb]
     exact x.2
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [show y = x from Subtype.ext hyx] at hy
   have hACQ : Od.Is.Ch04.actionCommutator φQ = ⊤ := by
    have hmap_le : (Od.Is.Ch04.actionCommutator φ).map (QuotientGroup.mk' V)
      ≤ Od.Is.Ch04.actionCommutator φQ := by
     rw [Subgroup.map_le_iff_le_comap, Od.Is.Ch04.actionCommutator,
      Subgroup.closure_le]
     rintro _ ⟨g, r, rfl⟩
     rw [SetLike.mem_coe, Subgroup.mem_comap]
     have hgen : (QuotientGroup.mk' V) (g * (φ r) g⁻¹)
       = (QuotientGroup.mk' V g) * (φQ r) ((QuotientGroup.mk' V g)⁻¹) := by
      rw [map_mul, hφQ, ← map_inv,
       Od.Is.Ch03.IsAInvariant.zk]
     rw [hgen]
     exact Subgroup.subset_closure ⟨_, _, rfl⟩
    rw [eq_top_iff]
    calc
     (⊤ : Subgroup (↥H ⧸ V))
      = (⊤ : Subgroup ↥H).map (QuotientGroup.mk' V) :=
       (Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective V)).symm
     _ = (Od.Is.Ch04.actionCommutator φ).map (QuotientGroup.mk' V) := by
       rw [hACH]
     _ ≤ Od.Is.Ch04.actionCommutator φQ := hmap_le
   have hzbaa : Od.Is.Ch03.IsAInvariant φQ
     (Od.Is.Ch01.fitting (↥H ⧸ V)) :=
    Od.Is.Ch03.IsAInvariant.zm φQ
   have hAC_le := zbx
    (Od.Is.Ch01.fitting.normal (↥H ⧸ V)) hzbaa
   rw [hACQ, top_le_iff] at hAC_le
   have hzbab : Od.Is.Ch01.fitting (↥H ⧸ V) = ⊤ := by
    rw [eq_top_iff, ← hAC_le]
    exact Od.GroupTheory.zr
   apply hfalse_of_pndvd
   intro hdvd
   apply hp_ndvd
   have hcardtop : Nat.card ↥(⊤ : Subgroup (↥H ⧸ V)) = Nat.card (↥H ⧸ V) :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
   rw [hzbab, hcardtop]
   exact hdvd
  set KG : Subgroup G := K.map H.subtype with hKG
  set VG : Subgroup G := V.map H.subtype with hVG
  set KG : Subgroup G := K.map H.subtype with hKG
  set S₁ : Subgroup G := KG ⊔ R₀ with hS₁
  have hzit : KG ≤ S₁ := le_sup_left
  have hziq : R₀ ≤ S₁ := le_sup_right
  have hzjq : KG ≤ H := Subgroup.map_subtype_le K
  have hzro : S₁ ≤ Subgroup.normalizer (KG : Set G) := by
   refine sup_le Subgroup.le_normalizer ?_
   intro g hg
   rw [Subgroup.mem_normalizer_iff]
   intro x
   constructor
   ·
    rintro ⟨k, hk, rfl⟩
    refine ⟨φ ⟨g, hR₀R hg⟩ k, hK_inv.smul_mem _ hk, ?_⟩
    simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
   ·
    rintro hgx
    obtain ⟨k, hk, hkeq⟩ := hgx
    refine ⟨(φ ⟨g, hR₀R hg⟩)⁻¹ k, hK_inv.zcc _ hk, ?_⟩
    have hv2 : ((φ ⟨g, hR₀R hg⟩ ((φ ⟨g, hR₀R hg⟩)⁻¹ k) : ↥H) : G)
      = g * (((φ ⟨g, hR₀R hg⟩)⁻¹ k : ↥H) : G) * g⁻¹ := by
     simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
    rw [MulAut.apply_inv_self] at hv2
    have h3 := hv2.symm.trans hkeq
    exact mul_left_cancel (mul_right_cancel h3)
  have hzbcf : ((KG.subgroupOf S₁) : Subgroup ↥S₁).Normal :=
   Subgroup.normal_subgroupOf_of_le_normalizer hzro
  have hdisjKR : Disjoint KG R₀ :=
   (hcompl.disjoint.mono hzjq hR₀R)
  have hcompl₁ : Subgroup.IsComplement' (KG.subgroupOf S₁) (R₀.subgroupOf S₁) := by
   refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
   ·
    refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
    rw [Subgroup.mem_inf] at hx
    simp only [Subgroup.mem_subgroupOf] at hx
    have hmem : (x : G) ∈ KG ⊓ R₀ := ⟨hx.1, hx.2⟩
    rw [hdisjKR.eq_bot, Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]
    exact Subtype.ext (by simpa using hmem)
   ·
    have hsup : ((KG.subgroupOf S₁) : Subgroup ↥S₁) ⊔ (R₀.subgroupOf S₁) = ⊤ := by
     rw [← Subgroup.subgroupOf_sup hzit hziq, Subgroup.subgroupOf_self]
    have hmul := Subgroup.normal_mul ((KG.subgroupOf S₁) : Subgroup ↥S₁) (R₀.subgroupOf S₁)
    rw [hsup, Subgroup.coe_top] at hmul
    exact hmul.symm
  have hzjr : Nat.card ↥(R₀.subgroupOf S₁) = r :=
   (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hziq).toEquiv).trans hr_card
  have hznb : Nat.card ↥(KG.subgroupOf S₁) = Nat.card ↥K :=
   (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzit).toEquiv).trans
    (Subgroup.card_map_of_injective H.subtype_injective)
  have hr_ndvd_K : ¬ r ∣ Nat.card ↥K := by
   intro hdvd
   have h1 : r ∣ Nat.card ↥H :=
    hdvd.trans (Subgroup.card_subgroup_dvd_card K)
   have h2 : r ∣ Nat.card ↥R := hr_card ▸ Subgroup.card_dvd_of_le hR₀R
   have := Nat.Coprime.eq_one_of_dvd (hHall.coprime_dvd_left h1) h2
   exact hr_prime.one_lt.ne' this
  have hzjg : VG.Normal := by
   constructor
   intro n hn gg
   obtain ⟨v, hv, rfl⟩ := hn
   have hvH : gg * (v : G) * gg⁻¹ ∈ H := (inferInstance : H.Normal).conj_mem _ v.2 gg
   have hfix : V.map (MulAut.conjNormal gg).toMonoidHom = V :=
    Subgroup.characteristic_iff_map_eq.mp hVchar (MulAut.conjNormal gg)
   have hmem : MulAut.conjNormal gg v ∈ V := by
    rw [← hfix]
    exact Subgroup.mem_map_of_mem _ hv
   exact ⟨MulAut.conjNormal gg v, hmem, by
    rw [Subgroup.coe_subtype, MulAut.conjNormal_apply]⟩
  have h318 : S₁ ⊓ Subgroup.centralizer (VG : Set G) = ⊥ := by
   rw [eq_bot_iff]
   intro g hg
   obtain ⟨hgS₁, hgc⟩ := Subgroup.mem_inf.mp hg
   set C : Subgroup G := S₁ ⊓ Subgroup.centralizer (VG : Set G) with hC
   by_contra hgne
   rw [Subgroup.mem_bot] at hgne
   have hCK : C ⊓ KG = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨_, hxc⟩, hxK⟩
    obtain ⟨k, hk, rfl⟩ := hxK
    have hkcent : k ∈ Subgroup.centralizer ((V : Subgroup ↥H) : Set ↥H) := by
     rw [Subgroup.mem_centralizer_iff]
     intro w hw
     apply Subtype.ext
     rw [Subgroup.coe_mul, Subgroup.coe_mul]
     exact Subgroup.mem_centralizer_iff.mp hxc (w : G) ⟨w, hw, rfl⟩
    rw [hCHV] at hkcent
    have hkb : k ∈ V ⊓ K := ⟨hkcent, hk⟩
    rw [hzir, Subgroup.mem_bot] at hkb
    rw [Subgroup.mem_bot, hkb]
    simp
   have hzbac : ((C.subgroupOf S₁) : Subgroup ↥S₁).Normal := by
    constructor
    intro c hc s
    rw [Subgroup.mem_subgroupOf] at hc ⊢
    obtain ⟨hcS₁, hcc⟩ := Subgroup.mem_inf.mp hc
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ s.2 hcS₁)
     (Subgroup.inv_mem _ s.2), ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hy' : (s : G)⁻¹ * y * (s : G) ∈ VG := by
     have := hzjg.conj_mem y hy (s : G)⁻¹
     simpa using this
    have hcy := Subgroup.mem_centralizer_iff.mp hcc _ hy'
    calc
     y * ((s : G) * (c : G) * (s : G)⁻¹)
      = (s : G) * (((s : G)⁻¹ * y * (s : G)) * (c : G)) * (s : G)⁻¹ := by group
     _ = (s : G) * ((c : G) * ((s : G)⁻¹ * y * (s : G))) * (s : G)⁻¹ := by rw [hcy]
     _ = ((s : G) * (c : G) * (s : G)⁻¹) * y := by group
   have hquot_card : Nat.card (↥S₁ ⧸ ((KG.subgroupOf S₁) : Subgroup ↥S₁)) = r := by
    have h1 : Nat.card ↥S₁ = Nat.card (↥S₁ ⧸ ((KG.subgroupOf S₁) : Subgroup ↥S₁))
      * Nat.card ↥(KG.subgroupOf S₁) :=
     Subgroup.card_eq_card_quotient_mul_card_subgroup _
    have h2 : Nat.card ↥(KG.subgroupOf S₁) * Nat.card ↥(R₀.subgroupOf S₁)
      = Nat.card ↥S₁ := hcompl₁.card_mul_card
    rw [← h2, mul_comm (Nat.card ↥(KG.subgroupOf S₁))] at h1
    have h3 := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(KG.subgroupOf S₁))) h1
    rw [← h3]
    exact hzjr
   have hztr : Nat.card ↥(C.subgroupOf S₁) ∣ r := by
    rw [← hquot_card]
    refine Subgroup.card_dvd_of_injective
     ((QuotientGroup.mk' ((KG.subgroupOf S₁) : Subgroup ↥S₁)).comp
      (C.subgroupOf S₁).subtype) ?_
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
     QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx
    have hxC : ((x : ↥S₁) : G) ∈ C := Subgroup.mem_subgroupOf.mp x.2
    have hxb : ((x : ↥S₁) : G) ∈ C ⊓ KG := ⟨hxC, hx⟩
    rw [hCK, Subgroup.mem_bot] at hxb
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Subtype.ext hxb)
   rcases (Nat.dvd_prime hr_prime).mp hztr with h1card | hCr
   ·
    have hC'bot : (C.subgroupOf S₁ : Subgroup ↥S₁) = ⊥ :=
     Subgroup.eq_bot_of_card_eq _ h1card
    have hgC' : (⟨g, hgS₁⟩ : ↥S₁) ∈ C.subgroupOf S₁ :=
     Subgroup.mem_subgroupOf.mpr ⟨hgS₁, hgc⟩
    rw [hC'bot, Subgroup.mem_bot] at hgC'
    exact hgne (by simpa using congrArg Subtype.val hgC')
   ·
    exfalso
    have hCR₀ : (C.subgroupOf S₁ : Subgroup ↥S₁) = R₀.subgroupOf S₁ := by
     by_contra hne
     have hinf_bot : (C.subgroupOf S₁ : Subgroup ↥S₁) ⊓ (R₀.subgroupOf S₁) = ⊥ := by
      by_contra hinfne
      have hle1 : Nat.card ↥((C.subgroupOf S₁ : Subgroup ↥S₁) ⊓ (R₀.subgroupOf S₁)) ∣ r := by
       rw [← hCr]
       exact Subgroup.card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime hr_prime).mp hle1 with hi1 | hir
      ·
       exact hinfne (Subgroup.eq_bot_of_card_eq _ hi1)
      ·
       have he1 : (C.subgroupOf S₁ : Subgroup ↥S₁) ⊓ (R₀.subgroupOf S₁)
         = C.subgroupOf S₁ :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (le_of_eq (hCr.trans hir.symm))
       have he2 : (C.subgroupOf S₁ : Subgroup ↥S₁) ⊓ (R₀.subgroupOf S₁)
         = R₀.subgroupOf S₁ :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (le_of_eq (hzjr.trans hir.symm))
       exact hne (he1.symm.trans he2)
     have hrdvd_quot : r ∣ Nat.card (↥S₁ ⧸ (C.subgroupOf S₁ : Subgroup ↥S₁)) := by
      have hinj : Function.Injective
        ((QuotientGroup.mk' (C.subgroupOf S₁ : Subgroup ↥S₁)).comp
         (R₀.subgroupOf S₁).subtype) := by
       rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
       intro x hx
       rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
       have hxm : (x : ↥S₁) ∈ (C.subgroupOf S₁ : Subgroup ↥S₁) ⊓ (R₀.subgroupOf S₁) :=
        ⟨hx, x.2⟩
       rw [hinf_bot, Subgroup.mem_bot] at hxm
       rw [Subgroup.mem_bot]
       exact Subtype.ext hxm
      rw [← hzjr]
      exact Subgroup.card_dvd_of_injective _ hinj
     have hr2 : r * r ∣ Nat.card ↥S₁ := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
       (C.subgroupOf S₁ : Subgroup ↥S₁)]
      exact mul_dvd_mul hrdvd_quot (dvd_of_eq hCr.symm)
     have hzob : Nat.card ↥S₁ = Nat.card ↥K * r := by
      rw [← hcompl₁.card_mul_card, hznb, hzjr]
     rw [hzob] at hr2
     exact hr_ndvd_K ((Nat.mul_dvd_mul_iff_right hr_prime.pos).mp hr2)
    have hzbcg : ((R₀.subgroupOf S₁) : Subgroup ↥S₁).Normal := hCR₀ ▸ hzbac
    have hcomm_bot :
      (⁅(KG.subgroupOf S₁ : Subgroup ↥S₁), R₀.subgroupOf S₁⁆ : Subgroup ↥S₁) = ⊥ := by
     rw [eq_bot_iff, ← hcompl₁.disjoint.eq_bot]
     exact le_inf (Subgroup.commutator_le_left _ _) (Subgroup.commutator_le_right _ _)
    apply h317
    intro x hxK
    rw [Subgroup.mem_centralizer_iff]
    intro y hyR₀
    have hx' : (⟨x, hzit hxK⟩ : ↥S₁) ∈ KG.subgroupOf S₁ :=
     Subgroup.mem_subgroupOf.mpr hxK
    have hy' : (⟨y, hziq hyR₀⟩ : ↥S₁) ∈ R₀.subgroupOf S₁ :=
     Subgroup.mem_subgroupOf.mpr hyR₀
    have hcomm1 : ⁅(⟨x, hzit hxK⟩ : ↥S₁), (⟨y, hziq hyR₀⟩ : ↥S₁)⁆ = 1 := by
     have hm := Subgroup.commutator_mem_commutator hx' hy'
     rwa [hcomm_bot, Subgroup.mem_bot] at hm
    have hc2 := commutatorElement_eq_one_iff_commute.mp hcomm1
    have hval := congrArg Subtype.val hc2.eq
    simp only [Subgroup.coe_mul] at hval
    exact hval.symm
  have hzmc : H ≠ ⊥ := by
   intro hHbot
   apply hcounter
   rw [hasPLengthOne]
   intro hdvd
   have h1 : Nat.card (↥(⁅H, R⁆ : Subgroup G) ⧸
     Od.Is.Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥(⁅H, R⁆ : Subgroup G)) ∣
     Nat.card ↥(⁅H, R⁆ : Subgroup G) :=
    ⟨_, Subgroup.card_eq_card_quotient_mul_card_subgroup _⟩
   have h2 : Nat.card ↥(⁅H, R⁆ : Subgroup G) = 1 := by
    rw [h36, hHbot, Subgroup.card_bot]
   rw [h2, Nat.dvd_one] at h1
   rw [h1, Nat.dvd_one] at hdvd
   exact hp.ne_one hdvd
  have hzjc : V ≠ ⊥ := by
   have : Nontrivial ↥H := (Subgroup.nontrivial_iff_ne_bot H).mpr hzmc
   exact hVdef ▸ Od.Is.Ch01.zei ↥H
  have ha0 : a ≠ 0 := by
   intro h0
   exact hzjc (Subgroup.eq_bot_of_card_eq _ (by rw [hVa, h0, pow_zero]))
  have hpr : p ≠ r := by
   intro hpr_eq
   have h1 : p ∣ Nat.card ↥H :=
    (show p ∣ Nat.card ↥V by rw [hVa]; exact dvd_pow_self p ha0).trans
     (Subgroup.card_subgroup_dvd_card V)
   have h2 : p ∣ Nat.card ↥R := by
    rw [hpr_eq, ← hr_card]
    exact Subgroup.card_dvd_of_le hR₀R
   exact hp.ne_one (Nat.Coprime.eq_one_of_dvd (hHall.coprime_dvd_left h1) h2)
  have hzob : Nat.card ↥S₁ = Nat.card ↥K * r := by
   rw [← hcompl₁.card_mul_card, hznb, hzjr]
  have hp_ndvd_S₁ : ¬ p ∣ Nat.card ↥S₁ := by
   rw [hzob]
   intro hdvd
   rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
   ·
    exact hzjj h
   ·
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp h)
  have hzip : Od.GroupTheory.IsElementaryAbelian p ↥VG := by
   have e := Subgroup.equivMapOfInjective V H.subtype H.subtype_injective
   refine ⟨fun x y => ?_, fun x => ?_⟩
   ·
    have h1 := congrArg e (hVelem.1 (e.symm x) (e.symm y))
    rwa [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at h1
   ·
    have h1 := congrArg e (hVelem.2 (e.symm x))
    rwa [map_pow, map_one, e.apply_symm_apply] at h1
  have h319a : VG ⊓ Subgroup.centralizer (R₀ : Set G) ≠ ⊥ := by
   intro hCVbot
   have hzbcy : IsMulCommutative ↥VG := ⟨⟨fun a b => hzip.1 a b⟩⟩
   have hpsmul : ∀ x : Additive ↥VG, (p : ℕ) • x = 0 := by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hzip.2 x.toMul
   have hVGmod : Module (ZMod p) (Additive ↥VG) := AddCommGroup.zmodModule hpsmul
   have : Module.Finite (ZMod p) (Additive ↥VG) := Module.Finite.of_finite
   set ρ : Representation (ZMod p) ↥S₁ (Additive ↥VG) :=
    (Od.BG.Ch1_Preliminary.mulAutToEnd ↥VG p).comp
     ((MulAut.conjNormal (G := G) (H := VG)).comp S₁.subtype) with hρdef
   have hρ_apply : ∀ (g : ↥S₁) (x : Additive ↥VG),
     ρ g x = Additive.ofMul (MulAut.conjNormal (H := VG) (g : G) (Additive.toMul x)) := by
    intro g x
    rfl
   have hodd_S₁ : Odd (Nat.card ↥S₁) := by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card S₁
    rw [hm, Nat.odd_mul] at hodd
    exact hodd.1
   have hchar : (Nat.card ↥S₁ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp_ndvd_S₁
   have hzbad : Nat.Coprime (Nat.card ↥(KG.subgroupOf S₁))
     (Nat.card ↥(R₀.subgroupOf S₁)) := by
    rw [hznb, hzjr]
    exact (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd_K).symm
   have hCV : ∀ v : Additive ↥VG,
     (∀ rr : ↥(R₀.subgroupOf S₁), ρ ((rr : ↥S₁)) v = v) → v = 0 := by
    intro v hv
    have hmem : ((Additive.toMul v : ↥VG) : G)
      ∈ VG ⊓ Subgroup.centralizer (R₀ : Set G) := by
     refine Subgroup.mem_inf.mpr
      ⟨(Additive.toMul v).2, Subgroup.mem_centralizer_iff.mpr fun gr hgr => ?_⟩
     have h1 := hv ⟨⟨gr, hziq hgr⟩, Subgroup.mem_subgroupOf.mpr hgr⟩
     rw [hρ_apply] at h1
     have h2 := congrArg Additive.toMul h1
     rw [toMul_ofMul] at h2
     have h3 := congrArg Subtype.val h2
     rw [MulAut.conjNormal_apply] at h3
     exact mul_inv_eq_iff_eq_mul.mp h3
    rw [hCVbot, Subgroup.mem_bot] at hmem
    have hw : (Additive.toMul v : ↥VG) = 1 := Subtype.ext hmem
    rw [← ofMul_toMul v, hw, ofMul_one]
   have hthm34 := S03d.thm34 ρ (KG.subgroupOf S₁) (R₀.subgroupOf S₁)
    hcompl₁ hzbad ⟨r, hr_prime, hzjr⟩ hodd_S₁ hchar hCV
   have hcomm_bot : (⁅R₀, KG⁆ : Subgroup G) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hsub : (⁅R₀, KG⁆ : Subgroup G) ≤ S₁ := by
     rw [Subgroup.commutator_le]
     intro g₁ hg₁ g₂ hg₂
     have h1 : g₁ ∈ S₁ := hziq hg₁
     have h2 : g₂ ∈ S₁ := hzit hg₂
     rw [commutatorElement_def]
     exact S₁.mul_mem (S₁.mul_mem (S₁.mul_mem h1 h2) (S₁.inv_mem h1)) (S₁.inv_mem h2)
    have hxS₁ : x ∈ S₁ := hsub hx
    have hmapeq : (⁅(R₀.subgroupOf S₁ : Subgroup ↥S₁), KG.subgroupOf S₁⁆
      : Subgroup ↥S₁).map S₁.subtype = ⁅R₀, KG⁆ := by
     rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
      Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hziq,
      inf_eq_left.mpr hzit]
    have hx' : (⟨x, hxS₁⟩ : ↥S₁)
      ∈ (⁅(R₀.subgroupOf S₁ : Subgroup ↥S₁), KG.subgroupOf S₁⁆ : Subgroup ↥S₁) := by
     have hmem : x ∈ (⁅(R₀.subgroupOf S₁ : Subgroup ↥S₁), KG.subgroupOf S₁⁆
       : Subgroup ↥S₁).map S₁.subtype := hmapeq.symm ▸ hx
     obtain ⟨z, hz, hzx⟩ := hmem
     rwa [show z = ⟨x, hxS₁⟩ from Subtype.ext hzx] at hz
    have hρ1 : ρ ⟨x, hxS₁⟩ = 1 := hthm34 _ hx'
    have hxc : x ∈ Subgroup.centralizer (VG : Set G) := by
     rw [Subgroup.mem_centralizer_iff]
     intro y hy
     have hx1 := DFunLike.congr_fun hρ1 (Additive.ofMul (⟨y, hy⟩ : ↥VG))
     rw [hρ_apply, Module.End.one_apply] at hx1
     have hcoe := congrArg Subtype.val (Additive.ofMul.injective hx1)
     rw [MulAut.conjNormal_apply] at hcoe
     exact (mul_inv_eq_iff_eq_mul.mp hcoe).symm
    have hfin : x ∈ S₁ ⊓ Subgroup.centralizer (VG : Set G) := ⟨hxS₁, hxc⟩
    rwa [h318] at hfin
   apply h317
   rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_comm]
   exact hcomm_bot
  have hA_exp : ∀ x ∈ VG ⊓ Subgroup.centralizer (R₀ : Set G), x ^ p = (1 : G) := by
   intro x hx
   obtain ⟨hxV, _⟩ := Subgroup.mem_inf.mp hx
   obtain ⟨w, hw, rfl⟩ := hxV
   have h1 : w ^ p = (1 : ↥H) := by
    have h2 := congrArg Subtype.val (hVelem.2 ⟨w, hw⟩)
    rwa [Subgroup.coe_pow, Subgroup.coe_one] at h2
   have h4 := congrArg Subtype.val h1
   rwa [Subgroup.coe_pow, Subgroup.coe_one] at h4
  have h319 : Nat.card ↥(VG ⊓ Subgroup.centralizer (R₀ : Set G)) = p :=
   zdr hZ
    (inf_le_inf_right _ (Subgroup.map_subtype_le V)) hp hA_exp h319a
  have hzbae : (P.map H.subtype : Subgroup G) ⊓ VG = ⊥ := by
   have h1 : P ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h2 : x ∈ V ⊓ N := ⟨hx.2, hzjz hx.1⟩
    rwa [hzka] at h2
   rw [← Subgroup.map_inf _ _ H.subtype H.subtype_injective, h1, Subgroup.map_bot]
  have h320 : (P.map H.subtype : Subgroup G) ⊓ Subgroup.centralizer (R₀ : Set G) = ⊥ := by
   by_contra hne
   set W : Subgroup G := (P.map H.subtype) ⊓ Subgroup.centralizer (R₀ : Set G) with hW
   have hWp : IsPGroup p ↥W :=
    (hPp.map H.subtype).to_le inf_le_left
   have hpdvdW : p ∣ Nat.card ↥W := by
    obtain ⟨m, hm⟩ := hWp.exists_card_eq
    rw [hm]
    refine dvd_pow_self p ?_
    intro h0
    exact hne (Subgroup.eq_bot_of_card_eq _ (by rw [hm, h0, pow_zero]))
   obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' p hpdvdW
   have hy_ordG : orderOf ((y : G)) = p := by
    rw [← hy_ord]
    exact orderOf_injective W.subtype W.subtype_injective y
   have hyP : (y : G) ∈ P.map H.subtype := y.2.1
   have hyC : (y : G) ∈ Subgroup.centralizer (R₀ : Set G) := y.2.2
   have hCnorm : ∀ z ∈ Subgroup.centralizer (R₀ : Set G),
     ∀ c ∈ Subgroup.centralizer (R₀ : Set G),
     z * c * z⁻¹ ∈ Subgroup.centralizer (R₀ : Set G) := by
    intro z hz c hc
    rw [Subgroup.mem_centralizer_iff] at hz hc ⊢
    intro g hg
    have h1 := hz g hg
    have h2 := hc g hg
    have h3 : g * z⁻¹ = z⁻¹ * g := (Commute.inv_right (h1 : Commute g z) : Commute g z⁻¹)
    calc
     g * (z * c * z⁻¹)
      = (g * z) * c * z⁻¹ := by group
     _ = (z * g) * c * z⁻¹ := by rw [h1]
     _ = z * (g * c) * z⁻¹ := by group
     _ = z * (c * g) * z⁻¹ := by rw [h2]
     _ = z * c * (g * z⁻¹) := by group
     _ = z * c * (z⁻¹ * g) := by rw [h3]
     _ = (z * c * z⁻¹) * g := by group
   obtain ⟨A, hA⟩ : ∃ A : Subgroup G, A = VG ⊓ Subgroup.centralizer (R₀ : Set G) := ⟨_, rfl⟩
   have hy_normA : (y : G) ∈ Subgroup.normalizer (A : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [hA]
    constructor
    ·
     intro hx1
     obtain ⟨hxV, hxc⟩ := Subgroup.mem_inf.mp hx1
     exact Subgroup.mem_inf.mpr ⟨hzjg.conj_mem x hxV (y : G), hCnorm _ hyC x hxc⟩
    ·
     intro hx1
     obtain ⟨hxV, hxc⟩ := Subgroup.mem_inf.mp hx1
     have h1 : (y : G)⁻¹ * ((y : G) * x * (y : G)⁻¹) * ((y : G)⁻¹)⁻¹ = x := by group
     refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
     ·
      have h2 := hzjg.conj_mem _ hxV (y : G)⁻¹
      rwa [h1] at h2
     ·
      have h2 := hCnorm _ (Subgroup.inv_mem _ hyC) _ hxc
      rwa [h1] at h2
   set Y : Subgroup G := Subgroup.zpowers (y : G) with hY
   set T : Subgroup G := A ⊔ Y with hT
   have hAT : A ≤ T := le_sup_left
   have hYT : Y ≤ T := le_sup_right
   have hyT : (y : G) ∈ T := hYT (Subgroup.mem_zpowers _)
   have hzbaf : T ≤ Subgroup.normalizer (A : Set G) :=
    sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr hy_normA)
   have hzbch : ((A.subgroupOf T) : Subgroup ↥T).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hzbaf
   have hzpy : Nat.card ↥(A.subgroupOf T) = p :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAT).toEquiv).trans (by rw [hA]; exact h319)
   have hTset : (T : Set G) = (A : Set G) * (Y : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left A Y
     (Subgroup.zpowers_le.mpr hy_normA)
   have hquot_gen : ∀ q : (↥T ⧸ (A.subgroupOf T : Subgroup ↥T)),
     q ∈ Subgroup.zpowers ((QuotientGroup.mk' (A.subgroupOf T)) ⟨(y : G), hyT⟩) := by
    intro q
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective _ q
    have htm : (t : G) ∈ (A : Set G) * (Y : Set G) := by
     rw [← hTset]
     exact t.2
    obtain ⟨av, hav, yv, hyv, heq⟩ := htm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hyv
    have ht_eq : t = (⟨av, hAT hav⟩ : ↥T) * (⟨(y : G), hyT⟩ : ↥T) ^ k := by
     apply Subtype.ext
     rw [Subgroup.coe_mul, Subgroup.coe_zpow]
     rw [← heq, hk]
    rw [ht_eq, map_mul, map_zpow]
    have hav1 : (QuotientGroup.mk' (A.subgroupOf T : Subgroup ↥T)) ⟨av, hAT hav⟩ = 1 := by
     rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
     exact Subgroup.mem_subgroupOf.mpr hav
    rw [hav1, one_mul]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
   have hquot_card : Nat.card (↥T ⧸ (A.subgroupOf T : Subgroup ↥T)) ∣ p := by
    have htop : Subgroup.zpowers ((QuotientGroup.mk' (A.subgroupOf T : Subgroup ↥T))
      ⟨(y : G), hyT⟩) = ⊤ := by
     rw [eq_top_iff]
     exact fun q _ => hquot_gen q
    have h1 : Nat.card (↥T ⧸ (A.subgroupOf T : Subgroup ↥T))
      = orderOf ((QuotientGroup.mk' (A.subgroupOf T : Subgroup ↥T)) ⟨(y : G), hyT⟩) := by
     rw [← Nat.card_zpowers, htop]
     exact Nat.card_congr Subgroup.topEquiv.symm.toEquiv
    rw [h1, ← hy_ordG]
    have h2 : orderOf (⟨(y : G), hyT⟩ : ↥T) = orderOf (y : G) :=
     (orderOf_injective T.subtype T.subtype_injective ⟨(y : G), hyT⟩).symm
    rw [← h2]
    exact orderOf_map_dvd _ _
   have hTp : IsPGroup p ↥T := by
    have h1 : Nat.card ↥T ∣ p * p := by
     rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
      (A.subgroupOf T : Subgroup ↥T), hzpy]
     exact mul_dvd_mul hquot_card dvd_rfl
    have h1' : Nat.card ↥T ∣ p ^ 2 := by rwa [← pow_two] at h1
    rcases (Nat.dvd_prime_pow hp).mp h1' with ⟨k, _, hcard⟩
    exact IsPGroup.of_card hcard
   have hzbag : T ≤ H ⊓ Subgroup.centralizer (R₀ : Set G) := by
    refine sup_le ?_ ?_
    ·
     rw [hA]
     exact le_inf (inf_le_left.trans (Subgroup.map_subtype_le V)) inf_le_right
    rw [Subgroup.zpowers_le]
    exact ⟨Subgroup.map_subtype_le P hyP, hyC⟩
   have hTZ : _root_.IsZGroup ↥T := by
    have := zn.mp hZ
    exact IsZGroup.of_injective (Subgroup.inclusion_injective hzbag)
   have hTcyc : IsCyclic ↥T := by
    have h1 : IsPGroup p ↥(⊤ : Subgroup ↥T) :=
     hTp.of_injective (⊤ : Subgroup ↥T).subtype (⊤ : Subgroup ↥T).subtype_injective
    have := IsPGroup.isCyclic_of_isZGroup h1
    exact isCyclic_of_surjective _ (Subgroup.topEquiv (G := ↥T)).surjective
   classical
   have := Fintype.ofFinite ↥T
   have hle : (Finset.univ.filter (fun a : ↥T => a ^ p = 1)).card ≤ p := by
    convert IsCyclic.card_pow_eq_one_le (α := ↥T) (n := p) hp.pos using 2
   have hsubset : Set.toFinset ((A.subgroupOf T : Subgroup ↥T) : Set ↥T)
     ⊆ Finset.univ.filter (fun a : ↥T => a ^ p = 1) := by
    intro t ht
    rw [Set.mem_toFinset] at ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    exact hA_exp _ (hA ▸ Subgroup.mem_subgroupOf.mp ht)
   have hcard_eq : (Set.toFinset ((A.subgroupOf T : Subgroup ↥T) : Set ↥T)).card = p := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact hzpy
   have hy_filter : (⟨(y : G), hyT⟩ : ↥T)
     ∈ Finset.univ.filter (fun a : ↥T => a ^ p = 1) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← hy_ordG]
    exact pow_orderOf_eq_one _
   have hyA : (y : G) ∈ A := by
    by_contra hnot
    have hnotfin : (⟨(y : G), hyT⟩ : ↥T)
      ∉ Set.toFinset ((A.subgroupOf T : Subgroup ↥T) : Set ↥T) := by
     rw [Set.mem_toFinset]
     intro hmem
     exact hnot (Subgroup.mem_subgroupOf.mp hmem)
    have hsub2 : insert (⟨(y : G), hyT⟩ : ↥T)
      (Set.toFinset ((A.subgroupOf T : Subgroup ↥T) : Set ↥T))
      ⊆ Finset.univ.filter (fun a : ↥T => a ^ p = 1) :=
     Finset.insert_subset hy_filter hsubset
    have hcard2 := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem hnotfin, hcard_eq] at hcard2
    omega
   have hybot : (y : G) ∈ (P.map H.subtype : Subgroup G) ⊓ VG := ⟨hyP, (hA ▸ hyA).1⟩
   rw [hzbae, Subgroup.mem_bot] at hybot
   rw [hybot, orderOf_one] at hy_ordG
   exact hp.one_lt.ne hy_ordG
  have hzkb : Od.Is.Ch03.IsAInvariant
    (φ.comp (Subgroup.inclusion hR₀R)) P :=
   fun a => hP_inv (Subgroup.inclusion hR₀R a)
  have h321 : Od.Is.Ch04.actionCommutator hzkb.restrict = ⊤ := by
   have hCopP : Nat.Coprime (Nat.card ↥R₀) (Nat.card ↥P) :=
    (hHall.symm.coprime_dvd_left (Subgroup.card_dvd_of_le hR₀R)).coprime_dvd_right
     (Subgroup.card_subgroup_dvd_card P)
   have hsup := Od.Is.Ch04.zo
    (φ := hzkb.restrict) hCopP (Or.inr inferInstance)
   have hfix_bot : Subgroup.fixedPointsOfMulAut hzkb.restrict = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.zq] at hx
    have hmem : ((x : ↥H) : G) ∈ (P.map H.subtype : Subgroup G)
      ⊓ Subgroup.centralizer (R₀ : Set G) := by
     refine ⟨⟨(x : ↥H), x.2, rfl⟩, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
     have h1 := hx ⟨g, hg⟩
     have h2 := congrArg Subtype.val h1
     rw [Od.Is.Ch03.IsAInvariant.zt] at h2
     have h3 := congrArg Subtype.val h2
     simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulAut.conjNormal_apply, Subgroup.coe_inclusion] at h3
     exact mul_inv_eq_iff_eq_mul.mp h3
    rw [h320, Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]
    exact Subtype.ext (Subtype.ext (by simpa using hmem))
   rw [hfix_bot, bot_sup_eq] at hsup
   exact hsup
  have h321G : (⁅(P.map H.subtype : Subgroup G), R₀⁆ : Subgroup G) = P.map H.subtype := by
   apply le_antisymm
   ·
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨ph, hph, rfl⟩ := hg₁
    have h2 : g₂ * (ph : G)⁻¹ * g₂⁻¹ ∈ (P.map H.subtype : Subgroup G) := by
     refine ⟨_, hP_inv.smul_mem ⟨g₂, hR₀R hg₂⟩ (P.inv_mem hph), ?_⟩
     simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply,
      Subgroup.coe_inv]
    have heq : ⁅(ph : G), g₂⁆ = (ph : G) * (g₂ * (ph : G)⁻¹ * g₂⁻¹) := by
     rw [commutatorElement_def]
     group
    change ⁅(ph : G), g₂⁆ ∈ (P.map H.subtype : Subgroup G)
    rw [heq]
    exact Subgroup.mul_mem _ ⟨ph, hph, rfl⟩ h2
   ·
    rintro _ ⟨pp, hpp, rfl⟩
    have hmem : (⟨pp, hpp⟩ : ↥P) ∈ Od.Is.Ch04.actionCommutator hzkb.restrict := by
     rw [h321]
     trivial
    have key : ∀ x ∈ Od.Is.Ch04.actionCommutator hzkb.restrict,
      ((x : ↥H) : G) ∈ (⁅(P.map H.subtype : Subgroup G), R₀⁆ : Subgroup G) := by
     intro x hx
     rw [Od.Is.Ch04.actionCommutator] at hx
     induction hx using Subgroup.closure_induction with
     | mem y hy =>
      obtain ⟨g, a, rfl⟩ := hy
      have h1 := congrArg Subtype.val
       (Od.Is.Ch03.IsAInvariant.zt hzkb a g⁻¹)
      simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype,
       MulAut.conjNormal_apply, Subgroup.coe_inclusion] at h1
      have hval : (((g * (hzkb.restrict a) g⁻¹ : ↥P) : ↥H) : G)
        = ⁅((g : ↥H) : G), (a : G)⁆ := by
       rw [Subgroup.coe_mul, Subgroup.coe_mul, h1, commutatorElement_def]
       simp only [Subgroup.coe_inv]
       group
      rw [hval]
      exact Subgroup.commutator_mem_commutator ⟨(g : ↥H), g.2, rfl⟩ a.2
     | one => simp
     | mul y z hy hz ihy ihz =>
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact Subgroup.mul_mem _ ihy ihz
     | inv y hy ihy =>
      rw [Subgroup.coe_inv, Subgroup.coe_inv]
      exact Subgroup.inv_mem _ ihy
    exact key _ hmem
  exact ⟨h317, hr_ndvd_K, hzjg, h318, hzjc, hpr, hzip, h319, h321G⟩
end Od.BG.Ch1.S03f
end
section
namespace Od.BG.Ch1.S03f
open scoped commutatorElement Pointwise IsMulCommutative
open Od.GroupTheory Od.Is.Ch04 Od.BG.Ch1.OperatorQuotientAction
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem zhu
  {G : Type} [Group G] [Finite G] [Group.IsSolvable G] {p : ℕ} (hp : p.Prime)
  {H R : Subgroup G} [H.Normal]
  (hcompl : Subgroup.IsComplement' H R)
  (hHall : Nat.Coprime (Nat.card ↥H) (Nat.card ↥R))
  (hcounter : ¬ hasPLengthOne p ↥(⁅H, R⁆ : Subgroup G))
  (h36 : (⁅H, R⁆ : Subgroup G) = H)
  (h38 : Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) ↥H = ⊥)
  (hfit : Od.Is.Ch01.fitting ↥H = Od.Is.Ch01.opCore p ↥H)
  (hVp : IsPGroup p ↥(Od.Is.Ch01.fitting ↥H))
  (hVelem : IsElementaryAbelian p ↥(Od.Is.Ch01.fitting ↥H))
  (hCHV : Subgroup.centralizer
    ((Od.Is.Ch01.fitting ↥H : Subgroup ↥H) : Set ↥H)
   = Od.Is.Ch01.fitting ↥H)
  (h311 : ∀ (A' B' : Subgroup G) [A'.Normal] [B'.Normal], A' ≤ H → B' ≤ H →
   A' ⊓ B' = ⊥ → A' = ⊥ ∨ B' = ⊥) :
  ∃ K P : Subgroup ↥H,
   Od.Is.Ch03.IsAInvariant
    ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) K ∧
   Od.Is.Ch03.IsAInvariant
    ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype) P ∧
   Od.Is.Ch03.IsAInvariant
    ((MulAut.conjNormal (G := G) (H := H)).comp R.subtype)
    (Od.Is.Ch01.fitting ↥H) ∧
   ¬ p ∣ Nat.card ↥K ∧
   Od.Is.Ch01.fitting ↥H ⊓ K = ⊥ ∧
   P ≤ Subgroup.normalizer (K : Set ↥H) ∧
   IsPGroup p ↥P ∧
   ¬ p ∣ Nat.card ↥(Od.Is.Ch01.fitting
    (↥H ⧸ (Od.Is.Ch01.fitting ↥H : Subgroup ↥H))) ∧
   (¬ p ∣ Nat.card (↥H ⧸ (Od.Is.Ch01.fitting ↥H : Subgroup ↥H)) → False) ∧
   K.map (QuotientGroup.mk' (Od.Is.Ch01.fitting ↥H))
    = Od.Is.Ch01.fitting (↥H ⧸ (Od.Is.Ch01.fitting ↥H : Subgroup ↥H)) ∧
   (⁅K, P⁆ : Subgroup ↥H) ≠ ⊥ ∧
   Od.Is.Ch01.fitting ↥H ⊓ Subgroup.centralizer (K : Set ↥H) = ⊥ ∧
   Od.Is.Ch01.fitting ↥H ⊓ Subgroup.normalizer (K : Set ↥H) = ⊥ ∧
   K.subgroupOf (Subgroup.normalizer (K : Set ↥H))
    = Od.Is.Ch01.fitting ↥(Subgroup.normalizer (K : Set ↥H)) ∧
   Subgroup.centralizer (K : Set ↥H) ≤ K := by
  have : Fact p.Prime := ⟨hp⟩
  set V : Subgroup ↥H := Od.Is.Ch01.fitting ↥H with hVdef
  have hVnorm : V.Normal := by rw [hVdef]; infer_instance
  have hVoPi : V = Od.Is.Ch03.oPiCore ({p} : Set ℕ) ↥H := by
   rw [hfit, ← Od.Is.Ch04.zdz]
  have hzvl : ∀ (N : Subgroup ↥H) [N.Normal],
    N = Od.Is.Ch03.oPiCore ({p} : Set ℕ) ↥H →
    Od.Is.Ch03.Subgroup.IsPiGroup ({p}ᶜ : Set ℕ)
     (Od.Is.Ch01.fitting (↥H ⧸ N)) := by
   intro N _ hN
   subst hN
   set Q : Type := ↥H ⧸ Od.Is.Ch03.oPiCore ({p} : Set ℕ) ↥H with hQ
   intro q hqF hqπ
   have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hqF).1
   have : Fact q.Prime := ⟨hq_prime⟩
   have hq_dvd : q ∣ Nat.card ↥(Od.Is.Ch01.fitting Q) :=
    (Nat.mem_primeFactors.mp hqF).2.1
   obtain ⟨P⟩ : Nonempty (Sylow q ↥(Od.Is.Ch01.fitting Q)) := inferInstance
   set Pbar : Subgroup Q :=
    (P : Subgroup ↥(Od.Is.Ch01.fitting Q)).map
     (Od.Is.Ch01.fitting Q).subtype with hPbar
   have hzxw : IsPGroup q ↥Pbar := P.2.map _
   have hPnorm : (P : Subgroup ↥(Od.Is.Ch01.fitting Q)).Normal :=
    Od.Is.Ch01.Sylow.zdn P
   have : (P : Subgroup ↥(Od.Is.Ch01.fitting Q)).Characteristic :=
    Sylow.characteristic_of_normal P hPnorm
   have : Pbar.Normal := hPbar ▸ inferInstance
   have hzrd : Pbar ≤ Od.Is.Ch01.opCore q Q :=
    Od.Is.Ch01.zda hzxw
   have hzxx : Pbar ≠ ⊥ := by
    have hcard_gt : 1 < Nat.card ↥Pbar := by
     rw [hPbar,
      Subgroup.card_map_of_injective (Od.Is.Ch01.fitting Q).subtype_injective,
      P.card_eq_multiplicity]
     exact Nat.one_lt_pow
      (hq_prime.factorization_pos_of_dvd Nat.card_pos.ne' hq_dvd).ne' hq_prime.one_lt
    intro hbot; rw [hbot, Subgroup.card_bot] at hcard_gt; exact lt_irrefl 1 hcard_gt
   have hop_pi : Od.Is.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ)
     (Od.Is.Ch01.opCore q Q) := by
    intro r hr
    obtain ⟨n, hn⟩ := (Od.Is.Ch01.zs q Q).exists_card_eq
    rw [hn] at hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hrp hq_prime).mp
     (hrp.dvd_of_dvd_pow (Nat.mem_primeFactors.mp hr).2.1)
    rw [Set.mem_singleton_iff, hrq]
    exact Set.mem_singleton_iff.mp hqπ
   have hoPi_bot : Od.Is.Ch03.oPiCore ({p} : Set ℕ) Q = ⊥ :=
    Od.Is.Ch03.zgi ({p} : Set ℕ)
   exact hzxx (le_bot_iff.mp ((hzrd.trans
    (Od.Is.Ch03.Subgroup.IsPiGroup.le_oPiCore hop_pi)).trans_eq hoPi_bot))
  have hp_ndvd : ¬ p ∣ Nat.card ↥(Od.Is.Ch01.fitting (↥H ⧸ V)) := by
   intro hdvd
   have := hzvl V hVoPi p
    (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩)
   simp at this
  have hVchar : V.Characteristic := by rw [hVdef]; infer_instance
  set U : Subgroup ↥H :=
   (Od.Is.Ch01.fitting (↥H ⧸ V)).comap (QuotientGroup.mk' V) with hUdef
  have hUchar : U.Characteristic := Subgroup.Characteristic.comap_quotient_mk inferInstance
  have hVU : V ≤ U := by
   rw [hUdef]
   intro v hv
   rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff v).mpr hv]
   exact one_mem _
  set φ : ↥R →* MulAut ↥H := (MulAut.conjNormal (G := G) (H := H)).comp R.subtype with hφ
  have hU_inv : Od.Is.Ch03.IsAInvariant φ U :=
   Od.Is.Ch03.IsAInvariant.zm φ
  set φU : ↥R →* MulAut ↥U := hU_inv.restrict with hφU
  have hCopU : Nat.Coprime (Nat.card ↥R) (Nat.card ↥U) :=
   hHall.symm.coprime_dvd_right (Subgroup.card_subgroup_dvd_card U)
  obtain ⟨K', hzlp, hzoa⟩ :=
   Od.BG.Ch1.S01.zhl (G := ↥U) (φ := φU) hCopU ({p}ᶜ : Set ℕ)
  set K : Subgroup ↥H := K'.map U.subtype with hKdef
  have hzbcz : K ≤ U := Subgroup.map_subtype_le K'
  have hK_inv : Od.Is.Ch03.IsAInvariant φ K :=
   ze hU_inv hzoa
  have hKcard : Nat.card ↥K = Nat.card ↥K' :=
   Subgroup.card_map_of_injective U.subtype_injective
  have hK'p' : ¬ p ∣ Nat.card ↥K' := by
   intro hdvd
   have := hzlp.1 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩)
   simp at this
  obtain ⟨a, hVa⟩ := hVp.exists_card_eq
  have hψker : ((QuotientGroup.mk' V).comp U.subtype).ker = V.subgroupOf U := by
   ext x
   simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hψrange : ((QuotientGroup.mk' V).comp U.subtype).range
    = Od.Is.Ch01.fitting (↥H ⧸ V) := by
   rw [MonoidHom.range_comp, U.range_subtype, hUdef]
   exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective V) _
  have hUcard : Nat.card ↥U
    = Nat.card ↥(Od.Is.Ch01.fitting (↥H ⧸ V)) * Nat.card ↥V := by
   rw [Subgroup.card_eq_card_quotient_mul_card_subgroup
    (((QuotientGroup.mk' V).comp U.subtype).ker)]
   congr 1
   ·
    exact Nat.card_congr ((QuotientGroup.quotientKerEquivRange _).trans
     (MulEquiv.subgroupCongr hψrange)).toEquiv
   ·
    rw [hψker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVU).toEquiv
  have hzts : Nat.Coprime (Nat.card ↥(Od.Is.Ch01.fitting (↥H ⧸ V))) K'.index := by
   rw [Nat.coprime_iff_gcd_eq_one]
   by_contra hne
   obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
   rw [Nat.dvd_gcd_iff] at hq_dvd
   have hqp : q = p := by
    have := hzlp.2 q (Nat.mem_primeFactors.mpr
     ⟨hq_prime, hq_dvd.2, Subgroup.index_ne_zero_of_finite⟩)
    simpa using this
   exact hp_ndvd (hqp ▸ hq_dvd.1)
  have hK'm : Nat.card ↥K' = Nat.card ↥(Od.Is.Ch01.fitting (↥H ⧸ V)) := by
   have hKidx : Nat.card ↥K' * K'.index = Nat.card ↥U := Subgroup.card_mul_index K'
   refine Nat.dvd_antisymm ?_ ?_
   ·
    have h1 : Nat.card ↥K' ∣ Nat.card ↥(Od.Is.Ch01.fitting (↥H ⧸ V)) * Nat.card ↥V :=
     hUcard ▸ Subgroup.card_subgroup_dvd_card K'
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
    rw [hVa]
    exact Nat.Coprime.pow_right a (hp.coprime_iff_not_dvd.mpr hK'p').symm
   ·
    have h2 : Nat.card ↥(Od.Is.Ch01.fitting (↥H ⧸ V))
      ∣ Nat.card ↥K' * K'.index := by
     rw [hKidx, hUcard]; exact dvd_mul_right _ _
    exact Nat.Coprime.dvd_of_dvd_mul_right hzts h2
  have hzpz : Nat.card ↥(V.subgroupOf U) = Nat.card ↥V :=
   Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVU).toEquiv
  have hcomplVK : Subgroup.IsComplement' (V.subgroupOf U) K' := by
   refine Subgroup.isComplement'_of_coprime ?_ ?_
   ·
    rw [hzpz, hK'm, hUcard]; exact mul_comm _ _
   ·
    rw [hzpz, hVa]
    exact Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hK'p')
  have hzrs : V ⊔ K = U := by
   have h1 := congrArg (Subgroup.map U.subtype) hcomplVK.sup_eq_top
   rwa [Subgroup.map_sup, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hVU, ← hKdef,
    ← MonoidHom.range_eq_map, U.range_subtype] at h1
  have hzir : V ⊓ K = ⊥ :=
   (Subgroup.disjoint_of_coprime_natCard (by
    rw [hVa, hKcard]
    exact Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hK'p'))).eq_bot
  set N : Subgroup ↥H := Subgroup.normalizer (K : Set ↥H) with hNdef
  have hzja : K ≤ N := Subgroup.le_normalizer
  have hN_inv : Od.Is.Ch03.IsAInvariant φ N := hK_inv.normalizer
  have hCopN : Nat.Coprime (Nat.card ↥R) (Nat.card ↥N) :=
   hHall.symm.coprime_dvd_right (Subgroup.card_subgroup_dvd_card N)
  obtain ⟨P', hziu⟩ := Od.Is.Ch04.zhg
   (G := ↥N) (φ := hN_inv.restrict) hCopN (Or.inr inferInstance) p
  set P : Subgroup ↥H := (P' : Subgroup ↥N).map N.subtype with hPdef
  have hzjz : P ≤ N := Subgroup.map_subtype_le _
  have hP_inv : Od.Is.Ch03.IsAInvariant φ P :=
   ze hN_inv hziu
  have hPp : IsPGroup p ↥P := P'.2.map _
  have h312 : V ⊔ N = ⊤ := by
   have hsq : ∀ (g : ↥H) (X : Subgroup ↥U),
     (X.map (MulAut.conjNormal (G := ↥H) (H := U) g).toMonoidHom).map U.subtype
      = (X.map U.subtype).map (MulAut.conj g).toMonoidHom := by
    intro g X
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
   have hsq' : ∀ (u : ↥U) (X : Subgroup ↥U),
     (X.map (MulAut.conj u).toMonoidHom).map U.subtype
      = (X.map U.subtype).map (MulAut.conj (u : ↥H)).toMonoidHom := by
    intro u X
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
   have hUN : ∀ hh : ↥H, hh ∈ U ⊔ N := by
    intro hh
    have hzxy : Od.Is.Ch03.IsHallSubgroup ({p}ᶜ : Set ℕ)
      (K'.map (MulAut.conjNormal (G := ↥H) (H := U) hh).toMonoidHom) :=
     zge _ hzlp
    obtain ⟨u, hu⟩ := Od.Is.Ch03.hall_C hzxy hzlp
    have h1 := congrArg (Subgroup.map U.subtype) hu
    rw [hsq', hsq, ← hKdef, Subgroup.map_map] at h1
    have hKK : K.map (MulAut.conj ((u : ↥H) * hh)).toMonoidHom = K := by
     have hcomp : (MulAut.conj ((u : ↥H) * hh)).toMonoidHom
       = (MulAut.conj (u : ↥H)).toMonoidHom.comp (MulAut.conj hh).toMonoidHom := by
      ext x
      simp only [MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply, MulAut.conj_apply]
      group
     rw [hcomp]
     exact h1
    have huh_norm : (u : ↥H) * hh ∈ N := by
     rw [hNdef, Subgroup.mem_normalizer_iff]
     intro x
     constructor
     ·
      intro hx
      have hmem : ((u : ↥H) * hh) * x * ((u : ↥H) * hh)⁻¹
        ∈ K.map (MulAut.conj ((u : ↥H) * hh)).toMonoidHom :=
       ⟨x, hx, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩
      rwa [hKK] at hmem
     ·
      intro hx
      rw [← hKK] at hx
      obtain ⟨y, hy, hyeq⟩ := hx
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyeq
      have hxy : y = x := by
       have := hyeq
       group at this
       exact mul_left_cancel (mul_right_cancel (mul_right_cancel this))
      exact hxy ▸ hy
    have hdec : hh = (u : ↥H)⁻¹ * ((u : ↥H) * hh) := by group
    rw [hdec]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (U.inv_mem u.2))
     (Subgroup.mem_sup_right huh_norm)
   have hzbah : U ⊔ N = ⊤ := by
    rw [eq_top_iff]
    exact fun hh _ => hUN hh
   rw [eq_top_iff, ← hzbah, ← hzrs]
   exact sup_le (sup_le le_sup_left (hzja.trans le_sup_right)) le_sup_right
  have hzoo : V.map (QuotientGroup.mk' V) = ⊥ := by
   rw [eq_bot_iff]
   rintro _ ⟨v, hv, rfl⟩
   rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
   exact hv
  have hzop : N.map (QuotientGroup.mk' V) = ⊤ := by
   have h1 := congrArg (Subgroup.map (QuotientGroup.mk' V)) h312
   rwa [Subgroup.map_sup, hzoo, bot_sup_eq,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective V)] at h1
  have hUmap : U.map (QuotientGroup.mk' V) = Od.Is.Ch01.fitting (↥H ⧸ V) := by
   rw [hUdef]
   exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective V) _
  have hKmap : K.map (QuotientGroup.mk' V) = Od.Is.Ch01.fitting (↥H ⧸ V) := by
   have h1 := congrArg (Subgroup.map (QuotientGroup.mk' V)) hzrs
   rwa [Subgroup.map_sup, hzoo, bot_sup_eq, hUmap] at h1
  have hfalse_of_pndvd : ¬ p ∣ Nat.card (↥H ⧸ V) → False := by
   intro hnd
   apply hcounter
   have hcard_eq : Nat.card (↥H ⧸ Od.Is.Ch03.oPiCore ({p} : Set ℕ) ↥H)
     = Nat.card (↥H ⧸ V) :=
    Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hVoPi.symm).toEquiv
   rw [h36, hasPLengthOne, zp h38, hcard_eq]
   exact hnd
  have h313 : (⁅K, P⁆ : Subgroup ↥H) ≠ ⊥ := by
   intro hKP
   have hPV : P ≤ V := by
    have hPQ_le : P.map (QuotientGroup.mk' V) ≤ Subgroup.centralizer
      ((Od.Is.Ch01.fitting (↥H ⧸ V) : Subgroup (↥H ⧸ V)) : Set (↥H ⧸ V)) := by
     rintro _ ⟨x, hx, rfl⟩
     rw [Subgroup.mem_centralizer_iff]
     rintro _ hfq
     rw [← hKmap] at hfq
     obtain ⟨k, hk, rfl⟩ := hfq
     have hcomm : (x : ↥H) * k = k * x :=
      (Subgroup.mem_centralizer_iff.mp
       (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hKP hk)) x hx
     simp only [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, hcomm]
    have hzxz : P.map (QuotientGroup.mk' V)
      ≤ Od.Is.Ch01.fitting (↥H ⧸ V) :=
     hPQ_le.trans Od.GroupTheory.zr
    have hPQ_p : IsPGroup p ↥(P.map (QuotientGroup.mk' V)) := hPp.map _
    obtain ⟨k, hk⟩ := hPQ_p.exists_card_eq
    have hk0 : k = 0 := by
     by_contra hk0
     exact hp_ndvd ((hk ▸ dvd_pow_self p hk0).trans (Subgroup.card_dvd_of_le hzxz))
    have hPQbot : P.map (QuotientGroup.mk' V) = ⊥ :=
     Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hPQbot
   apply hfalse_of_pndvd
   intro hdvd
   set ψ : ↥N →* ↥H ⧸ V := (QuotientGroup.mk' V).comp N.subtype with hψ
   have hψsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, hψ, MonoidHom.range_comp, N.range_subtype]
    exact hzop
   have hkerP : (P' : Subgroup ↥N) ≤ ψ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, Subgroup.coe_subtype,
     QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hPV (Subgroup.mem_map_of_mem N.subtype hx)
   have hNcard : Nat.card ↥N = Nat.card (↥H ⧸ V) * Nat.card ↥ψ.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψsurj).toEquiv]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
   have hdvd2 : p ^ (Nat.card ↥N).factorization p ∣ Nat.card ↥ψ.ker := by
    rw [← P'.card_eq_multiplicity]
    exact Subgroup.card_dvd_of_le hkerP
   have hcontra : p ^ ((Nat.card ↥N).factorization p + 1) ∣ Nat.card ↥N := by
    rw [pow_succ]
    calc
     p ^ (Nat.card ↥N).factorization p * p
      ∣ Nat.card ↥ψ.ker * Nat.card (↥H ⧸ V) := mul_dvd_mul hdvd2 hdvd
     _ = Nat.card ↥N := by rw [hNcard, mul_comm]
   exact Nat.pow_succ_factorization_not_dvd Nat.card_pos.ne' hp hcontra
  let : CommGroup ↥V := { (inferInstance : Group ↥V) with mul_comm := fun a b => hVelem.1 a b }
  set φKV : ↥K →* MulAut ↥V := (MulAut.conjNormal (G := ↥H) (H := V)).comp K.subtype with hφKV
  have hφKV_val : ∀ (k : ↥K) (v : ↥V),
    ((φKV k v : ↥V) : ↥H) = (k : ↥H) * v * (k : ↥H)⁻¹ := by
   intro k v
   simp only [hφKV, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
  have hCopKV : Nat.Coprime (Nat.card ↥K) (Nat.card ↥V) := by
   rw [hVa, hKcard]
   exact (Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hK'p')).symm
  have hcompl14 : Subgroup.IsComplement' (Subgroup.fixedPointsOfMulAut φKV)
    (Od.Is.Ch04.actionCommutator φKV) :=
   Od.BG.Ch1.S01.zl hCopKV
  have hAC : (Od.Is.Ch04.actionCommutator φKV).map V.subtype = ⁅V, K⁆ :=
   zy V K
  have hFP : (Subgroup.fixedPointsOfMulAut φKV).map V.subtype
    = V ⊓ Subgroup.centralizer (K : Set ↥H) := by
   ext x
   simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_inf]
   constructor
   ·
    rintro ⟨v, hv, rfl⟩
    refine ⟨v.2, Subgroup.mem_centralizer_iff.mpr fun k hk => ?_⟩
    have h1 := congrArg Subtype.val (Subgroup.zq.mp hv ⟨k, hk⟩)
    rw [hφKV_val] at h1
    exact mul_inv_eq_iff_eq_mul.mp h1
   ·
    rintro ⟨hxV, hxc⟩
    refine ⟨⟨x, hxV⟩, Subgroup.zq.mpr fun k => ?_, rfl⟩
    apply Subtype.ext
    rw [hφKV_val]
    have h2 := Subgroup.mem_centralizer_iff.mp hxc (k : ↥H) k.2
    rw [h2]
    group
  have hker_subtype : (H.subtype).ker = ⊥ :=
   (MonoidHom.ker_eq_bot_iff H.subtype).mpr H.subtype_injective
  have hconjK : ∀ x : ↥H, x ∈ N → K.map (MulAut.conj x).toMonoidHom = K := by
   intro x hx
   have hx' := Subgroup.mem_normalizer_iff.mp hx
   ext y
   simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
   constructor
   ·
    rintro ⟨z, hz, rfl⟩
    exact (hx' z).mp hz
   ·
    intro hy
    have h1 : x * (x⁻¹ * y * x) * x⁻¹ = y := by group
    exact ⟨x⁻¹ * y * x, (hx' _).mpr (h1.symm ▸ hy), by group⟩
  have hconjC : ∀ x : ↥H, x ∈ N →
    (Subgroup.centralizer (K : Set ↥H)).map (MulAut.conj x).toMonoidHom
     = Subgroup.centralizer (K : Set ↥H) := by
   intro x hx
   have hx' := Subgroup.mem_normalizer_iff.mp hx
   ext y
   simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
   constructor
   ·
    rintro ⟨z, hz, rfl⟩
    rw [Subgroup.mem_centralizer_iff] at hz ⊢
    intro k hk
    have hk' : x⁻¹ * k * x ∈ K := by
     refine (hx' (x⁻¹ * k * x)).mpr ?_
     have h1 : x * (x⁻¹ * k * x) * x⁻¹ = k := by group
     rwa [h1]
    have hcz := hz _ hk'
    calc
     k * (x * z * x⁻¹) = x * ((x⁻¹ * k * x) * z) * x⁻¹ := by group
     _ = x * (z * (x⁻¹ * k * x)) * x⁻¹ := by rw [hcz]
     _ = (x * z * x⁻¹) * k := by group
   ·
    intro hy
    refine ⟨x⁻¹ * y * x, ?_, by group⟩
    rw [Subgroup.mem_centralizer_iff] at hy ⊢
    intro k hk
    have hk' : x * k * x⁻¹ ∈ K := (hx' k).mp hk
    have hcy := hy _ hk'
    calc
     k * (x⁻¹ * y * x) = x⁻¹ * ((x * k * x⁻¹) * y) * x := by group
     _ = x⁻¹ * (y * (x * k * x⁻¹)) * x := by rw [hcy]
     _ = (x⁻¹ * y * x) * k := by group
  have hnormal_of_VN : ∀ (X : Subgroup ↥H), X ≤ V →
    (∀ x : ↥H, x ∈ N → X.map (MulAut.conj x).toMonoidHom = X) → X.Normal := by
   intro X hXV hXN
   constructor
   intro nn hnn g
   have hg : g ∈ (V : Set ↥H) * (N : Set ↥H) := by
    rw [← Subgroup.normal_mul, h312, Subgroup.coe_top]
    trivial
   obtain ⟨v, hv, x, hx, rfl⟩ := hg
   have h1 : x * nn * x⁻¹ ∈ X := by
    rw [← hXN x hx]
    exact ⟨nn, hnn, by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]⟩
   have hcomm : v * (x * nn * x⁻¹) = (x * nn * x⁻¹) * v := by
    simpa using congrArg Subtype.val (hVelem.1 ⟨v, hv⟩ ⟨x * nn * x⁻¹, hXV h1⟩)
   have h2 : (v * x) * nn * (v * x)⁻¹ = v * (x * nn * x⁻¹) * v⁻¹ := by group
   rw [h2, hcomm]
   simpa using h1
  have hBnorm : (⁅V, K⁆ : Subgroup ↥H).Normal := by
   refine hnormal_of_VN _ (Subgroup.commutator_le_left V K) fun x hx => ?_
   rw [Subgroup.map_commutator, Subgroup.characteristic_iff_map_eq.mp hVchar (MulAut.conj x),
    hconjK x hx]
  have hCnorm : (V ⊓ Subgroup.centralizer (K : Set ↥H)).Normal := by
   refine hnormal_of_VN _ inf_le_left fun x hx => ?_
   rw [Subgroup.map_inf _ _ _ (MulAut.conj x).injective,
    Subgroup.characteristic_iff_map_eq.mp hVchar (MulAut.conj x), hconjC x hx]
  have hV_inv : Od.Is.Ch03.IsAInvariant φ V :=
   Od.Is.Ch03.IsAInvariant.zm φ
  have hB_inv : Od.Is.Ch03.IsAInvariant φ (⁅V, K⁆ : Subgroup ↥H) := by
   intro r
   change (⁅V, K⁆ : Subgroup ↥H).map (φ r).toMonoidHom = ⁅V, K⁆
   have h1 : V.map (φ r).toMonoidHom = V := hV_inv r
   have h2 : K.map (φ r).toMonoidHom = K := hK_inv r
   rw [Subgroup.map_commutator, h1, h2]
  have hC_inv : Od.Is.Ch03.IsAInvariant φ
    (V ⊓ Subgroup.centralizer (K : Set ↥H)) := by
   rw [Od.Is.Ch03.zf]
   intro r y hy
   obtain ⟨hyV, hyc⟩ := Subgroup.mem_inf.mp hy
   refine Subgroup.mem_inf.mpr ⟨hV_inv.smul_mem r hyV, ?_⟩
   rw [Subgroup.mem_centralizer_iff] at hyc ⊢
   intro k hk
   have hk' : (φ r)⁻¹ k ∈ K := hK_inv.zcc r hk
   calc
    k * (φ r) y = (φ r) ((φ r)⁻¹ k * y) := by
      rw [map_mul, MulAut.apply_inv_self]
    _ = (φ r) (y * (φ r)⁻¹ k) := by rw [hyc _ hk']
    _ = (φ r) y * k := by rw [map_mul, MulAut.apply_inv_self]
  have hzbda : ((⁅V, K⁆ : Subgroup ↥H).map H.subtype).Normal :=
   zbi hcompl.sup_eq_top hB_inv
  have hzbdb : ((V ⊓ Subgroup.centralizer (K : Set ↥H)).map H.subtype).Normal :=
   zbi hcompl.sup_eq_top hC_inv
  have hzbai : (V ⊓ Subgroup.centralizer (K : Set ↥H)) ⊓ (⁅V, K⁆ : Subgroup ↥H) = ⊥ := by
   rw [eq_bot_iff]
   intro x hx
   obtain ⟨hxC, hxB⟩ := Subgroup.mem_inf.mp hx
   obtain ⟨hxV, hxc⟩ := Subgroup.mem_inf.mp hxC
   have hxFP : (⟨x, hxV⟩ : ↥V) ∈ Subgroup.fixedPointsOfMulAut φKV := by
    have h1 : x ∈ (Subgroup.fixedPointsOfMulAut φKV).map V.subtype := by
     rw [hFP]
     exact Subgroup.mem_inf.mpr ⟨hxV, hxc⟩
    obtain ⟨z, hz, hzx⟩ := h1
    rwa [show z = (⟨x, hxV⟩ : ↥V) from Subtype.ext hzx] at hz
   have hxAC : (⟨x, hxV⟩ : ↥V) ∈ Od.Is.Ch04.actionCommutator φKV := by
    have h1 : x ∈ (Od.Is.Ch04.actionCommutator φKV).map V.subtype := by
     rw [hAC]
     exact hxB
    obtain ⟨z, hz, hzx⟩ := h1
    rwa [show z = (⟨x, hxV⟩ : ↥V) from Subtype.ext hzx] at hz
   have hbot : (⟨x, hxV⟩ : ↥V) ∈ Subgroup.fixedPointsOfMulAut φKV
     ⊓ Od.Is.Ch04.actionCommutator φKV := ⟨hxFP, hxAC⟩
   rw [hcompl14.disjoint.eq_bot, Subgroup.mem_bot] at hbot
   rw [Subgroup.mem_bot]
   simpa using congrArg Subtype.val hbot
  have hzbaj : (V ⊓ Subgroup.centralizer (K : Set ↥H)) ⊔ (⁅V, K⁆ : Subgroup ↥H) = V := by
   have h2 := congrArg (Subgroup.map V.subtype) hcompl14.sup_eq_top
   rwa [Subgroup.map_sup, hFP, hAC, ← MonoidHom.range_eq_map, V.range_subtype] at h2
  have h314C : V ⊓ Subgroup.centralizer (K : Set ↥H) = ⊥ := by
   have hinfG : ((V ⊓ Subgroup.centralizer (K : Set ↥H)).map H.subtype)
     ⊓ ((⁅V, K⁆ : Subgroup ↥H).map H.subtype) = ⊥ := by
    rw [← Subgroup.map_inf _ _ H.subtype H.subtype_injective, hzbai, Subgroup.map_bot]
   rcases h311 _ _ (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _) hinfG with hc | hb
   ·
    rwa [Subgroup.map_eq_bot_iff, hker_subtype, le_bot_iff] at hc
   ·
    exfalso
    rw [Subgroup.map_eq_bot_iff, hker_subtype, le_bot_iff] at hb
    have hKle : K ≤ Subgroup.centralizer ((V : Subgroup ↥H) : Set ↥H) :=
     Subgroup.le_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb)
    have hKbot : K = ⊥ := by
     rw [eq_bot_iff]
     intro k hk
     have hkV : k ∈ V ⊓ K := ⟨hCHV ▸ hKle hk, hk⟩
     rwa [hzir] at hkV
    exact h313 (by rw [hKbot, Subgroup.commutator_bot_left])
  have h314B : (⁅V, K⁆ : Subgroup ↥H) = V := by
   have h1 := hzbaj
   rwa [h314C, bot_sup_eq] at h1
  have hzka : V ⊓ N = ⊥ := by
   rw [eq_bot_iff]
   intro v hv
   obtain ⟨hvV, hvN⟩ := Subgroup.mem_inf.mp hv
   have hvc : v ∈ Subgroup.centralizer (K : Set ↥H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have h1 : v * k * v⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hvN k).mp hk
    have h2 : v * k * v⁻¹ * k⁻¹ ∈ V := by
     have h3 : k * v⁻¹ * k⁻¹ ∈ V := hVnorm.conj_mem _ (V.inv_mem hvV) k
     have hcomb : v * k * v⁻¹ * k⁻¹ = v * (k * v⁻¹ * k⁻¹) := by group
     rw [hcomb]
     exact V.mul_mem hvV h3
    have h4 : v * k * v⁻¹ * k⁻¹ ∈ V ⊓ K := ⟨h2, K.mul_mem h1 (K.inv_mem hk)⟩
    rw [hzir, Subgroup.mem_bot] at h4
    rw [mul_inv_eq_one] at h4
    exact (mul_inv_eq_iff_eq_mul.mp h4).symm
   have hvmem : v ∈ V ⊓ Subgroup.centralizer (K : Set ↥H) := ⟨hvV, hvc⟩
   rwa [h314C] at hvmem
  set ψN : ↥N →* ↥H ⧸ V := (QuotientGroup.mk' V).comp N.subtype with hψN
  have hψNinj : Function.Injective ψN := by
   rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
   intro x hx
   rw [MonoidHom.mem_ker, hψN, MonoidHom.comp_apply, Subgroup.coe_subtype,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
   have hxVN : (x : ↥H) ∈ V ⊓ N := ⟨hx, x.2⟩
   rw [hzka, Subgroup.mem_bot] at hxVN
   rw [Subgroup.mem_bot]
   exact Subtype.ext hxVN
  have hψNsurj : Function.Surjective ψN := by
   rw [← MonoidHom.range_eq_top, hψN, MonoidHom.range_comp, N.range_subtype]
   exact hzop
  set eN : ↥N ≃* (↥H ⧸ V) := MulEquiv.ofBijective ψN ⟨hψNinj, hψNsurj⟩ with heN
  have heN_hom : eN.toMonoidHom = ψN := by
   ext x
   rfl
  have hzjo : K.subgroupOf N = Od.Is.Ch01.fitting ↥N := by
   have h1 : (K.subgroupOf N).map eN.toMonoidHom
     = Od.Is.Ch01.fitting (↥H ⧸ V) := by
    rw [heN_hom, hψN, ← Subgroup.map_map, Subgroup.subgroupOf_map_subtype,
     inf_eq_left.mpr hzja]
    exact hKmap
   have h2 : (Od.Is.Ch01.fitting ↥N).map eN.toMonoidHom
     = Od.Is.Ch01.fitting (↥H ⧸ V) := zgu eN
   exact Subgroup.map_injective eN.injective (h1.trans h2.symm)
  have h315 : (Od.Is.Ch01.fitting ↥N).map N.subtype = K := by
   rw [← hzjo, Subgroup.subgroupOf_map_subtype]
   exact inf_eq_left.mpr hzja
  have h316 : Subgroup.centralizer (K : Set ↥H) ≤ K := by
   intro c hc
   have hcN : c ∈ N := Subgroup.centralizer_le_normalizer (K : Set ↥H) hc
   have hcC : (⟨c, hcN⟩ : ↥N) ∈ Subgroup.centralizer
     ((K.subgroupOf N : Subgroup ↥N) : Set ↥N) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    exact Subgroup.mem_centralizer_iff.mp hc (k : ↥H) (Subgroup.mem_subgroupOf.mp hk)
   have hcF : (⟨c, hcN⟩ : ↥N) ∈ Od.Is.Ch01.fitting ↥N :=
    Od.GroupTheory.zr (hzjo ▸ hcC)
   rw [← hzjo] at hcF
   exact Subgroup.mem_subgroupOf.mp hcF
  have hzjj : ¬ p ∣ Nat.card ↥K := fun h => hK'p' (hKcard ▸ h)
  exact ⟨K, P, hK_inv, hP_inv, hV_inv, hzjj, hzir, hzjz, hPp, hp_ndvd,
   hfalse_of_pndvd, hKmap, h313, h314C, hzka, hzjo, h316⟩
end Od.BG.Ch1.S03f
end
section
namespace Od.BG.Ch1.S03f
open scoped commutatorElement Pointwise IsMulCommutative
open Od.GroupTheory Od.Is.Ch04 Od.BG.Ch1.OperatorQuotientAction
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem thm36_aux : ∀ (n : ℕ)
  {G : Type} [Group G] [Finite G] [Group.IsSolvable G],
  Odd (Nat.card G) →
  ∀ {H R : Subgroup G} [H.Normal],
  Subgroup.IsComplement' H R →
  Nat.Coprime (Nat.card ↥H) (Nat.card ↥R) →
  ∀ {R₀ : Subgroup G}, R₀ ≤ R → (∃ r : ℕ, r.Prime ∧ Nat.card ↥R₀ = r) →
  Od.GroupTheory.IsZGroup ↥(H ⊓ Subgroup.centralizer (R₀ : Set G)) →
  ∀ {p : ℕ}, p.Prime →
  Nat.card G = n →
  hasPLengthOne p ↥(⁅H, R⁆ : Subgroup G) := by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n IH =>
  intro G _ _ _ hodd H R _ hcompl hHall R₀ hR₀R hR₀p hZ p hp hn
  have : Fact p.Prime := ⟨hp⟩
  by_contra hcounter
  have hzkc : (⁅H, R⁆ : Subgroup G) ≤ H := Subgroup.commutator_le_left H R
  have h36 : (⁅H, R⁆ : Subgroup G) = H := by
   by_contra h36ne
   have hHRlt : (⁅H, R⁆ : Subgroup G) < H := lt_of_le_of_ne hzkc h36ne
   set S : Subgroup G := ⁅H, R⁆ ⊔ R with hS
   have hznc : (⁅H, R⁆ : Subgroup G) ≤ S := le_sup_left
   have hzml : R ≤ S := le_sup_right
   have hSnorm : S ≤ Subgroup.normalizer (⁅H, R⁆ : Subgroup G) :=
    sup_le Subgroup.le_normalizer
     (Subgroup.commutator_comm R H ▸ zg R H)
   have hzbbr : ((⁅H, R⁆ : Subgroup G).subgroupOf S).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hSnorm
   have hzrt : Nat.card ↥((⁅H, R⁆ : Subgroup G).subgroupOf S)
     = Nat.card ↥(⁅H, R⁆ : Subgroup G) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hznc).toEquiv
   have hRcard : Nat.card ↥(R.subgroupOf S) = Nat.card ↥R :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzml).toEquiv
   have hSdvd : Nat.card ↥S ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
   have hcompl' :
     Subgroup.IsComplement' ((⁅H, R⁆ : Subgroup G).subgroupOf S) (R.subgroupOf S) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    ·
     refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
     rw [Subgroup.mem_inf] at hx
     simp only [Subgroup.mem_subgroupOf] at hx
     have hmem : (x : G) ∈ (⁅H, R⁆ : Subgroup G) ⊓ R := ⟨hx.1, hx.2⟩
     have hdisj : Disjoint (⁅H, R⁆ : Subgroup G) R := hcompl.disjoint.mono_left hzkc
     rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
     rw [Subgroup.mem_bot]; exact Subtype.ext (by simpa using hmem)
    ·
     have hsup : ((⁅H, R⁆ : Subgroup G).subgroupOf S) ⊔ (R.subgroupOf S) = ⊤ := by
      rw [← Subgroup.subgroupOf_sup hznc hzml, Subgroup.subgroupOf_self]
     have hmul := Subgroup.normal_mul ((⁅H, R⁆ : Subgroup G).subgroupOf S) (R.subgroupOf S)
     rw [hsup, Subgroup.coe_top] at hmul
     exact hmul.symm
   have hHall' : Nat.Coprime (Nat.card ↥((⁅H, R⁆ : Subgroup G).subgroupOf S))
     (Nat.card ↥(R.subgroupOf S)) := by
    rw [hzrt, hRcard]
    exact hHall.coprime_dvd_left (Subgroup.card_dvd_of_le hzkc)
   have hodd' : Odd (Nat.card ↥S) := by
    obtain ⟨m, hm⟩ := hSdvd; rw [hm, Nat.odd_mul] at hodd; exact hodd.1
   have hR₀S : R₀ ≤ S := hR₀R.trans hzml
   have hR₀R' : R₀.subgroupOf S ≤ R.subgroupOf S := Subgroup.subgroupOf_mono S hR₀R
   have hzbak : Nat.card ↥(R₀.subgroupOf S) = Nat.card ↥R₀ :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR₀S).toEquiv
   have hR₀p' : ∃ r : ℕ, r.Prime ∧ Nat.card ↥(R₀.subgroupOf S) = r := by
    obtain ⟨r, hr, hrc⟩ := hR₀p; exact ⟨r, hr, hzbak.trans hrc⟩
   have hZ' : Od.GroupTheory.IsZGroup
     ↥((⁅H, R⁆ : Subgroup G).subgroupOf S
      ⊓ Subgroup.centralizer (R₀.subgroupOf S : Set ↥S)) := by
    set A : Subgroup ↥S :=
     (⁅H, R⁆ : Subgroup G).subgroupOf S
      ⊓ Subgroup.centralizer (R₀.subgroupOf S : Set ↥S) with hA
    have hle : A.map S.subtype ≤ H ⊓ Subgroup.centralizer (R₀ : Set G) := by
     rintro _ ⟨a, ha, rfl⟩
     obtain ⟨haHR, hacent⟩ := Subgroup.mem_inf.mp ha
     rw [Subgroup.mem_subgroupOf] at haHR
     refine Subgroup.mem_inf.mpr
      ⟨hzkc haHR, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
     have hgS : g ∈ S := hR₀S hg
     have hcomm := (Subgroup.mem_centralizer_iff.mp hacent) (⟨g, hgS⟩ : ↥S)
      (Subgroup.mem_subgroupOf.mpr hg)
     exact congrArg (Subtype.val) hcomm
    have : _root_.IsZGroup ↥(H ⊓ Subgroup.centralizer (R₀ : Set G)) :=
     zn.mp hZ
    have : _root_.IsZGroup ↥(A.map S.subtype) :=
     IsZGroup.of_injective (Subgroup.inclusion_injective hle)
    have e := Subgroup.equivMapOfInjective A S.subtype (Subgroup.subtype_injective S)
    have : _root_.IsZGroup ↥A := IsZGroup.of_injective (f := e.toMonoidHom) e.injective
    exact zn.mpr ‹_root_.IsZGroup ↥A›
   have hScard : Nat.card ↥S < n := by
    have e1 : Nat.card ↥((⁅H, R⁆ : Subgroup G).subgroupOf S) * Nat.card ↥(R.subgroupOf S)
      = Nat.card ↥S := hcompl'.card_mul_card
    have e2 : Nat.card ↥H * Nat.card ↥R = Nat.card G := hcompl.card_mul_card
    rw [hzrt, hRcard] at e1
    have hzvm : Nat.card ↥(⁅H, R⁆ : Subgroup G) < Nat.card ↥H := by
     refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hzkc))
      (fun heq => (ne_of_lt hHRlt) (Subgroup.eq_of_le_of_card_ge hzkc heq.ge))
    rw [← hn, ← e2, ← e1]
    exact mul_lt_mul_of_pos_right hzvm Nat.card_pos
   have hIH := IH (Nat.card ↥S) hScard hodd' hcompl' hHall' hR₀R' hR₀p' hZ' hp rfl
   have hmapeq : (⁅(⁅H, R⁆ : Subgroup G).subgroupOf S, R.subgroupOf S⁆ : Subgroup ↥S).map
     S.subtype = ⁅(⁅H, R⁆ : Subgroup G), R⁆ := by
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
     Subgroup.subgroupOf_map_subtype,
     inf_eq_left.mpr hznc, inf_eq_left.mpr hzml]
   have hiso := Subgroup.equivMapOfInjective
    (⁅(⁅H, R⁆ : Subgroup G).subgroupOf S, R.subgroupOf S⁆) S.subtype
    (Subgroup.subtype_injective S)
   have hpl := zv (p := p) hiso hIH
   rw [hmapeq, zdf H R hHall] at hpl
   exact hcounter hpl
  have h37 : ∀ (X : Subgroup G) [X.Normal], X ≠ ⊥ → X ≤ H →
    hasPLengthOne p (↥H ⧸ X.subgroupOf H) := by
   intro X _ hXne hXH
   have hcardX : 1 < Nat.card ↥X := by
    have hne1 : Nat.card ↥X ≠ 1 := fun h => hXne (Subgroup.eq_bot_of_card_eq X h)
    have hpos : 0 < Nat.card ↥X := Nat.card_pos
    omega
   have hcardG : Nat.card G = Nat.card (G ⧸ X) * Nat.card ↥X :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup X
   have hcardQ : Nat.card (G ⧸ X) < n := by
    rw [← hn, hcardG]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr hcardX
   have hoddQ : Odd (Nat.card (G ⧸ X)) := by
    rw [hcardG, Nat.odd_mul] at hodd; exact hodd.1
   have hzbdc : (H.map (QuotientGroup.mk' X)).Normal :=
    (inferInstance : H.Normal).map (QuotientGroup.mk' X) (QuotientGroup.mk'_surjective X)
   have hcomplQ : Subgroup.IsComplement' (H.map (QuotientGroup.mk' X))
     (R.map (QuotientGroup.mk' X)) :=
    Od.BG.Ch1.S03.zef hcompl hXH
   have hHallQ : Nat.Coprime (Nat.card ↥(H.map (QuotientGroup.mk' X)))
     (Nat.card ↥(R.map (QuotientGroup.mk' X))) := by
    refine (hHall.coprime_dvd_left ?_).coprime_dvd_right ?_
    ·
     exact Subgroup.card_map_dvd _ _
    ·
     exact Subgroup.card_map_dvd _ _
   have hR₀RQ : R₀.map (QuotientGroup.mk' X) ≤ R.map (QuotientGroup.mk' X) :=
    Subgroup.map_mono hR₀R
   have hR₀pQ : ∃ r : ℕ, r.Prime ∧ Nat.card ↥(R₀.map (QuotientGroup.mk' X)) = r := by
    obtain ⟨r, hr, hrc⟩ := hR₀p
    refine ⟨r, hr, ?_⟩
    have hdisj : Disjoint R₀ X := hcompl.disjoint.symm.mono hR₀R hXH
    have hinj : Function.Injective ⇑((QuotientGroup.mk' X).comp R₀.subtype) := by
     rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
     intro x hx
     rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
     have hmem : (x : G) ∈ R₀ ⊓ X := ⟨x.2, hx⟩
     rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
     rw [Subgroup.mem_bot]; exact Subtype.ext hmem
    have hrange : ((QuotientGroup.mk' X).comp R₀.subtype).range
      = R₀.map (QuotientGroup.mk' X) := by
     rw [MonoidHom.range_comp, R₀.range_subtype]
    rw [← hrc, ← hrange]
    exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm
   have hZQ : Od.GroupTheory.IsZGroup ↥((H.map (QuotientGroup.mk' X)) ⊓
     Subgroup.centralizer
      ((R₀.map (QuotientGroup.mk' X) : Subgroup (G ⧸ X)) : Set (G ⧸ X))) := by
    set φ : ↥R₀ →* MulAut ↥H := (MulAut.conjNormal (G := G) (H := H)).comp R₀.subtype with hφ
    have hval : ∀ (a : ↥R₀) (k : ↥H), (((φ a) k : ↥H) : G) = (a : G) * (k : G) * (a : G)⁻¹ := by
     intro a k
     simp only [hφ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply]
    have hN_inv : Od.Is.Ch03.IsAInvariant φ (X.subgroupOf H) := by
     rw [Od.Is.Ch03.zf]
     intro a k hk
     rw [Subgroup.mem_subgroupOf] at hk ⊢
     rw [hval]
     exact (inferInstance : X.Normal).conj_mem (k : G) hk (a : G)
    have hCopR₀ : Nat.Coprime (Nat.card ↥R₀) (Nat.card ↥H) :=
     (hHall.coprime_dvd_right (Subgroup.card_dvd_of_le hR₀R)).symm
    have hle : (H.map (QuotientGroup.mk' X)) ⊓ Subgroup.centralizer
      ((R₀.map (QuotientGroup.mk' X) : Subgroup (G ⧸ X)) : Set (G ⧸ X))
      ≤ (H ⊓ Subgroup.centralizer (R₀ : Set G)).map (QuotientGroup.mk' X) := by
     rintro _ hq
     obtain ⟨hqH, hqcent⟩ := Subgroup.mem_inf.mp hq
     obtain ⟨h, hhH, rfl⟩ := hqH
     have hcomm : ∀ a : ↥R₀, (QuotientGroup.mk' X) (a : G) * (QuotientGroup.mk' X) h
       = (QuotientGroup.mk' X) h * (QuotientGroup.mk' X) (a : G) :=
      fun a => (Subgroup.mem_centralizer_iff.mp hqcent) _ ⟨(a : G), a.2, rfl⟩
     have hg_fix : ∀ a : ↥R₀, ∃ nn ∈ X.subgroupOf H, (φ a) ⟨h, hhH⟩ = ⟨h, hhH⟩ * nn := by
      intro a
      refine ⟨⟨h, hhH⟩⁻¹ * (φ a) ⟨h, hhH⟩, ?_, by group⟩
      have hnnval : ((⟨h, hhH⟩⁻¹ * (φ a) ⟨h, hhH⟩ : ↥H) : G)
        = h⁻¹ * ((a : G) * h * (a : G)⁻¹) := by
       rw [Subgroup.coe_mul, Subgroup.coe_inv, hval]
      rw [Subgroup.mem_subgroupOf, ← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
       hnnval]
      simp only [map_mul, map_inv]
      rw [hcomm a]
      group
     obtain ⟨c, hc_fix, nn, hnnN, hcnn⟩ :=
      Od.Is.Ch04.zx hCopR₀ (Or.inr inferInstance)
       hN_inv hg_fix
     refine ⟨(c : G), Subgroup.mem_inf.mpr ⟨c.2, ?_⟩, ?_⟩
     ·
      rw [Subgroup.mem_centralizer_iff]
      intro g hg
      have hcc : (g : G) * (c : G) * (g : G)⁻¹ = (c : G) := by
       have hh := congrArg (Subtype.val) (hc_fix ⟨g, hg⟩)
       rwa [hval] at hh
      exact mul_inv_eq_iff_eq_mul.mp hcc
     ·
      have hcval : (c : G) = h * (nn : G) := by
       have hh := congrArg (Subtype.val) hcnn
       rwa [Subgroup.coe_mul] at hh
      rw [hcval, map_mul, show (QuotientGroup.mk' X) (nn : G) = 1 from
       (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mp hnnN), mul_one]
    have : _root_.IsZGroup ↥(H ⊓ Subgroup.centralizer (R₀ : Set G)) :=
     zn.mp hZ
    have : _root_.IsZGroup
      ↥((H ⊓ Subgroup.centralizer (R₀ : Set G)).map (QuotientGroup.mk' X)) :=
     IsZGroup.of_surjective (MonoidHom.subgroupMap_surjective (QuotientGroup.mk' X) _)
    exact zn.mpr (IsZGroup.of_injective (Subgroup.inclusion_injective hle))
   have hIH := IH (Nat.card (G ⧸ X)) hcardQ hoddQ hcomplQ hHallQ hR₀RQ hR₀pQ hZQ hp rfl
   have hbridge : (⁅H.map (QuotientGroup.mk' X), R.map (QuotientGroup.mk' X)⁆ : Subgroup (G ⧸ X))
     = H.map (QuotientGroup.mk' X) := by
    rw [← Subgroup.map_commutator, h36]
   rw [hbridge] at hIH
   have hker : ((QuotientGroup.mk' X).comp H.subtype).ker = X.subgroupOf H := by
    ext x
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
     QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
   have hrange : ((QuotientGroup.mk' X).comp H.subtype).range = H.map (QuotientGroup.mk' X) := by
    rw [MonoidHom.range_comp, H.range_subtype]
   have hiso : (↥H ⧸ X.subgroupOf H) ≃* ↥(H.map (QuotientGroup.mk' X)) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
     ((QuotientGroup.quotientKerEquivRange _).trans (MulEquiv.subgroupCongr hrange))
   exact zv (p := p) hiso.symm hIH
  have h38 : Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) ↥H = ⊥ := by
   by_contra h38ne
   set N : Subgroup ↥H := Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) ↥H with hN
   have hzwz : N.Normal := Od.Is.Ch03.oPiCore.normal ({p}ᶜ : Set ℕ) ↥H
   have hNchar : N.Characteristic := Od.Is.Ch03.oPiCore.characteristic ({p}ᶜ) ↥H
   have hNpi : Od.Is.Ch03.Subgroup.IsPiGroup ({p}ᶜ : Set ℕ) N :=
    Od.Is.Ch03.oPiCore.isPiGroup (G := ↥H) ({p}ᶜ : Set ℕ)
   clear_value N
   have hkerbot : (H.subtype).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff H.subtype).mpr H.subtype_injective
   have hXH : N.map H.subtype ≤ H := Subgroup.map_subtype_le N
   have hsubgroupOf : (N.map H.subtype).subgroupOf H = N :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective N
   have hzbci : (N.map H.subtype).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hnH : n ∈ H := hXH hn
    have hmemN : (⟨n, hnH⟩ : ↥H) ∈ N := by
     have hm : (⟨n, hnH⟩ : ↥H) ∈ (N.map H.subtype).subgroupOf H := by
      rw [Subgroup.mem_subgroupOf]; exact hn
     rwa [hsubgroupOf] at hm
    have hfix : N.map (MulAut.conjNormal g).toMonoidHom = N :=
     Subgroup.characteristic_iff_map_eq.mp hNchar (MulAut.conjNormal g)
    have himg : MulAut.conjNormal g (⟨n, hnH⟩ : ↥H) ∈ N := by
     rw [← hfix]; exact Subgroup.mem_map_of_mem _ hmemN
    exact ⟨MulAut.conjNormal g ⟨n, hnH⟩, himg, by
     rw [Subgroup.coe_subtype, MulAut.conjNormal_apply]⟩
   have hXne : N.map H.subtype ≠ ⊥ := by
    intro h
    rw [Subgroup.map_eq_bot_iff, hkerbot, le_bot_iff] at h
    exact h38ne h
   have h37N := h37 (N.map H.subtype) hXne hXH
   replace h37N := zv (p := p)
    (QuotientGroup.quotientMulEquivOfEq hsubgroupOf) h37N
   have hNp' : ¬ p ∣ Nat.card ↥N := by
    intro hdvd
    have hpmem := hNpi p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩)
    simp at hpmem
   apply hcounter
   rw [h36]
   exact zdq hNp' h37N
  have hfit : Od.Is.Ch01.fitting ↥H = Od.Is.Ch01.opCore p ↥H :=
   zdu hp h38
  have hVp : IsPGroup p ↥(Od.Is.Ch01.fitting ↥H) := by
   rw [hfit]; exact Od.Is.Ch01.zs p ↥H
  have hzbcj :
    ((_root_.frattini ↥(Od.Is.Ch01.fitting ↥H)).map
     (Od.Is.Ch01.fitting ↥H).subtype).Characteristic :=
   zfd
  have hΦbot : _root_.frattini ↥(Od.Is.Ch01.fitting ↥H) = ⊥ := by
   by_contra hΦne
   set Phi : Subgroup ↥H := (_root_.frattini ↥(Od.Is.Ch01.fitting ↥H)).map
    (Od.Is.Ch01.fitting ↥H).subtype with hzrn
   have hzoq : Phi ≤ Od.Is.Ch01.fitting ↥H := Subgroup.map_subtype_le _
   have hPhiP : IsPGroup p ↥Phi :=
    hVp.of_injective (Subgroup.inclusion hzoq) (Subgroup.inclusion_injective hzoq)
   have hkerbotV : ((Od.Is.Ch01.fitting ↥H).subtype).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).mpr (Subgroup.subtype_injective _)
   have hzbal : Phi ≠ ⊥ := by
    intro h
    rw [hzrn, Subgroup.map_eq_bot_iff, hkerbotV, le_bot_iff] at h
    exact hΦne h
   set X : Subgroup G := Phi.map H.subtype with hXdef
   have hzoc : X ≤ H := Subgroup.map_subtype_le _
   have hkerbot : (H.subtype).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff H.subtype).mpr H.subtype_injective
   have hX_ne : X ≠ ⊥ := by
    intro h
    rw [hXdef, Subgroup.map_eq_bot_iff, hkerbot, le_bot_iff] at h
    exact hzbal h
   have hzpe : X.subgroupOf H = Phi :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective Phi
   have h37X := h37 X hX_ne hzoc
   replace h37X := zv (p := p)
    (QuotientGroup.quotientMulEquivOfEq hzpe) h37X
   have hOp' : Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ)
     (↥H ⧸ Phi) = ⊥ := zdc hVp
   have hHpl : hasPLengthOne p ↥H :=
    zdt hPhiP hOp' h37X
   apply hcounter
   rw [h36]; exact hHpl
  have hVelem : Od.GroupTheory.IsElementaryAbelian p ↥(Od.Is.Ch01.fitting ↥H) :=
   (Od.BG.Ch1.S01.zbt hVp).mp hΦbot
  have hCHV : Subgroup.centralizer ((Od.Is.Ch01.fitting ↥H : Subgroup ↥H) : Set ↥H)
    = Od.Is.Ch01.fitting ↥H := by
   refine le_antisymm Od.GroupTheory.zr ?_
   intro v hv
   rw [Subgroup.mem_centralizer_iff]
   intro w hw
   simpa using congrArg (Subtype.val) (hVelem.1 ⟨w, hw⟩ ⟨v, hv⟩)
  have h311 : ∀ (A B : Subgroup G) [A.Normal] [B.Normal], A ≤ H → B ≤ H →
    A ⊓ B = ⊥ → A = ⊥ ∨ B = ⊥ := by
   intro A B _ _ hAH hBH hAB
   by_contra hcon
   push Not at hcon
   have hplA := h37 A hcon.1 hAH
   have hplB := h37 B hcon.2 hBH
   have hinf : (A.subgroupOf H) ⊓ (B.subgroupOf H) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    simp only [Subgroup.mem_subgroupOf] at hx
    have hmem : (x : G) ∈ A ⊓ B := ⟨hx.1, hx.2⟩
    rw [hAB, Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]; exact Subtype.ext (by simpa using hmem)
   have hHpl : hasPLengthOne p ↥H := zgo hinf hplA hplB
   apply hcounter; rw [h36]; exact hHpl
  obtain ⟨K, P, hK_inv, hP_inv, hV_inv, hzjj, hzir, hzjz, hPp, hp_ndvd,
   hfalse_of_pndvd, hKmap, h313, h314C, hzka, hzjo, h316⟩ :=
   zhu hp hcompl hHall hcounter h36 h38 hfit hVp hVelem hCHV h311
  set V : Subgroup ↥H := Od.Is.Ch01.fitting ↥H with hVdef
  have hVnorm : V.Normal := by rw [hVdef]; infer_instance
  have hVchar : V.Characteristic := by rw [hVdef]; infer_instance
  obtain ⟨a, hVa⟩ := hVp.exists_card_eq
  set N : Subgroup ↥H := Subgroup.normalizer (K : Set ↥H) with hNdef
  have hzja : K ≤ N := Subgroup.le_normalizer
  obtain ⟨r, hr_prime, hr_card⟩ := hR₀p
  obtain ⟨h317, hr_ndvd_K, hzya, h318, hzjc, hpr, hzip, h319, h321G⟩ :=
   zie hodd hp hr_prime hcompl hHall hR₀R hr_card hZ hcounter h36 hVdef
    hVelem hCHV hVa hp_ndvd hfalse_of_pndvd hKmap hzjj hzir hK_inv hV_inv hP_inv
    hzja hzjz hzka hzjo hPp
  set VG : Subgroup G := V.map H.subtype with hVG
  set KG : Subgroup G := K.map H.subtype with hKG
  set S₁ : Subgroup G := KG ⊔ R₀ with hS₁
  have hzit : KG ≤ S₁ := le_sup_left
  have hziq : R₀ ≤ S₁ := le_sup_right
  have hzjq : KG ≤ H := Subgroup.map_subtype_le K
  have hdisjKR : Disjoint KG R₀ := hcompl.disjoint.mono hzjq hR₀R
  have hzjg : VG.Normal := hzya
  have h322 : ∀ X : Subgroup G, X ≤ KG →
    R₀ ≤ Subgroup.normalizer (X : Set G) →
    (P.map H.subtype : Subgroup G) ≤ Subgroup.normalizer (X : Set G) →
    VG ⊔ X ⊔ (P.map H.subtype) ⊔ R₀ ≠ ⊤ →
    (⁅X, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) = ⊥ := by
   intro X hXK hXR₀ hXP hne
   set HX : Subgroup G := VG ⊔ X ⊔ P.map H.subtype with hHXdef
   set S₂ : Subgroup G := HX ⊔ R₀ with hS₂def
   set WG : Subgroup G := ⁅HX, R₀⁆ with hWGdef
   have hzoc : X ≤ H := hXK.trans hzjq
   have hzlq : HX ≤ H := by
    rw [hHXdef]
    exact sup_le (sup_le (Subgroup.map_subtype_le V) hzoc) (Subgroup.map_subtype_le P)
   have hzkj : HX ≤ S₂ := by rw [hS₂def]; exact le_sup_left
   have hzkk : R₀ ≤ S₂ := by rw [hS₂def]; exact le_sup_right
   have hzmg : VG ≤ HX := by rw [hHXdef]; exact le_sup_left.trans le_sup_left
   have hzyb : X ≤ HX := by rw [hHXdef]; exact le_sup_right.trans le_sup_left
   have hzvn : (P.map H.subtype : Subgroup G) ≤ HX := by
    rw [hHXdef]; exact le_sup_right
   have hzyc : X ≤ S₂ := hzyb.trans hzkj
   have hzno : S₂ ≤ Subgroup.normalizer (HX : Set G) := by
    rw [hS₂def]
    refine sup_le Subgroup.le_normalizer ?_
    intro g hg
    have hgV : g ∈ Subgroup.normalizer (VG : Set G) := by
     rw [Subgroup.normalizer_eq_top]
     trivial
    have hgX : g ∈ Subgroup.normalizer (X : Set G) := hXR₀ hg
    have hgP : g ∈ Subgroup.normalizer ((P.map H.subtype : Subgroup G) : Set G) :=
     za hP_inv (hR₀R hg)
    rw [hHXdef]
    exact zbo (zbo hgV hgX) hgP
   have hzbbe : ((HX.subgroupOf S₂) : Subgroup ↥S₂).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hzno
   have hdisjHX : Disjoint HX R₀ := hcompl.disjoint.mono hzlq hR₀R
   have hcompl₂ : Subgroup.IsComplement' (HX.subgroupOf S₂) (R₀.subgroupOf S₂) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    ·
     refine disjoint_iff.mpr (eq_bot_iff.mpr fun x hx => ?_)
     rw [Subgroup.mem_inf] at hx
     simp only [Subgroup.mem_subgroupOf] at hx
     have hmem : (x : G) ∈ HX ⊓ R₀ := ⟨hx.1, hx.2⟩
     rw [hdisjHX.eq_bot, Subgroup.mem_bot] at hmem
     rw [Subgroup.mem_bot]
     exact Subtype.ext (by simpa using hmem)
    ·
     have hsup : ((HX.subgroupOf S₂) : Subgroup ↥S₂) ⊔ (R₀.subgroupOf S₂) = ⊤ := by
      rw [← Subgroup.subgroupOf_sup hzkj hzkk, Subgroup.subgroupOf_self]
     have hmul := Subgroup.normal_mul ((HX.subgroupOf S₂) : Subgroup ↥S₂)
      (R₀.subgroupOf S₂)
     rw [hsup, Subgroup.coe_top] at hmul
     exact hmul.symm
   have hzbam : Nat.card ↥(HX.subgroupOf S₂) = Nat.card ↥HX :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzkj).toEquiv
   have hzqa : Nat.card ↥(R₀.subgroupOf S₂) = Nat.card ↥R₀ :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzkk).toEquiv
   have hHall₂ : Nat.Coprime (Nat.card ↥(HX.subgroupOf S₂))
     (Nat.card ↥(R₀.subgroupOf S₂)) := by
    rw [hzbam, hzqa]
    exact (hHall.coprime_dvd_left (Subgroup.card_dvd_of_le hzlq)).coprime_dvd_right
     (Subgroup.card_dvd_of_le hR₀R)
   have hodd₂ : Odd (Nat.card ↥S₂) := by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card S₂
    rw [hm, Nat.odd_mul] at hodd
    exact hodd.1
   have hR₀p₂ : ∃ r' : ℕ, r'.Prime ∧ Nat.card ↥(R₀.subgroupOf S₂) = r' :=
    ⟨r, hr_prime, hzqa.trans hr_card⟩
   have hZ₂ : Od.GroupTheory.IsZGroup
     ↥(HX.subgroupOf S₂ ⊓ Subgroup.centralizer (R₀.subgroupOf S₂ : Set ↥S₂)) := by
    set A : Subgroup ↥S₂ :=
     HX.subgroupOf S₂ ⊓ Subgroup.centralizer (R₀.subgroupOf S₂ : Set ↥S₂) with hA
    have hle : A.map S₂.subtype ≤ H ⊓ Subgroup.centralizer (R₀ : Set G) := by
     rintro _ ⟨a, ha, rfl⟩
     obtain ⟨haHX, hacent⟩ := Subgroup.mem_inf.mp ha
     rw [Subgroup.mem_subgroupOf] at haHX
     refine Subgroup.mem_inf.mpr
      ⟨hzlq haHX, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
     have hgS : g ∈ S₂ := hzkk hg
     have hcomm := (Subgroup.mem_centralizer_iff.mp hacent) (⟨g, hgS⟩ : ↥S₂)
      (Subgroup.mem_subgroupOf.mpr hg)
     exact congrArg (Subtype.val) hcomm
    have : _root_.IsZGroup ↥(H ⊓ Subgroup.centralizer (R₀ : Set G)) :=
     zn.mp hZ
    have : _root_.IsZGroup ↥(A.map S₂.subtype) :=
     IsZGroup.of_injective (Subgroup.inclusion_injective hle)
    have e := Subgroup.equivMapOfInjective A S₂.subtype (Subgroup.subtype_injective S₂)
    have : _root_.IsZGroup ↥A := IsZGroup.of_injective (f := e.toMonoidHom) e.injective
    exact zn.mpr ‹_root_.IsZGroup ↥A›
   have hcard₂ : Nat.card ↥S₂ < n := by
    have hdvd : Nat.card ↥S₂ ∣ Nat.card G := Subgroup.card_subgroup_dvd_card S₂
    rw [← hn]
    exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hdvd)
     (fun heq => hne (Subgroup.eq_top_of_card_eq S₂ heq))
   have hIH := IH (Nat.card ↥S₂) hcard₂ hodd₂ hcompl₂ hHall₂
    (le_refl (R₀.subgroupOf S₂)) hR₀p₂ hZ₂ hp rfl
   have hmapeq : (⁅HX.subgroupOf S₂, R₀.subgroupOf S₂⁆ : Subgroup ↥S₂).map S₂.subtype
     = WG := by
    rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
     Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hzkj,
     inf_eq_left.mpr hzkk, hWGdef]
   have hiso := Subgroup.equivMapOfInjective
    (⁅HX.subgroupOf S₂, R₀.subgroupOf S₂⁆) S₂.subtype (Subgroup.subtype_injective S₂)
   have hplWG : hasPLengthOne p ↥WG := by
    have hpl := zv (p := p) hiso hIH
    rwa [hmapeq] at hpl
   have hznp : S₂ ≤ Subgroup.normalizer (WG : Set G) := by
    rw [hS₂def, hWGdef]
    exact sup_le (zg HX R₀)
     (zd HX R₀)
   have hzvo : WG ≤ HX := by
    rw [hWGdef, Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    have hg₂n : g₂ ∈ Subgroup.normalizer (HX : Set G) := hzno (hzkk hg₂)
    rw [Subgroup.mem_normalizer_iff] at hg₂n
    have h2 : g₂ * g₁⁻¹ * g₂⁻¹ ∈ HX := (hg₂n g₁⁻¹).mp (HX.inv_mem hg₁)
    have heq : ⁅g₁, g₂⁆ = g₁ * (g₂ * g₁⁻¹ * g₂⁻¹) := by
     rw [commutatorElement_def]; group
    rw [heq]
    exact HX.mul_mem hg₁ h2
   have hOp'HX : Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) ↥HX = ⊥ := by
    have hVHXp : IsPGroup p ↥(VG.subgroupOf HX) :=
     (hVp.map H.subtype).of_injective (Subgroup.subgroupOfEquivOfLe hzmg).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hzmg).injective
    have hCent : Subgroup.centralizer ((VG.subgroupOf HX : Subgroup ↥HX) : Set ↥HX)
      ≤ VG.subgroupOf HX := by
     intro w hw
     rw [Subgroup.mem_subgroupOf]
     have hwH : (w : G) ∈ H := hzlq w.2
     have hwC : (⟨(w : G), hwH⟩ : ↥H)
       ∈ Subgroup.centralizer ((V : Subgroup ↥H) : Set ↥H) := by
      rw [Subgroup.mem_centralizer_iff]
      intro v hv
      have hvVG : (v : G) ∈ VG := by rw [hVG]; exact ⟨v, hv, rfl⟩
      have h1 := Subgroup.mem_centralizer_iff.mp hw (⟨(v : G), hzmg hvVG⟩ : ↥HX)
       (Subgroup.mem_subgroupOf.mpr hvVG)
      have h2 := congrArg Subtype.val h1
      simp only [Subgroup.coe_mul] at h2
      exact Subtype.ext (by simpa using h2)
     rw [hCHV] at hwC
     rw [hVG]
     exact ⟨⟨(w : G), hwH⟩, hwC, rfl⟩
    exact zcw hVHXp hCent
   have hOp'WG : Od.Is.Ch03.oPiCore ({p}ᶜ : Set ℕ) ↥WG = ⊥ := by
    have hzban : ((WG.subgroupOf HX) : Subgroup ↥HX).Normal :=
     Subgroup.normal_subgroupOf_of_le_normalizer (hzkj.trans hznp)
    exact zfa hzvo hzban hOp'HX
   have hzmh : (P.map H.subtype : Subgroup G) ≤ WG := by
    rw [hWGdef]
    calc
     (P.map H.subtype : Subgroup G) = ⁅P.map H.subtype, R₀⁆ := h321G.symm
     _ ≤ ⁅HX, R₀⁆ := Subgroup.commutator_mono hzvn le_rfl
   have hQp : IsPGroup p ↥((P.map H.subtype).subgroupOf WG) :=
    (hPp.map H.subtype).of_injective (Subgroup.subgroupOfEquivOfLe hzmh).toMonoidHom
     (Subgroup.subgroupOfEquivOfLe hzmh).injective
   have hzvp : (P.map H.subtype).subgroupOf WG ≤ Od.Is.Ch01.opCore p ↥WG :=
    zcn hplWG hOp'WG hQp
   set OpG : Subgroup G := (Od.Is.Ch01.opCore p ↥WG).map WG.subtype with hzod
   have hznq : (P.map H.subtype : Subgroup G) ≤ OpG := by
    rw [hzod]
    intro x hx
    exact ⟨⟨x, hzmh hx⟩, hzvp (Subgroup.mem_subgroupOf.mpr hx), rfl⟩
   have hOpGp : IsPGroup p ↥OpG := by
    rw [hzod]
    exact (Od.Is.Ch01.zs p ↥WG).map WG.subtype
   have hcomm_le : (⁅X, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) ≤ X ⊓ OpG := by
    rw [Subgroup.commutator_le]
    intro x hx q hq
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    ·
     have hqn := hXP hq
     rw [Subgroup.mem_normalizer_iff] at hqn
     have h2 : q * x⁻¹ * q⁻¹ ∈ X := (hqn x⁻¹).mp (X.inv_mem hx)
     have heq : ⁅x, q⁆ = x * (q * x⁻¹ * q⁻¹) := by
      rw [commutatorElement_def]; group
     rw [heq]
     exact X.mul_mem hx h2
    ·
     have hxn : x ∈ Subgroup.normalizer (OpG : Set G) := by
      rw [hzod]
      exact zj (hznp (hzyc hx))
     rw [Subgroup.mem_normalizer_iff] at hxn
     have h2 : x * q * x⁻¹ ∈ OpG := (hxn q).mp (hznq hq)
     have heq : ⁅x, q⁆ = (x * q * x⁻¹) * q⁻¹ := by
      rw [commutatorElement_def]
     rw [heq]
     exact OpG.mul_mem h2 (OpG.inv_mem (hznq hq))
   have hXp' : ¬ p ∣ Nat.card ↥X := by
    intro hd
    have h2 : Nat.card ↥X ∣ Nat.card ↥KG := Subgroup.card_dvd_of_le hXK
    rw [hKG, Subgroup.card_map_of_injective H.subtype_injective] at h2
    exact hzjj (hd.trans h2)
   have hinf_bot : X ⊓ OpG = ⊥ := by
    refine (Subgroup.disjoint_of_coprime_natCard ?_).eq_bot
    obtain ⟨k, hk⟩ := hOpGp.exists_card_eq
    rw [hk]
    exact Nat.Coprime.pow_right k (hp.coprime_iff_not_dvd.mpr hXp').symm
   rw [eq_bot_iff, ← hinf_bot]
   exact hcomm_le
  have hzim : R₀ ≤ Subgroup.normalizer (KG : Set G) := fun g hg =>
   za hK_inv (hR₀R hg)
  have hzin : (P.map H.subtype : Subgroup G) ≤ Subgroup.normalizer (KG : Set G) := by
   rintro _ ⟨x, hxP, rfl⟩
   have hxN : x ∈ N := hzjz hxP
   rw [hNdef] at hxN
   have h2 : H.subtype x ∈ (Subgroup.normalizer (K : Set ↥H)).map H.subtype :=
    Subgroup.mem_map_of_mem _ hxN
   rw [hKG]
   exact Subgroup.le_normalizer_map H.subtype h2
  have h313G : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) ≠ ⊥ := by
   intro hbot
   apply h313
   have hmap : (⁅K, P⁆ : Subgroup ↥H).map H.subtype
     = ⁅KG, (P.map H.subtype : Subgroup G)⁆ := by
    rw [Subgroup.map_commutator, hKG]
   have h3 : (⁅K, P⁆ : Subgroup ↥H).map H.subtype = (⊥ : Subgroup ↥H).map H.subtype := by
    rw [Subgroup.map_bot, hmap]
    exact hbot
   exact Subgroup.map_injective (Subgroup.subtype_injective H) h3
  have h323G : VG ⊔ KG ⊔ (P.map H.subtype) ⊔ R₀ = ⊤ := by
   by_contra hne
   exact h313G (h322 KG (le_refl KG) hzim hzin hne)
  have hzor : ∀ Y : Subgroup G, Y ≤ KG → R₀ ≤ Subgroup.normalizer (Y : Set G) →
    VG ⊔ Y ⊔ (P.map H.subtype) ⊔ R₀ = ⊤ → VG ⊔ Y ⊔ (P.map H.subtype) = H := by
   intro Y hYK hYR₀ htop
   have hzos : VG ⊔ Y ⊔ (P.map H.subtype) ≤ H :=
    sup_le (sup_le (Subgroup.map_subtype_le V) (hYK.trans hzjq))
     (Subgroup.map_subtype_le P)
   have hzre : R₀ ≤ Subgroup.normalizer
     ((VG ⊔ Y ⊔ (P.map H.subtype) : Subgroup G) : Set G) := by
    intro g hg
    have hgV : g ∈ Subgroup.normalizer (VG : Set G) := by
     rw [Subgroup.normalizer_eq_top]; trivial
    have hgP : g ∈ Subgroup.normalizer ((P.map H.subtype : Subgroup G) : Set G) :=
     za hP_inv (hR₀R hg)
    exact zbo (zbo hgV (hYR₀ hg)) hgP
   have hzbao : ((VG ⊔ Y ⊔ (P.map H.subtype) ⊔ R₀ : Subgroup G) : Set G)
     = ((VG ⊔ Y ⊔ (P.map H.subtype) : Subgroup G) : Set G) * (R₀ : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ hzre
   refine le_antisymm hzos ?_
   intro h hh
   have hmem : h ∈ ((VG ⊔ Y ⊔ (P.map H.subtype) ⊔ R₀ : Subgroup G) : Set G) := by
    rw [htop]; trivial
   rw [hzbao] at hmem
   obtain ⟨a, ha, r₀, hr₀, heq⟩ := hmem
   have hr₀H : r₀ ∈ H := by
    have h1 : r₀ = a⁻¹ * h := by rw [← heq]; group
    rw [h1]
    exact H.mul_mem (H.inv_mem (hzos ha)) hh
   have hr₀bot : r₀ ∈ H ⊓ R := ⟨hr₀H, hR₀R hr₀⟩
   rw [hcompl.disjoint.eq_bot, Subgroup.mem_bot] at hr₀bot
   rw [hr₀bot] at heq
   simp only [mul_one] at heq
   rwa [← heq]
  have h323H : VG ⊔ KG ⊔ (P.map H.subtype) = H :=
   hzor KG (le_refl KG) hzim h323G
  have hzvq : VG ⊔ KG ⊔ (P.map H.subtype) ≤ H := le_of_eq h323H
  have h323R : R = R₀ := by
   refine le_antisymm ?_ hR₀R
   intro x hx
   have hzrf : R₀ ≤ Subgroup.normalizer
     ((VG ⊔ KG ⊔ (P.map H.subtype) : Subgroup G) : Set G) := by
    intro g hg
    have hgV : g ∈ Subgroup.normalizer (VG : Set G) := by
     rw [Subgroup.normalizer_eq_top]; trivial
    have hgP : g ∈ Subgroup.normalizer ((P.map H.subtype : Subgroup G) : Set G) :=
     za hP_inv (hR₀R hg)
    exact zbo (zbo hgV (hzim hg)) hgP
   have hzbap : ((VG ⊔ KG ⊔ (P.map H.subtype) ⊔ R₀ : Subgroup G) : Set G)
     = ((VG ⊔ KG ⊔ (P.map H.subtype) : Subgroup G) : Set G) * (R₀ : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left _ _ hzrf
   have hmem : x ∈ ((VG ⊔ KG ⊔ (P.map H.subtype) ⊔ R₀ : Subgroup G) : Set G) := by
    rw [h323G]; trivial
   rw [hzbap] at hmem
   obtain ⟨a, ha, r₀, hr₀, heq⟩ := hmem
   have habot : a ∈ H ⊓ R := by
    refine ⟨hzvq ha, ?_⟩
    have h1 : a = x * r₀⁻¹ := by rw [← heq]; group
    rw [h1]
    exact R.mul_mem hx (R.inv_mem (hR₀R hr₀))
   rw [hcompl.disjoint.eq_bot, Subgroup.mem_bot] at habot
   rw [habot] at heq
   simp only [one_mul] at heq
   rwa [← heq]
  have hcop_KG_PG : ∀ Y : Subgroup G, Y ≤ KG →
    Nat.Coprime (Nat.card ↥Y) (Nat.card ↥(P.map H.subtype : Subgroup G)) := by
   intro Y hYK
   obtain ⟨k, hk⟩ := (hPp.map H.subtype).exists_card_eq
   rw [hk]
   refine Nat.Coprime.pow_right k (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_))
   intro hd
   have h3 : Nat.card ↥Y ∣ Nat.card ↥K := by
    have h4 : Nat.card ↥Y ∣ Nat.card ↥KG := Subgroup.card_dvd_of_le hYK
    rwa [hKG, Subgroup.card_map_of_injective H.subtype_injective] at h4
   exact hzjj (hd.trans h3)
  have hzmo : ∀ Y : Subgroup G, Y ≤ KG →
    Disjoint Y (P.map H.subtype : Subgroup G) := fun Y hYK =>
   Subgroup.disjoint_of_coprime_natCard (hcop_KG_PG Y hYK)
  have hzyd : ∀ Y : Subgroup G, Y ≤ KG →
    Disjoint VG (Y ⊔ (P.map H.subtype) : Subgroup G) := by
   intro Y hYK
   have hNG : Y ⊔ (P.map H.subtype) ≤ N.map H.subtype :=
    sup_le (hYK.trans (by rw [hKG]; exact Subgroup.map_mono hzja))
     (Subgroup.map_mono hzjz)
   have hVN : VG ⊓ N.map H.subtype = ⊥ := by
    rw [hVG, ← Subgroup.map_inf _ _ H.subtype H.subtype_injective, hzka,
     Subgroup.map_bot]
   exact (disjoint_iff.mpr hVN).mono_right hNG
  have hcard_VYP : ∀ Y : Subgroup G, Y ≤ KG →
    (P.map H.subtype : Subgroup G) ≤ Subgroup.normalizer (Y : Set G) →
    Nat.card ↥(VG ⊔ Y ⊔ (P.map H.subtype) : Subgroup G)
     = Nat.card ↥VG * (Nat.card ↥Y * Nat.card ↥(P.map H.subtype : Subgroup G)) := by
   intro Y hYK hYP
   rw [sup_assoc, zh
     (by rw [Subgroup.normalizer_eq_top]; exact le_top) (hzyd Y hYK),
    zh hYP (hzmo Y hYK)]
  have h322' : ∀ X : Subgroup G, X ≤ KG → X ≠ KG →
    R₀ ≤ Subgroup.normalizer (X : Set G) →
    (P.map H.subtype : Subgroup G) ≤ Subgroup.normalizer (X : Set G) →
    (⁅X, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) = ⊥ := by
   intro X hXK hXne hXR₀ hXP
   refine h322 X hXK hXR₀ hXP ?_
   intro htop
   apply hXne
   have hH_eq := hzor X hXK hXR₀ htop
   have h1 := hcard_VYP X hXK hXP
   have h2 := hcard_VYP KG (le_refl KG) hzin
   rw [hH_eq] at h1
   rw [h323H] at h2
   have h3 := h1.symm.trans h2
   have h4 := Nat.eq_of_mul_eq_mul_left Nat.card_pos h3
   have hX_eq := Nat.eq_of_mul_eq_mul_right Nat.card_pos h4
   exact Subgroup.eq_of_le_of_card_ge hXK hX_eq.ge
  have h16bKP : (⁅⁅KG, (P.map H.subtype : Subgroup G)⁆, P.map H.subtype⁆ : Subgroup G)
    = ⁅KG, (P.map H.subtype : Subgroup G)⁆ := by
   set KP : Subgroup G := KG ⊔ (P.map H.subtype) with hKPdef
   have hzot : KG ≤ KP := by rw [hKPdef]; exact le_sup_left
   have hzou : (P.map H.subtype : Subgroup G) ≤ KP := by
    rw [hKPdef]; exact le_sup_right
   have hzbaq : KP ≤ Subgroup.normalizer (KG : Set G) := by
    rw [hKPdef]
    exact sup_le Subgroup.le_normalizer hzin
   have : ((KG.subgroupOf KP) : Subgroup ↥KP).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hzbaq
   have hcop : Nat.Coprime (Nat.card ↥(KG.subgroupOf KP))
     (Nat.card ↥((P.map H.subtype).subgroupOf KP)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzot).toEquiv,
     Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzou).toEquiv]
    exact hcop_KG_PG KG (le_refl KG)
   have h2 := zdf (KG.subgroupOf KP)
    ((P.map H.subtype).subgroupOf KP) hcop
   have hKmap : (KG.subgroupOf KP).map KP.subtype = KG := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hzot]
   have hPmap : ((P.map H.subtype).subgroupOf KP).map KP.subtype = P.map H.subtype := by
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hzou]
   have h3 := congrArg (Subgroup.map KP.subtype) h2
   simp only [Subgroup.map_commutator] at h3
   rw [hKmap, hPmap] at h3
   exact h3
  have h324 : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) = KG := by
   by_contra hne24
   have hle : (⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) ≤ KG := by
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    have hg₂n := hzin hg₂
    rw [Subgroup.mem_normalizer_iff] at hg₂n
    have h2 : g₂ * g₁⁻¹ * g₂⁻¹ ∈ KG := (hg₂n g₁⁻¹).mp (KG.inv_mem hg₁)
    have heq : ⁅g₁, g₂⁆ = g₁ * (g₂ * g₁⁻¹ * g₂⁻¹) := by
     rw [commutatorElement_def]; group
    rw [heq]
    exact KG.mul_mem hg₁ h2
   have hR₀inv : R₀ ≤ Subgroup.normalizer
     ((⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) : Set G) := fun g hg =>
    zgy (hzim hg)
     (za hP_inv (hR₀R hg))
   have hPinv : (P.map H.subtype : Subgroup G) ≤ Subgroup.normalizer
     ((⁅KG, (P.map H.subtype : Subgroup G)⁆ : Subgroup G) : Set G) :=
    zd KG (P.map H.subtype)
   have hbot := h322' _ hle hne24 hR₀inv hPinv
   rw [h16bKP] at hbot
   exact h313G hbot
  have hzbck : Group.IsNilpotent ↥KG := by
   have e1 := Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
   have e2 := Subgroup.subgroupOfEquivOfLe hzja
   have : Group.IsNilpotent ↥(K.subgroupOf N) := by
    rw [hzjo]
    infer_instance
   refine Group.nilpotent_of_surjective (e1.toMonoidHom.comp e2.toMonoidHom) ?_
   rw [MonoidHom.coe_comp]
   exact e1.surjective.comp e2.surjective
  obtain ⟨q, hq_prime, hq_ne_p, hq_ne_r, hKGq⟩ :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ≠ r ∧ IsPGroup q ↥KG := by
   have hzlr : KG ≠ ⊥ := by
    intro hbot
    apply h313G
    rw [hbot, Subgroup.commutator_bot_left]
   have hcard_ne : Nat.card ↥KG ≠ 1 := fun h =>
    hzlr (Subgroup.eq_bot_of_card_eq _ h)
   obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hcard_ne
   have : Fact q.Prime := ⟨hq_prime⟩
   have hKGK : Nat.card ↥KG = Nat.card ↥K := by
    rw [hKG, Subgroup.card_map_of_injective H.subtype_injective]
   refine ⟨q, hq_prime, ?_, ?_, ?_⟩
   ·
    intro hqp
    have h2 : q ∣ Nat.card ↥K := hKGK ▸ hq_dvd
    exact hzjj (hqp ▸ h2)
   ·
    intro hqr
    have h2 : q ∣ Nat.card ↥K := hKGK ▸ hq_dvd
    exact hr_ndvd_K (hqr ▸ h2)
   ·
    by_contra hnotq
    apply h313G
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    have hproper : ∀ ℓ : (Nat.card ↥KG).primeFactors,
      (Od.Is.Ch01.opCore (ℓ : ℕ) ↥KG).map KG.subtype ≠ KG := by
     intro ℓ heq
     have : Fact (ℓ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors ℓ.2⟩
     have h2 : Nat.card ↥((Od.Is.Ch01.opCore (ℓ : ℕ) ↥KG).map KG.subtype)
       = Nat.card ↥(Od.Is.Ch01.opCore (ℓ : ℕ) ↥KG) :=
      Subgroup.card_map_of_injective (Subgroup.subtype_injective KG)
     rw [heq] at h2
     obtain ⟨m, hm⟩ :=
      (Od.Is.Ch01.zs (ℓ : ℕ) ↥KG).exists_card_eq
     have hKℓ : IsPGroup (ℓ : ℕ) ↥KG := IsPGroup.of_card (h2.trans hm)
     obtain ⟨m', hm'⟩ := hKℓ.exists_card_eq
     have hq_eq : q = (ℓ : ℕ) :=
      (Nat.prime_dvd_prime_iff_eq hq_prime (Nat.prime_of_mem_primeFactors ℓ.2)).mp
       (hq_prime.dvd_of_dvd_pow (hm' ▸ hq_dvd))
     exact hnotq (hq_eq ▸ hKℓ)
    have hzye : ∀ ℓ : (Nat.card ↥KG).primeFactors,
      (Od.Is.Ch01.opCore (ℓ : ℕ) ↥KG).map KG.subtype
       ≤ Subgroup.centralizer ((P.map H.subtype : Subgroup G) : Set G) := by
     intro ℓ
     have : Fact (ℓ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors ℓ.2⟩
     refine Subgroup.commutator_eq_bot_iff_le_centralizer.mp ?_
     refine h322' _ (Subgroup.map_subtype_le _) (hproper ℓ) ?_ ?_
     ·
      exact fun g hg => zj (hzim hg)
     ·
      exact fun g hg => zj (hzin hg)
    have hfit_top : Od.Is.Ch01.fitting ↥KG = ⊤ := by
     refine le_antisymm le_top ?_
     have : Group.IsNilpotent ↥(⊤ : Subgroup ↥KG) :=
      Group.nilpotent_of_surjective (Subgroup.topEquiv (G := ↥KG)).symm.toMonoidHom
       (Subgroup.topEquiv (G := ↥KG)).symm.surjective
     exact Od.Is.Ch01.zbh
    have hC : ∀ y : ↥KG, y ∈ (⨆ ℓ : (Nat.card ↥KG).primeFactors,
      Od.Is.Ch01.opCore (ℓ : ℕ) ↥KG : Subgroup ↥KG) →
      (y : G) ∈ Subgroup.centralizer ((P.map H.subtype : Subgroup G) : Set G) := by
     intro y hy
     exact Subgroup.iSup_induction
      (C := fun w : ↥KG => (w : G) ∈ Subgroup.centralizer
       ((P.map H.subtype : Subgroup G) : Set G))
      (fun ℓ : (Nat.card ↥KG).primeFactors => Od.Is.Ch01.opCore (ℓ : ℕ) ↥KG)
      hy (fun ℓ z hz => hzye ℓ ⟨z, hz, rfl⟩)
      (by simp)
      (fun z w hz hw => by
       change (z : G) * (w : G) ∈ _
       exact Subgroup.mul_mem _ hz hw)
    intro x hx
    refine hC ⟨x, hx⟩ ?_
    rw [← Od.Is.Ch01.zby, hfit_top]
    trivial
  have hzju : (P.map H.subtype : Subgroup G) ⊔ R₀ ≤ Subgroup.normalizer (KG : Set G) :=
   sup_le hzin hzim
  set A : Subgroup G := (P.map H.subtype) ⊔ R₀ with hAdef
  set φA : ↥A →* MulAut ↥KG :=
   KG.normalizerMonoidHom.comp (Subgroup.inclusion hzju) with hφA
  have hφA_val : ∀ (a : ↥A) (k : ↥KG),
    ((φA a k : ↥KG) : G) = (a : G) * (k : G) * (a : G)⁻¹ := fun a k => rfl
  have hAcard : Nat.card ↥A
    = Nat.card ↥(P.map H.subtype : Subgroup G) * Nat.card ↥R₀ := by
   rw [hAdef]
   exact zh
    (fun g hg => za hP_inv (hR₀R hg))
    (hcompl.disjoint.mono (Subgroup.map_subtype_le P) hR₀R)
  obtain ⟨hzkn, hK_exp⟩ : IsSpecial q ↥KG ∧ Monoid.exponent ↥KG = q := by
   have : Fact q.Prime := ⟨hq_prime⟩
   have hzlr : KG ≠ ⊥ := by
    intro hbot
    apply h313G
    rw [hbot, Subgroup.commutator_bot_left]
   have hq_dvd_KG : q ∣ Nat.card ↥KG := by
    obtain ⟨m, hm⟩ := hKGq.exists_card_eq
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    ·
     exact absurd (Subgroup.eq_bot_of_card_eq _ (by rw [hm, hm0, pow_zero])) hzlr
    ·
     rw [hm]
     exact dvd_pow_self q hmpos.ne'
   have hq_odd : Odd q := by
    rcases hq_prime.eq_two_or_odd' with h2 | hodd_q
    ·
     exfalso
     have h3 : (2 : ℕ) ∣ Nat.card G :=
      (h2 ▸ hq_dvd_KG).trans (Subgroup.card_subgroup_dvd_card KG)
     rcases hodd with ⟨t, ht⟩
     omega
    ·
     exact hodd_q
   have hCop : Nat.Coprime (Nat.card ↥A) (Nat.card ↥KG) := by
    rw [hAcard]
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, ?_⟩
    ·
     exact (hcop_KG_PG KG (le_refl KG)).symm
    ·
     rw [hr_card]
     refine (Nat.Prime.coprime_iff_not_dvd hr_prime).mpr ?_
     intro hd
     apply hr_ndvd_K
     have hKGK : Nat.card ↥KG = Nat.card ↥K := by
      rw [hKG, Subgroup.card_map_of_injective H.subtype_injective]
     exact hKGK ▸ hd
   obtain ⟨ψ₀, hψ₀P, k₀, hk₀K, hψ₀k₀⟩ :
     ∃ ψ₀ ∈ (P.map H.subtype : Subgroup G), ∃ k₀ ∈ KG, ψ₀ * k₀ * ψ₀⁻¹ ≠ k₀ := by
    by_contra hall
    push Not at hall
    apply h313G
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    rw [Subgroup.mem_bot]
    have h2 := hall g₂ hg₂ g₁ hg₁
    have h3 : g₂ * g₁ = g₁ * g₂ := by
     calc
      g₂ * g₁ = (g₂ * g₁ * g₂⁻¹) * g₂ := by group
      _ = g₁ * g₂ := by rw [h2]
    rw [commutatorElement_def,
     show g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = (g₁ * g₂) * (g₂ * g₁)⁻¹ by group, ← h3]
    group
   have hψ₀A : ψ₀ ∈ A := by rw [hAdef]; exact Subgroup.mem_sup_left hψ₀P
   have hψ_nt : ¬ ∀ g : ↥KG, φA ⟨ψ₀, hψ₀A⟩ g = g := by
    intro hall
    apply hψ₀k₀
    have h2 := congrArg Subtype.val (hall ⟨k₀, hk₀K⟩)
    rw [hφA_val] at h2
    exact h2
   obtain ⟨Q, hQ_inv, hQ_nt, hzjm, hQ_exp, _⟩ :=
    Od.BG.Ch1.S04.zbd
     hq_odd φA hKGq hCop hψ_nt
   have hQ_top : Q = ⊤ := by
    by_contra hQne
    have hzvr : Q.map KG.subtype ≠ KG := by
     intro heq
     apply hQne
     have h2 : Q.map KG.subtype = (⊤ : Subgroup ↥KG).map KG.subtype := by
      rw [heq, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
     exact Subgroup.map_injective (Subgroup.subtype_injective KG) h2
    have hQR₀ : R₀ ≤ Subgroup.normalizer ((Q.map KG.subtype : Subgroup G) : Set G) := by
     intro g hg
     have hgA : g ∈ A := by rw [hAdef]; exact Subgroup.mem_sup_right hg
     exact zbv hQ_inv (hφA_val ⟨g, hgA⟩)
    have hQP : (P.map H.subtype : Subgroup G)
      ≤ Subgroup.normalizer ((Q.map KG.subtype : Subgroup G) : Set G) := by
     intro g hg
     have hgA : g ∈ A := by rw [hAdef]; exact Subgroup.mem_sup_left hg
     exact zbv hQ_inv (hφA_val ⟨g, hgA⟩)
    have hbot := h322' (Q.map KG.subtype) (Subgroup.map_subtype_le Q) hzvr hQR₀ hQP
    obtain ⟨g0, hg0Q, hg0ne⟩ := hQ_nt
    apply hg0ne
    have hcent : (Q.map KG.subtype : Subgroup G)
      ≤ Subgroup.centralizer ((P.map H.subtype : Subgroup G) : Set G) :=
     Subgroup.commutator_eq_bot_iff_le_centralizer.mp hbot
    have h2 := Subgroup.mem_centralizer_iff.mp (hcent ⟨g0, hg0Q, rfl⟩) ψ₀ hψ₀P
    apply Subtype.ext
    rw [hφA_val]
    change ψ₀ * (KG.subtype g0) * ψ₀⁻¹ = KG.subtype g0
    rw [mul_inv_eq_iff_eq_mul]
    exact h2
   constructor
   ·
    exact IsSpecial.of_mulEquiv (Subgroup.topEquiv (G := ↥KG)) (hQ_top ▸ hzjm)
   ·
    exact (Monoid.exponent_eq_of_mulEquiv (Subgroup.topEquiv (G := ↥KG))).symm.trans
     (hQ_top ▸ hQ_exp)
  have h327 : (P.map H.subtype : Subgroup G) ⊓ Subgroup.centralizer (KG : Set G) = ⊥ := by
   rw [eq_bot_iff]
   rintro x ⟨hxP, hxC⟩
   obtain ⟨xh, hxhP, rfl⟩ := hxP
   have hxhC : xh ∈ Subgroup.centralizer (K : Set ↥H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have hkKG : (H.subtype k) ∈ KG := by
     rw [hKG]
     exact ⟨k, hk, rfl⟩
    have h2 := Subgroup.mem_centralizer_iff.mp hxC (H.subtype k) hkKG
    exact Subtype.ext (by simpa using h2)
   have hmem : (H.subtype xh) ∈ KG ⊓ (P.map H.subtype : Subgroup G) :=
    ⟨by rw [hKG]; exact ⟨xh, h316 hxhC, rfl⟩, ⟨xh, hxhP, rfl⟩⟩
   rw [(hzmo KG (le_refl KG)).eq_bot] at hmem
   exact hmem
  have h328 : A ⊓ Subgroup.centralizer (KG : Set G) = ⊥ := by
   by_contra hne
   obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd
    (fun h1 => hne (Subgroup.eq_bot_of_card_eq _ h1))
   have : Fact ℓ.Prime := ⟨hℓ_prime⟩
   obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' ℓ hℓ_dvd
   have hyMem := Subgroup.mem_inf.mp y.2
   have hy_ordG : orderOf ((y : G)) = ℓ := by
    rw [← hy_ord]
    exact orderOf_injective (A ⊓ Subgroup.centralizer (KG : Set G)).subtype
     (Subgroup.subtype_injective _) y
   have hℓ_pr : ℓ = p ∨ ℓ = r := by
    have h3 : ℓ ∣ Nat.card ↥A :=
     hℓ_dvd.trans (Subgroup.card_dvd_of_le inf_le_left)
    rw [hAcard] at h3
    rcases (Nat.Prime.dvd_mul hℓ_prime).mp h3 with h4 | h4
    ·
     left
     obtain ⟨k, hk⟩ := (hPp.map H.subtype).exists_card_eq
     rw [hk] at h4
     exact (Nat.prime_dvd_prime_iff_eq hℓ_prime hp).mp (hℓ_prime.dvd_of_dvd_pow h4)
    ·
     right
     rw [hr_card] at h4
     exact (Nat.prime_dvd_prime_iff_eq hℓ_prime hr_prime).mp h4
   have hziz : (P.map H.subtype : Subgroup G) ≤ A := by
    rw [hAdef]; exact le_sup_left
   have hzio : R₀ ≤ A := by
    rw [hAdef]; exact le_sup_right
   rcases hℓ_pr with hℓeq | hℓeq <;> rw [hℓeq] at hy_ordG
   ·
    have hzmf : A ≤ Subgroup.normalizer
      ((P.map H.subtype : Subgroup G) : Set G) := by
     rw [hAdef]
     exact sup_le Subgroup.le_normalizer
      (fun g hg => za hP_inv (hR₀R hg))
    have hzxj : (((P.map H.subtype).subgroupOf A) : Subgroup ↥A).Normal :=
     Subgroup.normal_subgroupOf_of_le_normalizer hzmf
    have hPGpos : 0 < Nat.card ↥(P.map H.subtype : Subgroup G) := Nat.card_pos
    have hquot_card : Nat.card
      (↥A ⧸ (((P.map H.subtype).subgroupOf A) : Subgroup ↥A)) = r := by
     have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (((P.map H.subtype).subgroupOf A) : Subgroup ↥A)
     rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hziz).toEquiv] at h2
     have h3 : Nat.card (↥A ⧸ (((P.map H.subtype).subgroupOf A) : Subgroup ↥A))
       * Nat.card ↥(P.map H.subtype : Subgroup G)
       = r * Nat.card ↥(P.map H.subtype : Subgroup G) := by
      rw [← h2, hAcard, hr_card, mul_comm]
     exact Nat.eq_of_mul_eq_mul_right hPGpos h3
    set yA : ↥A := ⟨(y : G), hyMem.1⟩ with hyAdef
    have hyA_ord : orderOf yA = p := by
     rw [← hy_ordG]
     exact (orderOf_injective A.subtype (Subgroup.subtype_injective A) yA).symm
    have himg : (QuotientGroup.mk' (((P.map H.subtype).subgroupOf A) : Subgroup ↥A)) yA
      = 1 := by
     have h4 : orderOf ((QuotientGroup.mk'
       (((P.map H.subtype).subgroupOf A) : Subgroup ↥A)) yA) ∣ p := by
      rw [← hyA_ord]
      exact orderOf_map_dvd _ _
     have h5 : orderOf ((QuotientGroup.mk'
       (((P.map H.subtype).subgroupOf A) : Subgroup ↥A)) yA) ∣ r := by
      rw [← hquot_card]
      exact orderOf_dvd_natCard _
     rcases (Nat.dvd_prime hp).mp h4 with h6 | h6
     ·
      exact orderOf_eq_one_iff.mp h6
     ·
      exfalso
      rw [h6] at h5
      exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr_prime).mp h5)
    have hyPG : (y : G) ∈ (P.map H.subtype : Subgroup G) := by
     rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at himg
     exact Subgroup.mem_subgroupOf.mp himg
    have hybot : (y : G) ∈ (P.map H.subtype : Subgroup G)
      ⊓ Subgroup.centralizer (KG : Set G) := ⟨hyPG, hyMem.2⟩
    rw [h327, Subgroup.mem_bot] at hybot
    rw [hybot, orderOf_one] at hy_ordG
    exact hp.one_lt.ne' hy_ordG.symm
   ·
    have : Fact r.Prime := ⟨hr_prime⟩
    set yA : ↥A := ⟨(y : G), hyMem.1⟩ with hyAdef
    have hyA_ord : orderOf yA = r := by
     rw [← hy_ordG]
     exact (orderOf_injective A.subtype (Subgroup.subtype_injective A) yA).symm
    have hfact : (Nat.card ↥A).factorization r = 1 := by
     obtain ⟨k, hk⟩ := (hPp.map H.subtype).exists_card_eq
     rw [hAcard, hk, hr_card, Nat.factorization_mul (pow_ne_zero k hp.ne_zero)
      hr_prime.ne_zero, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_apply, if_neg hpr, hr_prime.factorization_self]
    have hYcard : Nat.card ↥(Subgroup.zpowers yA)
      = r ^ (Nat.card ↥A).factorization r := by
     rw [hfact, pow_one, Nat.card_zpowers, hyA_ord]
    have hzbar : Nat.card ↥(R₀.subgroupOf A)
      = r ^ (Nat.card ↥A).factorization r := by
     rw [hfact, pow_one]
     exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzio).toEquiv).trans hr_card
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq ↥A
     (Sylow.ofCard (Subgroup.zpowers yA) hYcard)
     (Sylow.ofCard (R₀.subgroupOf A) hzbar)
    have ha2 : MulAut.conj a • (Subgroup.zpowers yA) = R₀.subgroupOf A := by
     have h2 := congrArg (fun S : Sylow r ↥A => (S : Subgroup ↥A)) ha
     simpa [Sylow.smul_def, Sylow.pointwise_smul_def, Sylow.coe_ofCard] using h2
    have hzbas : R₀ ≤ Subgroup.centralizer (KG : Set G) := by
     intro r₀ hr₀
     have hr₀A : r₀ ∈ A := hzio hr₀
     have hr₀mem : (⟨r₀, hr₀A⟩ : ↥A) ∈ MulAut.conj a • (Subgroup.zpowers yA) := by
      rw [ha2]
      exact Subgroup.mem_subgroupOf.mpr hr₀
     rw [Subgroup.mem_smul_pointwise_iff_exists] at hr₀mem
     obtain ⟨s, hs, hseq⟩ := hr₀mem
     have hsC : (s : G) ∈ Subgroup.centralizer (KG : Set G) := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hs
      have h3 : (s : G) = (y : G) ^ n := by
       rw [← hn, Subgroup.coe_zpow]
      rw [h3]
      exact Subgroup.zpow_mem _ hyMem.2 n
     have hseq2 : r₀ = (a : G) * (s : G) * (a : G)⁻¹ := by
      have h4 := congrArg Subtype.val hseq
      simp only [MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_mul,
       Subgroup.coe_inv] at h4
      exact h4.symm
     rw [Subgroup.mem_centralizer_iff]
     intro k hk
     have hk2 : (a : G)⁻¹ * k * (a : G) ∈ KG := by
      have h5 : (a : G)⁻¹ ∈ Subgroup.normalizer (KG : Set G) :=
       hzju (A.inv_mem a.2)
      rw [Subgroup.mem_normalizer_iff] at h5
      have h6 := (h5 k).mp hk
      rwa [inv_inv] at h6
     have h7 := Subgroup.mem_centralizer_iff.mp hsC _ hk2
     rw [hseq2]
     calc
      k * ((a : G) * (s : G) * (a : G)⁻¹)
       = (a : G) * ((a : G)⁻¹ * k * (a : G) * (s : G)) * (a : G)⁻¹ := by group
      _ = (a : G) * ((s : G) * ((a : G)⁻¹ * k * (a : G))) * (a : G)⁻¹ := by rw [h7]
      _ = ((a : G) * (s : G) * (a : G)⁻¹) * k := by group
    apply h317
    intro k hk
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    exact (Subgroup.mem_centralizer_iff.mp (hzbas hg) k hk).symm
  have hzln : R₀ ≤ Subgroup.normalizer ((P.map H.subtype : Subgroup G) : Set G) :=
   fun _g hg => za hP_inv (hR₀R hg)
  have hdisjPR : Disjoint (P.map H.subtype : Subgroup G) R₀ :=
   hcompl.disjoint.mono (Subgroup.map_subtype_le P) hR₀R
  exact zhp hp hq_prime hr_prime hq_ne_p hq_ne_r hpr hodd hVG hKG hZ
   hzip hzjc hzir h314C hCHV hPp hr_card hKGq hzkn hK_exp hAdef φA
   hφA_val hAcard hzju h311 h313G h317 hzit hziq hdisjKR h318 h319 h321G
   h322' h323G h324 h328 hzim hzin hzln hdisjPR
theorem thm36
  {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (hodd : Odd (Nat.card G))
  {H R : Subgroup G} [H.Normal] (hcompl : Subgroup.IsComplement' H R)
  (hHall : Nat.Coprime (Nat.card ↥H) (Nat.card ↥R))
  {R₀ : Subgroup G} (hR₀R : R₀ ≤ R) (hR₀p : ∃ r : ℕ, r.Prime ∧ Nat.card ↥R₀ = r)
  (hZ : Od.GroupTheory.IsZGroup ↥(H ⊓ Subgroup.centralizer (R₀ : Set G)))
  {p : ℕ} (hp : p.Prime) :
  hasPLengthOne p ↥(⁅H, R⁆ : Subgroup G) :=
 thm36_aux (Nat.card G) hodd hcompl hHall hR₀R hR₀p hZ hp rfl
end Od.BG.Ch1.S03f
end
namespace OMA
theorem zii {D : Type*} [Group D] {a b z : D} (hz : ∀ g, z * g = g * z)
  (h : b * a = a * b * z) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n * z ^ (n * (n - 1) / 2) := by
 have hz' : ∀ (k : ℕ) (g : D), z ^ k * g = g * z ^ k := fun k g =>
  (Commute.pow_left (show Commute z g from hz g) k)
 have h1 : ∀ n : ℕ, b ^ n * a = a * b ^ n * z ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
   calc
    b ^ (n + 1) * a = b ^ n * (b * a) := by rw [pow_succ, mul_assoc]
    _ = (b ^ n * a) * b * z := by rw [h]; simp only [mul_assoc]
    _ = a * b ^ n * (z ^ n * b) * z := by rw [ih]; simp only [mul_assoc]
    _ = a * b ^ (n + 1) * z ^ (n + 1) := by rw [hz']; simp only [pow_succ, mul_assoc]
 induction n with
 | zero => simp
 | succ n ih =>
  have ht : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
   rw [← Finset.sum_range_id_mul_two, ← Finset.sum_range_id_mul_two,
    Nat.mul_div_cancel _ two_pos, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ, add_comm]
  calc
   (a * b) ^ (n + 1) = a ^ n * b ^ n * (z ^ (n * (n - 1) / 2) * (a * b)) := by
     rw [pow_succ, ih]; simp only [mul_assoc]
   _ = a ^ n * (b ^ n * a) * b * z ^ (n * (n - 1) / 2) := by rw [hz']; simp only [mul_assoc]
   _ = a ^ n * a * b ^ n * (z ^ n * b) * z ^ (n * (n - 1) / 2) := by
     rw [h1]; simp only [mul_assoc]
   _ = _ := by rw [hz', ht, pow_add z, pow_succ a, pow_succ b]; simp only [mul_assoc]

end OMA
theorem OMA.cycOdd : ∀ (n : ℕ) (P : Type) [Group P] [Finite P] (p : ℕ), Nat.card P = n → p.Prime → IsPGroup p P →
  p ≠ 2 → (∀ a b : P, a ^ p = 1 → b ^ p = 1 → a * b = b * a → a ≠ 1 → b ∈ Subgroup.zpowers a) → IsCyclic P := by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
 intro P _ _ p hn hp hP hp2 hU
 haveI : Fact p.Prime := ⟨hp⟩
 by_contra hnc
 have hgen : ∀ a : P, Subgroup.zpowers a ⊔ frattini P ≠ ⊤ := by
  intro a h
  have h1 := frattini_nongenerating h
  exact hnc ⟨a, fun x => (h1 ▸ Subgroup.mem_top x : x ∈ Subgroup.zpowers a)⟩
 have hcom : ∀ K : Subgroup P, K ≠ ⊤ → ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
  intro K hK a ha b hb
  have hlt : Nat.card K < n := by
   rw [← hn]
   exact lt_of_le_of_ne (Subgroup.card_le_card_group K) (fun h => hK (Subgroup.eq_top_of_card_eq K h))
  have hc := ih _ hlt K p rfl hp (hP.to_subgroup K) hp2 (by
   intro x y hx hy hxy hx1
   obtain ⟨k, hk⟩ := hU x y (by simpa using congrArg Subtype.val hx)
    (by simpa using congrArg Subtype.val hy) (by simpa using congrArg Subtype.val hxy)
    (fun h => hx1 (Subtype.ext h))
   exact ⟨k, Subtype.ext (by simpa using hk)⟩)
  exact congrArg Subtype.val ((IsCyclic.isMulCommutative (α := K)).is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
 have hcen : ∀ m ∈ frattini P, ∀ a : P, m * a = a * m := fun m hm a =>
  hcom _ (hgen a) m (Subgroup.mem_sup_right hm) a (Subgroup.mem_sup_left (Subgroup.mem_zpowers a))
 have hpow : ∀ x : P, x ^ p ∈ frattini P := fun x => Od.Is.Ch04.zdp hP x
 have hcm : ∀ a b : P, b⁻¹ * a⁻¹ * b * a ∈ frattini P := by
  intro a b
  refine Od.Is.Ch04.zbn hP ?_
  have h := Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹)
  rw [commutatorElement_def, inv_inv, inv_inv] at h
  exact h
 have hmul : ∀ a b : P, (a * b) ^ p = a ^ p * b ^ p := by
  intro a b
  have hz := hcen _ (hcm a b)
  have h1 : (b⁻¹ * a⁻¹ * b * a) ^ p = 1 := by
   have h2 : a⁻¹ * b * a = b * (b⁻¹ * a⁻¹ * b * a) := by group
   have h3 : (a⁻¹ * b * a) ^ p = b ^ p := by
    have h4 := conj_pow (a := a⁻¹) (b := b) (i := p)
    rw [inv_inv] at h4
    rw [h4, mul_assoc, hcen _ (hpow b) a, inv_mul_cancel_left]
   rw [h2, (show Commute b (b⁻¹ * a⁻¹ * b * a) from (hz b).symm).mul_pow] at h3
   exact mul_eq_left.mp h3
  have h5 := OMA.zii hz (show b * a = a * b * (b⁻¹ * a⁻¹ * b * a) by group) p
  obtain ⟨k, hk⟩ : p ∣ p * (p - 1) / 2 := by
   have ho := hp.odd_of_ne_two hp2
   obtain ⟨t, ht⟩ := ho
   exact ⟨t, by rw [show p - 1 = 2 * t by omega, show p * (2 * t) = 2 * (p * t) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]⟩
  rw [h5, hk, pow_mul, h1, one_pow, mul_one]
 let f : P →* P := MonoidHom.mk' (fun x => x ^ p) hmul
 have hr : f.range ≤ frattini P := by
  rintro _ ⟨x, rfl⟩
  exact hpow x
 have hk : Nat.card f.ker ≤ p := by
  by_cases h : ∃ a : P, a ^ p = 1 ∧ a ≠ 1
  ·
   obtain ⟨a, ha, ha1⟩ := h
   obtain ⟨z, hz, hz1⟩ : ∃ z : P, (z ^ p = 1 ∧ z ≠ 1) ∧ ∀ g, z * g = g * z := by
    haveI : Nontrivial P := ⟨a, 1, ha1⟩
    haveI := hP.center_nontrivial
    obtain ⟨c, hc⟩ := (hP.to_subgroup (Subgroup.center P)).exists_card_eq
    have hd : p ∣ Nat.card (Subgroup.center P) := by
     have := (hP.to_subgroup (Subgroup.center P)).card_eq_or_dvd
     rcases this with h | h
     ·
      exact absurd h (Finite.one_lt_card).ne'
     ·
      exact h
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
    refine ⟨z, ⟨?_, ?_⟩, fun g => (Subgroup.mem_center_iff.mp z.2 g).symm⟩
    ·
     have := pow_orderOf_eq_one z
     rw [hz] at this
     simpa using congrArg Subtype.val this
    ·
     intro h
     have h2 : z = 1 := Subtype.ext h
     rw [h2, orderOf_one] at hz
     exact hp.one_lt.ne hz
   have hle : f.ker ≤ Subgroup.zpowers z := fun b hb => hU z b hz.1 hb (hz1 b) hz.2
   refine (Subgroup.card_le_of_le hle).trans ?_
   rw [Nat.card_zpowers]
   exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hz.1)
  ·
   push_neg at h
   have : f.ker = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr h
   rw [this, Subgroup.card_bot]
   exact hp.one_lt.le
 have hi : (frattini P).index ≤ p := by
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker] at h1
  have h2 := (frattini P).card_mul_index
  have h3 := Subgroup.card_le_of_le hr
  have h4 : 0 < Nat.card (frattini P) := Nat.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ h4
  calc
   _ = Nat.card P := h2
   _ = Nat.card f.ker * Nat.card f.range := h1.symm
   _ ≤ p * Nat.card (frattini P) := Nat.mul_le_mul hk h3
   _ = _ := mul_comm _ _
 have hne : frattini P ≠ ⊤ := fun h => hgen 1 (by rw [h, sup_top_eq])
 obtain ⟨a, ha⟩ : ∃ a, a ∉ frattini P := by
  by_contra h
  push_neg at h
  exact hne ((Subgroup.eq_top_iff' _).mpr h)
 have hlt : frattini P < Subgroup.zpowers a ⊔ frattini P :=
  lt_of_le_of_ne le_sup_right (fun h => ha (h ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers a)))
 obtain ⟨j, hj⟩ := (hP.index (Subgroup.zpowers a ⊔ frattini P))
 have h6 := Subgroup.relIndex_mul_index hlt.le
 have h7 : (frattini P).relIndex (Subgroup.zpowers a ⊔ frattini P) ≠ 1 := fun h =>
  absurd (Subgroup.relIndex_eq_one.mp h) (not_le_of_gt hlt)
 have h8 : (frattini P).relIndex (Subgroup.zpowers a ⊔ frattini P) ≠ 0 := fun h => by
  rw [h, zero_mul] at h6
  exact Subgroup.index_ne_zero_of_finite h6.symm
 rcases Nat.eq_zero_or_pos j with rfl | hj0
 ·
  exact hgen a (Subgroup.index_eq_one.mp (by simpa using hj))
 ·
  have h9 : p ≤ (Subgroup.zpowers a ⊔ frattini P).index := by
   rw [hj]
   exact Nat.le_self_pow hj0.ne' p
  have h10 : 2 * p ≤ (frattini P).index := by
   rw [← h6]
   exact Nat.mul_le_mul (by omega) h9
  have := hp.pos
  omega
open scoped commutatorElement in
theorem OMA.main36 (G : Type) [Group G] [Finite G] (hs : Group.IsSolvable G) (ho : Odd (Nat.card G))
  (N K : Subgroup G) (x : G) (hN : N.Normal) (hco : (Nat.card N).Coprime N.index)
  (hK : N.IsComplement' K) (hNG : N ≤ commutator G) (hxK : x ∈ K) (hx : (orderOf x).Prime)
  (hZ : ∀ r, r.Prime → ∀ a ∈ N, ∀ b ∈ N, a ^ r = 1 → b ^ r = 1 → a * b = b * a → x * a = a * x →
   x * b = b * x → a ≠ 1 → b ∈ Subgroup.zpowers a) (p : ℕ) (hp : p.Prime) :
  ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A ≤ B ∧ B ≤ N ∧
   ¬ p ∣ Nat.card A ∧ (∃ n, A.relIndex B = p ^ n) ∧ ¬ p ∣ B.relIndex N := by
 classical
 haveI := hs
 haveI := hN
 haveI : Fact p.Prime := ⟨hp⟩
 have hNK : (⁅N, K⁆ : Subgroup G) = N := by
  have hle : (⁅N, K⁆ : Subgroup G) ≤ N := Subgroup.commutator_le_left N K
  have hsup : N ⊔ K = ⊤ := hK.sup_eq_top
  haveI hn : (⁅N, K⁆ : Subgroup G).Normal := Od.Is.Ch04.zbq hsup
  let π := QuotientGroup.mk' (⁅N, K⁆ : Subgroup G)
  have hker : π.ker = ⁅N, K⁆ := QuotientGroup.ker_mk' _
  have h1 : (⁅N.map π, K.map π⁆ : Subgroup _) = ⊥ := by
   rw [← Subgroup.map_commutator, (Subgroup.map_eq_bot_iff _), hker]
  have htop : N.map π ⊔ K.map π = ⊤ := by
   rw [← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  haveI hNb : (N.map π).Normal := hN.map π (QuotientGroup.mk'_surjective _)
  -- the commutator subgroup of the quotient lies in the product of the two derived groups
  have hc : ∀ n ∈ N.map π, ∀ k ∈ K.map π, n * k = k * n := fun n hn k hk => by
   have h := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h1) hn
   exact (Subgroup.mem_centralizer_iff.mp h k hk).symm
  have hdis : ∀ y ∈ N.map π, y ∈ K.map π → y = 1 := by
   rintro _ ⟨n, hn, rfl⟩ ⟨k, hk, hkn⟩
   have h : k⁻¹ * n ∈ (⁅N, K⁆ : Subgroup G) := QuotientGroup.eq.mp hkn
   have hk1 : k ∈ N := by
    have := N.mul_mem hn (N.inv_mem (hle h))
    have e : n * (k⁻¹ * n)⁻¹ = k := by group
    rwa [e] at this
   have : k = 1 := Subgroup.disjoint_def.mp hK.disjoint hk1 hk
   rw [← hkn, this, map_one]
  have hcomm : commutator (G ⧸ (⁅N, K⁆ : Subgroup G)) ≤
    (⁅N.map π, N.map π⁆ : Subgroup _) ⊔ (⁅K.map π, K.map π⁆ : Subgroup _) := by
   rw [commutator_def, Subgroup.commutator_le]
   intro a _ b _
   obtain ⟨n, hn, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (htop ▸ Subgroup.mem_top a)
   obtain ⟨m, hm, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (htop ▸ Subgroup.mem_top b)
   have e : ⁅n * k, m * l⁆ = ⁅n, m⁆ * ⁅k, l⁆ := by
    rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
    have c1 := hc m hm k hk
    have c2 := hc n⁻¹ (inv_mem hn) (k * l * k⁻¹) (mul_mem (mul_mem hk hl) (inv_mem hk))
    have c3 := hc m⁻¹ (inv_mem hm) (k * l * k⁻¹ * l⁻¹) (mul_mem (mul_mem (mul_mem hk hl) (inv_mem hk)) (inv_mem hl))
    calc
     n * k * (m * l) * (n * k)⁻¹ * (m * l)⁻¹
      = n * (k * m) * l * k⁻¹ * n⁻¹ * l⁻¹ * m⁻¹ := by group
     _ = n * (m * k) * l * k⁻¹ * n⁻¹ * l⁻¹ * m⁻¹ := by rw [c1]
     _ = n * m * ((k * l * k⁻¹) * n⁻¹) * l⁻¹ * m⁻¹ := by group
     _ = n * m * (n⁻¹ * (k * l * k⁻¹)) * l⁻¹ * m⁻¹ := by rw [c2]
     _ = n * m * n⁻¹ * ((k * l * k⁻¹ * l⁻¹) * m⁻¹) := by group
     _ = n * m * n⁻¹ * (m⁻¹ * (k * l * k⁻¹ * l⁻¹)) := by rw [c3]
     _ = _ := by group
   rw [e]
   exact Subgroup.mul_mem_sup (Subgroup.commutator_mem_commutator hn hm)
    (Subgroup.commutator_mem_commutator hk hl)
  have hperf : N.map π ≤ ⁅N.map π, N.map π⁆ := by
   intro y hy
   have hy1 : y ∈ commutator (G ⧸ (⁅N, K⁆ : Subgroup G)) := by
    have h2 : N.map π ≤ (commutator G).map π := Subgroup.map_mono hNG
    have h3 := h2 hy
    rw [commutator_def, Subgroup.map_commutator] at h3
    rw [commutator_def]
    exact Subgroup.commutator_mono le_top le_top h3
   obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup_of_normal_left.mp (hcomm hy1)
   have huN : u ∈ N.map π := Subgroup.commutator_le_left _ _ hu
   have hvK : v ∈ K.map π := Subgroup.commutator_le_self _ hv
   have hvN : v ∈ N.map π := by
    have := mul_mem (inv_mem huN) hy
    rwa [← huv, inv_mul_cancel_left] at this
   rw [← huv, hdis v hvN hvK, mul_one]
   exact hu
  have hbot : N.map π = ⊥ := by
   by_contra hne
   exact absurd hperf (not_le_of_gt (Group.IsSolvable.commutator_lt_of_ne_bot hne))
  exact le_antisymm hle (by rw [← hker]; exact (Subgroup.map_eq_bot_iff _).mp hbot)
 have key : ∀ C : Subgroup G, (∀ c ∈ C, c ∈ N ∧ x * c = c * x) → Od.GroupTheory.IsZGroup ↥C := by
  intro C hC r hr P
  haveI : Fact r.Prime := ⟨hr⟩
  by_cases hr2 : r = 2
  ·
   obtain ⟨n, hn⟩ := P.2.exists_card_eq
   have hd : Nat.card (P : Subgroup ↥C) ∣ Nat.card G :=
    (Subgroup.card_subgroup_dvd_card _).trans (Subgroup.card_subgroup_dvd_card _)
   have h1 : Nat.card (P : Subgroup ↥C) = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    ·
     exact hn.trans (pow_zero r)
    ·
     exfalso
     have h2 : 2 ∣ Nat.card G := by
      refine Dvd.dvd.trans ?_ hd
      rw [show Nat.card (P : Subgroup ↥C) = r ^ n from hn, hr2]
      exact dvd_pow_self 2 h.ne'
     exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
   haveI := (Nat.card_eq_one_iff_unique.mp h1).1
   exact isCyclic_of_subsingleton
  ·
   refine OMA.cycOdd _ ↥(P : Subgroup ↥C) r rfl hr P.2 hr2 ?_
   intro a b ha hb hab ha1
   have ea : ((a : ↥C) : G) ^ r = 1 := congrArg (fun z : ↥(P : Subgroup ↥C) => ((z : ↥C) : G)) ha
   have eb : ((b : ↥C) : G) ^ r = 1 := congrArg (fun z : ↥(P : Subgroup ↥C) => ((z : ↥C) : G)) hb
   have eab : ((a : ↥C) : G) * ((b : ↥C) : G) = ((b : ↥C) : G) * ((a : ↥C) : G) :=
    congrArg (fun z : ↥(P : Subgroup ↥C) => ((z : ↥C) : G)) hab
   obtain ⟨k, hk⟩ := hZ r hr _ (hC _ (a : ↥C).2).1 _ (hC _ (b : ↥C).2).1 ea eb eab
    (hC _ (a : ↥C).2).2 (hC _ (b : ↥C).2).2 (fun h => ha1 (Subtype.ext (Subtype.ext h)))
   exact ⟨k, Subtype.ext (Subtype.ext hk)⟩
 have hZG := key (N ⊓ Subgroup.centralizer ((Subgroup.zpowers x : Subgroup G) : Set G)) (fun c hc =>
  ⟨hc.1, Subgroup.mem_centralizer_iff.mp hc.2 x (Subgroup.mem_zpowers x)⟩)
 have hcK : (Nat.card N).Coprime (Nat.card K) := by
  rw [hK.symm.index_eq_card] at hco
  exact hco
 have hpl := Od.BG.Ch1.S03f.thm36 ho hK hcK ((Subgroup.zpowers_le).mpr hxK)
  ⟨_, hx, Nat.card_zpowers x⟩ hZG hp
 have hpl' : Od.BG.Ch1.hasPLengthOne p ↥N := by
  have : ∀ S : Subgroup G, S = N → Od.BG.Ch1.hasPLengthOne p ↥S →
    Od.BG.Ch1.hasPLengthOne p ↥N := by
   rintro _ rfl h
   exact h
  exact this _ hNK hpl
 let O := Od.Is.Ch03.oPiCore {q | q ∉ ({p} : Set ℕ)} ↥N
 let Q := Od.Is.Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥N
 haveI hOc : O.Characteristic := inferInstanceAs (Od.Is.Ch03.oPiCore _ ↥N).Characteristic
 haveI hQc : Q.Characteristic := by
  change (Subgroup.comap (QuotientGroup.mk' O) (Od.Is.Ch03.oPiCore ({p} : Set ℕ) (↥N ⧸ O))).Characteristic
  exact Subgroup.Characteristic.comap_quotient_mk inferInstance
 have hOQ : O ≤ Q := Od.Is.Ch03.zcy ({p} : Set ℕ) ↥N
 have hinj := N.subtype_injective
 refine ⟨O.map N.subtype, Q.map N.subtype, inferInstance, inferInstance, Subgroup.map_mono hOQ,
  Subgroup.map_subtype_le Q, ?_, ?_, ?_⟩
 ·
  rw [Subgroup.card_map_of_injective hinj]
  intro hd
  have h := Od.Is.Ch03.oPiCore.isPiGroup {q | q ∉ ({p} : Set ℕ)} (G := ↥N) p
   (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩)
  exact h rfl
 ·
  rw [Subgroup.relIndex_map_map_of_injective O Q hinj]
  have h1 : O.relIndex Q = Nat.card (Od.Is.Ch03.oPiCore ({p} : Set ℕ) (↥N ⧸ O)) := by
   have h2 := Subgroup.relIndex_ker (QuotientGroup.mk' O) (K := Q)
   rw [QuotientGroup.ker_mk'] at h2
   rw [h2]
   have h4 : Q.map (QuotientGroup.mk' O) = Od.Is.Ch03.oPiCore ({p} : Set ℕ) (↥N ⧸ O) :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O) _
   rw [h4]
  rw [h1]
  have h3 := Od.Is.Ch03.oPiCore.isPiGroup ({p} : Set ℕ) (G := ↥N ⧸ O)
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {q} hq hd => ?_)⟩
  exact h3 q (Nat.mem_primeFactors.mpr ⟨hq, hd, Nat.card_pos.ne'⟩)
 ·
  intro hd
  apply hpl'
  have h0 : (⊤ : Subgroup ↥N).map N.subtype = N := by
   rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have h1 := Subgroup.relIndex_map_map_of_injective Q ⊤ hinj
  rw [h0, Subgroup.relIndex_top_right] at h1
  rwa [h1] at hd
end OMAMain

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 :=
  fun k1 k2 k3 k4 G _ _ hs ho N K x hN hco hK hNG hxK hx hZ p hp =>
    haveI : OMAH := ⟨k1, k2, k3, k4⟩
    OMA.main36 G hs ho N K x hN hco hK hNG hxK hx hZ p hp
