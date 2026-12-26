import OMAStatements.S_gauss_group_values_below_seven_halves

-- Source: Alejandro Rey Sanchez, arXiv:2611.36760, Conjecture 7.1.
-- Statement by @cenyejinxi. Proof by @DoyeonKim3604 with Codex.
-- Prior partial results and context: https://github.com/tomato414941/truth-mines/pull/365
-- and https://github.com/alex-reysa/gauss-group-function-lean . Independent Lean implementation.
-- Earlier searches on the board by Harry-Jing, SirMacke and Cameron-Lyons.
--
-- Cyclic subgroups contribute |G|. Sum the remaining mass over conjugates of
-- small subgroups and cyclic extensions, bounding overlaps by automorphism counts.
-- Below 7/2 all odd Sylow subgroups are cyclic. An odd-order action on a 2-subgroup
-- forces the exceptional quaternion case. Otherwise fusion is controlled inside
-- the Sylow 2-subgroup. The quiet case reduces to a coprime product, and the
-- 2-group calculation uses a normal Klein four with cyclic quotient.
-- See allValues for the case split, spectrum_of_two for the reduction,
-- allRealized for the witnesses and threeAccumulation for the topological part.

section
namespace Gauss

open OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

theorem cardGenerators {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    (Finset.univ.filter fun x : G => Subgroup.zpowers x = H).card =
      if IsCyclic H then Nat.card (MulAut H) else 0 := by
  by_cases h : IsCyclic H
  · rw [if_pos h, IsCyclic.card_mulAut, Nat.card_eq_fintype_card,
      ← IsCyclic.card_orderOf_eq_totient (α := H) dvd_rfl]
    symm
    refine Finset.card_bij (fun a _ => (a : G)) ?_ ?_ ?_
    · intro a ha
      have ho := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.property)
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, ho, Nat.card_eq_fintype_card]
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro x hx
      have he := (Finset.mem_filter.mp hx).2
      have hm : x ∈ H := he ▸ Subgroup.mem_zpowers x
      refine ⟨⟨x, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, he, Nat.card_eq_fintype_card]
  · rw [if_neg h, Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    apply h
    rw [← (Finset.mem_filter.mp hx).2]
    infer_instance

theorem cyclicSum (G : Type*) [Group G] [Fintype G] :
    (∑ H : Subgroup G, (if IsCyclic H then Nat.card (MulAut H) else 0)) = Nat.card G := by
  simp_rw [← cardGenerators]
  simpa [Nat.card_eq_fintype_card] using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset G) Finset.univ Subgroup.zpowers

theorem splitS (G : Type*) [Group G] [Fintype G] :
    S G = Nat.card G + ∑ H : Subgroup G, (if IsCyclic H then 0 else Nat.card (MulAut H)) := by
  rw [S, ← cyclicSum G, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun H _ => by split <;> simp)

theorem one_le_f (G : Type*) [Group G] [Fintype G] : 1 ≤ f G := by
  have hp : 0 < Nat.card G := Nat.card_pos
  rw [f, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast show Nat.card G ≤ S G from by rw [splitS]; omega

theorem f_cyclic (G : Type*) [Group G] [Fintype G] [IsCyclic G] : f G = 1 := by
  have h : ∀ H : Subgroup G, IsCyclic H := fun H => inferInstance
  simp [f, splitS, h]

theorem realizeOne : (1 : ℝ) ∈ I :=
  ⟨Multiplicative (ZMod 1), inferInstance, inferInstance, f_cyclic _⟩

end Gauss
end

section
namespace Gauss

open OMA.S_gauss_group_values_below_seven_halves MulAction Subgroup
open scoped Pointwise Classical

variable {G : Type*} [Group G]

theorem conj_stab (B : Subgroup G) (x : G) :
    ConjAct.toConjAct x ∈ stabilizer (ConjAct G) B ↔ x ∈ normalizer (B : Set G) := by
  rw [mem_stabilizer_iff, mem_normalizer_iff]
  constructor
  · intro he y
    have h := smul_mem_pointwise_smul_iff (a := ConjAct.toConjAct x) (x := y) (S := B)
    rw [he, ConjAct.toConjAct_smul] at h
    exact h.symm
  · intro hn
    apply SetLike.ext
    intro y
    obtain ⟨z, rfl⟩ := (MulAction.bijective (ConjAct.toConjAct x) : Function.Bijective
      (fun t : G => ConjAct.toConjAct x • t)).surjective y
    change ConjAct.toConjAct x • z ∈ ConjAct.toConjAct x • B ↔ ConjAct.toConjAct x • z ∈ B
    rw [smul_mem_pointwise_smul_iff, ConjAct.toConjAct_smul]
    exact hn z

theorem conjEquiv {B C : Subgroup G} (h : C ∈ orbit (ConjAct G) B) : Nonempty (B ≃* C) := by
  obtain ⟨x, rfl⟩ := mem_orbit_iff.mp h
  obtain ⟨y, rfl⟩ := ConjAct.toConjAct.surjective x
  exact ⟨(MulAut.conj y).subgroupMap B⟩

theorem card_conj [Fintype G] (B : Subgroup G) :
    Nat.card (orbit (ConjAct G) B) * Nat.card (normalizer (B : Set G)) = Nat.card G := by
  let e : normalizer (B : Set G) ≃ stabilizer (ConjAct G) B :=
    Equiv.subtypeEquiv ConjAct.toConjAct.toEquiv (fun x => (conj_stab B x).symm)
  rw [Nat.card_congr e, Nat.card_congr (ConjAct.toConjAct (G := G)).toEquiv]
  simp only [Nat.card_eq_fintype_card]
  exact card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) B

noncomputable def mass (B : Subgroup G) : ℝ :=
  if IsCyclic B then 0 else Nat.card (MulAut B)

theorem mass_nonneg (B : Subgroup G) : 0 ≤ mass B := by
  unfold mass
  split <;> positivity

theorem mass_conj {B C : Subgroup G} (h : C ∈ orbit (ConjAct G) B) : mass C = mass B := by
  obtain ⟨e⟩ := conjEquiv h
  have hi : IsCyclic C ↔ IsCyclic B := by
    constructor
    · intro _
      exact isCyclic_of_surjective e.symm e.symm.surjective
    · intro _
      exact isCyclic_of_surjective e e.surjective
  simp only [mass, hi, Nat.card_congr (MulAut.congr e).toEquiv]

variable [Fintype G]

theorem sum_mass :
    (∑ B : Subgroup G, mass B) = (f G - 1) * Nat.card G := by
  have h : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [f, sub_mul, div_mul_cancel₀ _ h, one_mul, splitS]
  push_cast
  simp [mass]

theorem orbit_mass (B : Subgroup G) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, mass C =
      Nat.card G * (mass B / Nat.card (normalizer (B : Set G))) := by
  rw [Finset.sum_congr rfl (fun C h => mass_conj (B := B) (Set.mem_toFinset.mp h)),
    Finset.sum_const, nsmul_eq_mul, Set.toFinset_card, ← Nat.card_eq_fintype_card,
    ← card_conj B]
  push_cast
  have hp : 0 < Nat.card (normalizer (B : Set G)) := Nat.card_pos
  field_simp

theorem single_bound (B : Subgroup G) :
    1 + mass B / Nat.card (normalizer (B : Set G)) ≤ f G := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (orbit (ConjAct G) B).toFinset) (f := mass)
    (fun C _ _ => mass_nonneg C)
  rw [orbit_mass, sum_mass, mul_comm (f G - 1)] at h
  have hp : 0 < Nat.card G := Nat.card_pos
  have ht := le_of_mul_le_mul_left h (by positivity)
  linarith

end Gauss
end

section
/-!
The cyclic-quotient charging identity.  For fixed B the variable x runs through the
normalizer quotient.  Preimages of a given cyclic subgroup occur exactly φ(orderOf x)
times, even for non-abelian B.  Set the weight to zero to restrict the family.
-/

namespace Gauss

open scoped Classical
open Subgroup

noncomputable section

variable {G : Type*} [Group G]

/-- The group that parametrizes cyclic extensions of B inside G. -/
abbrev NQuot (B : Subgroup G) := normalizer (B : Set G) ⧸ B.subgroupOf (normalizer (B : Set G))

def nproj (B : Subgroup G) : normalizer (B : Set G) →* NQuot B :=
  QuotientGroup.mk' (B.subgroupOf (normalizer (B : Set G)))

theorem nproj_surjective (B : Subgroup G) : Function.Surjective (nproj B) :=
  QuotientGroup.mk'_surjective _

@[simp] theorem ker_nproj (B : Subgroup G) :
    (nproj B).ker = B.subgroupOf (normalizer (B : Set G)) :=
  QuotientGroup.ker_mk' _

/-- Preimage in the normalizer of the cyclic subgroup generated by x. -/
def extension (B : Subgroup G) (x : NQuot B) : Subgroup G :=
  ((zpowers x).comap (nproj B)).map (normalizer (B : Set G)).subtype

theorem extension_eq_iff (B : Subgroup G) {x y : NQuot B} :
    extension B x = extension B y ↔ zpowers x = zpowers y := by
  rw [extension, extension, (map_injective (normalizer (B : Set G)).subtype_injective).eq_iff,
    (comap_injective (nproj_surjective B)).eq_iff]

theorem extension_nproj (B : Subgroup G) (y : normalizer (B : Set G)) :
    extension B (nproj B y) = B ⊔ zpowers (y : G) := by
  rw [extension, ← MonoidHom.map_zpowers, comap_map_eq, ker_nproj, Subgroup.map_sup,
    map_subgroupOf_eq_of_le B.le_normalizer, MonoidHom.map_zpowers, sup_comm]
  rfl

theorem le_extension (B : Subgroup G) (x : NQuot B) :
    B ≤ extension B x := by
  obtain ⟨y, rfl⟩ := nproj_surjective B x
  rw [extension_nproj]
  exact le_sup_left

theorem extension_le_normalizer (B : Subgroup G) (x : NQuot B) :
    extension B x ≤ normalizer (B : Set G) :=
  map_subtype_le _

theorem extension_normal (B : Subgroup G) (x : NQuot B) :
    (B.subgroupOf (extension B x)).Normal :=
  normal_subgroupOf_of_le_normalizer (extension_le_normalizer B x)

theorem card_normalizer (B : Subgroup G) :
    Nat.card (normalizer (B : Set G)) = Nat.card (NQuot B) * Nat.card B := by
  have h := (B.subgroupOf (normalizer (B : Set G))).card_eq_card_quotient_mul_card_subgroup
  rwa [Nat.card_congr (subgroupOfEquivOfLe B.le_normalizer).toEquiv] at h

variable [Fintype G]

theorem card_extension (B : Subgroup G) (x : NQuot B) :
    Nat.card (extension B x) = orderOf x * Nat.card B := by
  rw [extension, card_map_of_injective (normalizer (B : Set G)).subtype_injective]
  have h := ((zpowers x).comap (nproj B)).index_mul_card
  rw [index_comap_of_surjective _ (nproj_surjective B), card_normalizer] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite
    (H := zpowers x)))
  rw [h, ← mul_assoc, ← Nat.card_zpowers x, index_mul_card]

def extensions (B : Subgroup G) : Finset (Subgroup G) :=
  Finset.univ.image (extension B)

theorem mem_extensions_iff (B K : Subgroup G) :
    K ∈ extensions B ↔ ∃ g ∈ normalizer (B : Set G), K = B ⊔ zpowers g := by
  rw [extensions, Finset.mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩
    obtain ⟨y, rfl⟩ := nproj_surjective B x
    exact ⟨y, y.property, extension_nproj B y⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, Finset.mem_univ _, extension_nproj B ⟨g, hg⟩⟩

theorem card_extension_fiber (B : Subgroup G) (x : NQuot B) :
    (Finset.univ.filter fun y : NQuot B => extension B y = extension B x).card =
      Nat.totient (orderOf x) := by
  simp_rw [extension_eq_iff]
  rw [cardGenerators, if_pos (inferInstance : IsCyclic (zpowers x)),
    IsCyclic.card_mulAut, Nat.card_zpowers]

theorem sum_extensions (B : Subgroup G) (w : Subgroup G → ℝ) :
    ∑ K ∈ extensions B, w K =
      ∑ x : NQuot B, w (extension B x) / (Nat.totient (orderOf x) : ℝ) := by
  have h : ∀ x ∈ Finset.univ, extension B x ∈ extensions B :=
    fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to h]
  refine Finset.sum_congr rfl ?_
  intro K hK
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK
  have ht : 0 < Nat.totient (orderOf x) := Nat.totient_pos.mpr (orderOf_pos x)
  have ht' : (Nat.totient (orderOf x) : ℝ) ≠ 0 := by positivity
  symm
  calc
    _ = ∑ _y ∈ (Finset.univ.filter fun y => extension B y = extension B x),
        w (extension B x) / (Nat.totient (orderOf x) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      have he := (Finset.mem_filter.mp hy).2
      have hz := (extension_eq_iff B).mp he
      rw [he, ← Nat.card_zpowers y, hz, Nat.card_zpowers]
    _ = _ := by
      rw [Finset.sum_const, card_extension_fiber, nsmul_eq_mul, mul_div_cancel₀ _ ht']

theorem charge_extensions (B : Subgroup G) (w : Subgroup G → ℝ) :
    (∑ K ∈ extensions B, w K) / (Nat.card (normalizer (B : Set G)) : ℝ) =
      (∑ x : NQuot B, w (extension B x) / ((Nat.card B : ℝ) * Nat.totient (orderOf x))) /
        (Nat.card (NQuot B) : ℝ) := by
  rw [sum_extensions, card_normalizer, Nat.cast_mul, mul_comm, ← div_div,
    Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => by rw [div_div, mul_comm])

end

end Gauss
end

section
namespace Gauss
open OMA.S_gauss_group_values_below_seven_halves Subgroup MulAction
open scoped Pointwise Classical

variable {G : Type*} [Group G] [Fintype G]

theorem card_normalizer_conj {B C : Subgroup G} (h : C ∈ orbit (ConjAct G) B) :
    Nat.card (normalizer (C : Set G)) = Nat.card (normalizer (B : Set G)) := by
  have he := card_conj C
  rw [orbit_eq_iff.mpr h] at he
  apply Nat.eq_of_mul_eq_mul_left _ (he.trans (card_conj B).symm)
  exact Nat.card_pos_iff.mpr ⟨⟨⟨_, mem_orbit_self B⟩⟩, by infer_instance⟩

noncomputable def row (w : Subgroup G → Subgroup G → ℝ) (B K : Subgroup G) : ℝ :=
  if K ∈ extensions B then w B K else 0

theorem row_sum (w : Subgroup G → Subgroup G → ℝ) (B : Subgroup G) :
    (∑ K : Subgroup G, row w B K) / (Nat.card (normalizer (B : Set G)) : ℝ) =
      (∑ x : NQuot B, w B (extension B x) /
        ((Nat.card B : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot B) : ℝ) := by
  rw [← charge_extensions]
  simp [row]

theorem charge_bound {ι : Type*} (t : Finset ι) (base : ι → Subgroup G)
    (w : ι → Subgroup G → Subgroup G → ℝ) (c : ι → ℝ)
    (cost : ∀ i ∈ t, ∀ B ∈ orbit (ConjAct G) (base i), c i ≤
      (∑ x : NQuot B, w i B (extension B x) /
        ((Nat.card B : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot B) : ℝ))
    (cap : ∀ K : Subgroup G,
      ∑ i ∈ t, ∑ B ∈ (orbit (ConjAct G) (base i)).toFinset, row (w i) B K ≤ mass K) :
    ∑ i ∈ t, c i ≤ f G - 1 := by
  have hp : 0 < Nat.card G := Nat.card_pos
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Nat.card G by positivity)
  rw [← sum_mass, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun K _ => cap K)
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_comm, ← card_conj (base i), Nat.cast_mul, mul_left_comm,
    Nat.card_eq_fintype_card (α := orbit (ConjAct G) (base i)), ← Set.toFinset_card, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun B hB => ?_
  have h := cost i hi B (Set.mem_toFinset.mp hB)
  have hpos : 0 < Nat.card (normalizer (B : Set G)) := Nat.card_pos
  rw [← row_sum, le_div_iff₀ (by positivity), card_normalizer_conj (Set.mem_toFinset.mp hB)] at h
  exact h

theorem charge_single {B : Subgroup G} (w : Subgroup G → Subgroup G → ℝ) {c : ℝ}
    (cost : ∀ C ∈ orbit (ConjAct G) B, c ≤
      (∑ x : NQuot C, w C (extension C x) /
        ((Nat.card C : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot C) : ℝ))
    (cap : ∀ K : Subgroup G,
      ∑ C ∈ (orbit (ConjAct G) B).toFinset, row w C K ≤ mass K) :
    c ≤ f G - 1 := by
  simpa using charge_bound ({()} : Finset Unit) (fun _ => B)
    (fun _ => w) (fun _ => c) (fun _ _ => cost) (by simpa using cap)

end Gauss
end

section
namespace Gauss
open OMA.S_gauss_group_values_below_seven_halves Subgroup MulAction
open scoped Pointwise Classical

variable {G : Type*} [Group G]

noncomputable def cq (B : Subgroup G) : Subgroup (NQuot B) :=
  ((centralizer (B : Set G)).subgroupOf (normalizer (B : Set G))).map (nproj B)

theorem cq_preimage {B : Subgroup G} (h : IsMulCommutative B) :
    (cq B).comap (nproj B) =
      (centralizer (B : Set G)).subgroupOf (normalizer (B : Set G)) := by
  rw [cq, comap_map_eq, ker_nproj, sup_eq_left]
  exact fun {_} hy => le_centralizer_iff_isMulCommutative.mpr h (mem_subgroupOf.mp hy)

theorem comm_ext_iff {B : Subgroup G} (h : IsMulCommutative B) (x : NQuot B) :
    IsMulCommutative (extension B x) ↔ x ∈ cq B := by
  obtain ⟨y, rfl⟩ := nproj_surjective B x
  rw [extension_nproj, ← le_centralizer_iff_isMulCommutative,
    ← mem_comap, cq_preimage h, mem_subgroupOf]
  constructor
  · intro hu
    have hl : B ≤ B ⊔ zpowers (y : G) := le_sup_left
    have hr : zpowers (y : G) ≤ B ⊔ zpowers (y : G) := le_sup_right
    exact (centralizer_le hl) (hu (hr (mem_zpowers _)))
  · intro hy
    have hy' := zpowers_le.mpr hy
    have hz : zpowers (y : G) ≤ centralizer (zpowers (y : G) : Set G) :=
      le_centralizer_iff_isMulCommutative.mpr inferInstance
    exact sup_le (le_centralizer_iff.mpr
      (sup_le (le_centralizer_iff_isMulCommutative.mpr h) hy'))
      (le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp hy') hz))

theorem conj_centralizer {B C : Subgroup G} (hc : C ∈ orbit (ConjAct G) B) :
    Nat.card (centralizer (C : Set G)) = Nat.card (centralizer (B : Set G)) := by
  obtain ⟨x, rfl⟩ := mem_orbit_iff.mp hc
  let e := MulDistribMulAction.toMulEquiv G x
  have he : ∀ a : G, e a ∈ centralizer ((x • B : Subgroup G) : Set G) ↔
      a ∈ centralizer (B : Set G) := by
    intro a
    rw [mem_centralizer_iff, mem_centralizer_iff]
    constructor
    · intro h b hb
      apply e.injective
      rw [map_mul, map_mul]
      exact h (x • b) (smul_mem_pointwise_smul _ _ _ hb)
    · intro h b hb
      obtain ⟨c, rfl⟩ := e.surjective b
      have hh : c ∈ B := smul_mem_pointwise_smul_iff.mp hb
      rw [← map_mul, ← map_mul, h c hh]
  exact (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun a => (he a).symm)).symm

variable [Fintype G]

theorem cq_card {B : Subgroup G} (h : IsMulCommutative B) :
    Nat.card (cq B) * Nat.card B = Nat.card (centralizer (B : Set G)) := by
  have ha := ((cq B).comap (nproj B)).index_mul_card
  rw [index_comap_of_surjective _ (nproj_surjective B), cq_preimage h,
    Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (B : Set G))).toEquiv,
    card_normalizer] at ha
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := cq B)))
  rw [ha, ← mul_assoc, index_mul_card]

noncomputable def cweight (B K : Subgroup G) : ℝ :=
  if IsMulCommutative K then
    (Nat.card (MulAut B) : ℝ) * Nat.totient (Nat.card K / Nat.card B) else 0

noncomputable def ccost (B : Subgroup G) : ℝ :=
  (Nat.card (MulAut B) : ℝ) * Nat.card (centralizer (B : Set G)) /
    ((Nat.card B : ℝ) * Nat.card (normalizer (B : Set G)))

theorem cweight_sum {B : Subgroup G} (h : IsMulCommutative B) :
    (∑ x : NQuot B, cweight B (extension B x) /
        ((Nat.card B : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot B) : ℝ) =
    ccost B := by
  have hB : 0 < Nat.card B := Nat.card_pos
  have hh : ∀ x : NQuot B, cweight B (extension B x) /
        ((Nat.card B : ℝ) * Nat.totient (orderOf x)) =
      if x ∈ cq B then (Nat.card (MulAut B) : ℝ) / Nat.card B else 0 := by
    intro x
    rw [cweight, comm_ext_iff h, card_extension, Nat.mul_div_cancel _ hB]
    split
    · have ht : 0 < Nat.totient (orderOf x) := Nat.totient_pos.mpr (orderOf_pos x)
      field_simp
    · simp
  simp_rw [hh]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ccost, card_normalizer,
    ← cq_card h]
  have he : (Finset.univ.filter fun x => x ∈ cq B).card = Nat.card (cq B) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _ |>.symm
  rw [he]
  push_cast
  field_simp

theorem ccost_conj {B C : Subgroup G} (hc : C ∈ orbit (ConjAct G) B) :
    ccost C = ccost B := by
  obtain ⟨e⟩ := conjEquiv hc
  rw [ccost, ccost, conj_centralizer hc, card_normalizer_conj hc,
    Nat.card_congr e.toEquiv, Nat.card_congr (MulAut.congr e).toEquiv]

end Gauss
end

section
namespace Gauss
open OMA.S_gauss_group_values_below_seven_halves Subgroup MulAction
open scoped Pointwise Classical

variable {G : Type*} [Group G] [Fintype G] {B C K : Subgroup G}

theorem base_le_of_extension (h : K ∈ extensions C) : C ≤ K := by
  obtain ⟨g, _, rfl⟩ := (mem_extensions_iff C K).mp h
  exact le_sup_left

theorem quotient_gen (h : K ∈ extensions C) :
    ∃ x : K, C.subgroupOf K ⊔ zpowers x = ⊤ := by
  have hc := base_le_of_extension h
  obtain ⟨g, _, he⟩ := (mem_extensions_iff C K).mp h
  have hz : zpowers g ≤ K := le_sup_right.trans he.ge
  refine ⟨⟨g, hz (mem_zpowers g)⟩, ?_⟩
  apply Subgroup.map_injective K.subtype_injective
  rw [Subgroup.map_sup, map_subgroupOf_eq_of_le hc, MonoidHom.map_zpowers,
    ← MonoidHom.range_eq_map, range_subtype]
  exact he.symm

theorem idx_of_ext (h : K ∈ extensions C) :
    (C.subgroupOf K).index = Nat.card K / Nat.card C := by
  have he := (C.subgroupOf K).index_mul_card
  rw [Nat.card_congr (subgroupOfEquivOfLe (base_le_of_extension h)).toEquiv] at he
  rw [← he, Nat.mul_div_cancel _ Nat.card_pos]

theorem ext_equiv (hB : C ∈ orbit (ConjAct G) B) (h : K ∈ extensions C) :
    Nonempty (B ≃* C.subgroupOf K) := by
  obtain ⟨e⟩ := conjEquiv hB
  exact ⟨e.trans (subgroupOfEquivOfLe (base_le_of_extension h)).symm⟩

theorem central_cap (hn : ¬ IsCyclic B)
    (hbound : IsMulCommutative K → ∀ (E : Subgroup K), Nonempty (B ≃* E) →
      (∃ x : K, E ⊔ zpowers x = ⊤) → ∀ T : Finset (Subgroup K),
      (∀ D ∈ T, Nonempty (E ≃* D) ∧ ∃ y : K, D ⊔ zpowers y = ⊤) →
      T.card * Nat.card (MulAut E) * Nat.totient E.index ≤ Nat.card (MulAut K)) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, row cweight C K ≤ mass K := by
  let U := (orbit (ConjAct G) B).toFinset.filter fun C => K ∈ extensions C
  let T := U.image fun C => C.subgroupOf K
  have hm : ∀ C ∈ U, C ∈ orbit (ConjAct G) B ∧ K ∈ extensions C := by
    intro C h
    simpa [U] using h
  have ht : T.card = U.card := by
    apply Finset.card_image_of_injOn
    intro C hC D hD he
    have he' := congrArg (Subgroup.map K.subtype) he
    change (C.subgroupOf K).map K.subtype = (D.subgroupOf K).map K.subtype at he'
    rwa [map_subgroupOf_eq_of_le (base_le_of_extension (hm C hC).2),
      map_subgroupOf_eq_of_le (base_le_of_extension (hm D hD).2)] at he'
  unfold row
  rw [← Finset.sum_filter]
  change ∑ C ∈ U, cweight C K ≤ mass K
  by_cases hcomm : IsMulCommutative K
  · by_cases hne : U.Nonempty
    · obtain ⟨C, hC⟩ := hne
      obtain ⟨hc, he⟩ := hm C hC
      obtain ⟨e⟩ := ext_equiv hc he
      have hnK : ¬ IsCyclic K := by
        intro hK
        apply hn
        exact isCyclic_of_injective (((C.subgroupOf K).subtype).comp e.toMonoidHom)
          ((C.subgroupOf K).subtype_injective.comp e.injective)
      have hcap := hbound hcomm _ ⟨e⟩ (quotient_gen he) T (by
        intro D hD
        obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp hD
        obtain ⟨hL, hk⟩ := hm L hl
        obtain ⟨d⟩ := ext_equiv hL hk
        exact ⟨⟨e.symm.trans d⟩, quotient_gen hk⟩)
      have hw : ∀ D ∈ U, cweight D K =
          (Nat.card (MulAut (C.subgroupOf K)) : ℝ) * Nat.totient (C.subgroupOf K).index := by
        intro D hD
        obtain ⟨d⟩ := conjEquiv (hm D hD).1
        obtain ⟨c⟩ := conjEquiv hc
        rw [cweight, if_pos hcomm, idx_of_ext he, ← Nat.card_congr d.toEquiv,
          ← Nat.card_congr c.toEquiv, ← Nat.card_congr (MulAut.congr e).toEquiv,
          ← Nat.card_congr (MulAut.congr d).toEquiv]
      rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, mass, if_neg hnK,
        ← ht, ← mul_assoc]
      exact_mod_cast hcap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mass_nonneg _
  · simpa [cweight, hcomm] using mass_nonneg K

end Gauss
end

section
namespace Gauss
open Subgroup MulAction
open scoped Pointwise Classical IsMulCommutative

variable {E : Type*} [Group E] [Fintype E] {p r : ℕ}

theorem elemNotCyclic (hp : p < Nat.card E) (he : ∀ a : E, a ^ p = 1) (hp' : 0 < p) :
    ¬ IsCyclic E := by
  intro hc
  have h := Monoid.exponent_dvd_of_forall_pow_eq_one he
  rw [IsCyclic.exponent_eq_card] at h
  exact hp.not_ge (Nat.le_of_dvd hp' h)

theorem elemAut (hp : p.Prime) (hc : IsMulCommutative E)
    (he : ∀ a : E, a ^ p = 1) (hr : Nat.card E = p ^ r) :
    Nat.card (MulAut E) = ∏ i : Fin r, (p ^ r - p ^ (i : ℕ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (Additive E) :=
    AddCommGroup.zmodModule (n := p) (G := Additive E) (fun a => show a.toMul ^ p = 1 from he _)
  let : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  have hr' : Module.finrank (ZMod p) (Additive E) = r := by
    apply Nat.pow_right_injective hp.two_le
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive E)
    rw [Nat.card_zmod] at h
    exact h.symm.trans hr
  let b := Module.finBasisOfFinrankEq (ZMod p) (Additive E) hr'
  let e := (Matrix.GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Additive E))
  let t : (Additive E ≃ₗ[ZMod p] Additive E) ≃ MulAut E :=
    { toFun := fun u => u.toAddEquiv.toMultiplicative
      invFun := fun v => { v.toAdditive with map_smul' := ZMod.map_smul v.toAdditive }
      left_inv := fun u => by ext x; rfl
      right_inv := fun v => by ext x; rfl }
  rw [← Nat.card_congr (e.toEquiv.trans t), Matrix.card_GL_field, ZMod.card]

theorem elemAutPlane (hp : p.Prime) (hc : IsMulCommutative E)
    (he : ∀ a : E, a ^ p = 1) (hr : Nat.card E = p ^ 2) :
    Nat.card (MulAut E) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [elemAut hp hc he hr, Fin.prod_univ_two]
  simp

theorem elemAutEight (hc : IsMulCommutative E) (he : ∀ a : E, a ^ 2 = 1)
    (hr : Nat.card E = 8) :
    Nat.card (MulAut E) = 168 := by
  rw [elemAut Nat.prime_two hc he (show Nat.card E = 2 ^ 3 from hr)]
  decide

variable {G : Type*} [Group G] [Fintype G] {B C : Subgroup G}

theorem commOfEquiv (e : B ≃* C) (h : IsMulCommutative B) : IsMulCommutative C := by
  constructor
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, mul_comm u v]

theorem elementary_cost (h : IsMulCommutative B) (hm :
      ∀ K : Subgroup G, ∑ C ∈ (orbit (ConjAct G) B).toFinset, row cweight C K ≤ mass K) :
    ccost B ≤ OMA.S_gauss_group_values_below_seven_halves.f G - 1 := by
  apply charge_single cweight _ hm
  intro C hc
  obtain ⟨e⟩ := conjEquiv hc
  rw [cweight_sum (commOfEquiv e h), ccost_conj hc]

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

noncomputable def actionSize (B : Subgroup G) : ℕ :=
  Nat.card B.normalizerMonoidHom.range

theorem action_dvd (B : Subgroup G) : actionSize B ∣ Nat.card (MulAut B) :=
  B.normalizerMonoidHom.range.card_subgroup_dvd_card

theorem action_card (B : Subgroup G) :
    actionSize B * Nat.card (centralizer (B : Set G)) = Nat.card (normalizer (B : Set G)) := by
  have h := B.normalizerMonoidHom.ker.index_mul_card
  rw [index_ker, normalizerMonoidHom_ker,
    Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (B : Set G))).toEquiv] at h
  exact h

theorem ccost_action (B : Subgroup G) :
    ccost B = (Nat.card (MulAut B) : ℝ) / (Nat.card B * (actionSize B : ℝ)) := by
  have hp : 0 < Nat.card (centralizer (B : Set G)) := Nat.card_pos
  rw [ccost, ← action_card, Nat.cast_mul]
  field_simp

theorem smallCost {B : Subgroup G} (hc : ccost B ≤ f G - 1) (h : f G < 7 / 2) :
    2 * Nat.card (MulAut B) < 5 * Nat.card B * actionSize B := by
  rw [ccost_action] at hc
  have hB : 0 < Nat.card B := Nat.card_pos
  have hd : 0 < actionSize B := Nat.card_pos
  have hs := (div_lt_iff₀ (by positivity : (0 : ℝ) < Nat.card B * (actionSize B : ℝ))).mp
    (show (Nat.card (MulAut B) : ℝ) / (Nat.card B * (actionSize B : ℝ)) < 5 / 2 by linarith)
  exact_mod_cast (show (2 : ℝ) * Nat.card (MulAut B) < 5 * Nat.card B * (actionSize B : ℝ)
    from by linarith)

theorem planeLargeAction {B : Subgroup G} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hab : IsMulCommutative B) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (hc : ccost B ≤ f G - 1) (h : f G < 7 / 2) :
    p ≤ actionSize B := by
  have hs := smallCost hc h
  rw [elemAutPlane hp hab he hr, hr] at hs
  by_contra! hn
  have h1 : p ^ 2 - p = p * (p - 1) := by
    rw [Nat.mul_sub, mul_one, pow_two]
  have h2 : 5 * p ≤ 2 * (p ^ 2 - 1) := by
    have h3 : 3 * p ≤ p ^ 2 := by nlinarith
    omega
  rw [h1] at hs
  have h4 : actionSize B ≤ p - 1 := by omega
  apply hs.not_ge
  calc
    _ ≤ 5 * p ^ 2 * (p - 1) := Nat.mul_le_mul_left _ h4
    _ = 5 * p * (p * (p - 1)) := by ring
    _ ≤ _ := by rw [← mul_assoc 2]; exact Nat.mul_le_mul_right _ h2

theorem eightAction {B : Subgroup G}
    (hab : IsMulCommutative B) (he : ∀ a : B, a ^ 2 = 1) (hr : Nat.card B = 8)
    (hc : ccost B ≤ f G - 1) (h : f G < 7 / 2) :
    3 ∣ actionSize B ∨ 7 ∣ actionSize B := by
  have hs := smallCost hc h
  have hd := action_dvd B
  rw [elemAutEight hab he hr, hr] at hs
  rw [elemAutEight hab he hr] at hd
  have ha : 8 < actionSize B := by omega
  by_contra! hn
  have h3 : Nat.Coprime 3 (actionSize B) := Nat.prime_three.coprime_iff_not_dvd.mpr hn.1
  have h7 : Nat.Coprime 7 (actionSize B) := (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr hn.2
  have hz : actionSize B ∣ 8 := (h3.mul_left h7).symm.dvd_of_dvd_mul_left hd
  exact ha.not_ge (Nat.le_of_dvd (by decide) hz)

end Gauss
end

section
/-!
Cyclic extensions by one generator.  To extend an isomorphism on the kernel,
enlarge its graph by the pair of generators.  The conjugation relation makes the
graph normal and the power relation bounds the size of the enlarged subgroup.
The two projections are then bijective.
-/

namespace Gauss

open scoped Classical
open Subgroup

noncomputable section

variable {G H : Type*} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H}

/-- Equality on a subgroup and one extra generator determines a homomorphism. -/
theorem cyclic_extension_ext {x : G} (hx : A ⊔ zpowers x = ⊤)
    {e e' : G ≃* H} (eqx : e x = e' x) (eqa : ∀ a : A, e a = e' a) :
    e = e' := by
  let D := e.toMonoidHom.eqLocus e'.toMonoidHom
  have ha : A ≤ D := fun a h => eqa ⟨a, h⟩
  have hs : zpowers x ≤ D := zpowers_le.mpr eqx
  have ht : (⊤ : Subgroup G) ≤ D := hx ▸ sup_le ha hs
  exact MulEquiv.ext fun g => ht (mem_top g)

variable [Finite G] [Finite H]

/-- A cardinal bound for the subgroup generated by a normalized subgroup and a lift. -/
theorem card_join_cyclic_le {x : G} {m : ℕ} (hm : 0 < m)
    (hn : x ∈ normalizer (A : Set G)) (hp : x ^ m ∈ A) :
    Nat.card (A ⊔ zpowers x : Subgroup G) ≤ m * Nat.card A := by
  let _ := Fintype.ofFinite G
  let y : normalizer (A : Set G) := ⟨x, hn⟩
  have hpow : nproj A y ^ m = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, ker_nproj]
    exact hp
  have h := Nat.mul_le_mul_right (Nat.card A) (orderOf_le_of_pow_eq_one hm hpow)
  rw [← card_extension, extension_nproj] at h
  exact h

private theorem equiv_of_graph (R : Subgroup (G × H))
    (left : R.map (MonoidHom.fst G H) = ⊤)
    (right : R.map (MonoidHom.snd G H) = ⊤)
    (size : Nat.card R ≤ Nat.card G) (same : Nat.card G = Nat.card H) :
    ∃ e : G ≃* H, ∀ p ∈ R, e p.1 = p.2 := by
  let l := (MonoidHom.fst G H).comp R.subtype
  let r := (MonoidHom.snd G H).comp R.subtype
  have sl : Function.Surjective l := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, R.range_subtype]
    exact left
  have sr : Function.Surjective r := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, R.range_subtype]
    exact right
  have heq := le_antisymm size (Nat.card_le_card_of_surjective l sl)
  let fl := MulEquiv.ofBijective l ((Nat.bijective_iff_surjective_and_card l).mpr ⟨sl, heq⟩)
  let fr := MulEquiv.ofBijective r ((Nat.bijective_iff_surjective_and_card r).mpr
    ⟨sr, heq.trans same⟩)
  refine ⟨fl.symm.trans fr, ?_⟩
  intro p hp
  change fr (fl.symm (fl ⟨p, hp⟩)) = fr ⟨p, hp⟩
  rw [fl.symm_apply_apply]

/-- The power of the lift and its action on the kernel are the only compatibility
conditions for extending an isomorphism to a finite cyclic extension. -/
theorem extend_cyclic_equiv [A.Normal] (u : A ≃* B) (x : G) (y : H)
    (hx : A ⊔ zpowers x = ⊤) (hy : B ⊔ zpowers y = ⊤)
    (hidx : A.index = B.index)
    (hpow : ∀ a : A, (a : G) = x ^ A.index → (u a : H) = y ^ A.index)
    (hconj : ∀ a b : A, (b : G) = x * (a : G) * x⁻¹ →
      (u b : H) = y * (u a : H) * y⁻¹) :
    ∃ e : G ≃* H, e x = y ∧ ∀ a : A, e a = (u a : H) := by
  let d : A →* G × H := A.subtype.prod (B.subtype.comp u.toMonoidHom)
  let R := d.range ⊔ zpowers (x, y)
  have hn : (x, y) ∈ normalizer (d.range : Set (G × H)) := by
    rw [mem_normalizer_iff_map_conj_eq]
    apply eq_of_le_of_card_ge
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      let b : A := ⟨x * (a : G) * x⁻¹, (inferInstance : A.Normal).conj_mem _ a.property x⟩
      exact ⟨b, Prod.ext rfl (hconj a b rfl)⟩
    · rw [card_map_of_injective (MulAut.conj (x, y)).injective]
  have hp : (x, y) ^ A.index ∈ d.range := by
    let a : A := ⟨x ^ A.index, A.pow_index_mem x⟩
    exact ⟨a, Prod.ext rfl (hpow a rfl)⟩
  have hleft : R.map (MonoidHom.fst G H) = ⊤ := by
    unfold R
    rw [Subgroup.map_sup, MonoidHom.map_range, MonoidHom.map_zpowers]
    change A.subtype.range ⊔ zpowers x = ⊤
    rw [A.range_subtype, hx]
  have hright : R.map (MonoidHom.snd G H) = ⊤ := by
    unfold R
    rw [Subgroup.map_sup, MonoidHom.map_range, MonoidHom.map_zpowers]
    change (B.subtype.comp u.toMonoidHom).range ⊔ zpowers y = ⊤
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr u.surjective,
      ← MonoidHom.range_eq_map, B.range_subtype, hy]
  have size : Nat.card R ≤ Nat.card G := by
    have h := card_join_cyclic_le (Nat.pos_of_ne_zero index_ne_zero_of_finite) hn hp
    have hd : Nat.card d.range ≤ Nat.card A :=
      Nat.card_le_card_of_surjective _ d.rangeRestrict_surjective
    exact h.trans ((Nat.mul_le_mul_left A.index hd).trans_eq A.index_mul_card)
  have same : Nat.card G = Nat.card H := by
    rw [← A.index_mul_card, ← B.index_mul_card, hidx, Nat.card_congr u.toEquiv]
  obtain ⟨e, he⟩ := equiv_of_graph R hleft hright size same
  exact ⟨e, he (x,y) ((show zpowers (x,y) ≤ R from le_sup_right) (mem_zpowers _)),
    fun a => he (d a) ((show d.range ≤ R from le_sup_left) ⟨a, rfl⟩)⟩

end
end Gauss
end

section
namespace Gauss.Elem
open Subgroup
open scoped Classical

variable {K : Type*} [Group K] {E B : Subgroup K} [B.Normal]

theorem gen_iff {y : K} :
    B ⊔ zpowers y = ⊤ ↔ zpowers (QuotientGroup.mk' B y) = ⊤ := by
  have hk : B.map (QuotientGroup.mk' B) = ⊥ :=
    (Subgroup.map_eq_bot_iff B).mpr (by rw [QuotientGroup.ker_mk'])
  constructor
  · intro h
    have hm := congrArg (Subgroup.map (QuotientGroup.mk' B)) h
    rwa [Subgroup.map_sup, hk, bot_sup_eq, MonoidHom.map_zpowers,
      map_top_of_surjective _ (QuotientGroup.mk'_surjective B)] at hm
  · intro h
    rw [← MonoidHom.map_zpowers] at h
    have hm := congrArg (Subgroup.comap (QuotientGroup.mk' B)) h
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_comm, comap_top] at hm

variable [Fintype K]

/-- An automorphism is counted for just one image of the specified subgroup
and just one image of the specified element in the associated quotient. -/
theorem count {x : K} (hy : ∃ y, B ⊔ zpowers y = ⊤) (hi : E.index = B.index)
    {Z : Type*} (data : ∀ q : {q : K ⧸ B // zpowers q = ⊤},
      ∃ f : Z → MulAut K, Function.Injective f ∧
        ∀ z, E.map (f z).toMonoidHom = B ∧ QuotientGroup.mk' B (f z x) = q.val) :
    Nat.card Z * Nat.totient E.index ≤ Nat.card {e : MulAut K // E.map e.toMonoidHom = B} := by
  let Q := {q : K ⧸ B // zpowers q = ⊤}
  have hQ : Nat.card Q = Nat.totient E.index := by
    obtain ⟨y,hy⟩ := hy
    have : IsCyclic (K ⧸ B) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_,gen_iff.mp hy⟩
    unfold Q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, cardGenerators,
      if_pos (inferInstance : IsCyclic (⊤ : Subgroup (K ⧸ B))),
      IsCyclic.card_mulAut, Subgroup.card_top, hi, index_eq_card]
  choose f hfinj hf using data
  rw [← hQ, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun z : Z × Q => ⟨f z.2 z.1,(hf z.2 z.1).1⟩) ?_
  rintro ⟨u,q⟩ ⟨v,r⟩ h
  have he : f q u = f r v := congrArg Subtype.val h
  have heq : q = r := Subtype.ext (by rw [← (hf q u).2, he, (hf r v).2])
  subst r
  exact Prod.ext (hfinj q he) rfl

omit [B.Normal] in
theorem many (E : Subgroup K) (T : Finset (Subgroup K)) (n : ℕ)
    (hT : ∀ B ∈ T, n ≤ Nat.card {e : MulAut K // E.map e.toMonoidHom = B}) :
    T.card * n ≤ Nat.card (MulAut K) := by
  let D (B : Subgroup K) := {e : MulAut K // E.map e.toMonoidHom = B}
  calc
    T.card * n = ∑ _B ∈ T, n := by simp
    _ ≤ ∑ B ∈ T, Nat.card (D B) := Finset.sum_le_sum hT
    _ ≤ ∑ B : Subgroup K, Nat.card (D B) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
    _ = Nat.card (MulAut K) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun e : MulAut K => E.map e.toMonoidHom))

end Gauss.Elem
end

section
/-!
For a cyclic group C of order 2^k and D of order two, an automorphism of C × D
amounts to a pair of generators of specified orders. Every noncyclic proper
subgroup lies in the previous group of the family. Counting those subgroups by
induction gives the required values of the Gauss function.
-/

namespace Gauss.RankTwo

open Subgroup
open scoped Classical
noncomputable section

variable {G : Type*} [CommGroup G]

/-- The subgroup of elements killed by n. -/
def tor (G : Type*) [CommGroup G] (n : ℕ) : Subgroup G :=
  (powMonoidHom n).ker

@[simp] theorem mem_tor {n : ℕ} {x : G} : x ∈ tor G n ↔ x ^ n = 1 := Iff.rfl

theorem cardTor [Fintype G] [IsCyclic G] {n : ℕ} (hn : 0 < n)
    (hd : n ∣ Nat.card G) : Nat.card (tor G n) = n := by
  apply le_antisymm
  · change Nat.card {x : G // x ^ n = 1} ≤ n
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le hn
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨d, hd⟩ := hd
  have hd' : 0 < d := by
    by_contra! h
    have := Nat.card_pos (α := G)
    rw [hd, Nat.eq_zero_of_le_zero h, mul_zero] at this
    omega
  have he : orderOf (g ^ d) = n := by
    rw [orderOf_pow, hg, hd, Nat.gcd_eq_right (dvd_mul_left d n),
      Nat.mul_div_cancel _ hd']
  have hle : zpowers (g ^ d) ≤ tor G n := by
    rw [zpowers_le, mem_tor, ← he]
    exact pow_orderOf_eq_one _
  simpa only [Nat.card_zpowers, he] using Subgroup.card_le_of_le hle

theorem halfBound [Finite G] (H : Subgroup G) (hne : H ≠ ⊤) :
    2 * Nat.card H ≤ Nat.card G := by
  have hpos : 0 < H.index :=
    Nat.pos_of_ne_zero fun h => by
      have hc := H.index_mul_card
      rw [h, zero_mul] at hc
      exact Nat.card_pos.ne hc
  have h1 : H.index ≠ 1 := mt index_eq_one.mp hne
  calc
    _ ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ (by omega)
    _ = _ := H.index_mul_card

theorem genMap {C : Type*} [CommGroup C] {a : C}
    (ha : ∀ c, c ∈ zpowers a) {x : G} (hx : orderOf x = Nat.card C) :
    ∃ f : C →* G, f a = x := by
  let z : zpowers x := ⟨x, mem_zpowers x⟩
  have hz : ∀ u, u ∈ zpowers z := by
    intro u
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp u.property
    exact mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
  let d := zmodMulEquivOfGenerator ha (rfl : Nat.card C = Nat.card C)
  let e := zmodMulEquivOfGenerator hz ((Nat.card_zpowers x).trans hx)
  refine ⟨(zpowers x).subtype.comp (d.symm.trans e).toMonoidHom, ?_⟩
  change (e (d.symm a)).val = x
  simp [d, e, z]

theorem fullRange [Finite G] {x y : G} (hx : 2 * orderOf x = Nat.card G)
    (hy : y ∉ zpowers x) {φ : G →* G} (h1 : x ∈ φ.range) (h2 : y ∈ φ.range) :
    Function.Surjective φ := by
  rw [← MonoidHom.range_eq_top]
  by_contra h
  have he : zpowers x = φ.range := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr h1)
    rw [Nat.card_zpowers]
    have := halfBound φ.range h
    omega
  exact hy (he.symm ▸ h2)

variable {C D : Type} [CommGroup C] [CommGroup D]

/-- Ordered generating pairs. -/
abbrev Pairs (G : Type) [CommGroup G] (m : ℕ) :=
  Σ x : {x : G // orderOf x = m}, {y : tor G 2 // y.val ∉ zpowers x.val}

/-- The images of two fixed generators determine an automorphism. A pair of the prescribed form generates the whole group since it generates strictly more than half of it. -/
theorem pairCount [Fintype C] [Fintype D] [IsCyclic C] [IsCyclic D]
    (hD : Nat.card D = 2) :
    Nat.card (MulAut (C × D)) = Nat.card (Pairs (C × D) (Nat.card C)) := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := D)
  let u : C × D := (a, 1)
  let v : C × D := (1, b)
  have hu : orderOf u = Nat.card C := by
    rw [show u = (a, (1:D)) from rfl, Prod.orderOf, orderOf_one, Nat.lcm_one_right]
    exact orderOf_eq_card_of_forall_mem_zpowers ha
  have hv : orderOf b = 2 := (orderOf_eq_card_of_forall_mem_zpowers hb).trans hD
  have hv2 : v ^ 2 = 1 := by
    ext
    · simp [v]
    · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hv : orderOf b ∣ 2)
  have hvu : v ∉ zpowers u := by
    intro h
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
    have hb' : b = 1 := by simpa [u,v] using (congrArg Prod.snd hj).symm
    rw [hb', orderOf_one] at hv
    omega
  let φ : MulAut (C × D) → Pairs (C × D) (Nat.card C) := fun e =>
    ⟨⟨e u, (e.orderOf_eq u).trans hu⟩,
      ⟨⟨e v, mem_tor.mpr (by rw [← map_pow, hv2, map_one])⟩, by
        intro h
        obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
        exact hvu (mem_zpowers_iff.mpr ⟨j, e.injective ((map_zpow e u j).trans hj)⟩)⟩⟩
  apply Nat.card_congr
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro e f hef
    have he : e u = f u := congrArg (fun p => p.fst.val) hef
    have hf : e v = f v := congrArg (fun p => p.snd.val.val) hef
    ext ⟨c,d⟩ : 1
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (ha c)
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (hb d)
    rw [show (a ^ i, b ^ j) = u ^ i * v ^ j by ext <;> simp [u,v]]
    simp only [map_mul, map_zpow, he, hf]
  · rintro ⟨⟨x,hx⟩, ⟨⟨y,hy⟩,hy'⟩⟩
    change y ∉ zpowers x at hy'
    have ho : orderOf y = Nat.card D := by
      rw [hD]
      apply orderOf_eq_prime_pow (n := 0) (p := 2)
      · simp only [pow_zero, pow_one]
        rintro rfl
        exact hy' (one_mem _)
      · simpa only [zero_add, pow_one] using mem_tor.mp hy
    obtain ⟨f,hf⟩ := genMap ha hx
    obtain ⟨g,hg⟩ := genMap hb ho
    let ψ := f.coprod g
    have hψ₁ : ψ u = x := by simp [ψ, u, hf]
    have hψ₂ : ψ v = y := by simp [ψ, v, hg]
    have hsurj : Function.Surjective ψ :=
      fullRange (by rw [hx, Nat.card_prod, hD, mul_comm]) hy' ⟨u, hψ₁⟩ ⟨v, hψ₂⟩
    let e := MulEquiv.ofBijective ψ
      ((Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hsurj, rfl⟩)
    refine ⟨e, ?_⟩
    clear hf hg
    subst x y
    rfl

end
end Gauss.RankTwo

namespace Gauss.RankTwo
open Subgroup
open scoped Classical

variable {C D G : Type} [CommGroup C] [CommGroup D] [CommGroup G]

omit [CommGroup G] in
theorem cardOutside [Fintype G] (P : G → Prop) :
    Nat.card {x : G // ¬ P x} = Nat.card G - Nat.card {x : G // P x} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

theorem cardTorInter (H : Subgroup G) :
    Nat.card {y : tor G 2 // y.val ∈ H} = Nat.card (tor H 2) := by
  apply Nat.card_congr
  refine ⟨fun y => ⟨⟨y.val.val, y.property⟩, mem_tor.mpr (Subtype.ext ?_)⟩,
    fun z => ⟨⟨z.val.val, mem_tor.mpr ?_⟩, z.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  · exact mem_tor.mp y.val.property
  · exact congrArg Subtype.val (mem_tor.mp z.property)

theorem powD (hD : Nat.card D = 2) {n : ℕ} (hn : 2 ∣ n) (d : D) : d ^ n = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_natCard d) (by rwa [hD]))

theorem cardTorProd (C : Type) [CommGroup C] (hD : Nat.card D = 2) {n : ℕ}
    (hn : 2 ∣ n) : Nat.card (tor (C × D) n) = Nat.card (tor C n) * 2 := by
  rw [← hD, ← Nat.card_prod]
  apply Nat.card_congr
  refine ⟨fun x => (⟨x.val.1, mem_tor.mpr ?_⟩, x.val.2),
    fun z => ⟨(z.1.val,z.2), mem_tor.mpr (Prod.ext ?_ ?_)⟩, fun _ => rfl, fun _ => rfl⟩
  · exact congrArg Prod.fst (mem_tor.mp x.property)
  · exact mem_tor.mp z.1.property
  · exact powD hD hn _

theorem powCD (hC : Nat.card C = 2 ^ (k+1)) (hD : Nat.card D = 2) (x : C × D) :
    x ^ (2 ^ (k+1)) = 1 := by
  apply Prod.ext
  · change x.1 ^ (2 ^ (k+1)) = 1
    rw [← hC]
    exact pow_card_eq_one'
  · exact powD hD (dvd_pow_self _ (Nat.succ_ne_zero _)) x.2

theorem orderCount [Fintype C] [Fintype D] [IsCyclic C]
    (hC : Nat.card C = 2 ^ (k+1)) (hD : Nat.card D = 2) :
    Nat.card {x : C × D // orderOf x = Nat.card C} =
      if k = 0 then 3 else 2 ^ (k+1) := by
  have hi : ∀ x : C × D, orderOf x = Nat.card C ↔ x ∉ tor (C × D) (2 ^ k) := by
    intro x
    rw [hC, mem_tor]
    constructor
    · intro hx h
      have hle := orderOf_le_of_pow_eq_one (by positivity) h
      rw [hx, pow_succ] at hle
      have : 0 < 2 ^ k := by positivity
      omega
    · intro h
      exact orderOf_eq_prime_pow h (powCD hC hD x)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hi), cardOutside (· ∈ tor (C × D) (2 ^ k))]
  change Nat.card (C × D) - Nat.card (tor (C × D) (2 ^ k)) = _
  rw [Nat.card_prod, hC, hD]
  split
  · rename_i hk
    subst k
    have ht : tor (C × D) 1 = ⊥ := by ext; simp
    simp only [pow_zero, ht, Subgroup.card_bot]
    decide
  · rename_i hk
    rw [cardTorProd C hD (dvd_pow_self _ hk), cardTor (by positivity)
      (by rw [hC]; exact pow_dvd_pow _ (Nat.le_succ _)), pow_succ]
    omega

theorem cardAutProduct [Fintype C] [Fintype D] [IsCyclic C] [IsCyclic D]
    (hC : Nat.card C = 2 ^ (k+1)) (hD : Nat.card D = 2) :
    Nat.card (MulAut (C × D)) = (if k = 0 then 3 else 2 ^ (k+1)) * 2 := by
  have hd : 2 ∣ Nat.card C := by rw [hC]; exact dvd_pow_self _ (Nat.succ_ne_zero _)
  have h2 : Nat.card (tor (C × D) 2) = 4 := by
    rw [cardTorProd C hD (dvd_refl 2), cardTor (by decide) hd]
  have hy : ∀ x : {x : C × D // orderOf x = Nat.card C},
      Nat.card {y : tor (C × D) 2 // y.val ∉ zpowers x.val} = 2 := by
    intro x
    rw [cardOutside (fun y : tor (C × D) 2 => y.val ∈ zpowers x.val),
      h2, cardTorInter, cardTor (by decide) (by rw [Nat.card_zpowers, x.property]; exact hd)]
  rw [pairCount hD, Nat.card_sigma]
  simp_rw [hy]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    orderCount hC hD]

end Gauss.RankTwo

namespace Gauss
open OMA.S_gauss_group_values_below_seven_halves
open Subgroup
open scoped Classical

namespace RankTwo

variable {C D : Type} [CommGroup C] [CommGroup D] [Fintype C] [Fintype D]

noncomputable def excess (G : Type) [CommGroup G] [Fintype G] : ℕ :=
  ∑ H : Subgroup G, if IsCyclic H then 0 else Nat.card (MulAut H)

theorem excessStep (e : C →* D) (he : Function.Injective e)
    (he' : e.range ≠ ⊤) (hn : ¬ IsCyclic D)
    (hc : ∀ H : Subgroup D, H ≠ ⊤ → ¬H ≤ e.range → IsCyclic H) :
    excess D = excess C + Nat.card (MulAut D) := by
  let w := fun H : Subgroup D =>
    if H = ⊤ then 0 else if IsCyclic H then 0 else Nat.card (MulAut H)
  have hr : excess C = ∑ H, w H := by
    refine Fintype.sum_of_injective (map e) (map_injective he) _ w ?_ ?_
    · intro H h
      by_cases ht : H = ⊤
      · exact if_pos ht
      have hh : ¬H ≤ e.range := fun hle => h ⟨H.comap e, map_comap_eq_self hle⟩
      simp only [w, if_neg ht, if_pos (hc H ht hh)]
    · intro K
      have ht : map e K ≠ ⊤ := by
        intro h
        exact he' (top_unique (h ▸ K.map_le_range e))
      let t := K.equivMapOfInjective e he
      have hi : IsCyclic K ↔ IsCyclic (K.map e) :=
        ⟨fun _ => isCyclic_of_surjective t t.surjective,
          fun _ => isCyclic_of_surjective t.symm t.symm.surjective⟩
      simp only [w, if_neg ht, ← hi, Nat.card_congr (MulAut.congr t).toEquiv]
  rw [hr, show Nat.card (MulAut D) =
      ∑ H : Subgroup D, if H = ⊤ then Nat.card (MulAut D) else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro H _
  by_cases ht : H = ⊤
  · subst H
    have ht' : ¬IsCyclic (⊤ : Subgroup D) :=
      fun _ => hn (isCyclic_of_surjective topEquiv topEquiv.surjective)
    simp only [w, if_neg ht', if_true, zero_add]
    exact Nat.card_congr (MulAut.congr topEquiv).toEquiv
  · simp only [w, if_neg ht, add_zero]

/-- A subgroup outside the smaller product contains an element of order half the group size. If proper, it is cyclic. -/
theorem properExcess [IsCyclic C] (hC : Nat.card C = 2 ^ (k+1)) (hD : Nat.card D = 2) :
    excess (C × D) = excess (tor C (2 ^ k) × D) + Nat.card (MulAut (C × D)) := by
  let K := tor C (2 ^ k)
  let e : (K × D) →* (C × D) := K.subtype.prodMap (MonoidHom.id D)
  have he : Function.Injective e := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd C D) h)
  have he' : e.range ≠ ⊤ := by
    intro h
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C)
    obtain ⟨z,hz⟩ := MonoidHom.range_eq_top.mp h (x,1)
    have hf : z.1.val = x := congrArg Prod.fst hz
    have hmem : x ∈ K := hf ▸ z.1.property
    have ho := orderOf_le_of_pow_eq_one (by positivity) (mem_tor.mp hmem)
    rw [hx, hC, pow_succ] at ho
    have : 0 < 2 ^ k := by positivity
    omega
  have hn : ¬IsCyclic (C × D) := by
    intro h
    obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := C × D)
    have ho := orderOf_le_of_pow_eq_one (by positivity) (powCD hC hD x)
    rw [hx, Nat.card_prod, hC, hD] at ho
    have : 0 < 2 ^ (k+1) := by positivity
    omega
  refine excessStep e he he' hn ?_
  intro H hH hnH
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ H, x ∉ e.range := by
    by_contra! h
    exact hnH (fun _ hx => h _ hx)
  have hpow : x ^ (2 ^ k) ≠ 1 := by
    intro h
    have hm : x.1 ∈ K := mem_tor.mpr (congrArg Prod.fst h)
    exact hne ⟨(⟨x.1,hm⟩,x.2), rfl⟩
  apply isCyclic_of_card_le_orderOf (⟨x,hx⟩ : H)
  rw [Subgroup.orderOf_mk, orderOf_eq_prime_pow hpow (powCD hC hD x)]
  have hb := halfBound H hH
  rw [Nat.card_prod, hC, hD] at hb
  omega

/-- The total contribution of noncyclic subgroups is twice the group order minus two. -/
theorem excessProduct [IsCyclic C] [IsCyclic D]
    (k : ℕ) (hC : Nat.card C = 2 ^ (k+1)) (hD : Nat.card D = 2) :
    excess (C × D) + 2 = 4 * 2 ^ (k+1) := by
  induction k generalizing C with
  | zero =>
    have hK : Nat.card (tor C (2 ^ 0) × D) = 2 := by
      rw [Nat.card_prod, hD, cardTor (by decide) (by simp)]
      decide
    have := isCyclic_of_prime_card hK
    have h0 : excess (tor C (2 ^ 0) × D) = 0 := by
      apply Finset.sum_eq_zero
      intro H _
      exact if_pos (inferInstance : IsCyclic H)
    rw [properExcess hC hD, cardAutProduct hC hD, h0]
    decide
  | succ k ih =>
    have hK : Nat.card (tor C (2 ^ (k+1))) = 2 ^ (k+1) :=
      cardTor (by positivity) (by rw [hC]; exact pow_dvd_pow _ (Nat.le_succ _))
    have hi := ih hK
    rw [properExcess hC hD, cardAutProduct hC hD, if_neg (Nat.succ_ne_zero k)]
    rw [pow_succ _ (k+1)]
    omega

end RankTwo

theorem realizeSeq (k : ℕ) (hk : 1 ≤ k) : (3 - 1 / 2 ^ k : ℝ) ∈ I := by
  obtain _|k := k
  · omega
  let C := Multiplicative (ZMod (2 ^ (k+1)))
  let D := Multiplicative (ZMod 2)
  have hC : Nat.card C = 2 ^ (k+1) := Nat.card_zmod _
  have hD : Nat.card D = 2 := Nat.card_zmod _
  refine ⟨C × D, inferInstance, inferInstance, ?_⟩
  have he := RankTwo.excessProduct k hC hD
  have hs : S (C × D) + 2 = 6 * 2 ^ (k+1) := by
    rw [splitS, Nat.card_prod, hC, hD]
    unfold RankTwo.excess at he
    omega
  have hs' : (S (C × D) : ℝ) + 2 = 6 * 2 ^ (k+1) := by exact_mod_cast hs
  rw [f, Nat.card_prod, hC, hD, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  linarith

end Gauss
end

section
namespace Gauss.Elem
open Subgroup MulAction
open scoped Classical

variable {E : Type*} [CommGroup E] {p : ℕ}

/-- A linear isomorphism of two lines carrying one nonzero vector to the other
extends to an automorphism of the elementary abelian group. -/
theorem move (hp : p.Prime) (hE : ∀ u : E, u ^ p = 1)
    {a b : E} (h : a = 1 ↔ b = 1) : ∃ e : MulAut E, e a = b := by
  by_cases ha : a = 1
  · exact ⟨1, by rw [ha, h.mp ha, map_one]⟩
  have hb := mt h.mpr ha
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (Additive E) :=
    AddCommGroup.zmodModule (n := p) (G := Additive E) (fun u => show (u.toMul) ^ p = 1 from hE u.toMul)
  let f := LinearEquiv.toSpanNonzeroSingleton (ZMod p) (Additive E) (Additive.ofMul a)
    (show Additive.ofMul a ≠ 0 from ha)
  let g := LinearEquiv.toSpanNonzeroSingleton (ZMod p) (Additive E) (Additive.ofMul b)
    (show Additive.ofMul b ≠ 0 from hb)
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  have hh := he (f 1)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at hh
  simp only [g, f, LinearEquiv.toSpanNonzeroSingleton_one] at hh
  exact ⟨e.toAddEquiv.toMultiplicative, hh.symm⟩

theorem klein (he : ∀ a : E, a ^ 2 = 1) (hc : Nat.card E = 4) :
    IsKleinFour E := by
  have : Finite E := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨hc, (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr ?_⟩
  intro a ha
  exact orderOf_eq_prime_pow (p := 2) (n := 0) (by simpa) (by simpa using he a)

theorem cardAutFour (he : ∀ a : E, a ^ 2 = 1) (hc : Nat.card E = 4) :
    Nat.card (MulAut E) = 6 := by
  let C := Multiplicative (ZMod 2)
  have hC : Nat.card C = 2 := Nat.card_zmod _
  have := klein he hc
  have := klein (E := C × C) (Gauss.RankTwo.powCD (k := 0) hC hC) (by
    rw [Nat.card_prod, hC])
  obtain ⟨t⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := E) (G₂ := C × C)
  rw [Nat.card_congr (MulAut.congr t).toEquiv,
    Gauss.RankTwo.cardAutProduct (k := 0) hC hC]
  decide

variable [Fintype E]

theorem cardStab (a : E) :
    Nat.card (MulAut E) ≤ Nat.card E * Nat.card (stabilizer (MulAut E) a) := by
  have hq := Nat.card_le_card_of_injective (fun u : orbit (MulAut E) a => u.val)
    Subtype.val_injective
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ hq)
  simp only [Nat.card_eq_fintype_card, card_orbit_mul_card_stabilizer_eq_card_group]

theorem cardStabFour (a : E) (he : ∀ u : E, u ^ 2 = 1) (hc : Nat.card E = 4) :
    8 ≤ Nat.card E * Nat.card (stabilizer (MulAut E) a) := by
  have h := cardStab a
  rw [hc, cardAutFour he hc] at h
  rw [hc]
  omega

end Gauss.Elem
end

section
namespace Gauss
open Subgroup MulAction
open scoped Classical
namespace Elem

variable {K : Type*} [CommGroup K] [Fintype K] {E B : Subgroup K}
  {x : K} {p m : ℕ}

/-- Extend all the compatible assignments of values on the subgroup and one lift. -/
theorem extendFamily (hx : E ⊔ zpowers x = ⊤) (hi : E.index = B.index)
    (q : {q : K ⧸ B // zpowers q = ⊤})
    {Z : Type*} (u : Z → (E ≃* B)) (y : Z → K)
    (hq : ∀ z, QuotientGroup.mk' B (y z) = q.val)
    (hpow : ∀ z, (u z ⟨x ^ E.index, E.pow_index_mem x⟩ : K) = (y z) ^ E.index)
    (hinj : ∀ z w, y z = y w → u z = u w → z = w) :
    ∃ f : Z → MulAut K, Function.Injective f ∧
      ∀ z, E.map (f z).toMonoidHom = B ∧ QuotientGroup.mk' B (f z x) = q.val := by
  have h : ∀ z, ∃ e : MulAut K, e x = y z ∧ ∀ a : E, e a = (u z a : K) := by
    intro z
    have hg : B ⊔ zpowers (y z) = ⊤ := gen_iff.mpr (by rw [hq]; exact q.property)
    apply extend_cyclic_equiv (u z) x (y z) hx hg hi
    · intro a ha
      have he : a = ⟨x ^ E.index, E.pow_index_mem x⟩ := Subtype.ext ha
      rw [he, hpow]
    · intro a b he
      rw [mul_comm x, mul_assoc, mul_inv_cancel, mul_one] at he
      rw [Subtype.ext he, mul_comm (y z), mul_assoc, mul_inv_cancel, mul_one]
  choose f hf hu using h
  refine ⟨f, ?_, ?_⟩
  · intro z w he
    apply hinj
    · rw [← hf, ← hf, he]
    · ext a
      exact (hu z a).symm.trans (by rw [he, hu])
  · intro z
    refine ⟨?_, by rw [hf, hq]⟩
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      exact (hu z ⟨a,ha⟩).symm ▸ (u z ⟨a,ha⟩).property
    · intro b hb
      obtain ⟨a,ha⟩ := (u z).surjective ⟨b,hb⟩
      exact ⟨a.val, a.property, (hu z a).trans (congrArg Subtype.val ha)⟩

omit [Fintype K] in
theorem transferExp (t : E ≃* B) (hE : ∀ a : E, a ^ p = 1) : ∀ b : B, b ^ p = 1 := by
  intro b
  obtain ⟨a, rfl⟩ := t.surjective b
  rw [← map_pow, hE, map_one]

theorem coprimeLift (hB : ∀ b : B, b ^ p = 1) (hc : p.Coprime m)
    (hi : m = B.index) (q : K ⧸ B) (b : B) :
    ∃ y : K, QuotientGroup.mk' B y = q ∧ y ^ m = b := by
  have hiPow : Function.Injective (fun d : B => d ^ m) := by
    intro c d h
    change c ^ m = d ^ m at h
    have ho : orderOf (c / d) ∣ p.gcd m :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (hB _))
        (orderOf_dvd_iff_pow_eq_one.mpr (by rw [div_pow, h, div_self']))
    rw [hc.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff, div_eq_one] at ho
    exact ho
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective B q
  let r : B := ⟨y ^ m, by rw [hi]; exact B.pow_index_mem _⟩
  obtain ⟨d, hd⟩ := Finite.surjective_of_injective hiPow (b / r)
  refine ⟨(d : K) * y, ?_, ?_⟩
  · have hm : QuotientGroup.mk' B (d : K) = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact d.property
    rw [map_mul, hm, one_mul, hy]
  · rw [mul_pow]
    exact congrArg Subtype.val (eq_div_iff_mul_eq'.mp hd)

theorem coprimeBound (hE : ∀ a : E, a ^ p = 1) (hc : p.Coprime E.index)
    (hx : E ⊔ zpowers x = ⊤) (hy : ∃ y, B ⊔ zpowers y = ⊤)
    (hi : E.index = B.index) (t : E ≃* B) :
    Nat.card (MulAut E) * E.index.totient ≤
      Nat.card {e : MulAut K // E.map e.toMonoidHom = B} := by
  apply count (x := x) hy hi
  intro q
  let u := fun z : MulAut E => z.trans t
  let a : E := ⟨x ^ E.index, E.pow_index_mem x⟩
  choose y hq hpow using fun z => coprimeLift (transferExp t hE) hc hi q.val (u z a)
  apply extendFamily hx hi q u y hq (fun z => (hpow z).symm)
  intro z w _ h
  apply MulEquiv.ext
  intro c
  exact t.injective (DFunLike.congr_fun h c)

omit [Fintype K] in
theorem expOfGen (hx : E ⊔ zpowers x = ⊤) (hE : ∀ a : E, a ^ m = 1)
    (hpow : x ^ m = 1) (z : K) : z ^ m = 1 := by
  have h : E ≤ RankTwo.tor K m :=
    fun a ha => RankTwo.mem_tor.mpr (congrArg Subtype.val (hE ⟨a,ha⟩))
  have hx' : zpowers x ≤ RankTwo.tor K m := zpowers_le.mpr (RankTwo.mem_tor.mpr hpow)
  exact RankTwo.mem_tor.mp ((sup_le h hx') (hx.symm ▸ mem_top z))

theorem divBound (hp : p.Prime) (hE : ∀ a : E, a ^ p = 1) (hd : p ∣ E.index)
    (hx : E ⊔ zpowers x = ⊤) (hy : ∃ y, B ⊔ zpowers y = ⊤)
    (hi : E.index = B.index) (t : E ≃* B) :
    Nat.card E * Nat.card (stabilizer (MulAut E) (⟨x ^ E.index,E.pow_index_mem x⟩ : E)) *
      E.index.totient ≤ Nat.card {e : MulAut K // E.map e.toMonoidHom = B} := by
  have he : ∀ a : E, a ^ E.index = 1 := fun a =>
    orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr (hE a)) hd)
  let a : E := ⟨x ^ E.index, E.pow_index_mem x⟩
  rw [Nat.card_congr t.toEquiv, ← Nat.card_prod]
  apply count (x := x) hy hi
  intro q
  obtain ⟨y, hq⟩ := QuotientGroup.mk'_surjective B q.val
  have hg : B ⊔ zpowers y = ⊤ := gen_iff.mpr (by rw [hq]; exact q.property)
  let b : B := ⟨y ^ E.index, by rw [hi]; exact B.pow_index_mem _⟩
  have hab : a = 1 ↔ t.symm b = 1 := by
    rw [t.symm_apply_eq, map_one]
    exact ⟨fun h => Subtype.ext (expOfGen hx he (congrArg Subtype.val h) y),
      fun h => Subtype.ext (expOfGen hg (transferExp t he) (congrArg Subtype.val h) x)⟩
  obtain ⟨r,hr⟩ := move hp hE hab
  let Z := B × stabilizer (MulAut E) a
  let u := fun z : Z => (z.2.val.trans r).trans t
  let g := fun z : Z => (z.1.val * y)
  apply extendFamily hx hi q u g
  · intro z
    have hm : QuotientGroup.mk' B z.1.val = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact z.1.property
    rw [show g z = z.1.val * y from rfl, map_mul, hm, one_mul, hq]
  · intro z
    have hs : z.2.val a = a := mem_stabilizer_iff.mp z.2.property
    have hz : z.1.val ^ E.index = 1 := congrArg Subtype.val (transferExp t he z.1)
    change (t (r (z.2.val a)) : K) = (z.1.val * y) ^ E.index
    rw [hs, hr, t.apply_symm_apply, mul_pow, hz, one_mul]
  · intro z w h heq
    refine Prod.ext (Subtype.ext (mul_right_cancel h)) (Subtype.ext ?_)
    apply MulEquiv.ext
    intro c
    exact r.injective (t.injective (DFunLike.congr_fun heq c))

end Elem
end Gauss

namespace Gauss
open Subgroup
open scoped Classical

/-- Sum over all the chosen possible images of the elementary abelian kernel.
For a Klein four kernel and even quotient order the factor improves to eight. -/
theorem elementaryCap {K : Type*} [Group K] [Fintype K] (hcomm : ∀ x y : K, x*y=y*x)
    {p : ℕ} (hp : p.Prime) (E : Subgroup K) (hE : ∀ x : E, x^p=1)
    (hgen : ∃ x, E ⊔ zpowers x = ⊤) (T : Finset (Subgroup K))
    (hT : ∀ B ∈ T, Nonempty (E ≃* B) ∧ ∃ y, B ⊔ zpowers y = ⊤) :
    T.card * (if p=2 ∧ Nat.card E=4 ∧ 2∣E.index then 8 else Nat.card (MulAut E)) *
      Nat.totient E.index ≤ Nat.card (MulAut K) := by
  let : CommGroup K := { (inferInstance : Group K) with mul_comm := hcomm }
  rw [mul_assoc]
  apply Elem.many E
  intro B hB
  obtain ⟨⟨t⟩,hy⟩ := hT B hB
  obtain ⟨x,hx⟩ := hgen
  have hi : E.index = B.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := E))
    rw [E.index_mul_card, Nat.card_congr t.toEquiv, B.index_mul_card]
  by_cases hd : p ∣ E.index
  · refine le_trans (Nat.mul_le_mul_right _ ?_) (Elem.divBound hp hE hd hx hy hi t)
    split
    · rename_i h
      exact Elem.cardStabFour _ (h.1 ▸ hE) h.2.1
    · exact Elem.cardStab _
  · rw [if_neg (show ¬(p = 2 ∧ Nat.card E = 4 ∧ 2 ∣ E.index) from
      fun h => hd (h.1.symm ▸ h.2.2))]
    exact Elem.coprimeBound hE (hp.coprime_iff_not_dvd.mpr hd) hx hy hi t

end Gauss

namespace Gauss
open Subgroup

theorem elementaryCapBasic {K : Type*} [Group K] [Fintype K] (hcomm : IsMulCommutative K)
    {p : ℕ} (hp : p.Prime) (E : Subgroup K) (hE : ∀ x : E, x ^ p = 1)
    (hgen : ∃ x, E ⊔ zpowers x = ⊤) (T : Finset (Subgroup K))
    (hT : ∀ B ∈ T, Nonempty (E ≃* B) ∧ ∃ y, B ⊔ zpowers y = ⊤) :
    T.card * Nat.card (MulAut E) * Nat.totient E.index ≤ Nat.card (MulAut K) := by
  have h := elementaryCap (isMulCommutative_iff.mp hcomm) hp E hE hgen T hT
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)) h
  split
  · rename_i hs
    let : CommGroup K := { (inferInstance : Group K) with mul_comm := isMulCommutative_iff.mp hcomm }
    rw [Elem.cardAutFour (E := E) (hs.1 ▸ hE) hs.2.1]
    decide
  · exact le_rfl

end Gauss
end

section
namespace Gauss

open Subgroup

/-- A generator of the image of a finite cyclic group lifts to a generator. -/
theorem lift_cyclic_generator {G H : Type*} [Group G] [Finite G] [Group H]
    (f : G →* H) {x : G} {y : H} (h : zpowers (f x) = zpowers y) :
    ∃ z : G, zpowers z = zpowers x ∧ f z = y := by
  have hd := orderOf_map_dvd f x
  have hf := (isOfFinOrder_of_finite x).mono hd
  have hy : y ∈ zpowers (f x) := h.symm ▸ mem_zpowers y
  obtain ⟨n, en⟩ := hf.mem_powers_iff_mem_zpowers.mpr hy
  change f x ^ n = y at en
  have hc : n.Coprime (orderOf (f x)) := by
    have he : orderOf (f x ^ n) = orderOf (f x) := by
      rw [en, ← Nat.card_zpowers, ← Nat.card_zpowers, h]
    rw [hf.orderOf_pow, Nat.div_eq_self] at he
    exact (show (orderOf (f x)).Coprime n from he.resolve_left hf.orderOf_pos.ne').symm
  let : NeZero (orderOf x) := ⟨(orderOf_pos x).ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime _ hc)
  refine ⟨x ^ u.val.val, le_antisymm (zpowers_le.mpr ((zpowers x).pow_mem
    (mem_zpowers x) _)) (zpowers_le.mpr ?_), ?_⟩
  · obtain ⟨k,hk⟩ := exists_pow_eq_self_of_coprime (x := x) (ZMod.val_coe_unit_coprime u)
    have hm := (zpowers (x ^ u.val.val)).pow_mem (mem_zpowers _) k
    rwa [hk] at hm
  · rw [map_pow, ← en, pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff,
      ← ZMod.cast_eq_val, ← ZMod.unitsMap_val hd, hu, ZMod.coe_unitOfCoprime]

end Gauss
end

section
namespace Gauss.Z

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {A K : Subgroup G}

theorem auto_power [IsCyclic G] (e : MulAut G) : ∃ n : ℤ, ∀ a, e a = a ^ n := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hx (e x))
  refine ⟨n, fun a => ?_⟩
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp (hx a)
  rw [map_zpow, ← hn, ← zpow_mul, ← zpow_mul, mul_comm n m]

theorem auto_comm [IsCyclic G] (u v : MulAut G) (x : G) : u (v x) = v (u x) := by
  obtain ⟨n, hn⟩ := auto_power u
  rw [hn, hn, map_zpow]

theorem normal_le_cyclic [A.Normal] [IsCyclic A] (h : K ≤ A) : K.Normal := by
  refine ⟨fun a ha x => ?_⟩
  obtain ⟨n, hn⟩ := auto_power (MulAut.conjNormal (H := A) x)
  have eq := congrArg Subtype.val (hn ⟨a, h ha⟩)
  rw [MulAut.conjNormal_apply, Subgroup.coe_zpow] at eq
  exact eq.symm ▸ K.zpow_mem ha n

theorem derived [A.Normal] {x g : G} (hg : zpowers g = A) :
    ⁅A ⊔ zpowers x, A ⊔ zpowers x⁆ = zpowers ⁅x,g⁆ := by
  have hga : g ∈ A := hg ▸ mem_zpowers _
  have hc : zpowers ⁅x,g⁆ ≤ A := zpowers_le.mpr <|
    commutator_le_right ⊤ A (commutator_mem_commutator (mem_top x) hga)
  have : IsCyclic A := A.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, hg⟩
  have := normal_le_cyclic hc
  let π := QuotientGroup.mk' (zpowers ⁅x,g⁆)
  have he : ⁅π x, π g⁆ = 1 := by
    have h : ⁅x,g⁆ ∈ π.ker := by rw [QuotientGroup.ker_mk']; exact mem_zpowers _
    rwa [MonoidHom.mem_ker, map_commutatorElement] at h
  have hmc : zpowers (π g) ≤ centralizer (zpowers (π x) : Set _) := by
    rw [zpowers_le, mem_centralizer_iff]
    intro y hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    exact (show Commute (π x) (π g) from commutatorElement_eq_one_iff_mul_comm.mp he).zpow_left k
  refine le_antisymm ?_ (zpowers_le.mpr (commutator_mem_commutator
    (mem_sup_right (mem_zpowers x)) (mem_sup_left hga)))
  have heq : π.ker = zpowers ⁅x,g⁆ := QuotientGroup.ker_mk' _
  apply le_trans _ heq.le
  rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, Subgroup.map_sup,
    ← hg, MonoidHom.map_zpowers, MonoidHom.map_zpowers, commutator_eq_bot_iff_le_centralizer]
  refine sup_le (le_centralizer_iff.mpr (sup_le ?_ (le_centralizer_iff.mp hmc)))
    (le_centralizer_iff.mpr (sup_le hmc ?_))
  all_goals exact le_centralizer_iff_isMulCommutative.mpr IsCyclic.isMulCommutative

theorem same_derived [A.Normal] [IsCyclic A] {x y : G}
    (h : ⁅A ⊔ zpowers x, A ⊔ zpowers x⁆ = A)
    (hy : MulAut.conjNormal (H := A) y = MulAut.conjNormal (H := A) x) :
    ⁅A ⊔ zpowers y, A ⊔ zpowers y⁆ = A := by
  obtain ⟨g, hg⟩ := A.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  have he : y * g * y⁻¹ = x * g * x⁻¹ :=
    congrArg (fun f : MulAut A => (f ⟨g, hg ▸ mem_zpowers g⟩ : G)) hy
  rw [derived hg] at h ⊢
  rwa [commutatorElement_def, he, ← commutatorElement_def]

theorem generator_pow [A.Normal] [IsCyclic A] {x : G}
    (h : ⁅A ⊔ zpowers x, A ⊔ zpowers x⁆ = A) : x ^ A.index = 1 := by
  obtain ⟨g,hg⟩ := A.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  rw [derived hg] at h
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (show x ^ A.index ∈ zpowers g from
    hg.symm ▸ A.pow_index_mem x)
  have hc : Commute (x * g * x⁻¹) g := by
    have hm := (inferInstance : A.Normal).conj_mem g (hg ▸ mem_zpowers g) x
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (show x * g * x⁻¹ ∈ zpowers g from hg.symm ▸ hm)
    rw [← hn]
    exact (Commute.refl g).zpow_left n
  have he : orderOf g = orderOf ⁅x,g⁆ := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers, hg, h]
  rw [← hk, ← orderOf_dvd_iff_zpow_eq_one, he, orderOf_dvd_iff_zpow_eq_one,
    commutatorElement_def, hc.inv_right.mul_zpow, ← MulAut.conj_apply, ← map_zpow,
    inv_zpow, hk, MulAut.conj_apply, ← commutatorElement_def]
  exact commutatorElement_eq_one_iff_mul_comm.mpr ((Commute.refl x).pow_right _)

end Gauss.Z
end

section
namespace Gauss.Z

open Subgroup

noncomputable section

variable {G : Type*} [Group G] {A : Subgroup G}

def restrict (A : Subgroup G) [A.Characteristic] (e : MulAut G) : MulAut A :=
  (e.subgroupMap A).trans (MulEquiv.subgroupCongr
    (characteristic_iff_map_eq.mp inferInstance e))

theorem restrict_apply (A : Subgroup G) [A.Characteristic] (e : MulAut G) (a : A) :
    (restrict A e a : G) = e a := rfl

theorem gen_of_auto [A.Characteristic] {x : G} (hx : A ⊔ zpowers x = ⊤)
    (e : MulAut G) : A ⊔ zpowers (e x) = ⊤ := by
  have h := congrArg (Subgroup.map e.toMonoidHom) hx
  rwa [Subgroup.map_sup, MonoidHom.map_zpowers, characteristic_iff_map_eq.mp inferInstance e,
    Subgroup.map_top_of_surjective _ e.surjective] at h

theorem same_action_auto (A : Subgroup G) [A.Characteristic] [IsCyclic A]
    (x : G) (e : MulAut G) :
    MulAut.conjNormal (H := A) (e x) = MulAut.conjNormal (H := A) x := by
  apply MulEquiv.ext
  intro a
  obtain ⟨b, rfl⟩ := (restrict A e).surjective a
  rw [← auto_comm (restrict A e) (MulAut.conjNormal (H := A) x)]
  apply Subtype.ext
  rw [MulAut.conjNormal_apply, restrict_apply, restrict_apply, MulAut.conjNormal_apply,
    map_mul, map_mul, map_inv]

theorem card_internal [Finite G] [A.Characteristic] [IsCyclic A] {x : G}
    (hx : A ⊔ zpowers x = ⊤) (hd : ⁅(⊤ : Subgroup G), ⊤⁆ = A) :
    Nat.card (MulAut G) = Nat.card (MulAut A) *
      Nat.card {y : G // A ⊔ zpowers y = ⊤ ∧
        MulAut.conjNormal (H := A) y = MulAut.conjNormal (H := A) x} := by
  let E : MulAut G → MulAut A × {y : G // A ⊔ zpowers y = ⊤ ∧
      MulAut.conjNormal (H := A) y = MulAut.conjNormal (H := A) x} :=
    fun e => (restrict A e, ⟨e x, gen_of_auto hx e, same_action_auto A x e⟩)
  suffices h : Function.Bijective E by
    rw [← Nat.card_prod]
    exact Nat.card_congr (Equiv.ofBijective E h)
  constructor
  · intro e e' he
    apply cyclic_extension_ext hx (congrArg (fun p => p.2.val) he)
    exact fun a => congrArg (fun p => (p.1 a : G)) he
  · rintro ⟨u, y, hy, he⟩
    have gx : x ^ A.index = 1 := generator_pow (by rwa [hx])
    have gy : y ^ A.index = 1 := generator_pow (by rwa [hy])
    have hp : ∀ a : A, (a : G) = x ^ A.index → (u a : G) = y ^ A.index := by
      intro a ha
      have ha' : a = 1 := Subtype.ext (ha.trans gx)
      rw [gy, ha', map_one, coe_one]
    have hc : ∀ a b : A, (b : G) = x * (a : G) * x⁻¹ →
        (u b : G) = y * (u a : G) * y⁻¹ := by
      intro a b hb
      have hb' : b = MulAut.conjNormal (H := A) x a := Subtype.ext hb
      rw [hb', auto_comm, ← he, MulAut.conjNormal_apply]
    obtain ⟨e, ex, ea⟩ := extend_cyclic_equiv u x y hx hy rfl hp hc
    exact ⟨e, Prod.ext (MulEquiv.ext fun a => Subtype.ext (ea a)) (Subtype.ext ex)⟩

theorem gen_coe_iff {K : Subgroup G} (ha : A ≤ K) (y : K) :
    (A.subgroupOf K ⊔ zpowers y = ⊤) ↔ A ⊔ zpowers (y : G) = K := by
  rw [← (map_injective K.subtype_injective).eq_iff, Subgroup.map_sup,
    map_subgroupOf_eq_of_le ha, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, K.range_subtype]
  rfl

theorem action_coe_iff {K : Subgroup G} [A.Normal] (ha : A ≤ K) (y x : K) :
    (MulAut.conjNormal (H := A.subgroupOf K) y = MulAut.conjNormal (H := A.subgroupOf K) x) ↔
      MulAut.conjNormal (H := A) (y : G) = MulAut.conjNormal (H := A) (x : G) := by
  constructor
  · intro h
    apply MulEquiv.ext
    intro a
    let b : A.subgroupOf K := ⟨⟨a, ha a.property⟩, a.property⟩
    exact Subtype.ext (congrArg (fun u : MulAut (A.subgroupOf K) => ((u b : K) : G)) h)
  · intro h
    apply MulEquiv.ext
    intro a
    let b : A := ⟨((a : K) : G), a.property⟩
    exact Subtype.ext (Subtype.ext (congrArg (fun u : MulAut A => (u b : G)) h))

open scoped Classical

theorem card_external [Fintype G] {K : Subgroup G} [A.Normal] [IsCyclic A]
    {x : G} (hx : A ⊔ zpowers x = K) (hd : ⁅K,K⁆ = A) :
    Nat.card (MulAut K) = Nat.card (MulAut A) *
      (Finset.univ.filter fun y : G => A ⊔ zpowers y = K ∧
        MulAut.conjNormal (H := A) y = MulAut.conjNormal (H := A) x).card := by
  have ha : A ≤ K := hx ▸ le_sup_left
  have hc : _root_.commutator K = A.subgroupOf K := by
    apply map_injective K.subtype_injective
    rwa [map_subtype_commutator, map_subgroupOf_eq_of_le ha]
  have : (A.subgroupOf K).Characteristic := by rw [← hc]; infer_instance
  let e := subgroupOfEquivOfLe ha
  have : IsCyclic (A.subgroupOf K) := isCyclic_of_surjective _ e.symm.surjective
  let z : K := ⟨x, hx ▸ mem_sup_right (mem_zpowers x)⟩
  rw [card_internal ((gen_coe_iff ha z).mpr hx) hc, Nat.card_congr (MulAut.congr e).toEquiv]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  refine Equiv.ofBijective (fun y => ⟨(y.val : G), ?_⟩) ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (gen_coe_iff ha _).mp y.property.1,
      (action_coe_iff ha _ z).mp y.property.2⟩
  constructor
  · intro a b h
    have t := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext t)
  · rintro ⟨y,hy⟩
    obtain ⟨hg,he⟩ := (Finset.mem_filter.mp hy).2
    let w : K := ⟨y, hg ▸ mem_sup_right (mem_zpowers y)⟩
    exact ⟨⟨w, (gen_coe_iff ha w).mpr hg, (action_coe_iff ha w z).mpr he⟩, rfl⟩

end

end Gauss.Z
end

section
namespace Gauss

open OMA.S_gauss_group_values_below_seven_halves
open Subgroup
open scoped Classical

namespace Z

variable {G : Type*} [Group G] {A K : Subgroup G}

theorem map_gen [A.Normal] [IsCyclic A] (x : G) :
    (A ⊔ zpowers x).map (MulAut.conjNormal (H := A)) =
      zpowers (MulAut.conjNormal (H := A) x) := by
  have ha : A.map (MulAut.conjNormal (H := A)) = ⊥ := by
    apply (Subgroup.map_eq_bot_iff A).mpr
    intro a h
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro b
    apply Subtype.ext
    change a * (b : G) * a⁻¹ = (b : G)
    have h' := le_centralizer_iff_isMulCommutative.mpr (IsCyclic.isMulCommutative (α := A)) h
    rw [← (mem_centralizer_iff.mp h' b b.property), mul_inv_cancel_right]
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, ha, bot_sup_eq]

theorem gen_exists (K : Subgroup G) [IsCyclic (Abelianization K)] :
    ∃ x : G, ⁅K,K⁆ ⊔ zpowers x = K := by
  obtain ⟨g, hg⟩ := (_root_.isCyclic_iff_exists_zpowers_eq_top
    (α := Abelianization K)).mp inferInstance
  have hs : Function.Surjective (Abelianization.of : K →* Abelianization K) :=
    QuotientGroup.mk'_surjective _
  obtain ⟨x, rfl⟩ := hs g
  rw [← MonoidHom.map_zpowers] at hg
  have h := congrArg (Subgroup.comap Abelianization.of) hg
  rw [comap_map_eq, Abelianization.ker_of, sup_comm, comap_top] at h
  have e := congrArg (Subgroup.map K.subtype) h
  rw [Subgroup.map_sup, map_subtype_commutator, MonoidHom.map_zpowers,
    ← MonoidHom.range_eq_map, K.range_subtype] at e
  exact ⟨_, e⟩

theorem card_fiber_dvd [Fintype G] {H : Type*} [Group H] [Finite H] [DecidableEq H] (θ : G →* H)
    (x : G) : Nat.card G ∣ Nat.card H *
      (Finset.univ.filter fun y => θ y = θ x).card := by
  have eq : (Finset.univ.filter fun y => θ y = θ x).card = Nat.card θ.ker := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun a _ => (a : G) * x) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_mul, MonoidHom.mem_ker.mp a.property, one_mul]⟩
    · intro a _ b _ h
      exact Subtype.ext (mul_right_cancel h)
    · intro y h
      have he := (Finset.mem_filter.mp h).2
      have hm : y * x⁻¹ ∈ θ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
      exact ⟨⟨_, hm⟩, Finset.mem_univ _, inv_mul_cancel_right y x⟩
  rw [eq, θ.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange θ).toEquiv]
  exact mul_dvd_mul_right θ.range.card_subgroup_dvd_card _

variable [Fintype G]

/-- Collect subgroups with common derived group and common induced conjugation image. -/
theorem block_dvd (A : Subgroup G) [A.Normal] [IsCyclic A]
    (hc : ∀ K : Subgroup G, ⁅K,K⁆ = A → IsCyclic (Abelianization K))
    (B : Subgroup (MulAut A)) :
    Nat.card G ∣ ∑ K ∈ (Finset.univ.filter fun K : Subgroup G => ⁅K,K⁆ = A).filter
        (fun K => K.map (MulAut.conjNormal (H := A)) = B), Nat.card (MulAut K) := by
  let θ := MulAut.conjNormal (H := A)
  let T := (Finset.univ.filter fun K : Subgroup G => ⁅K,K⁆ = A).filter fun K => K.map θ = B
  change Nat.card G ∣ ∑ K ∈ T, Nat.card (MulAut K)
  by_cases hn : T.Nonempty
  · obtain ⟨L, hL⟩ := hn
    have hl := (Finset.mem_filter.mp hL).2
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
    have := hc L hd
    obtain ⟨x,hx⟩ := gen_exists L
    rw [hd] at hx
    have hb : zpowers (θ x) = B := (map_gen x).symm.trans (hx ▸ hl)
    have hdx : ⁅A ⊔ zpowers x, A ⊔ zpowers x⁆ = A := by rwa [hx]
    let U := Finset.univ.filter fun y => θ y = θ x
    let ψ := fun y : G => A ⊔ zpowers y
    have hu : (U : Set G).MapsTo ψ T := by
      intro y hy
      have he := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, same_derived hdx he⟩,
          (map_gen y).trans (by rw [he, hb])⟩
    have eq : ∑ K ∈ T, Nat.card (MulAut K) = Nat.card (MulAut A) * U.card := by
      rw [Finset.card_eq_sum_card_fiberwise hu, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K hK
      have hk := (Finset.mem_filter.mp hK).2
      have hd' := (Finset.mem_filter.mp (Finset.mem_filter.mp hK).1).2
      have := hc K hd'
      obtain ⟨w, hw⟩ := gen_exists K
      rw [hd'] at hw
      have he : zpowers (θ w) = zpowers (θ x) := by
        rw [hb, ← map_gen, hw]; exact hk
      obtain ⟨z, hz, hz'⟩ := lift_cyclic_generator θ he
      have hgen : A ⊔ zpowers z = K := by rwa [hz]
      rw [card_external hgen hd']
      congr 2
      ext y
      simp only [U, ψ, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hz', and_comm]
    rw [eq]
    exact card_fiber_dvd θ x
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    exact dvd_zero _

end Z

theorem z_dvd_S (G : Type*) [Group G] [Fintype G] [IsZGroup G] :
    Nat.card G ∣ S G := by
  rw [S, ← Finset.sum_fiberwise _ (fun K : Subgroup G => ⁅K,K⁆)]
  apply Finset.dvd_sum
  intro A _
  by_cases he : ∃ K : Subgroup G, ⁅K,K⁆ = A
  · obtain ⟨K,rfl⟩ := he
    have : IsCyclic (_root_.commutator G) := IsZGroup.isCyclic_commutator G
    have hle : ⁅K,K⁆ ≤ _root_.commutator G := commutator_mono le_top le_top
    have := Z.normal_le_cyclic hle
    have := Subgroup.isCyclic_of_le hle
    rw [← Finset.sum_fiberwise _ (fun L : Subgroup G =>
      L.map (MulAut.conjNormal (H := ⁅K,K⁆)))]
    exact Finset.dvd_sum (fun B _ => Z.block_dvd _ (fun L _ => inferInstance) B)
  · push Not at he
    simp [he]

theorem f_z (G : Type*) [Group G] [Fintype G] [IsZGroup G] :
    ∃ n : ℕ, f G = n := by
  obtain ⟨n, hn⟩ := z_dvd_S G
  refine ⟨n, ?_⟩
  have hp : 0 < Nat.card G := Nat.card_pos
  rw [f, hn, Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

end Gauss
end

section
namespace Gauss

open OMA.S_gauss_group_values_below_seven_halves Filter Topology

theorem tendsToThree :
    Tendsto (fun k : ℕ => (3 - 1 / 2 ^ k : ℝ)) atTop (𝓝 3) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).inv_tendsto_atTop
  simpa [one_div] using (tendsto_const_nhds (x := (3 : ℝ)) |>.sub h)

theorem limitThree (hseq : ∀ k : ℕ, 1 ≤ k → (3 - 1 / 2 ^ k : ℝ) ∈ I) :
    (3 : ℝ) ∈ derivedSet I := by
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨k, hk, hmem⟩ :=
    ((eventually_ge_atTop 1).and (tendsToThree.eventually hU)).exists
  exact ⟨_, ⟨hmem, hseq k hk⟩, (sub_lt_self (3 : ℝ) (by positivity : (0 : ℝ) < 1 / 2 ^ k)).ne⟩

theorem isolatedBelow
    (hb : ∀ x : ℝ, x ∈ I → x < 3 →
      x = 1 ∨ x = 2 ∨ ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k) :
    ∀ x ∈ derivedSet I, (3 : ℝ) ≤ x := by
  intro x hx
  by_contra! h
  let r := (x + 3) / 2
  have hxr : x < r := by unfold r; linarith
  have hr : r < 3 := by unfold r; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsToThree.eventually (lt_mem_nhds hr))
  let F : Set ℝ := insert 1 (insert 2 ((fun k : ℕ => (3 - 1 / 2 ^ k : ℝ)) '' Set.Iio N))
  have hF : F.Finite :=
    (((Set.finite_Iio N).image _).insert _).insert _
  have hU : (F \ {x})ᶜ ∈ 𝓝 x :=
    (hF.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  rw [mem_derivedSet, accPt_iff_nhds] at hx
  obtain ⟨y, ⟨⟨hy, hy'⟩, hyI⟩, hne⟩ := hx _ (inter_mem (gt_mem_nhds hxr) hU)
  have hyl : y < r := hy
  apply hy'
  refine ⟨?_, hne⟩
  rcases hb y hyI (hyl.trans hr) with rfl | rfl | ⟨k, _, rfl⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨k, ?_, rfl⟩)
    exact lt_of_not_ge (fun hk => (not_lt_of_ge hyl.le) (hN k hk))

theorem finish
    (htwo : (2 : ℝ) ∈ I)
    (hthree : (3 : ℝ) ∈ I)
    (hseq : ∀ k : ℕ, 1 ≤ k → (3 - 1 / 2 ^ k : ℝ) ∈ I)
    (hb : ∀ (G : Type) [Group G] [Fintype G], f G < 7 / 2 →
      f G = 1 ∨ f G = 2 ∨ f G = 3 ∨ ∃ k : ℕ, 1 ≤ k ∧ f G = 3 - 1 / 2 ^ k) :
    I ∩ Set.Ico 1 (7 / 2) = {1, 2, 3} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} ∧
      IsLeast (derivedSet I) 3 := by
  constructor
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨G, g, t, rfl⟩, _, hx⟩
      rcases hb G hx with a | a | a | a
      · exact .inl (.inl a)
      · exact .inl (.inr (.inl a))
      · exact .inl (.inr (.inr a))
      · exact .inr a
    · rintro ((rfl | rfl | rfl) | ⟨k, hk, rfl⟩)
      · exact ⟨realizeOne, by norm_num⟩
      · exact ⟨htwo, by norm_num⟩
      · exact ⟨hthree, by norm_num⟩
      · have hm := hseq k hk
        refine ⟨hm, ?_, ?_⟩
        · obtain ⟨G, g, t, he⟩ := hm
          rw [← he]
          exact one_le_f G
        · have hp : (0 : ℝ) < 1 / 2 ^ k := by positivity
          linarith
  · refine ⟨limitThree hseq, isolatedBelow ?_⟩
    rintro _ ⟨G, g, t, rfl⟩ hx
    rcases hb G (by linarith) with a | a | a | a
    · exact .inl a
    · exact .inr (.inl a)
    · exact (hx.ne a).elim
    · exact .inr (.inr a)

end Gauss
end

section
namespace Gauss

open OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

/-- Proper subgroups of a group of semiprime order are cyclic. -/
theorem cyclic_proper_semiprime {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : Nat.card G = p * q)
    (H : Subgroup G) (hlt : H ≠ ⊤) : IsCyclic H := by
  have hd := H.card_subgroup_dvd_card
  rw [h] at hd
  by_cases hpH : p ∣ Nat.card H
  · obtain ⟨d, hd'⟩ := hpH
    rw [hd'] at hd
    rcases (Nat.dvd_prime hq.out).mp ((mul_dvd_mul_iff_left hp.out.ne_zero).mp hd) with he | he
    · rw [he, mul_one] at hd'
      exact isCyclic_of_prime_card hd'
    · exact (hlt (H.eq_top_of_card_eq (by rw [h, hd', he]))).elim
  · have hc := (hp.out.coprime_iff_not_dvd.mpr hpH).symm
    rcases (Nat.dvd_prime hq.out).mp (hc.dvd_of_dvd_mul_left hd) with he | he
    · rw [Subgroup.card_eq_one.mp he]
      infer_instance
    · exact isCyclic_of_prime_card he

theorem S_of_cyclic_proper {G : Type*} [Group G] [Fintype G]
    (hn : ¬ IsCyclic G) (h : ∀ H : Subgroup G, H ≠ ⊤ → IsCyclic H) :
    S G = Nat.card G + Nat.card (MulAut G) := by
  have ht : ¬ IsCyclic (⊤ : Subgroup G) := fun _ =>
    hn (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)
  rw [splitS, Finset.sum_eq_single_of_mem ⊤ (Finset.mem_univ _), if_neg ht]
  · exact congrArg (Nat.card G + ·) (Nat.card_congr (MulAut.congr Subgroup.topEquiv).toEquiv)
  · exact fun H _ hne => if_pos (h H hne)

namespace Dihedral
open DihedralGroup

variable {p : ℕ} [hp : Fact p.Prime]

private def affine (a : (ZMod p)ˣ) (b : ZMod p) : MulAut (DihedralGroup p) where
  toFun
    | r i => r (a * i)
    | sr i => sr (b + a * i)
  invFun
    | r i => r (↑a⁻¹ * i)
    | sr i => sr (↑a⁻¹ * (i - b))
  left_inv := by
    rintro (i | i) <;> simp only [add_sub_cancel_left, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv := by
    rintro (i | i) <;> simp only [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]
  map_mul' := by
    rintro (i | i) (j | j) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
      congr 1 <;> ring

private theorem affine_bijective (h2 : p ≠ 2) :
    Function.Bijective (fun t : (ZMod p)ˣ × ZMod p => affine t.1 t.2) := by
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ h
    have hu := congrArg (fun g : MulAut (DihedralGroup p) => g (r 1)) h
    have hv := congrArg (fun g : MulAut (DihedralGroup p) => g (sr 0)) h
    change r ((a : ZMod p) * 1) = r ((a' : ZMod p) * 1) at hu
    change sr (b + (a : ZMod p) * 0) = sr (b' + (a' : ZMod p) * 0) at hv
    rw [mul_one, mul_one] at hu
    rw [mul_zero, mul_zero, add_zero, add_zero] at hv
    exact Prod.ext (Units.ext (r.inj hu)) (sr.inj hv)
  · intro g
    obtain ⟨a,ha⟩ : ∃ a : ZMod p, g (r 1) = r a := by
      have he := g.orderOf_eq (r 1)
      cases ht : g (r 1) with
      | r a => exact ⟨a,rfl⟩
      | sr a => rw [ht, orderOf_sr, orderOf_r_one] at he; exact (h2 he.symm).elim
    have na : a ≠ 0 := by
      intro e
      have he := g.orderOf_eq (r 1)
      rw [ha, e, r_zero, orderOf_one, orderOf_r_one] at he
      exact hp.out.ne_one he.symm
    have hr : ∀ i : ZMod p, g (r i) = r (a * i) := by
      intro i
      have he := map_pow g (r 1) i.val
      rwa [r_one_pow, ha, r_pow, ZMod.natCast_zmod_val] at he
    obtain ⟨b,hb⟩ : ∃ b : ZMod p, g (sr 0) = sr b := by
      cases ht : g (sr 0) with
      | sr b => exact ⟨b,rfl⟩
      | r b =>
        have e : sr (0 : ZMod p) = r (b / a) :=
          g.injective (by rw [ht, hr, mul_div_cancel₀ _ na])
        exact nomatch e
    refine ⟨(Units.mk0 a na,b), ?_⟩
    apply MulEquiv.ext
    rintro (i | i)
    · exact (hr i).symm
    · change sr (b + a * i) = g (sr i)
      have he := map_mul g (sr 0) (r i)
      rwa [sr_mul_r, zero_add, hb, hr, sr_mul_r, eq_comm] at he

theorem card_aut (h2 : p ≠ 2) : Nat.card (MulAut (DihedralGroup p)) = (p-1)*p := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (affine_bijective h2)), Nat.card_prod,
    Nat.card_zmod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

theorem value (h2 : p ≠ 2) : f (DihedralGroup p) = ((p : ℝ) + 1) / 2 := by
  have hp' := hp.out.pos
  rw [f, S_of_cyclic_proper (not_isCyclic hp.out.ne_one)
    (cyclic_proper_semiprime (nat_card (n := p))), nat_card, card_aut h2]
  push_cast [Nat.cast_sub hp']
  field_simp
  ring

end Dihedral

theorem realizeTwo : (2 : ℝ) ∈ I := by
  refine ⟨DihedralGroup 3, inferInstance, inferInstance, ?_⟩
  rw [Dihedral.value (by decide)]
  norm_num

theorem realizeThree : (3 : ℝ) ∈ I := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨DihedralGroup 5, inferInstance, inferInstance, ?_⟩
  rw [Dihedral.value (by decide)]
  norm_num

end Gauss
end

section
namespace Gauss
open OMA.S_gauss_group_values_below_seven_halves

theorem allRealized :
    ({1, 2, 3} : Set ℝ) ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} ⊆ I ∩ Set.Ico 1 (7 / 2) := by
  rintro x (hx | hx)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨realizeOne, by norm_num⟩
    · exact ⟨realizeTwo, by norm_num⟩
    · exact ⟨realizeThree, by norm_num⟩
  · obtain ⟨k, hk, rfl⟩ := hx
    have hm := realizeSeq k hk
    refine ⟨hm, ?_, ?_⟩
    · obtain ⟨G, g, t, he⟩ := hm
      rw [← he]
      exact one_le_f G
    · have hp : (0 : ℝ) < 1 / 2 ^ k := by positivity
      linarith

theorem threeAccumulation : (3 : ℝ) ∈ derivedSet I := limitThree realizeSeq

theorem spectrum_of_exclusion
    (hb : ∀ (G : Type) [Group G] [Fintype G], f G < 7 / 2 →
      f G = 1 ∨ f G = 2 ∨ f G = 3 ∨ ∃ k : ℕ, 1 ≤ k ∧ f G = 3 - 1 / 2 ^ k) :
    I ∩ Set.Ico 1 (7 / 2) = {1, 2, 3} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} ∧
      IsLeast (derivedSet I) 3 := finish realizeTwo realizeThree realizeSeq hb

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {p : ℕ} {B : Subgroup G}

theorem universalCap (hp : p.Prime) (he : ∀ a : B, a ^ p = 1)
    (hn : ¬ IsCyclic B) (K : Subgroup G) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, row cweight C K ≤ mass K := by
  apply central_cap hn
  intro hc E heq hg T hT
  obtain ⟨e⟩ := heq
  exact elementaryCapBasic hc hp E (fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← map_pow, he, map_one]) hg T hT

theorem elementaryBound (hp : p.Prime) (hab : IsMulCommutative B)
    (he : ∀ a : B, a ^ p = 1) (hn : p < Nat.card B) :
    (Nat.card (MulAut B) : ℝ) / (Nat.card B * (actionSize B : ℝ)) ≤ f G - 1 := by
  rw [← ccost_action]
  exact elementary_cost hab (universalCap hp he (elemNotCyclic hn he hp.pos))

theorem planeRestriction (hp : p.Prime) (hp3 : 3 ≤ p)
    (hab : IsMulCommutative B) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (h : f G < 7 / 2) : p ≤ actionSize B := by
  apply planeLargeAction hp hp3 hab he hr _ h
  rw [ccost_action]
  exact elementaryBound hp hab he (by rw [hr]; nlinarith)

theorem eightRestriction (hab : IsMulCommutative B)
    (he : ∀ a : B, a ^ 2 = 1) (hr : Nat.card B = 8) (h : f G < 7 / 2) :
    3 ∣ actionSize B ∨ 7 ∣ actionSize B := by
  apply eightAction hab he hr _ h
  rw [ccost_action]
  exact elementaryBound Nat.prime_two hab he (by omega)

theorem centralAction (hc : normalizer (B : Set G) ≤ centralizer (B : Set G)) :
    actionSize B = 1 := by
  have h := action_card B
  rw [le_antisymm hc (centralizer_le_normalizer _)] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := centralizer (B : Set G)))
    (h.trans (one_mul _).symm)

theorem noCentralOddPlane (hp : p.Prime) (hp3 : 3 ≤ p)
    (hab : IsMulCommutative B) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (hc : normalizer (B : Set G) ≤ centralizer (B : Set G)) : 7 / 2 ≤ f G := by
  by_contra! h
  have hh := planeRestriction hp hp3 hab he hr h
  rw [centralAction hc] at hh
  omega

theorem noCentralEight (hab : IsMulCommutative B)
    (he : ∀ a : B, a ^ 2 = 1) (hr : Nat.card B = 8)
    (hc : normalizer (B : Set G) ≤ centralizer (B : Set G)) : 7 / 2 ≤ f G := by
  by_contra! h
  have hh := eightRestriction hab he hr h
  rw [centralAction hc] at hh
  omega

theorem z_values [IsZGroup G] (h : f G < 7 / 2) : f G = 1 ∨ f G = 2 ∨ f G = 3 := by
  obtain ⟨n, hn⟩ := f_z G
  have hl := one_le_f G
  rw [hn] at hl h ⊢
  have h1 : 1 ≤ n := by exact_mod_cast hl
  have h2 : n < 4 := by exact_mod_cast (show (n : ℝ) < 4 by linarith)
  interval_cases n <;> norm_num

theorem spectrum_of_nonZ
    (hb : ∀ (H : Type) [Group H] [Fintype H], ¬IsZGroup H → f H < 7 / 2 →
      f H = 1 ∨ f H = 2 ∨ f H = 3 ∨ ∃ k : ℕ, 1 ≤ k ∧ f H = 3 - 1 / 2 ^ k) :
    I ∩ Set.Ico 1 (7 / 2) = {1, 2, 3} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} ∧
      IsLeast (derivedSet I) 3 := by
  apply spectrum_of_exclusion
  intro H u t h
  by_cases hz : IsZGroup H
  · rcases z_values h with a | a | a
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr (.inl a))
  exact hb H hz h

end Gauss
end

section
namespace Gauss

open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] {B K : Subgroup G}

noncomputable def qAction (h : IsMulCommutative B) :
    NQuot B →* B.normalizerMonoidHom.range :=
  QuotientGroup.lift (B.subgroupOf (normalizer (B : Set G)))
    B.normalizerMonoidHom.rangeRestrict (by
      intro a ha
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      change B.normalizerMonoidHom a = 1
      rw [← MonoidHom.mem_ker, normalizerMonoidHom_ker]
      exact le_centralizer_iff_isMulCommutative.mpr h (mem_subgroupOf.mp ha))

theorem qAction_surj (h : IsMulCommutative B) : Function.Surjective (qAction h) := by
  rintro ⟨d, a, rfl⟩
  exact ⟨nproj B a, rfl⟩

theorem qAction_ker (h : IsMulCommutative B) : (qAction h).ker = cq B := by
  ext x
  obtain ⟨a, rfl⟩ := nproj_surjective B x
  rw [MonoidHom.mem_ker, ← mem_comap, cq_preimage h, ← normalizerMonoidHom_ker,
    MonoidHom.mem_ker]
  exact Subtype.ext_iff

def actsTrivPow (p : ℕ) (B K : Subgroup G) : Prop :=
  ∀ g ∈ K, g ^ p ∈ centralizer (B : Set G)

theorem actsTrivPow_iff (h : IsMulCommutative B) (p : ℕ) (x : NQuot B) :
    actsTrivPow p B (extension B x) ↔ qAction h x ^ p = 1 := by
  rw [← map_pow, ← MonoidHom.mem_ker, qAction_ker]
  constructor
  · intro ha
    obtain ⟨g, rfl⟩ := nproj_surjective B x
    rw [← map_pow, ← mem_comap, cq_preimage h, mem_subgroupOf, Subgroup.coe_pow]
    apply ha
    rw [extension_nproj]
    have ht : zpowers (g : G) ≤ B ⊔ zpowers (g : G) := le_sup_right
    exact ht (mem_zpowers _)
  · intro hx g hg
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hg
    change (a : G) ^ p ∈ centralizer (B : Set G)
    rw [← Subgroup.coe_pow, ← mem_subgroupOf (K := normalizer (B : Set G)),
      ← cq_preimage h, mem_comap, map_pow]
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (mem_comap.mp ha)
    rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    exact (cq B).zpow_mem hx _

theorem actsTrivConj {p : ℕ} (h : actsTrivPow p B K)
    [hn : (B.subgroupOf K).Normal] (x : K) :
    (MulAut.conjNormal x : MulAut (B.subgroupOf K)) ^ p = 1 := by
  rw [← map_pow]
  ext b
  change (x : G) ^ p * (b.val : G) * ((x : G) ^ p)⁻¹ = (b.val : G)
  rw [← mem_centralizer_iff.mp (h x x.property) _ (mem_subgroupOf.mp b.property),
    mul_inv_cancel_right]

variable [Fintype G]

theorem qAction_card (h : IsMulCommutative B) :
    Nat.card (NQuot B) = actionSize B * Nat.card (cq B) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := B))
  rw [← card_normalizer, mul_assoc, cq_card h, action_card]

theorem card_preimage {H : Type*} [Group H] [Fintype H] (g : G →* H)
    (hg : Function.Surjective g) (P : H → Prop) :
    (Finset.univ.filter (fun y : G => P (g y))).card =
      Nat.card {y : H // P y} * Nat.card g.ker := by
  have hh : (↑(Finset.univ.filter fun y : G => P (g y)) : Set G).MapsTo g
      (Finset.univ.filter P) := by
    intro y hy
    simpa using hy
  rw [Finset.card_eq_sum_card_fiberwise hh]
  have ht : ∀ y ∈ Finset.univ.filter P,
      ((Finset.univ.filter fun x : G => P (g x)).filter fun x => g x = y).card =
      Nat.card g.ker := by
    intro y hy
    have hP := (Finset.mem_filter.mp hy).2
    have he : ((Finset.univ.filter fun x : G => P (g x)).filter fun x => g x = y) =
        Finset.univ.filter (fun x => g x = y) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_iff_right_of_imp fun hxy => hxy.symm ▸ hP
    rw [he, ← Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hg y),
      Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card (α := {y : H // P y}), Fintype.card_subtype]

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B K : Subgroup G} {p : ℕ}

noncomputable def tweight (p : ℕ) (B K : Subgroup G) : ℝ :=
  if actsTrivPow p B K ∧ ¬IsMulCommutative K then
    (if p = 2 then 1 else (p : ℝ)) * Nat.card B * Nat.totient (Nat.card K / Nat.card B)
  else 0

noncomputable def elemCount (p : ℕ) (B : Subgroup G) : ℕ :=
  Nat.card {a : B.normalizerMonoidHom.range // orderOf a = p}

theorem tweight_sum (hp : p.Prime) (h : IsMulCommutative B) :
    (∑ x : NQuot B, tweight p B (extension B x) /
        ((Nat.card B : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot B) : ℝ) =
    (if p = 2 then 1 else (p : ℝ)) * elemCount p B / (actionSize B : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hB : 0 < Nat.card B := Nat.card_pos
  have hh : ∀ x : NQuot B, tweight p B (extension B x) /
        ((Nat.card B : ℝ) * Nat.totient (orderOf x)) =
      if orderOf (qAction h x) = p then (if p = 2 then 1 else (p : ℝ)) else 0 := by
    intro x
    have he : x ∈ cq B ↔ qAction h x = 1 := by rw [← qAction_ker h, MonoidHom.mem_ker]
    simp only [tweight, comm_ext_iff h, he, actsTrivPow_iff h, orderOf_eq_prime_iff,
      card_extension, Nat.mul_div_cancel _ hB]
    split
    · have ht : 0 < Nat.totient (orderOf x) := Nat.totient_pos.mpr (orderOf_pos x)
      field_simp
    · simp
  simp_rw [hh]
  have hc : (Finset.univ.filter fun a => orderOf (qAction h a) = p).card =
      elemCount p B * Nat.card (qAction h).ker := by
    refine Eq.trans ?_ (card_preimage (qAction h) (qAction_surj h) (fun a => orderOf a = p))
    apply congrArg Finset.card
    ext a
    simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    hc, qAction_ker h, qAction_card h]
  have hn : 0 < Nat.card (cq B) := Nat.card_pos
  push_cast
  field_simp

noncomputable def pweight (p : ℕ) (B K : Subgroup G) : ℝ :=
  cweight B K + tweight p B K

theorem pweight_sum (hp : p.Prime) (h : IsMulCommutative B) :
    (∑ x : NQuot B, pweight p B (extension B x) /
        ((Nat.card B : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot B) : ℝ) =
    ccost B + (if p = 2 then 1 else (p : ℝ)) * elemCount p B / (actionSize B : ℝ) := by
  simp only [pweight, add_div, Finset.sum_add_distrib, cweight_sum h, tweight_sum hp h]

theorem actionSize_conj {C : Subgroup G} (hv : C ∈ orbit (ConjAct G) B) :
    actionSize C = actionSize B := by
  have hh := action_card C
  rw [conj_centralizer hv, card_normalizer_conj hv] at hh
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hh.trans (action_card B).symm)

theorem count_lower (hp : p.Prime) (hd : p ∣ actionSize B) : p-1 ≤ elemCount p B := by
  let D := B.normalizerMonoidHom.range
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := D) p hd
  have he : Nat.card (zpowers a) = p := by rw [Nat.card_zpowers, ha]
  have hn := IsCyclic.card_orderOf_eq_totient (α := zpowers a)
    (show p ∣ Fintype.card (zpowers a) by rw [← Nat.card_eq_fintype_card, he])
  rw [Nat.totient_prime hp] at hn
  rw [← hn, elemCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_le_card_of_injOn (fun x => x.val) ?_ (Subtype.val_injective.injOn)
  intro x hx
  simpa [Subgroup.orderOf_coe] using hx

theorem plane_local (hp : p.Prime) (h : IsMulCommutative B) (hd : p ∣ actionSize B)
    {C : Subgroup G} (hv : C ∈ orbit (ConjAct G) B) :
    ccost B + (if p = 2 then 1 else (p : ℝ)) * ((p - 1 : ℕ) : ℝ) / (actionSize B : ℝ) ≤
    (∑ x : NQuot C, pweight p C (extension C x) /
        ((Nat.card C : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot C) : ℝ) := by
  obtain ⟨e⟩ := conjEquiv hv
  have hh := count_lower (B := C) hp (by rwa [actionSize_conj hv])
  rw [pweight_sum hp (commOfEquiv e h), ccost_conj hv, actionSize_conj hv]
  gcongr

end Gauss
end

section
/-!
Transvections on an elementary abelian group of order p².
The image of α−1 is exactly its kernel, a group of order p.
This supplies an adapted pair of generators without choosing field coordinates.
-/

namespace Gauss.Trans

open scoped Classical
open Subgroup

noncomputable section
variable {p : ℕ} {E : Type*} [CommGroup E]

def diff (α : MulAut E) : E →* E :=
  α.toMonoidHom / MonoidHom.id _

@[simp] theorem diff_apply (α : MulAut E) (a : E) :
    diff α a = α a / a := rfl

@[simp] theorem mem_ker_diff (α : MulAut E) (a : E) :
    a ∈ (diff α).ker ↔ α a = a := by
  rw [MonoidHom.mem_ker, diff_apply, div_eq_one]

theorem commutes (α : MulAut E) (u : zpowers α) (a : E) :
    α (u.val a) = u.val (α a) := by
  have h : Commute α u.val := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp u.property
    rw [← hk]
    exact (Commute.refl α).zpow_right k
  exact DFunLike.congr_fun h.eq a

/-- The three facts needed to construct an adapted basis for α. -/
structure Plane (p : ℕ) (α : MulAut E) : Prop where
  prime : p.Prime
  size : Nat.card E = p ^ 2
  exponent : ∀ a : E, a ^ p = 1
  action : orderOf α = p

variable [Finite E] {α : MulAut E}

theorem Plane.fixed_in_range (P : Plane p α) :
    ∃ c : E, c ∈ (diff α).range ∧ α c = c ∧ c ≠ 1 := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  let R : SubMulAction (zpowers α) E := {
    carrier := (diff α).range
    smul_mem' := by
      rintro u _ ⟨a, rfl⟩
      refine ⟨u.val a, ?_⟩
      change diff α (u.val a) = u.val (diff α a)
      rw [diff_apply, diff_apply, map_div, commutes]
  }
  have hn : ∃ a, diff α a ≠ 1 := by
    by_contra! h
    have ha : α = 1 := by
      ext a
      exact div_eq_one.mp (h a)
    exact P.prime.ne_one (P.action.symm.trans (orderOf_eq_one_iff.mpr ha))
  obtain ⟨a, ha⟩ := hn
  have hd : p ∣ Nat.card R := by
    have h := card_dvd_of_le (zpowers_le.mpr (show diff α a ∈ (diff α).range from ⟨a, rfl⟩))
    rw [Nat.card_zpowers, orderOf_eq_prime (P.exponent _) ha] at h
    exact h
  have hP : IsPGroup p (zpowers α) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, P.action, pow_one])
  let oneR : R := ⟨1, (diff α).range.one_mem⟩
  have hfix : oneR ∈ MulAction.fixedPoints (zpowers α) R := by
    intro u
    exact Subtype.ext (map_one u.val)
  obtain ⟨c, hc, hn⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point R hd hfix
  exact ⟨c.val, c.property, congrArg Subtype.val (hc ⟨α, mem_zpowers α⟩),
    fun h => hn (Subtype.ext h.symm)⟩

theorem Plane.lines (P : Plane p α) :
    (diff α).range = (diff α).ker ∧ Nat.card (diff α).ker = p := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  obtain ⟨c, hr, hf, hn⟩ := P.fixed_in_range
  have hk := zpowers_le.mpr ((mem_ker_diff α c).mpr hf)
  have hi := zpowers_le.mpr hr
  have hc : Nat.card (zpowers c) = p := by
    rw [Nat.card_zpowers, orderOf_eq_prime (P.exponent _) hn]
  have h₁ := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hk)
  have h₂ := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hi)
  have h := (diff α).ker.card_mul_index
  rw [index_ker, P.size, sq] at h
  rw [hc] at h₁ h₂
  have he₁ : Nat.card (diff α).ker ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ P.prime.pos
    exact (Nat.mul_le_mul_left _ h₂).trans_eq h
  have he₂ : Nat.card (diff α).range ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ P.prime.pos
    exact (Nat.mul_le_mul_right _ h₁).trans_eq h
  exact ⟨(eq_of_le_of_card_ge hi (he₂.trans_eq hc.symm)).symm.trans
      (eq_of_le_of_card_ge hk (he₁.trans_eq hc.symm)), le_antisymm he₁ h₁⟩

theorem Plane.fixed_diff (P : Plane p α) (a : E) : α (diff α a) = diff α a := by
  rw [← mem_ker_diff, ← P.lines.1]
  exact ⟨a, rfl⟩

theorem Plane.index (P : Plane p α) : (diff α).ker.index = p := by
  rw [index_ker, P.lines.1, P.lines.2]

theorem Plane.basis {c : E} (P : Plane p α) (hf : α c = c) (hn : c ≠ 1) :
    ∃ b : E, diff α b = c ∧ (diff α).ker ⊔ zpowers b = ⊤ := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  have hc : c ∈ (diff α).ker := (mem_ker_diff _ _).mpr hf
  have hcr := hc
  rw [← P.lines.1] at hcr
  obtain ⟨b, hb⟩ := hcr
  have hz : zpowers c = (diff α).ker := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr hc)
    rw [Nat.card_zpowers, orderOf_eq_prime (P.exponent _) hn, P.lines.2]
  refine ⟨b, hb, ?_⟩
  rw [← hb, ← MonoidHom.map_zpowers, ← P.lines.1] at hz
  rw [← sup_comm, ← comap_map_eq, hz]
  exact MonoidHom.comap_range_self _

theorem Plane.lineGen {c : E} (P : Plane p α) (hf : α c = c) (hn : c ≠ 1) :
    ∃ z : (diff α).ker, z.val = c ∧ ∀ a, a ∈ zpowers z := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  let z : (diff α).ker := ⟨c, (mem_ker_diff _ _).mpr hf⟩
  have ht : zpowers z = ⊤ := by
    apply eq_top_of_card_eq
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, P.lines.2]
    exact orderOf_eq_prime (P.exponent c) hn
  exact ⟨z, rfl, fun a => ht ▸ mem_top a⟩

variable {B : Type*} [CommGroup B] [Finite B] {β : MulAut B}

theorem Plane.intertwine_ne (P : Plane p α) (Q : Plane p β) {c : E} {d : B}
    (hc : α c = c) (hd : β d = d) (hcn : c ≠ 1) (hdn : d ≠ 1) :
    ∃ u : E ≃* B, u c = d ∧ ∀ a, u (α a) = β (u a) := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  obtain ⟨z, hz, hzg⟩ := P.lineGen hc hcn
  obtain ⟨w, hw, hwg⟩ := Q.lineGen hd hdn
  have hzw : orderOf z = orderOf w := by
    rw [← Subgroup.orderOf_coe z, ← Subgroup.orderOf_coe w, hz, hw,
      orderOf_eq_prime (P.exponent _) hcn, orderOf_eq_prime (Q.exponent _) hdn]
  let v := mulEquivOfOrderOfEq hzg hwg hzw
  have hv : v z = w := mulEquivOfOrderOfEq_apply_gen _ _ _
  obtain ⟨a, ha, hgen⟩ := P.basis hc hcn
  obtain ⟨b, hb, hgen'⟩ := Q.basis hd hdn
  have hpow : ∀ t : (diff α).ker, t.val = a ^ (diff α).ker.index →
      (v t : B) = b ^ (diff α).ker.index := by
    intro t ht
    rw [P.index, P.exponent] at ht
    rw [show t = 1 from Subtype.ext ht, map_one, P.index, Q.exponent]
    rfl
  have hconj : ∀ t s : (diff α).ker, s.val = a * t.val * a⁻¹ →
      (v s : B) = b * (v t : B) * b⁻¹ := by
    intro t s hs
    rw [mul_comm a, mul_assoc, mul_inv_cancel, mul_one] at hs
    rw [Subtype.ext hs, mul_comm b, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨u, hu, hrest⟩ := extend_cyclic_equiv v a b hgen hgen' (P.index.trans Q.index.symm)
    hpow hconj
  have huc : u c = d := by rw [← hz, hrest, hv, hw]
  refine ⟨u, huc, ?_⟩
  have hcomm : α.trans u = u.trans β := by
    apply cyclic_extension_ext hgen
    · rw [diff_apply, div_eq_iff_eq_mul] at ha hb
      simp only [MulEquiv.trans_apply, ha, map_mul, hu, hb, huc]
    · intro t
      simp only [MulEquiv.trans_apply, (mem_ker_diff _ _).mp t.property, hrest,
        (mem_ker_diff _ _).mp (v t).property]
  exact fun t => DFunLike.congr_fun hcomm t

theorem Plane.intertwine (P : Plane p α) (Q : Plane p β) {c : E} {d : B}
    (hc : α c = c) (hd : β d = d) (h : c = 1 ↔ d = 1) :
    ∃ u : E ≃* B, u c = d ∧ ∀ a, u (α a) = β (u a) := by
  by_cases hn : c = 1
  · obtain ⟨z, _, hz, hzn⟩ := P.fixed_in_range
    obtain ⟨w, _, hw, hwn⟩ := Q.fixed_in_range
    obtain ⟨u, _, hu⟩ := P.intertwine_ne Q hz hw hzn hwn
    exact ⟨u, by rw [hn, h.mp hn, map_one], hu⟩
  exact P.intertwine_ne Q hc hd hn (mt h.mpr hn)

end
end Gauss.Trans
end

section
namespace Gauss.Trans
open scoped Classical
open Subgroup

noncomputable section
variable {p m : ℕ} {K : Type*} [Group K]

theorem Plane.surj_power {B : Type*} [CommGroup B] [Finite B] {β : MulAut B}
    (P : Plane p β) (h : ¬ p ∣ m) (c : B) (hc : β c = c) :
    ∃ b, (diff β b) ^ m = c := by
  have hinj : Function.Injective (fun z : B => z ^ m) := by
    intro a b he
    change a ^ m = b ^ m at he
    have ht : orderOf (a / b) ∣ p.gcd m :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (P.exponent _))
        (orderOf_dvd_iff_pow_eq_one.mpr (by rw [div_pow, div_eq_one, he]))
    rwa [(P.prime.coprime_iff_not_dvd.mpr h).gcd_eq_one, Nat.dvd_one,
      orderOf_eq_one_iff, div_eq_one] at ht
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective hinj c
  change z ^ m = c at hz
  have hmem : z ∈ (diff β).range := by
    rw [P.lines.1, mem_ker_diff]
    exact hinj (by dsimp only; rw [← map_pow, hz, hc])
  obtain ⟨b, rfl⟩ := hmem
  exact ⟨b, hz⟩

/-- Collecting two elements when their commutator commutes with both of them. -/
theorem power_collect {g a d : K} (h : g * a = d * a * g)
    (hda : Commute d a) (hdg : Commute d g) (m : ℕ) :
    (a * g) ^ m = a ^ m * d ^ (m.choose 2) * g ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hpow : g * a ^ n = a ^ n * d ^ n * g := by
      have ht : SemiconjBy g a (d * a) := h
      rw [show g * a ^ n = (d * a) ^ n * g from ht.pow_right n,
        hda.eq, hda.symm.mul_pow]
    rw [pow_succ', ih, mul_assoc a g, ← mul_assoc g _ (g ^ n),
      ← mul_assoc g, hpow, mul_assoc _ g (d ^ _), (hdg.symm.pow_right _).eq,
      Nat.choose, Nat.choose_one_right, pow_add d, pow_succ' a, pow_succ' g]
    simp only [mul_assoc]

variable [Fintype K] {E : Subgroup K} [E.Normal]

/-- A normal elementary abelian subgroup and a p-torsion conjugation action. -/
structure Action (p : ℕ) (E : Subgroup K) [E.Normal] : Prop where
  prime : p.Prime
  size : Nat.card E = p ^ 2
  exponent : ∀ a : E, a ^ p = 1
  torsion : ∀ x : K, (MulAut.conjNormal x : MulAut E) ^ p = 1

abbrev Action.comm (A : Action p E) : CommGroup E :=
  let _ : Fact p.Prime := ⟨A.prime⟩
  IsPGroup.commGroupOfCardEqPrimeSq A.size

omit [Fintype K] in
theorem Action.trivial (A : Action p E) (a : E) :
    (MulAut.conjNormal (a : K) : MulAut E) = 1 := by
  let _ := A.comm
  rw [MulAut.conjNormal_val]
  apply MulEquiv.ext
  intro e
  change a * e * a⁻¹ = e
  rw [mul_comm a, mul_assoc, mul_inv_cancel, mul_one]

omit [Fintype K] in
theorem Action.nontrivial (A : Action p E) (hn : ¬ IsMulCommutative K)
    {x : K} (hx : E ⊔ zpowers x = ⊤) : (MulAut.conjNormal x : MulAut E) ≠ 1 := by
  intro h
  let _ : Fact p.Prime := ⟨A.prime⟩
  have hec := IsPGroup.isMulCommutative_of_card_eq_prime_sq A.size
  have hxc : x ∈ centralizer (E : Set K) := by
    rw [mem_centralizer_iff]
    intro a ha
    have he := congrArg Subtype.val (DFunLike.congr_fun h (⟨a, ha⟩ : E))
    change x * a * x⁻¹ = a at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have hl := zpowers_le.mpr hxc
  have hr : zpowers x ≤ centralizer (zpowers x : Set K) :=
    le_centralizer_iff_isMulCommutative.mpr inferInstance
  have hu : E ⊔ zpowers x ≤ centralizer ((E ⊔ zpowers x : Subgroup K) : Set K) :=
    sup_le (le_centralizer_iff.mpr
      (sup_le (le_centralizer_iff_isMulCommutative.mpr hec) hl))
      (le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp hl) hr))
  rw [hx] at hu
  apply hn
  exact ⟨⟨fun a b => mem_centralizer_iff.mp (hu (mem_top b)) a (mem_top a)⟩⟩

omit [Fintype K] in
theorem Action.plane (A : Action p E) (hn : ¬ IsMulCommutative K)
    {x : K} (hx : E ⊔ zpowers x = ⊤) :
    let _ := A.comm
    Plane p (MulAut.conjNormal x : MulAut E) := by
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ := A.comm
  exact ⟨A.prime, A.size, A.exponent, orderOf_eq_prime (A.torsion x) (A.nontrivial hn hx)⟩

omit [Fintype K] in
theorem Action.dvd (A : Action p E) (hn : ¬ IsMulCommutative K)
    {x : K} (hx : E ⊔ zpowers x = ⊤) : p ∣ E.index := by
  let _ := A.comm
  rw [← (A.plane hn hx).action, orderOf_dvd_iff_pow_eq_one, ← map_pow]
  exact A.trivial ⟨_, E.pow_index_mem x⟩

theorem Action.power (A : Action p E) (hm : p ∣ m) (g : K) (a : E) :
    ((a : K) * g) ^ m =
      (((MulAut.conjNormal g a / a : E) : K) ^ (m.choose 2)) * g ^ m := by
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ := A.comm
  let α : MulAut E := MulAut.conjNormal g
  let d := diff α a
  have hd : α d = d := by
    by_cases he : α = 1
    · rw [he, MulAut.one_apply]
    exact Plane.fixed_diff (p := p)
      ⟨A.prime, A.size, A.exponent, orderOf_eq_prime (A.torsion g) he⟩ a
  have h : g * (a : K) = (d : K) * a * g := by
    change g * (a : K) = (g * (a : K) * g⁻¹ / a) * a * g
    rw [div_mul_cancel, inv_mul_cancel_right]
  have hda : Commute (d : K) a := congrArg Subtype.val (mul_comm d a)
  have hdg : Commute (d : K) g := by
    have hd' : g * (d : K) * g⁻¹ = d := congrArg Subtype.val hd
    exact (mul_inv_eq_iff_eq_mul.mp hd').symm
  have ha : (a : K) ^ m = 1 := congrArg Subtype.val
    (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr (A.exponent a)) hm))
  rw [power_collect h hda hdg, ha, one_mul]
  rfl

theorem Action.good_power (A : Action p E) (hm : p ∣ m) (hg : p ∣ m.choose 2)
    (g : K) (a : E) : ((a : K) * g) ^ m = g ^ m := by
  have h : ∀ b : E, (b : K) ^ (m.choose 2) = 1 := fun b => congrArg Subtype.val
    (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_iff_pow_eq_one.mpr (A.exponent b)) hg))
  rw [A.power hm, h, one_mul]

theorem Action.good_exp (A : Action p E) (hm : p ∣ m) (hg : p ∣ m.choose 2)
    {x : K} (hx : E ⊔ zpowers x = ⊤) (hp : x ^ m = 1) (z : K) : z ^ m = 1 := by
  have hz : z ∈ E ⊔ zpowers x := hx.symm ▸ mem_top z
  obtain ⟨a, ha, g, hgen, rfl⟩ := mem_sup_of_normal_left.mp hz
  have hg' : g ^ m = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers hgen).trans
      (orderOf_dvd_iff_pow_eq_one.mpr hp))
  exact (A.good_power hm hg g ⟨a,ha⟩).trans hg'

end
end Gauss.Trans
end

section
namespace Gauss

open MulAction Subgroup
open scoped Pointwise Classical commutatorElement

noncomputable section

variable {G : Type*} [Group G]

/-- The normalizer index governing the cost of a fixed-point-free cyclic action. -/
def fixedIndex (B : Subgroup G) (s : MulAut B) : ℕ :=
  (B.normalizerMonoidHom.range ⊓ normalizer (zpowers s : Set (MulAut B))).relIndex
    (normalizer (zpowers s : Set (MulAut B)))

variable [Fintype G]

def fixedFiber (B : Subgroup G) (s : MulAut B) : Finset (normalizer (B : Set G)) :=
  Finset.univ.filter fun y => B.normalizerMonoidHom y = s

def fixedJoin (B : Subgroup G) (y : normalizer (B : Set G)) : Subgroup G :=
  B ⊔ zpowers (y : G)

def fixedFamily (B : Subgroup G) (s : MulAut B) : Finset (Subgroup G) :=
  (fixedFiber B s).image (fixedJoin B)

def fixedOrbit (B : Subgroup G) (s : MulAut B) : Finset (Subgroup G) :=
  Finset.univ.biUnion fun g : ConjAct G => (fixedFamily B s).image (fun K => g • K)

namespace FF

variable {B : Subgroup G} {s : MulAut B} {K : Subgroup G}

theorem mem_family : K ∈ fixedFamily B s ↔
    ∃ y : normalizer (B : Set G), B.normalizerMonoidHom y = s ∧ fixedJoin B y = K := by
  simp [fixedFamily, fixedFiber]

theorem mem_orbit : K ∈ fixedOrbit B s ↔
    ∃ g : ConjAct G, ∃ L ∈ fixedFamily B s, g • L = K := by
  simp [fixedOrbit]

theorem joined {y : normalizer (B : Set G)} (hy : fixedJoin B y = K) :
    B ≤ K ∧ K ≤ normalizer (B : Set G) ∧ (y : G) ∈ K := by
  subst K
  exact ⟨le_sup_left, sup_le B.le_normalizer (zpowers_le.mpr y.property),
    mem_sup_right (mem_zpowers _)⟩

theorem generator_le {y : normalizer (B : Set G)} (hy : fixedJoin B y = K) :
    ⁅K,K⁆ ≤ B := by
  obtain ⟨hB,hn,hyK⟩ := joined hy
  have := normal_subgroupOf_of_le_normalizer hn
  let Y : K := ⟨y,hyK⟩
  let π := QuotientGroup.mk' (B.subgroupOf K)
  have ht : B.subgroupOf K ⊔ zpowers Y = ⊤ := (Z.gen_coe_iff hB Y).mpr hy
  have hk : (B.subgroupOf K).map π = ⊥ :=
    (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).symm.le
  have htop : (⊤ : Subgroup K).map π = zpowers (π Y) := by
    rw [← ht, Subgroup.map_sup, hk, MonoidHom.map_zpowers, bot_sup_eq]
  have he : _root_.commutator K ≤ B.subgroupOf K := by
    have hπ : π.ker = B.subgroupOf K := QuotientGroup.ker_mk' _
    apply le_trans _ hπ.le
    change ⁅(⊤ : Subgroup K),⊤⁆ ≤ π.ker
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, htop,
      commutator_eq_bot_iff_le_centralizer, le_centralizer_iff_isMulCommutative]
    exact IsCyclic.isMulCommutative
  rw [← map_subtype_commutator, ← map_subgroupOf_eq_of_le hB]
  exact Subgroup.map_mono he

theorem delta_surjective (hff : ∀ b : B, s b = b → b = 1) :
    Function.Surjective fun a : B => s a * a⁻¹ := by
  apply Finite.surjective_of_injective
  intro a b h
  have he : s (b⁻¹ * a) = b⁻¹ * a := by
    simp only at h
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, inv_mul_cancel_right]
  exact (inv_mul_eq_one.mp (hff _ he)).symm

theorem local_support (hff : ∀ b : B, s b = b → b = 1) (hK : K ∈ fixedFamily B s) :
    ⁅K,K⁆ = B ∧ ⁅K,B⁆ = B := by
  obtain ⟨y, hs, hy⟩ := mem_family.mp hK
  obtain ⟨hB,hn,hyK⟩ := joined hy
  have hb : B ≤ ⁅K,B⁆ := by
    intro a ha
    obtain ⟨b, he⟩ := delta_surjective hff ⟨a,ha⟩
    rw [← hs] at he
    have he' : ⁅(y : G),(b : G)⁆ = a := congrArg Subtype.val he
    exact he' ▸ commutator_mem_commutator hyK b.property
  exact ⟨le_antisymm (generator_le hy) (hb.trans (commutator_mono le_rfl hB)),
    le_antisymm (le_normalizer_iff_commutator_le_right.mp hn) hb⟩

theorem conj_comm (g : ConjAct G) (K L : Subgroup G) : ⁅g • K,g • L⁆ = g • ⁅K,L⁆ := by
  obtain ⟨x,rfl⟩ := ConjAct.toConjAct.surjective g
  exact (Subgroup.map_commutator K L (MulAut.conj x).toMonoidHom).symm

end FF

variable {B : Subgroup G} {s : MulAut B} {K : Subgroup G}

theorem fixed_derived (hff : ∀ b : B, s b = b → b = 1) (hK : K ∈ fixedOrbit B s) :
    ⁅K,K⁆ ∈ orbit (ConjAct G) B := by
  obtain ⟨g,L,hL,rfl⟩ := FF.mem_orbit.mp hK
  exact mem_orbit_iff.mpr ⟨g, by rw [FF.conj_comm, (FF.local_support hff hL).1]⟩

theorem fixed_noncentral (hbn : B ≠ ⊥) (hff : ∀ b : B, s b = b → b = 1)
    (hK : K ∈ fixedOrbit B s) :
    ⁅K,⁅K,K⁆⁆ = ⁅K,K⁆ ∧ ⁅K,K⁆ ≠ ⊥ := by
  obtain ⟨g,L,hL,rfl⟩ := FF.mem_orbit.mp hK
  obtain ⟨hd,hc⟩ := FF.local_support hff hL
  rw [FF.conj_comm, hd, FF.conj_comm, hc]
  exact ⟨rfl, fun h => hbn ((MulAction.injective g) (h.trans (smul_bot g).symm))⟩

theorem fixed_index_pos (B : Subgroup G) (s : MulAut B) : 0 < fixedIndex B s :=
  Nat.pos_of_ne_zero index_ne_zero_of_finite

end
end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B C K : Subgroup G} {p : ℕ}

theorem norm_of_ext (h : K ∈ extensions C) : (C.subgroupOf K).Normal := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  exact extension_normal _ _

theorem act_of_ext (hp : p.Prime) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (ho : C ∈ orbit (ConjAct G) B) (h : K ∈ extensions C) (ha : actsTrivPow p C K)
    [hn : (C.subgroupOf K).Normal] : Trans.Action p (C.subgroupOf K) := by
  obtain ⟨e⟩ := ext_equiv ho h
  refine ⟨hp, (Nat.card_congr e.toEquiv).symm.trans hr, ?_, actsTrivConj ha⟩
  intro a
  obtain ⟨b, rfl⟩ := e.surjective a
  rw [← map_pow, he, map_one]

theorem forceDvdTwo (hp : p.Prime) (hp2 : p ≠ 2) {m : ℕ} (hm : p ∣ m) :
    p ∣ m.choose 2 := by
  have h2 := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 2 by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  apply h2.dvd_of_dvd_mul_left
  rw [mul_comm, show m.choose 2 * 2 = m * (m - 1) from
    (Nat.choose_succ_right_eq m 1).trans (by rw [Nat.choose_one_right])]
  exact dvd_mul_of_dvd_left hm _

theorem trans_cap (hp : p.Prime) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (hn : ¬ IsMulCommutative K)
    (hbound : ∀ E D : Subgroup K, ∀ [E.Normal] [D.Normal],
      Trans.Action p E → Trans.Action p D →
      (∃ x, E ⊔ zpowers x = ⊤) → (∃ y, D ⊔ zpowers y = ⊤) →
      (if p = 2 then 1 else p) * Nat.card E * Nat.totient E.index ≤
        Nat.card {e : MulAut K // E.map e.toMonoidHom = D}) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, row (pweight p) C K ≤ mass K := by
  let U := (orbit (ConjAct G) B).toFinset.filter fun C => K ∈ extensions C ∧ actsTrivPow p C K
  let T := U.image fun C => C.subgroupOf K
  have hm : ∀ C ∈ U, C ∈ orbit (ConjAct G) B ∧ K ∈ extensions C ∧ actsTrivPow p C K := by
    intro C h
    simpa [U] using h
  have ht : T.card = U.card := by
    apply Finset.card_image_of_injOn
    intro C hC D hD heq
    have he' := congrArg (Subgroup.map K.subtype) heq
    change (C.subgroupOf K).map K.subtype = (D.subgroupOf K).map K.subtype at he'
    rwa [map_subgroupOf_eq_of_le (base_le_of_extension (hm C hC).2.1),
      map_subgroupOf_eq_of_le (base_le_of_extension (hm D hD).2.1)] at he'
  have hs : ∀ C : Subgroup G, row (pweight p) C K =
      if K ∈ extensions C ∧ actsTrivPow p C K then
        ((if p = 2 then 1 else (p : ℝ)) * Nat.card C *
          Nat.totient (Nat.card K / Nat.card C) : ℝ) else 0 := by
    intro C
    simp [row, pweight, cweight, tweight, hn, ite_and]
  simp_rw [hs]
  rw [← Finset.sum_filter]
  by_cases hne : U.Nonempty
  · obtain ⟨C, hC⟩ := hne
    obtain ⟨hc, he', ha⟩ := hm C hC
    have := norm_of_ext he'
    have hA := act_of_ext hp he hr hc he' ha
    have hcap := Elem.many (C.subgroupOf K) T
      ((if p = 2 then 1 else p) * Nat.card (C.subgroupOf K) * Nat.totient (C.subgroupOf K).index)
      (by
        intro D hD
        obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp hD
        obtain ⟨hL, hk, hy⟩ := hm L hl
        have := norm_of_ext hk
        exact hbound _ _ hA (act_of_ext hp he hr hL hk hy) (quotient_gen he') (quotient_gen hk))
    have hw : ∀ D ∈ U, ((if p = 2 then 1 else (p : ℝ)) * Nat.card D *
        Nat.totient (Nat.card K / Nat.card D) : ℝ) =
        ((if p = 2 then 1 else (p : ℝ)) * Nat.card (C.subgroupOf K) *
          Nat.totient (C.subgroupOf K).index : ℝ) := by
      intro D hD
      obtain ⟨d⟩ := conjEquiv (hm D hD).1
      obtain ⟨c⟩ := conjEquiv hc
      rw [idx_of_ext he', Nat.card_congr (subgroupOfEquivOfLe (base_le_of_extension he')).toEquiv,
        ← Nat.card_congr d.toEquiv, ← Nat.card_congr c.toEquiv]
    have hnK : ¬ IsCyclic K := fun h => hn IsCyclic.isMulCommutative
    rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, mass, if_neg hnK, ← ht]
    split_ifs at * <;> exact_mod_cast hcap
  · have hf := Finset.not_nonempty_iff_eq_empty.mp hne
    unfold U at hf
    rw [hf, Finset.sum_empty]
    exact mass_nonneg _

end Gauss
end

section
namespace Gauss.Trans
open scoped Classical
open Subgroup

noncomputable section
variable {p m : ℕ} {K : Type*} [Group K] [Fintype K]
  {E B : Subgroup K} [E.Normal] [B.Normal]

omit [Fintype K] in
theorem same_coset (b : B) (y : K) :
    QuotientGroup.mk' B ((b : K) * y) = QuotientGroup.mk' B y := by
  have hb : QuotientGroup.mk' B (b : K) = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact b.property
  rw [map_mul, hb, one_mul]

omit [Fintype K] in
theorem fixed_pow (y : K) (h : y ^ m ∈ B) :
    MulAut.conjNormal y (⟨y ^ m, h⟩ : B) = (⟨y ^ m, h⟩ : B) := by
  apply Subtype.ext
  rw [MulAut.conjNormal_apply]
  change y * y ^ m * y⁻¹ = y ^ m
  rw [(Commute.refl y).pow_right m |>.eq, mul_inv_cancel_right]

/-- Arbitrary fixed-vector target for the exceptional norm, when p fails to
divide the binomial coefficient. -/
theorem Action.adjust (A : Action p B) (hn : ¬ IsMulCommutative K)
    {y : K} (hy : B ⊔ zpowers y = ⊤) (hi : m = B.index) (h : ¬ p ∣ m.choose 2)
    (c : B) (hc : MulAut.conjNormal y c = c) :
    ∃ y' : K, QuotientGroup.mk' B y' = QuotientGroup.mk' B y ∧ y' ^ m = c := by
  let _ := A.comm
  have hm : p ∣ m := hi.symm ▸ A.dvd hn hy
  let z : B := ⟨y ^ m, hi.symm ▸ B.pow_index_mem y⟩
  have hz : MulAut.conjNormal y z = z := fixed_pow y _
  obtain ⟨b, hb⟩ := (A.plane hn hy).surj_power h (c / z) (by rw [map_div, hc, hz])
  refine ⟨(b : K) * y, same_coset b y, ?_⟩
  rw [A.power hm]
  exact congrArg Subtype.val (div_eq_iff_eq_mul.mp hb.symm).symm

/-- Choose a compatible lift, with a family of distinct twists preserving its
m-th power. -/
theorem target (A : Action p E) (D : Action p B) (hn : ¬ IsMulCommutative K)
    {x y : K} (hx : E ⊔ zpowers x = ⊤) (hy : B ⊔ zpowers y = ⊤)
    (hi : E.index = B.index) :
    ∃ (y' : K) (S : Subgroup B), QuotientGroup.mk' B y' = QuotientGroup.mk' B y ∧
      (x ^ E.index = 1 ↔ y' ^ E.index = 1) ∧
      Nat.card S = (if p ∣ E.index.choose 2 then p ^ 2 else p) ∧
      ∀ b : S, ((b.val : K) * y') ^ E.index = y' ^ E.index := by
  let _ := D.comm
  have hm := A.dvd hn hx
  by_cases h : p ∣ E.index.choose 2
  · refine ⟨y, ⊤, rfl, ?_, ?_, fun b => D.good_power hm h y b.val⟩
    · exact ⟨fun hx' => A.good_exp hm h hx hx' y, fun hy' => D.good_exp hm h hy hy' x⟩
    rw [if_pos h, card_top, D.size]
  obtain ⟨c, _, hc, hcn⟩ := (D.plane hn hy).fixed_in_range
  let d : B := if x ^ E.index = 1 then 1 else c
  have hd : MulAut.conjNormal y d = d := by
    unfold d
    split
    · exact map_one _
    exact hc
  obtain ⟨y', hq, hpow⟩ := D.adjust hn hy hi h d hd
  have hy' : B ⊔ zpowers y' = ⊤ := Elem.gen_iff.mpr (by rw [hq]; exact Elem.gen_iff.mp hy)
  let β : MulAut B := MulAut.conjNormal y'
  refine ⟨y', (diff β).ker, hq, ?_, ?_, ?_⟩
  · rw [hpow]
    unfold d
    by_cases hxx : x ^ E.index = 1 <;> simp [hxx, hcn]
  · rw [if_neg h]
    exact (D.plane hn hy').lines.2
  intro b
  have hb : MulAut.conjNormal y' b.val / b.val = 1 := b.property
  rw [D.power hm, hb, Subgroup.coe_one, one_pow, one_mul]

theorem fixed_on_line {M : Type*} [Group M] {α : MulAut M} {c : M}
    (hc : α c = c) (z : zpowers α) : z.val c = c := by
  have h : zpowers α ≤ MulAction.stabilizer (MulAut M) c :=
    zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hc)
  exact MulAction.mem_stabilizer_iff.mp (h z.property)

theorem extendFamily (D : Action p B) {x y : K}
    (hx : E ⊔ zpowers x = ⊤) (hy : B ⊔ zpowers y = ⊤)
    (hi : E.index = B.index) (u : E ≃* B)
    (hu : (u ⟨x ^ E.index, E.pow_index_mem x⟩ : K) = y ^ E.index)
    (hc : ∀ a : E, u (MulAut.conjNormal x a) = MulAut.conjNormal y (u a))
    (S : Subgroup B) (hS : ∀ b : S, ((b.val : K) * y) ^ E.index = y ^ E.index) :
    ∃ f : S × zpowers (MulAut.conjNormal x : MulAut E) → MulAut K,
      Function.Injective f ∧ ∀ z, E.map (f z).toMonoidHom = B ∧
        QuotientGroup.mk' B (f z x) = QuotientGroup.mk' B y := by
  let α : MulAut E := MulAut.conjNormal x
  let Z := S × zpowers α
  let g := fun z : Z => (z.1.val : K) * y
  let v := fun z : Z => z.2.val.trans u
  have h : ∀ z : Z, ∃ e : MulAut K, e x = g z ∧ ∀ a : E, e a = (v z a : K) := by
    intro z
    have hg : B ⊔ zpowers (g z) = ⊤ := Elem.gen_iff.mpr (by
      unfold g; rw [same_coset]; exact Elem.gen_iff.mp hy)
    apply extend_cyclic_equiv (v z) x (g z) hx hg hi
    · intro a ha
      have he : a = ⟨x ^ E.index, E.pow_index_mem x⟩ := Subtype.ext ha
      change (u (z.2.val a) : K) = ((z.1.val : K) * y) ^ E.index
      rw [he, fixed_on_line (fixed_pow _ _) z.2, hu, hS]
    · intro a b he
      have hb : b = α a := Subtype.ext he
      have hg' : (MulAut.conjNormal (g z) : MulAut B) = MulAut.conjNormal y := by
        unfold g
        rw [map_mul, D.trivial, one_mul]
      rw [← MulAut.conjNormal_apply, hg', hb]
      apply congrArg Subtype.val
      change u (z.2.val (α a)) = MulAut.conjNormal y (u (z.2.val a))
      have ha : α (z.2.val a) = z.2.val (α a) := by
        have ht : Commute α z.2.val := by
          obtain ⟨k, hk⟩ := mem_zpowers_iff.mp z.2.property
          rw [← hk]
          exact (Commute.refl α).zpow_right k
        exact DFunLike.congr_fun ht.eq a
      rw [← ha]
      exact hc _
  choose f hf hv using h
  refine ⟨f, ?_, ?_⟩
  · intro z w he
    have hg : g z = g w := (hf z).symm.trans (by rw [he, hf])
    have hb : z.1 = w.1 := Subtype.ext (Subtype.ext (mul_right_cancel hg))
    refine Prod.ext hb (Subtype.ext ?_)
    apply MulEquiv.ext
    intro a
    apply u.injective
    apply Subtype.ext
    exact (hv z a).symm.trans (by rw [he, hv]; rfl)
  intro z
  refine ⟨?_, by rw [hf]; exact same_coset z.1.val y⟩
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact (hv z ⟨a, ha⟩).symm ▸ (v z ⟨a, ha⟩).property
  · intro b hb
    obtain ⟨a, ha⟩ := (v z).surjective ⟨b, hb⟩
    exact ⟨a.val, a.property, (hv z a).trans (congrArg Subtype.val ha)⟩

theorem count (hp : p.Prime) (hn : ¬ IsMulCommutative K)
    (hE : Nat.card E = p ^ 2) (hB : Nat.card B = p ^ 2)
    (eE : ∀ a : E, a ^ p = 1) (eB : ∀ a : B, a ^ p = 1)
    (aE : ∀ x : K, (MulAut.conjNormal x : MulAut E) ^ p = 1)
    (aB : ∀ x : K, (MulAut.conjNormal x : MulAut B) ^ p = 1)
    (hx : ∃ x, E ⊔ zpowers x = ⊤) (hy : ∃ y, B ⊔ zpowers y = ⊤) :
    (if p ∣ E.index.choose 2 then p ^ 2 else p) * p * E.index.totient ≤
      Nat.card {e : MulAut K // E.map e.toMonoidHom = B} := by
  let A : Action p E := ⟨hp, hE, eE, aE⟩
  let D : Action p B := ⟨hp, hB, eB, aB⟩
  let _ := A.comm
  let _ := D.comm
  obtain ⟨x, hx⟩ := hx
  have hi : E.index = B.index := by
    have h := E.card_mul_index.trans B.card_mul_index.symm
    rw [hE, hB] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h
  let n := (if p ∣ E.index.choose 2 then p ^ 2 else p) * p
  rw [show (if p ∣ E.index.choose 2 then p ^ 2 else p) * p = Nat.card (Fin n) by
    rw [Nat.card_fin]]
  apply Elem.count (x := x) hy hi
  intro q
  obtain ⟨y₀, hq⟩ := QuotientGroup.mk'_surjective B q.val
  have hy₀ : B ⊔ zpowers y₀ = ⊤ := Elem.gen_iff.mpr (by rw [hq]; exact q.property)
  obtain ⟨y, S, hmk, hpd, hS, ht⟩ := target A D hn hx hy₀ hi
  have hy' : B ⊔ zpowers y = ⊤ := Elem.gen_iff.mpr (by rw [hmk, hq]; exact q.property)
  let c : E := ⟨x ^ E.index, E.pow_index_mem x⟩
  let d : B := ⟨y ^ E.index, by rw [hi]; exact B.pow_index_mem y⟩
  have hcd : c = 1 ↔ d = 1 := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact hpd
  obtain ⟨u, hu, hc⟩ := (A.plane hn hx).intertwine (D.plane hn hy')
    (fixed_pow x c.property) (fixed_pow y d.property) hcd
  obtain ⟨f, hf, hf'⟩ := extendFamily D hx hy' hi u (congrArg Subtype.val hu) hc S ht
  let Z := S × zpowers (MulAut.conjNormal x : MulAut E)
  have hz : Nat.card Z = n := by
    unfold Z n
    rw [Nat.card_prod, hS, Nat.card_zpowers, (A.plane hn hx).action]
  let e : Fin n ≃ Z := (Finite.equivFinOfCardEq hz).symm
  exact ⟨f ∘ e, hf.comp e.injective,
    fun i => ⟨(hf' _).1, (hf' _).2.trans (hmk.trans hq)⟩⟩

end
end Gauss.Trans
end

section
namespace Gauss.FF

open Subgroup
open scoped Classical

noncomputable section

variable {G : Type*} [Group G] {B K : Subgroup G} {s : MulAut B}

theorem norm_zpowers {H : Type*} [Group H] {u a : H}
    (hu : u ∈ normalizer (zpowers a : Set H)) :
    zpowers a = zpowers (u⁻¹ * a * u) := by
  have h : u⁻¹ * a * u ∈ zpowers a := (mem_normalizer_iff''.mp hu a).mp (mem_zpowers a)
  refine le_antisymm (zpowers_le.mpr ?_) (zpowers_le.mpr h)
  have hn : u * a * u⁻¹ ∈ zpowers a := (mem_normalizer_iff.mp hu a).mp (mem_zpowers a)
  have hm : MulAut.conj u⁻¹ (u * a * u⁻¹) ∈ (zpowers a).map (MulAut.conj u⁻¹).toMonoidHom :=
    ⟨_,hn,rfl⟩
  rw [MonoidHom.map_zpowers] at hm
  simpa [MulAut.conj_apply, mul_assoc] using hm

variable [Fintype G]

theorem change_generator (hK : K ∈ fixedFamily B s)
    (u : normalizer (zpowers s : Set (MulAut B))) :
    ∃ x : normalizer (B : Set G), fixedJoin B x = K ∧
      ∀ a : B, u.val (B.normalizerMonoidHom x a) = s (u.val a) := by
  obtain ⟨y,hsy,hy⟩ := mem_family.mp hK
  have eq : zpowers (B.normalizerMonoidHom y) = zpowers (u.val⁻¹ * s * u.val) := by
    rw [hsy]; exact norm_zpowers u.property
  obtain ⟨x,hx,hsx⟩ := lift_cyclic_generator B.normalizerMonoidHom eq
  refine ⟨x, ?_, fun a => ?_⟩
  · have h := congrArg (Subgroup.map (normalizer (B : Set G)).subtype) hx
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at h
    exact (congrArg (B ⊔ ·) h).trans hy
  · have he : u.val * B.normalizerMonoidHom x = s * u.val := by
      rw [hsx, ← mul_assoc, mul_inv_cancel_left]
    exact congrArg (fun v : MulAut B => v a) he

theorem pow_one (hff : ∀ b : B, s b = b → b = 1)
    {x : normalizer (B : Set G)} (hx : fixedJoin B x = K)
    (u : MulAut B) (hu : ∀ a : B, u (B.normalizerMonoidHom x a) = s (u a)) :
    (⟨x, (joined hx).2.2⟩ : K) ^ (B.subgroupOf K).index = 1 := by
  have := normal_subgroupOf_of_le_normalizer (joined hx).2.1
  let X : K := ⟨x, (joined hx).2.2⟩
  let m := (B.subgroupOf K).index
  let b : B := ⟨↑(X ^ m), (B.subgroupOf K).pow_index_mem X⟩
  have he : B.normalizerMonoidHom x b = b := by
    apply Subtype.ext
    change (x : G) * (↑(X ^ m) : G) * (x : G)⁻¹ = (↑(X ^ m) : G)
    rw [Subgroup.coe_pow]
    change (x : G) * (x : G) ^ m * (x : G)⁻¹ = (x : G) ^ m
    rw [((Commute.refl (x : G)).pow_right m).eq, mul_inv_cancel_right]
  have hb : b = 1 := u.injective ((hff _ ((hu b).symm.trans (congrArg u he))).trans
    (map_one u).symm)
  exact Subtype.ext (congrArg (fun a : B => (a : G)) hb)

theorem extend (hff : ∀ b : B, s b = b → b = 1)
    {x y : normalizer (B : Set G)} (hx : fixedJoin B x = K) (hy : fixedJoin B y = K)
    (hsy : B.normalizerMonoidHom y = s)
    (u : MulAut B) (hu : ∀ a : B, u (B.normalizerMonoidHom x a) = s (u a)) :
    ∃ e : MulAut K, (e ⟨x, (joined hx).2.2⟩ : G) = y ∧ ∀ a : B,
      (e ⟨a, (joined hx).1 a.property⟩ : G) = (u a : G) := by
  let X : K := ⟨x, (joined hx).2.2⟩
  let Y : K := ⟨y, (joined hy).2.2⟩
  let c := subgroupOfEquivOfLe (joined hx).1
  let v : MulAut (B.subgroupOf K) := (c.trans u).trans c.symm
  have := normal_subgroupOf_of_le_normalizer (joined hx).2.1
  have gx := (Z.gen_coe_iff (joined hx).1 X).mpr hx
  have gy := (Z.gen_coe_iff (joined hx).1 Y).mpr hy
  have hm : X ^ (B.subgroupOf K).index = 1 := pow_one hff hx u hu
  have hn : Y ^ (B.subgroupOf K).index = 1 :=
    pow_one hff hy 1 (fun a => by rw [hsy]; rfl)
  have hp : ∀ a : B.subgroupOf K, (a : K) = X ^ (B.subgroupOf K).index →
      (v a : K) = Y ^ (B.subgroupOf K).index := by
    intro a ha
    have ha' : a = 1 := Subtype.ext (ha.trans hm)
    rw [ha', hn, map_one, coe_one]
  have hc : ∀ a b : B.subgroupOf K, (b : K) = X * (a : K) * X⁻¹ →
      (v b : K) = Y * (v a : K) * Y⁻¹ := by
    intro a b hb
    have h : c b = B.normalizerMonoidHom x (c a) :=
      Subtype.ext (congrArg (fun a : K => (a : G)) hb)
    have he := hu (c a)
    rw [← h, ← hsy] at he
    exact Subtype.ext (congrArg (fun a : B => (a : G)) he)
  obtain ⟨e, he, ha⟩ := extend_cyclic_equiv v X Y gx gy rfl hp hc
  exact ⟨e, congrArg Subtype.val he, fun b => congrArg Subtype.val (ha (c.symm b))⟩

theorem local_count (hff : ∀ b : B, s b = b → b = 1) (hK : K ∈ fixedFamily B s) :
    Nat.card (normalizer (zpowers s : Set (MulAut B))) *
      ((fixedFiber B s).filter fun y => fixedJoin B y = K).card ≤ Nat.card (MulAut K) := by
  let U := normalizer (zpowers s : Set (MulAut B))
  let T := (fixedFiber B s).filter fun y => fixedJoin B y = K
  choose x hx hu using change_generator hK
  have he : ∀ (u : U) (y : T), ∃ e : MulAut K,
      (e ⟨x u, (joined (hx u)).2.2⟩ : G) = y.val ∧ ∀ a : B,
      (e ⟨a, (joined (hx u)).1 a.property⟩ : G) = (u.val a : G) := by
    intro u y
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp y.property
    exact extend hff (hx u) hy' (Finset.mem_filter.mp hy).2 u (hu u)
  choose e he1 he2 using he
  have hi : Function.Injective (fun p : U × T => e p.1 p.2) := by
    rintro ⟨u,y⟩ ⟨v,z⟩ h
    change e u y = e v z at h
    have huv : u = v := by
      apply Subtype.ext
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      rw [← he2 u y a, ← he2 v z a, h]
    subst v
    have hyz : y = z := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← he1 u y, ← he1 u z, h]
    rw [hyz]
  have h := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := T), Fintype.card_coe] at h
  exact h

end

end Gauss.FF
end

section
namespace Gauss

open Subgroup MulAction
open scoped Pointwise Classical

noncomputable section

namespace FF

variable {G : Type*} [Group G] {B K L : Subgroup G} {s : MulAut B}

def preNorm (B : Subgroup G) (s : MulAut B) : Subgroup (normalizer (B : Set G)) :=
  (normalizer (zpowers s : Set (MulAut B))).comap B.normalizerMonoidHom

theorem card_rel {H J : Subgroup G} (h : H ≤ J) :
    H.relIndex J * Nat.card H = Nat.card J := by
  rw [relIndex, ← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv, index_mul_card]

theorem card_inf (H J : Subgroup G) :
    H.relIndex J * Nat.card (H ⊓ J : Subgroup G) = Nat.card J := by
  rw [← inf_relIndex_right, card_rel inf_le_right]

theorem card_image {H : Type*} [Group H] (J : Subgroup G) (θ : G →* H) :
    Nat.card (J.map θ) * Nat.card (θ.ker ⊓ J : Subgroup G) = Nat.card J := by
  rw [← relIndex_ker, card_inf]

theorem card_preNorm (B : Subgroup G) (s : MulAut B) :
    fixedIndex B s * Nat.card (preNorm B s) =
      Nat.card (normalizer (zpowers s : Set (MulAut B))) * Nat.card B.normalizerMonoidHom.ker := by
  have he := card_image (preNorm B s) B.normalizerMonoidHom
  have hl : B.normalizerMonoidHom.ker ≤ preNorm B s := by
    intro x hx
    exact show B.normalizerMonoidHom x ∈ normalizer (zpowers s : Set (MulAut B)) from
      (MonoidHom.mem_ker.mp hx).symm ▸ one_mem _
  rw [inf_eq_left.mpr hl] at he
  unfold preNorm at he
  rw [Subgroup.map_comap_eq] at he
  unfold preNorm fixedIndex
  rw [← he, ← mul_assoc, card_rel inf_le_right]

variable [Fintype G]

theorem image (hB : IsMulCommutative B) (hK : K ∈ fixedFamily B s) :
    (K.subgroupOf (normalizer (B : Set G))).map B.normalizerMonoidHom = zpowers s := by
  obtain ⟨y, hs, hy⟩ := mem_family.mp hK
  let N := normalizer (B : Set G)
  have h : K.subgroupOf N = B.subgroupOf N ⊔ zpowers y := by
    apply map_injective N.subtype_injective
    rw [map_subgroupOf_eq_of_le (joined hy).2.1, Subgroup.map_sup,
      map_subgroupOf_eq_of_le B.le_normalizer, MonoidHom.map_zpowers]
    exact hy.symm
  have hz : (B.subgroupOf N).map B.normalizerMonoidHom = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, normalizerMonoidHom_ker]
    intro x hx
    exact (le_centralizer_iff_isMulCommutative.mpr hB) (show (x : G) ∈ B from hx)
  rw [h, Subgroup.map_sup, hz, MonoidHom.map_zpowers, hs, bot_sup_eq]

theorem maps_to (hB : IsMulCommutative B) (hK : K ∈ fixedFamily B s)
    (hL : L ∈ fixedFamily B s) {g : normalizer (B : Set G)}
    (hg : ConjAct.toConjAct (g : G) • K = L) {u : MulAut B} (hu : u ∈ zpowers s) :
    B.normalizerMonoidHom g * u * (B.normalizerMonoidHom g)⁻¹ ∈ zpowers s := by
  rw [← image hB hK] at hu
  obtain ⟨a, ha, rfl⟩ := hu
  rw [← image hB hL, ← map_mul, ← map_inv, ← map_mul]
  refine ⟨g * a * g⁻¹, ?_, rfl⟩
  change ConjAct.toConjAct (g : G) • (a : G) ∈ L
  rw [← hg, smul_mem_pointwise_smul_iff]
  exact ha

theorem transport (hB : IsMulCommutative B) (hff : ∀ b : B, s b = b → b = 1)
    (hK : K ∈ fixedFamily B s) (hL : L ∈ fixedFamily B s) {g : ConjAct G}
    (hg : g • K = L) :
    ConjAct.ofConjAct g ∈ (preNorm B s).map (normalizer (B : Set G)).subtype := by
  obtain ⟨a, rfl⟩ := ConjAct.toConjAct.surjective g
  have ha : a ∈ normalizer (B : Set G) := by
    apply (conj_stab _ _).mp
    rw [mem_stabilizer_iff, ← (local_support hff hK).1, ← conj_comm, hg, (local_support hff hL).1,
      (local_support hff hK).1]
  let z : normalizer (B : Set G) := ⟨a,ha⟩
  refine ⟨z, mem_normalizer_iff.mpr (fun u => ⟨fun hu => maps_to hB hK hL (g := z) hg hu,
    fun hu => ?_⟩), rfl⟩
  have hi : ConjAct.toConjAct ((z⁻¹ : normalizer (B : Set G)) : G) • L = K :=
    by
      change (ConjAct.toConjAct a)⁻¹ • L = K
      rw [← hg, inv_smul_smul]
  have hm := maps_to hB hL hK (g := z⁻¹) hi hu
  simpa [mul_assoc] using hm

theorem overlap (hB : IsMulCommutative B) (hff : ∀ b : B, s b = b → b = 1)
    (K : Subgroup G) :
    (Finset.univ.filter fun g : ConjAct G => g⁻¹ • K ∈ fixedFamily B s).card ≤
      Nat.card (preNorm B s) := by
  let T := Finset.univ.filter fun g : ConjAct G => g⁻¹ • K ∈ fixedFamily B s
  by_cases hn : T.Nonempty
  · obtain ⟨a, ha⟩ := hn
    let M := (preNorm B s).map (normalizer (B : Set G)).subtype
    have ht (g : T) : ConjAct.ofConjAct (a⁻¹ * g.val) ∈ M := by
      apply transport hB hff (Finset.mem_filter.mp g.property).2 (Finset.mem_filter.mp ha).2
      rw [mul_smul, smul_inv_smul]
    let f : T → M := fun g => ⟨_, ht g⟩
    have hi : Function.Injective f := by
      intro g g' h
      have he := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel (ConjAct.ofConjAct.injective he))
    have hc := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_eq_fintype_card (α := T), Fintype.card_coe,
      card_map_of_injective (normalizer (B : Set G)).subtype_injective] at hc
    exact hc
  · change T.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    exact Nat.zero_le _

theorem local_order (hB : IsMulCommutative B) (hK : K ∈ fixedFamily B s) :
    Nat.card (K ⊓ centralizer (B : Set G) : Subgroup G) * orderOf s = Nat.card K := by
  let N := normalizer (B : Set G)
  have h := card_image (K.subgroupOf N) B.normalizerMonoidHom
  have hn : K ≤ N := by
    obtain ⟨_, _, hy⟩ := mem_family.mp hK
    exact (joined hy).2.1
  rw [image hB hK, Nat.card_zpowers, normalizerMonoidHom_ker,
    ← card_map_of_injective N.subtype_injective, Subgroup.map_inf _ _ _ N.subtype_injective,
    map_subgroupOf_eq_of_le (centralizer_le_normalizer _), map_subgroupOf_eq_of_le hn,
    Nat.card_congr (subgroupOfEquivOfLe hn).toEquiv, inf_comm, mul_comm] at h
  exact h

omit [Fintype G] in
theorem centralizer_smul (g : ConjAct G) (B : Subgroup G) :
    centralizer (↑(g • B) : Set G) = g • centralizer (B : Set G) := by
  apply SetLike.ext
  intro a
  obtain ⟨x,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : G => g • z)).surjective a
  rw [smul_mem_pointwise_smul_iff, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h b hb
    have hm := h (g • b) ((smul_mem_pointwise_smul_iff).mpr hb)
    exact (MulAction.injective g) (by simpa only [smul_mul'] using hm)
  · intro h b hb
    obtain ⟨y,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun z : G => g • z)).surjective b
    rw [SetLike.mem_coe, smul_mem_pointwise_smul_iff] at hb
    rw [← smul_mul', ← smul_mul', h y hb]

end FF

theorem fixed_order {G : Type*} [Group G] [Fintype G] {B K : Subgroup G} {s : MulAut B}
    (hB : IsMulCommutative B) (hff : ∀ b : B, s b = b → b = 1)
    (hK : K ∈ fixedOrbit B s) :
    Nat.card (K ⊓ centralizer (↑(⁅K,K⁆ : Subgroup G) : Set G) : Subgroup G) * orderOf s = Nat.card K := by
  obtain ⟨g,L,hL,rfl⟩ := FF.mem_orbit.mp hK
  rw [FF.conj_comm, (FF.local_support hff hL).1, FF.centralizer_smul]
  obtain ⟨a,rfl⟩ := ConjAct.toConjAct.surjective g
  let e := (MulAut.conj a).toMonoidHom
  have hi : Function.Injective e := (MulAut.conj a).injective
  change Nat.card (L.map e ⊓ (centralizer (B : Set G)).map e : Subgroup G) * _ =
    Nat.card (L.map e)
  rw [← Subgroup.map_inf _ _ e hi, card_map_of_injective hi, card_map_of_injective hi]
  exact FF.local_order hB hL

end

end Gauss
end

section
namespace Gauss

open Subgroup MulAction
open scoped Pointwise Classical

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {B K : Subgroup G} {s : MulAut B}

namespace FF

theorem card_fiber (hs : s ∈ B.normalizerMonoidHom.range) :
    (fixedFiber B s).card = Nat.card B.normalizerMonoidHom.ker := by
  obtain ⟨x, rfl⟩ := hs
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun a _ => a.val * x) ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [map_mul, MonoidHom.mem_ker.mp a.property, one_mul]⟩
  · intro a _ b _ h
    exact Subtype.ext (mul_right_cancel h)
  · intro y h
    have he := (Finset.mem_filter.mp h).2
    have hm : y * x⁻¹ ∈ B.normalizerMonoidHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    exact ⟨⟨_, hm⟩, Finset.mem_univ _, inv_mul_cancel_right y x⟩

theorem family_weight (hbn : B ≠ ⊥) (hs : s ∈ B.normalizerMonoidHom.range)
    (hff : ∀ b : B, s b = b → b = 1) :
    (fixedIndex B s : ℝ) * Nat.card (preNorm B s) ≤ ∑ K ∈ fixedFamily B s, mass K := by
  have ht : (↑(fixedFiber B s) : Set (normalizer (B : Set G))).MapsTo
      (fixedJoin B) (fixedFamily B s) :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [← Nat.cast_mul, card_preNorm, ← card_fiber hs, Finset.card_eq_sum_card_fiberwise ht,
    Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro K hK
  have hn : ¬ IsCyclic K := by
    intro hc
    have he : ⁅K,K⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
      (le_centralizer_iff_isMulCommutative.mpr IsCyclic.isMulCommutative)
    exact hbn ((local_support hff hK).1.symm.trans he)
  rw [mass, if_neg hn]
  exact_mod_cast local_count hff hK

theorem summed_overlap (hB : IsMulCommutative B) (hff : ∀ b : B, s b = b → b = 1) :
    (Nat.card G : ℝ) * (∑ K ∈ fixedFamily B s, mass K) ≤
      (Nat.card (preNorm B s) : ℝ) * ∑ K ∈ fixedOrbit B s, mass K := by
  have hs (g : ConjAct G) :
      ∑ K ∈ fixedFamily B s, mass K = ∑ L ∈ fixedOrbit B s,
        if g⁻¹ • L ∈ fixedFamily B s then mass L else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun K _ => g • K) ?_ ?_ ?_ ?_
    · intro K hK
      exact Finset.mem_filter.mpr ⟨mem_orbit.mpr ⟨g,K,hK,rfl⟩, by simpa using hK⟩
    · intro a _ b _ h
      exact MulAction.injective g h
    · intro L hL
      exact ⟨_, (Finset.mem_filter.mp hL).2, smul_inv_smul g L⟩
    · intro K _
      exact (mass_conj (mem_orbit_iff.mpr ⟨g,rfl⟩)).symm
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (ConjAct G)) = Finset.univ)
    (fun g _ => hs g)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (ConjAct.toConjAct (G := G)).toEquiv, Finset.sum_comm] at he
  rw [he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap hB hff K) (mass_nonneg _)

end FF

/-- All conjugates of the fixed-point-free cyclic action together have cost at least
the relative normalizer index. -/
theorem fixed_cost (hB : IsMulCommutative B) (hbn : B ≠ ⊥)
    (hs : s ∈ B.normalizerMonoidHom.range) (hff : ∀ b : B, s b = b → b = 1) :
    (fixedIndex B s : ℝ) * Nat.card G ≤ ∑ K ∈ fixedOrbit B s, mass K := by
  have hp : 0 < Nat.card (FF.preNorm B s) := Nat.card_pos
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Nat.card (FF.preNorm B s) by positivity)
  apply le_trans _ (FF.summed_overlap hB hff)
  rw [mul_comm (fixedIndex B s : ℝ), ← mul_assoc, mul_comm _ (Nat.card G : ℝ), mul_assoc,
    mul_comm (Nat.card (FF.preNorm B s) : ℝ)]
  exact mul_le_mul_of_nonneg_left (FF.family_weight hbn hs hff) (by positivity)

omit [Fintype G] in
theorem prime_fixed (hp : (Nat.card B).Prime) (hne : s ≠ 1) :
    ∀ b : B, s b = b → b = 1 := by
  let : Fact (Nat.card B).Prime := ⟨hp⟩
  intro b hb
  rcases (zpowers b).eq_bot_or_eq_top_of_prime_card with h | h
  · exact mem_bot.mp (show b ∈ (⊥ : Subgroup B) from h ▸ mem_zpowers b)
  · exfalso
    apply hne
    apply MulEquiv.ext
    intro c
    obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp (show c ∈ zpowers b from h.symm ▸ mem_top c)
    rw [map_zpow, hb]
    rfl

theorem prime_cost_index (hp : (Nat.card B).Prime)
    (hs : s ∈ B.normalizerMonoidHom.range) (hne : s ≠ 1) :
    (fixedIndex B s : ℝ) * Nat.card G ≤ ∑ K ∈ fixedOrbit B s, mass K := by
  let : Fact (Nat.card B).Prime := ⟨hp⟩
  have : IsCyclic B := isCyclic_of_prime_card rfl
  have hn : B ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hp
    exact Nat.not_prime_one hp
  exact fixed_cost IsCyclic.isMulCommutative hn hs (prime_fixed hp hne)

theorem prime_cost (hp : (Nat.card B).Prime)
    (hs : s ∈ B.normalizerMonoidHom.range) (hne : s ≠ 1) :
    (1 : ℝ) * Nat.card G ≤ ∑ K ∈ fixedOrbit B s, mass K := by
  apply le_trans _ (prime_cost_index hp hs hne)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ fixedIndex B s from fixed_index_pos B s)) (by positivity)

end

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B C K : Subgroup G} {p : ℕ}

theorem planeCap (hp : p.Prime) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (K : Subgroup G) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, row (pweight p) C K ≤ mass K := by
  by_cases hn : IsMulCommutative K
  · have heq : ∀ C : Subgroup G, row (pweight p) C K = row cweight C K := by
      intro C
      simp [row, pweight, tweight, hn]
    simp_rw [heq]
    have hp2 := hp.two_le
    exact universalCap hp he (elemNotCyclic (by rw [hr]; nlinarith) he hp.pos) K
  apply trans_cap hp he hr hn
  intro E D iE iD A D' hx hy
  apply le_trans _ (Trans.count hp hn A.size D'.size A.exponent D'.exponent
    A.torsion D'.torsion hx hy)
  apply Nat.mul_le_mul_right
  rw [A.size]
  by_cases h2 : p = 2
  · subst p
    rw [if_pos (rfl : (2 : ℕ) = 2)]
    split <;> decide
  obtain ⟨x, hx⟩ := hx
  rw [if_neg h2, if_pos (forceDvdTwo hp h2 (A.dvd hn hx)), mul_comm p]

theorem orbit_lower_total (B : Subgroup G) (w : Subgroup G → Subgroup G → ℝ) {c : ℝ}
    (hcost : ∀ C ∈ orbit (ConjAct G) B, c ≤
      (∑ x : NQuot C, w C (extension C x) /
        ((Nat.card C : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot C) : ℝ)) :
    c * Nat.card G ≤
      ∑ K : Subgroup G, ∑ C ∈ (orbit (ConjAct G) B).toFinset, row w C K := by
  rw [Finset.sum_comm, ← card_conj B, Nat.cast_mul, mul_left_comm,
    Nat.card_eq_fintype_card (α := orbit (ConjAct G) B), ← Set.toFinset_card,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun C hC => ?_
  have h := hcost C (Set.mem_toFinset.mp hC)
  have hpos : 0 < Nat.card (normalizer (C : Set G)) := Nat.card_pos
  rw [← row_sum, le_div_iff₀ (by positivity), card_normalizer_conj (Set.mem_toFinset.mp hC)] at h
  exact h

theorem add_charges {w : Subgroup G → ℝ} (hw : ∀ K, w K ≤ mass K)
    (t : Finset (Subgroup G)) (hd : ∀ K ∈ t, w K = 0)
    {a b : ℝ} (ha : a * Nat.card G ≤ ∑ K, w K) (hb : b * Nat.card G ≤ ∑ K ∈ t, mass K) :
    a + b ≤ f G - 1 := by
  have hp : 0 < Nat.card G := Nat.card_pos
  apply le_of_mul_le_mul_right _ (show 0 < (Nat.card G : ℝ) by positivity)
  rw [add_mul, ← sum_mass]
  apply le_trans (add_le_add ha hb)
  have he : (∑ K ∈ t, mass K) =
      ∑ K : Subgroup G, if K ∈ t then mass K else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun K _ => ?_
  split
  · rename_i h; simp [hd K h]
  · simpa using hw K

noncomputable def planeFee (p : ℕ) (B : Subgroup G) : ℝ :=
  ccost B + (if p = 2 then 1 else (p : ℝ)) * ((p - 1 : ℕ) : ℝ) / (actionSize B : ℝ)

theorem plane_bound (hp : p.Prime) (h : IsMulCommutative B)
    (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2) (hd : p ∣ actionSize B) :
    planeFee p B ≤ f G - 1 :=
  charge_single (pweight p) (fun _ hv => plane_local hp h hd hv) (planeCap hp he hr)

end Gauss
end

section
namespace Gauss

open Subgroup
open scoped Classical commutatorElement

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

theorem Trans.Action.central_comm {E : Subgroup G} [E.Normal]
    (A : Trans.Action p E) {x : G} (hx : E ⊔ zpowers x = ⊤) :
    _root_.commutator G ≤ center G := by
  by_cases hn : IsMulCommutative G
  · rw [commutator_eq_bot G]
    exact bot_le
  let _ : Fact p.Prime := ⟨A.prime⟩
  let _ := A.comm
  have hE := IsPGroup.isMulCommutative_of_card_eq_prime_sq A.size
  let α : MulAut E := MulAut.conjNormal x
  have hdelta (a : E) : ⁅x, (a : G)⁆ ∈ center G := by
    let d := Trans.diff α a
    have hd : (d : G) = ⁅x, (a : G)⁆ := by
      rw [commutatorElement_def]
      change x * (a : G) * x⁻¹ / a = _
      rw [div_eq_mul_inv]
    have hdx : x * (d : G) * x⁻¹ = d := congrArg Subtype.val ((A.plane hn hx).fixed_diff a)
    have h1 : E ≤ centralizer ({(d : G)} : Set G) := by
      intro b hb
      rw [mem_centralizer_iff]
      rintro _ (rfl : _ = _)
      exact congrArg Subtype.val (mul_comm d (⟨b,hb⟩ : E))
    have h2 : zpowers x ≤ centralizer ({(d : G)} : Set G) := by
      rw [zpowers_le, mem_centralizer_iff]
      rintro _ (rfl : _ = _)
      exact (mul_inv_eq_iff_eq_mul.mp hdx).symm
    have ht : (⊤ : Subgroup G) ≤ centralizer ({(d : G)} : Set G) := hx ▸ sup_le h1 h2
    rw [← hd, mem_center_iff]
    exact fun g => (mem_centralizer_iff.mp (ht (mem_top g)) _ (Set.mem_singleton _)).symm
  let π := QuotientGroup.mk' (center G)
  have hπ : π.ker = center G := QuotientGroup.ker_mk' _
  have hxπ : zpowers (π x) ≤ centralizer (E.map π : Set (G ⧸ center G)) := by
    rw [zpowers_le, mem_centralizer_iff]
    rintro _ ⟨a,ha,rfl⟩
    symm
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
      ← MonoidHom.mem_ker, hπ]
    exact hdelta ⟨a,ha⟩
  have hz : zpowers (π x) ≤ centralizer (zpowers (π x) : Set (G ⧸ center G)) :=
    le_centralizer_iff_isMulCommutative.mpr inferInstance
  have hπE : E.map π ≤ centralizer (E.map π : Set (G ⧸ center G)) :=
    le_centralizer_iff_isMulCommutative.mpr (Subgroup.map_isMulCommutative E π)
  apply le_trans _ hπ.le
  change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ π.ker
  rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, ← hx, Subgroup.map_sup,
    MonoidHom.map_zpowers, commutator_eq_bot_iff_le_centralizer]
  exact sup_le (le_centralizer_iff.mpr (sup_le hπE hxπ))
    (le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp hxπ) hz))

/-- Transvection extensions have central derived subgroup.  This separates their
support from that of fixed-point-free cyclic actions. -/
theorem trans_support {B K : Subgroup G}
    (hp : p.Prime) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (hK : K ∈ extensions B) (ha : actsTrivPow p B K) : ⁅K,⁅K,K⁆⁆ = ⊥ := by
  have hB := base_le_of_extension hK
  have hnormal : (B.subgroupOf K).Normal := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK
    exact extension_normal _ _
  have A : Trans.Action p (B.subgroupOf K) := by
    let e := subgroupOfEquivOfLe hB
    refine ⟨hp, (Nat.card_congr e.toEquiv).trans hr, ?_, actsTrivConj ha⟩
    intro a
    apply e.injective
    rw [map_pow, he, map_one]
  obtain ⟨y, hy⟩ := quotient_gen hK
  have hc := A.central_comm hy
  rw [commutator_eq_bot_iff_le_centralizer, ← map_subtype_commutator]
  intro g hg
  rw [mem_centralizer_iff]
  rintro _ ⟨d, hd, rfl⟩
  exact congrArg Subtype.val (mem_center_iff.mp (hc hd) ⟨g,hg⟩).symm

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B C K : Subgroup G} {p : ℕ}

theorem plane_vanish (hp : p.Prime) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (h : ⁅K,⁅K,K⁆⁆ ≠ ⊥) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, row (pweight p) C K = 0 := by
  have hn : ¬IsMulCommutative K := by
    intro hc
    have hz : ⁅K,K⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff_isMulCommutative.mpr hc)
    exact h (by rw [hz]; simp)
  apply Finset.sum_eq_zero
  intro C hC
  obtain ⟨e⟩ := conjEquiv (B := B) (C := C) (Set.mem_toFinset.mp hC)
  by_cases hm : K ∈ extensions C
  · have ht : ¬ actsTrivPow p C K := by
      intro ha
      refine h (trans_support hp ?_ ((Nat.card_congr e.toEquiv).symm.trans hr) hm ha)
      intro a
      obtain ⟨b, rfl⟩ := e.surjective a
      rw [← map_pow, he, map_one]
    simp [row, pweight, cweight, tweight, hn, ht]
  · simp [row, hm]

theorem plane_extra (hp : p.Prime) (hab : IsMulCommutative B) (he : ∀ a : B, a ^ p = 1)
    (hr : Nat.card B = p ^ 2) (n : ℕ)
    (hn : ∀ C ∈ orbit (ConjAct G) B, n ≤ elemCount p C)
    (t : Finset (Subgroup G)) (hd : ∀ K ∈ t, ⁅K,⁅K,K⁆⁆ ≠ ⊥) {c : ℝ}
    (hc : c * Nat.card G ≤ ∑ K ∈ t, mass K) :
    ccost B + (if p = 2 then 1 else (p : ℝ)) * (n : ℝ) / (actionSize B : ℝ) + c ≤ f G - 1 := by
  refine add_charges (planeCap hp he hr) t (fun K hk => plane_vanish hp he hr (hd K hk))
    (orbit_lower_total B (pweight p) ?_) hc
  intro C hv
  obtain ⟨e⟩ := conjEquiv hv
  rw [pweight_sum hp (commOfEquiv e hab), ccost_conj hv, actionSize_conj hv]
  have hh := hn C hv
  gcongr

theorem plane_prime (hp : p.Prime) (hab : IsMulCommutative B) (he : ∀ a : B, a ^ p = 1)
    (hr : Nat.card B = p ^ 2) (hd : p ∣ actionSize B)
    {P : Subgroup G} (hP : (Nat.card P).Prime) {s : MulAut P}
    (hs : s ∈ P.normalizerMonoidHom.range) (hne : s ≠ 1) :
    planeFee p B + 1 ≤ f G - 1 := by
  have hb : P ≠ ⊥ := fun h => hP.ne_one (by rw [h, card_bot])
  refine plane_extra hp hab he hr (p-1)
    (fun C hv => count_lower hp (by rwa [actionSize_conj hv])) (fixedOrbit P s)
    ?_ (prime_cost hP hs hne)
  intro K hk
  obtain ⟨heq, hbot⟩ := fixed_noncentral hb (prime_fixed hP hne) hk
  rwa [heq]

end Gauss
end

section
namespace Gauss.Klein

open Subgroup MulAction
open scoped Pointwise Classical IsMulCommutative

variable {V : Type*} [Group V] [Finite V] {s t : MulAut V}

omit [Finite V] in
theorem fixed_iff {a : V} : a ∈ fixedPoints (zpowers s) V ↔ s a = a := by
  constructor
  · exact fun h => h ⟨s, mem_zpowers _⟩
  intro h
  have hz : zpowers s ≤ stabilizer (MulAut V) a := zpowers_le.mpr (mem_stabilizer_iff.mpr h)
  exact fun z => mem_stabilizer_iff.mp (hz z.property)

theorem fixed_four {p : ℕ} (hp : p.Prime) (hc : Nat.card V = 4) (hs : orderOf s = p) :
    let n := Nat.card (fixedPoints (zpowers s) V)
    n < 4 ∧ 4 % p = n % p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : s ≠ 1 := fun h => hp.ne_one (hs.symm.trans (orderOf_eq_one_iff.mpr h))
  have hne : ∃ a, s a ≠ a := by
    by_contra! h
    exact hn (MulEquiv.ext h)
  obtain ⟨a, ha⟩ := hne
  have lt := Finite.card_subtype_lt (show a ∉ fixedPoints (zpowers s) V from mt fixed_iff.mp ha)
  rw [hc] at lt
  have hP : IsPGroup p (zpowers s) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hs, pow_one])
  have hm := hP.card_modEq_card_fixedPoints V
  rw [hc] at hm
  exact ⟨lt, hm⟩

theorem free (hc : Nat.card V = 4) (hs : orderOf s = 3) :
    ∀ a : V, s a = a → a = 1 := by
  have h := fixed_four Nat.prime_three hc hs
  have hcard : Nat.card (fixedPoints (zpowers s) V) = 1 := by
    dsimp only at h
    omega
  intro a ha
  let u : fixedPoints (zpowers s) V := ⟨1, fixed_iff.mpr (map_one _)⟩
  let v : fixedPoints (zpowers s) V := ⟨a, fixed_iff.mpr ha⟩
  by_contra hn
  have : Nontrivial (fixedPoints (zpowers s) V) := ⟨v,u,fun hv => hn (congrArg Subtype.val hv)⟩
  exact (Finite.one_lt_card_iff_nontrivial.mpr this).ne hcard.symm

theorem not_commute (hc : Nat.card V = 4) (hs : orderOf s = 3) (ht : orderOf t = 2) :
    ¬Commute t s := by
  have h := fixed_four Nat.prime_two hc ht
  let u : fixedPoints (zpowers t) V := ⟨1, fixed_iff.mpr (map_one _)⟩
  have hn : Nonempty (fixedPoints (zpowers t) V) := ⟨u⟩
  have hcard : Nat.card (fixedPoints (zpowers t) V) = 2 := by
    have hp : 0 < Nat.card (fixedPoints (zpowers t) V) := Nat.card_pos
    dsimp only at h
    omega
  obtain ⟨v, hv, hvu⟩ := (Nat.card_eq_two_iff' u).mp hcard
  intro he
  have htv := fixed_iff.mp v.property
  have hc' : t (s v.val) = s v.val := (DFunLike.congr_fun he.eq v.val).trans (by rw [MulAut.mul_apply, htv])
  let w : fixedPoints (zpowers t) V := ⟨s v.val, fixed_iff.mpr hc'⟩
  have hw : w ≠ u := by
    intro hw
    apply hv
    apply Subtype.ext
    apply s.injective
    rw [show u.val = 1 from rfl, map_one]
    exact congrArg Subtype.val hw
  exact hv (Subtype.ext (free hc hs v.val (congrArg Subtype.val (hvu w hw))))

omit [Finite V] in
theorem order_three_normal (ha : Nat.card (MulAut V) = 6) (hs : orderOf s = 3) :
    (zpowers s).Normal := by
  have h := (zpowers s).index_mul_card
  rw [Nat.card_zpowers, hs, ha] at h
  exact normal_of_index_eq_two (by omega)

theorem inverts (hc : Nat.card V = 4) (ha : Nat.card (MulAut V) = 6)
    (hs : orderOf s = 3) (ht : orderOf t = 2) : t * s * t⁻¹ = s⁻¹ := by
  have hm := (order_three_normal ha hs).conj_mem _ (mem_zpowers s) t
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  rw [Finset.mem_range, hs] at hk
  have hn : s ≠ 1 := fun h => by rw [h, orderOf_one] at hs; contradiction
  interval_cases k
  · rw [pow_zero] at he
    exact False.elim (hn ((MulAut.conj t).injective (by rw [map_one]; exact he.symm)))
  · rw [pow_one] at he
    exact False.elim (not_commute hc hs ht (mul_inv_eq_iff_eq_mul.mp he.symm))
  rw [← he, eq_inv_iff_mul_eq_one, ← pow_succ]
  simpa only [hs] using pow_orderOf_eq_one s

theorem involutions {D : Subgroup (MulAut V)} (hs : orderOf s = 3) (ht : orderOf t = 2)
    (hsD : s ∈ D) (htD : t ∈ D) (he : t * s * t⁻¹ = s⁻¹) :
    3 ≤ Nat.card {a : D // orderOf a = 2} := by
  have hinv (a : zpowers s) : t * a.val * t⁻¹ = a.val⁻¹ := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp a.property
    change MulAut.conj t a.val = a.val⁻¹
    rw [← hk, map_zpow, MulAut.conj_apply, he, inv_zpow]
  have hne (a : zpowers s) : t * a.val ≠ 1 := by
    intro h
    have hx : t ∈ zpowers s := (eq_inv_of_mul_eq_one_left h).symm ▸ (zpowers s).inv_mem a.property
    have hd := orderOf_dvd_of_mem_zpowers hx
    rw [ht, hs] at hd
    omega
  have ho (a : zpowers s) : orderOf (t * a.val) = 2 := by
    have h2 : t⁻¹ = t := inv_eq_of_mul_eq_one_right (by
      rw [← sq, ← ht, pow_orderOf_eq_one])
    have h := hinv a
    rw [h2] at h
    exact orderOf_eq_prime (by rw [sq, ← mul_assoc, h, inv_mul_cancel]) (hne a)
  have hl : zpowers s ≤ D := zpowers_le.mpr hsD
  let f : zpowers s → {a : D // orderOf a = 2} :=
    fun a => ⟨⟨t * a.val, D.mul_mem htD (hl a.property)⟩, by rw [Subgroup.orderOf_mk]; exact ho _⟩
  have hi : Function.Injective f := fun a b h =>
    Subtype.ext (mul_left_cancel (congrArg (fun z => z.val.val) h))
  have hh := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_zpowers, hs] at hh

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G}

omit [Fintype G] in
theorem index_three {σ : MulAut B} (hσ : orderOf σ = 3)
    (ha : Nat.card (MulAut B) = 6) (hd : actionSize B = 3) : fixedIndex B σ = 2 := by
  have _ := order_three_normal ha hσ
  have he := B.normalizerMonoidHom.range.index_mul_card
  change B.normalizerMonoidHom.range.index * actionSize B = _ at he
  rw [fixedIndex, normalizer_eq_top (H := zpowers σ), inf_top_eq, relIndex_top_right]
  rw [ha, hd] at he
  omega

theorem three_involutions (ha : Nat.card (MulAut B) = 6)
    (hr : Nat.card B = 4) (hd : actionSize B = 6) :
    3 ≤ elemCount 2 B := by
  have hd' : B.normalizerMonoidHom.range = ⊤ :=
    eq_top_of_card_eq _ (hd.trans ha.symm)
  obtain ⟨a,ha'⟩ := exists_prime_orderOf_dvd_card' (G := MulAut B) 3 (by rw [ha]; decide)
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := MulAut B) 2 (by rw [ha]; decide)
  exact involutions ha' hb (by rw [hd']; exact mem_top _) (by rw [hd']; exact mem_top _)
    (inverts hr ha ha' hb)

theorem three_conj (ha : Nat.card (MulAut B) = 6)
    (hr : Nat.card B = 4) (hd : actionSize B = 6) :
    ∀ C ∈ orbit (ConjAct G) B, 3 ≤ elemCount 2 C := by
  intro C hC
  obtain ⟨e⟩ := conjEquiv hC
  exact three_involutions ((Nat.card_congr (MulAut.congr e).toEquiv).symm.trans ha)
    ((Nat.card_congr e.toEquiv).symm.trans hr) ((actionSize_conj hC).trans hd)

theorem full_inversion (ha : Nat.card (MulAut B) = 6) (hr : Nat.card B = 4)
    (hd : actionSize B = 6) :
    ∃ x y : normalizer (B : Set G), orderOf (B.normalizerMonoidHom y) = 3 ∧
      B.normalizerMonoidHom x * B.normalizerMonoidHom y * (B.normalizerMonoidHom x)⁻¹ =
        (B.normalizerMonoidHom y)⁻¹ := by
  have hd' : B.normalizerMonoidHom.range = ⊤ :=
    eq_top_of_card_eq _ (hd.trans ha.symm)
  have surj := MonoidHom.range_eq_top.mp hd'
  obtain ⟨a,ha'⟩ := exists_prime_orderOf_dvd_card' (G := MulAut B) 3 (by rw [ha]; decide)
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := MulAut B) 2 (by rw [ha]; decide)
  obtain ⟨x, rfl⟩ := surj b
  obtain ⟨y, rfl⟩ := surj a
  exact ⟨x, y, ha', inverts hr ha ha' hb⟩

end Gauss.Klein
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical Pointwise

variable {G : Type*} [Group G] [Fintype G] {B C : Subgroup G}

/-- Distinct derived subgroup sizes separate two fixed-point-free contributions. -/
theorem fixed_orbit_disjoint {s : MulAut B} {t : MulAut C}
    (h : Nat.card B ≠ Nat.card C)
    (hs : ∀ b : B, s b = b → b = 1) (ht : ∀ c : C, t c = c → c = 1) :
    Disjoint (fixedOrbit B s) (fixedOrbit C t) := by
  rw [Finset.disjoint_left]
  intro K hk hk'
  obtain ⟨e⟩ := conjEquiv (fixed_derived hs hk)
  obtain ⟨f⟩ := conjEquiv (fixed_derived ht hk')
  exact h ((Nat.card_congr e.toEquiv).trans (Nat.card_congr f.toEquiv).symm)

theorem fixed_orbit_support {s : MulAut B} (hb : B ≠ ⊥)
    (hs : ∀ b : B, s b = b → b = 1) :
    ∀ K ∈ fixedOrbit B s, ⁅K,⁅K,K⁆⁆ ≠ ⊥ := by
  intro K hk
  obtain ⟨heq,hne⟩ := fixed_noncentral hb hs hk
  rwa [heq]

namespace Klein

theorem small (hf : f G < 7/2) (he : ∀ a : B, a ^ 2 = 1) (hr : Nat.card B = 4)
    (inv : actionSize B = 6 → ∃ (C : Subgroup G) (t : MulAut C),
      Nat.card C = 3 ∧ t ∈ C.normalizerMonoidHom.range ∧ t ≠ 1) :
    actionSize B = 1 ∨ actionSize B = 2 := by
  have hr' : Nat.card B = 2 ^ 2 := hr
  have hab := IsPGroup.isMulCommutative_of_card_eq_prime_sq hr'
  have ha : Nat.card (MulAut B) = 6 := elemAutPlane Nat.prime_two hab he hr'
  have hd := action_dvd B
  rw [ha] at hd
  have hd' : actionSize B = 1 ∨ actionSize B = 2 ∨ actionSize B = 3 ∨ actionSize B = 6 := by
    have hu := Nat.le_of_dvd (show 0 < 6 by decide) hd
    revert hd
    interval_cases actionSize B <;> decide
  rcases hd' with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  have hd3 : 3 ∣ actionSize B := by
    rcases h with h | h
    · rw [h]
    rw [h]; decide
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := B.normalizerMonoidHom.range) 3 hd3
  have hos : orderOf s.val = 3 := (Subgroup.orderOf_coe s).trans hs
  have hfree := free hr hos
  have hbn : B ≠ ⊥ := by
    intro h
    rw [h, card_bot] at hr
    contradiction
  have hc := fixed_cost hab hbn s.property hfree
  have hsupp := fixed_orbit_support hbn hfree
  exfalso
  rcases h with h3 | h6
  · have hbudget := plane_extra Nat.prime_two hab he hr' 0
      (fun _ _ => Nat.zero_le _) _ hsupp hc
    rw [ccost_action, ha, hr, h3, index_three hos ha h3] at hbudget
    norm_num at hbudget
    linarith
  obtain ⟨C,t,hC,ht,htne⟩ := inv h6
  have hp : (Nat.card C).Prime := hC.symm ▸ Nat.prime_three
  have hcn : C ≠ ⊥ := by
    intro h
    rw [h, card_bot] at hC
    contradiction
  have htfree := prime_fixed hp htne
  have htc := prime_cost hp ht htne
  have htupp := fixed_orbit_support hcn htfree
  have hdj := fixed_orbit_disjoint (by rw [hr,hC]; decide) hfree htfree
  have cost : ((fixedIndex B s.val : ℝ) + 1) * Nat.card G ≤
      ∑ K ∈ fixedOrbit B s.val ∪ fixedOrbit C t, mass K := by
    rw [add_mul, Finset.sum_union hdj]
    exact add_le_add hc htc
  have hsupp' : ∀ K ∈ fixedOrbit B s.val ∪ fixedOrbit C t, ⁅K,⁅K,K⁆⁆ ≠ ⊥ :=
    fun K hK => (Finset.mem_union.mp hK).elim (hsupp K) (htupp K)
  have hbudget := plane_extra Nat.prime_two hab he hr' 3
    (three_conj ha hr h6) _ hsupp' cost
  have hpos : (1 : ℝ) ≤ fixedIndex B s.val := by
    exact_mod_cast (show 1 ≤ fixedIndex B s.val from fixed_index_pos _ _)
  rw [ccost_action, ha, hr, h6] at hbudget
  norm_num at hbudget
  linarith

end Klein
end Gauss
end

section
namespace Gauss.Inv

open Subgroup MulAction

variable {G H : Type*} [Group G] [Group H]

theorem odd_cycle {X : Type*} [Finite X] (h : Odd (Nat.card X)) (f : Equiv.Perm X) :
    ∃ n : ℕ, ∃ x : X, (f ^ (2 * n + 1)) x = x := by
  obtain ⟨k,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos f).ne'
  have hm : 0 < m := by obtain ⟨j,rfl⟩ := ho; omega
  have hp : IsPGroup 2 (zpowers (f ^ m)) := by
    apply IsPGroup.of_card (n := k)
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hm.ne' (dvd_of_mul_left_eq _ he.symm),
      he, Nat.mul_div_cancel _ hm]
  obtain ⟨x,hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card X h.not_two_dvd_nat
  obtain ⟨n, rfl⟩ := ho
  exact ⟨n,x, mem_fixedPoints.mp hx ⟨_, mem_zpowers _⟩⟩

theorem odd_fiber (h : Odd (Nat.card G)) (π : G →* H) (x : G) :
    Odd (Nat.card {a : G // π a = π x}) := by
  let e : π.ker ≃ {a : G // π a = π x} :=
    { toFun := fun a => ⟨a.val * x, by rw [map_mul, MonoidHom.mem_ker.mp a.property, one_mul]⟩
      invFun := fun a => ⟨a.val * x⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, a.property, mul_inv_cancel]⟩
      left_inv := fun a => Subtype.ext (mul_inv_cancel_right a.val x)
      right_inv := fun a => Subtype.ext (inv_mul_cancel_right a.val x) }
  rw [← Nat.card_congr e]
  exact Odd.of_dvd_nat h π.ker.card_subgroup_dvd_card

/-- An odd cycle of inversion composed with the induced action supplies an inverted element. -/
theorem inverted [Finite G] (h : Odd (Nat.card G)) (π : G →* H) (x : G) (hx : π x ≠ 1)
    (σ : MulAut G) (hσ : ∀ a, π (σ a) = (π a)⁻¹) :
    ∃ (n : ℕ) (a : G), a ≠ 1 ∧ (σ ^ n) a = a⁻¹ := by
  let X := {a : G // π a = π x}
  let F : X → X := fun a => ⟨(σ a.val)⁻¹, by
    rw [map_inv, hσ, inv_inv, a.property]⟩
  have hi : Function.Injective F := by
    intro a b h
    have e : (σ a.val)⁻¹ = (σ b.val)⁻¹ := congrArg Subtype.val h
    exact Subtype.ext (σ.injective (inv_injective e))
  let E : Equiv.Perm X := Equiv.ofBijective F ⟨hi, Finite.surjective_of_injective hi⟩
  have eE (b : X) : (E b).val = (σ b.val)⁻¹ := rfl
  obtain ⟨n,a,he⟩ := odd_cycle (odd_fiber h π x) E
  have hev (k : ℕ) : ((E ^ (2 * k)) a).val = (σ ^ (2 * k)) a.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show 2 * k + 2 = (2 * k + 1) + 1 from rfl,
        pow_succ', pow_succ', pow_succ', pow_succ']
      change (E (E ((E ^ (2 * k)) a))).val = σ (σ ((σ ^ (2 * k)) a.val))
      rw [eE, eE, map_inv, inv_inv, ih]
  refine ⟨2 * n + 1, a.val, ?_, ?_⟩
  · intro ha
    exact hx (a.property.symm.trans (by rw [ha, map_one]))
  · rw [pow_succ'] at he ⊢
    have he' : (E ((E ^ (2 * n)) a)).val = a.val := congrArg Subtype.val he
    rw [eE, hev] at he'
    exact inv_eq_iff_eq_inv.mp he'

theorem intertwine {G H : Type*} [Group G] [Group H]
    (π : G →* H) (σ : MulAut G) (τ : MulAut H)
    (h : ∀ a, π (σ a) = τ (π a)) (n : ℕ) (a : G) :
    π ((σ ^ n) a) = (τ ^ n) (π a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change π (σ ((σ ^ n) a)) = τ ((τ ^ n) (π a))
    rw [h, ih]

end Gauss.Inv
end

section
namespace Gauss.Inv

open Subgroup MulAction
open scoped Pointwise

variable {G H : Type*} [Group G] [Group H] {p : ℕ}

theorem inv_powers {x y : G} (h : x * y * x⁻¹ = y⁻¹)
    {a : G} (ha : a ∈ zpowers y) : x * a * x⁻¹ = a⁻¹ := by
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp ha
  rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, h, inv_zpow]

theorem inv_normalizes {x y : G} (h : x * y * x⁻¹ = y⁻¹) :
    x ∈ normalizer (zpowers y : Set G) := by
  rw [mem_normalizer_iff]
  intro a
  constructor
  · intro ha
    rw [inv_powers h ha]
    exact (zpowers y).inv_mem ha
  · intro ha
    have hi : (x * a * x⁻¹)⁻¹ = a := by
      apply (MulAut.conj x).injective
      rw [map_inv, MulAut.conj_apply, inv_powers h ha, inv_inv, MulAut.conj_apply]
    rw [← hi]
    exact (zpowers y).inv_mem ha

theorem local_inv [Finite G] (hp : p.Prime) (ho : Odd p) (π : G →* H) {x y : G}
    (hy : orderOf (π y) = p) (he : π x * π y * (π x)⁻¹ = (π y)⁻¹) :
    ∃ g b : G, orderOf b = p ∧ g * b * g⁻¹ = b⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  let L := (zpowers (π y)).comap π
  let φ := π.comp L.subtype
  have hx : x ∈ normalizer (L : Set G) := by
    rw [mem_normalizer_iff]
    intro a
    change π a ∈ zpowers (π y) ↔ π (x * a * x⁻¹) ∈ zpowers (π y)
    rw [map_mul, map_mul, map_inv]
    exact mem_normalizer_iff.mp (inv_normalizes he) _
  let c : MulAut L := L.normalizerMonoidHom ⟨x,hx⟩
  let P : Sylow p L := Classical.arbitrary _
  let T : Subgroup L := P
  have hnt : ¬ T ≤ φ.ker := by
    intro ht
    apply P.not_dvd_index
    have hr : φ.range = zpowers (π y) := by
      rw [MonoidHom.range_comp, L.range_subtype, Subgroup.map_comap_eq]
      exact inf_eq_right.mpr (zpowers_le.mpr ⟨y,rfl⟩)
    apply dvd_trans _ (Subgroup.index_dvd_of_le ht)
    rw [index_ker, hr, Nat.card_zpowers, hy]
  obtain ⟨w,hw,hw'⟩ := Set.not_subset.mp (show ¬(T : Set L) ⊆ φ.ker from hnt)
  obtain ⟨a, ha⟩ := exists_smul_eq L (c • P) P
  let d := MulAut.conj a * c
  have hd : T.map d.toMonoidHom = T := by
    rw [Sylow.smul_def, ← mul_smul, Sylow.ext_iff, Sylow.pointwise_smul_def] at ha
    exact ha
  let σ := (d.subgroupMap T).trans (MulEquiv.subgroupCongr hd)
  have hφ : ∀ b : T, (φ.comp T.subtype) (σ b) = ((φ.comp T.subtype) b)⁻¹ := by
    intro b
    change φ (a * c b.val * a⁻¹) = (φ b.val)⁻¹
    have heq : φ (c b.val) = (φ b.val)⁻¹ := by
      change π (x * (b.val : G) * x⁻¹) = (π (b.val : G))⁻¹
      rw [map_mul, map_mul, map_inv]
      exact inv_powers he b.val.property
    have hc : Commute (φ a) (φ b.val) := by
      obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (show φ a ∈ zpowers (π y) from a.property)
      obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (show φ b.val ∈ zpowers (π y) from b.val.property)
      rw [← hi, ← hj]
      exact (Commute.refl _).zpow_zpow _ _
    rw [map_mul, map_mul, map_inv, heq, hc.inv_right.eq, mul_inv_cancel_right]
  have hpT : IsPGroup p T := P.isPGroup'
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hpT
  have hodd : Odd (Nat.card T) := hk.symm ▸ ho.pow
  obtain ⟨m,t,ht,hm⟩ := inverted hodd (φ.comp T.subtype) ⟨w,hw⟩ hw' σ hφ
  let ψ := L.subtype.comp T.subtype
  let z := (a : G) * x
  have hg : ∀ b, ψ (σ b) = MulAut.conj z (ψ b) := by
    intro b
    change (a : G) * (x * ψ b * x⁻¹) * (a : G)⁻¹ = (a.val * x) * ψ b * (a.val * x)⁻¹
    group
  have hinv : z ^ m * ψ t * (z ^ m)⁻¹ = (ψ t)⁻¹ := by
    have h := intertwine ψ σ (MulAut.conj z) hg m t
    rw [hm, map_inv, ← map_pow, MulAut.conj_apply] at h
    exact h.symm
  have hpdiv : p ∣ orderOf (ψ t) := by
    change p ∣ orderOf ((t.val : L) : G)
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]
    obtain ⟨j,hj⟩ := IsPGroup.iff_orderOf.mp hpT t
    cases j with
    | zero => exact (ht (orderOf_eq_one_iff.mp (by simpa using hj))).elim
    | succ j => rw [hj, pow_succ]; exact dvd_mul_left _ _
  exact ⟨z ^ m, ψ t ^ (orderOf (ψ t) / p),
    orderOf_pow_orderOf_div (orderOf_pos _).ne' hpdiv,
    inv_powers hinv ((zpowers _).pow_mem (mem_zpowers _) _)⟩

end Gauss.Inv
end

section
namespace Gauss

open Subgroup
open scoped Classical

/-- An inverted element of odd prime order in the image of a subgroup
supplies an inverted subgroup of the same order in the ambient group. -/
theorem inversion_lift {G H : Type*} [Group G] [Fintype G] [Group H] {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (J : Subgroup G) (π : J →* H) {x y : J}
    (hy : orderOf (π y) = p) (he : π x * π y * (π x)⁻¹ = (π y)⁻¹) :
    ∃ (B : Subgroup G) (s : MulAut B), Nat.card B = p ∧
      s ∈ B.normalizerMonoidHom.range ∧ s ≠ 1 ∧ ∀ b : B, s b = b⁻¹ := by
  obtain ⟨g,b,hb,hi⟩ := Inv.local_inv hp ho π hy he
  let B := zpowers (b : G)
  have hc : Nat.card B = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hb]
  have he' : (g : G) * (b : G) * (g : G)⁻¹ = (b : G)⁻¹ :=
    congrArg Subtype.val hi
  let x' : normalizer (B : Set G) := ⟨g, Inv.inv_normalizes he'⟩
  let s := B.normalizerMonoidHom x'
  have hs : ∀ a : B, s a = a⁻¹ := fun a => Subtype.ext (Inv.inv_powers he' a.property)
  refine ⟨B,s,hc,⟨x',rfl⟩, ?_,hs⟩
  intro h
  have hbb := hs ⟨b,mem_zpowers _⟩
  rw [h] at hbb
  have heq : (b : G) = (b : G)⁻¹ := congrArg (fun a : B => (a : G)) hbb
  have hb2 : (b : G) ^ 2 = 1 := by rw [sq, ← mul_inv_cancel (b : G)]; exact congrArg _ heq
  have hd : p ∣ 2 := by
    rw [← hb, ← Subgroup.orderOf_coe b]
    exact orderOf_dvd_of_pow_eq_one hb2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact hp.ne_one h
  · exact ho.not_two_dvd_nat h.symm.dvd

end Gauss
end

section
namespace Gauss

open scoped Classical
open Subgroup OMA.S_gauss_group_values_below_seven_halves

/-- Below 7/2 no element of order three can act on a Klein four subgroup.
The full symmetric action is excluded using an inverted subgroup of order three. -/
theorem klein_action {G : Type*} [Group G] [Fintype G] {B : Subgroup G}
    (hs : f G < 7 / 2) (he : ∀ a : B, a ^ 2 = 1) (hr : Nat.card B = 4) :
    actionSize B = 1 ∨ actionSize B = 2 := by
  apply Klein.small hs he hr
  intro hd
  have hab := IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card B = 2 ^ 2 from hr)
  have ha : Nat.card (MulAut B) = 6 := elemAutPlane Nat.prime_two hab he hr
  obtain ⟨x,y,hy,hxy⟩ := Klein.full_inversion ha hr hd
  obtain ⟨C,t,hc,ht,hn,_⟩ := inversion_lift Nat.prime_three (by decide)
    (normalizer (B : Set G)) B.normalizerMonoidHom hy hxy
  exact ⟨C,t,hc,ht,hn⟩

end Gauss
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {A E : Subgroup G} {x : G}

/-- Adjoining an element of order two modulo a normalized subgroup doubles its size. -/
theorem card_double (hn : x ∈ normalizer (A : Set G)) (hx : x ∉ A) (hs : x ^ 2 ∈ A) :
    Nat.card (A ⊔ zpowers x : Subgroup G) = 2 * Nat.card A := by
  let y : normalizer (A : Set G) := ⟨x, hn⟩
  have ho : orderOf (nproj A y) = 2 := by
    apply orderOf_eq_prime
    · rw [← map_pow, ← MonoidHom.mem_ker, ker_nproj]
      exact hs
    rw [Ne, ← MonoidHom.mem_ker, ker_nproj]
    exact hx
  have h := card_extension A (nproj A y)
  rw [extension_nproj, ho] at h
  exact h

omit [Fintype G] in
theorem exp_double (hc : x ∈ centralizer (A : Set G))
    (ha : ∀ a : A, a ^ 2 = 1) (hs : x ^ 2 = 1) :
    ∀ b : (A ⊔ zpowers x : Subgroup G), b ^ 2 = 1 := by
  let K := A ⊔ zpowers x
  have hA : A ≤ K := le_sup_left
  have hn : K ≤ normalizer (A : Set G) :=
    sup_le A.le_normalizer (zpowers_le.mpr (centralizer_le_normalizer _ hc))
  have hnorm := normal_subgroupOf_of_le_normalizer hn
  let X : K := ⟨x, mem_sup_right (mem_zpowers _)⟩
  have hgen : A.subgroupOf K ⊔ zpowers X = ⊤ := (Z.gen_coe_iff hA X).mpr rfl
  intro b
  have hb : b ∈ A.subgroupOf K ⊔ zpowers X := hgen.symm ▸ mem_top _
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup_of_normal_left.mp hb
  have hu' : (u : G) ∈ A := mem_subgroupOf.mp hu
  have hux : Commute u X := Subtype.ext (mem_centralizer_iff.mp hc _ hu')
  have huv : Commute u v := by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hv
    exact hux.zpow_right _
  have hu2 : u ^ 2 = 1 := Subtype.ext (congrArg (fun z : A => (z : G)) (ha ⟨u,hu'⟩))
  have hv2 : v ^ 2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers hv).trans
      (orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext hs : X ^ 2 = 1)))
  rw [huv.mul_pow, hu2, hv2, one_mul]

theorem other_four {a : G} (ha : a ∈ E) (ha1 : a ≠ 1) (ha2 : a ^ 2 = 1)
    (hx : x ∉ E) (hx2 : x ^ 2 = 1) (hc : Commute a x) :
    ∃ F : Subgroup G, x ∈ F ∧ F ≠ E ∧ Nat.card F = 4 ∧ ∀ z : F, z ^ 2 = 1 := by
  have hx' : x ∉ zpowers a := fun h => hx ((zpowers_le.mpr ha) h)
  have hxc : x ∈ centralizer (zpowers a : Set G) := by
    rw [mem_centralizer_iff]
    intro b hb
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hb
    exact hc.zpow_left n
  have hxm : x ∈ zpowers a ⊔ zpowers x := mem_sup_right (mem_zpowers _)
  refine ⟨_, hxm, fun h => hx (h ▸ hxm), ?_, exp_double hxc ?_ hx2⟩
  · rw [card_double (centralizer_le_normalizer _ hxc) hx' (by rw [hx2]; exact one_mem _),
      Nat.card_zpowers, orderOf_eq_prime ha2 ha1]
  intro z
  exact Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem_zpowers z.property).trans
    (orderOf_dvd_iff_pow_eq_one.mpr ha2)))

theorem action (hp : IsPGroup 2 G) [E.Normal] (he : ∀ a : E, a ^ 2 = 1)
    (hr : Nat.card E = 4) : Trans.Action 2 E := by
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (show Nat.card E = 2 ^ 2 from hr)
  have ha : Nat.card (MulAut E) = 6 := elemAutPlane Nat.prime_two hcomm he hr
  refine ⟨Nat.prime_two, hr, he, ?_⟩
  intro g
  let α : MulAut E := MulAut.conjNormal g
  have hc : (orderOf α).Coprime 3 := Nat.Coprime.of_dvd_left
    (orderOf_map_dvd (MulAut.conjNormal (H := E)) g)
    (hp.orderOf_coprime (by decide) g)
  apply orderOf_dvd_iff_pow_eq_one.mp
  have hd := orderOf_dvd_natCard α
  rw [ha] at hd
  exact hc.dvd_of_dvd_mul_right hd

theorem index_power (hp : IsPGroup 2 G) (A : Subgroup G) : ∃ k : ℕ, A.index = 2 ^ k := by
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hd := A.index_dvd_card
  rw [hn] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k, hk⟩

theorem index_cases (hp : IsPGroup 2 G) (hi : A.index ≠ 1) :
    A.index = 2 ∨ 4 ∣ A.index := by
  obtain ⟨k, hk⟩ := index_power hp A
  match k with
  | 0 => exact False.elim (hi hk)
  | 1 => exact .inl hk
  | k+2 =>
    right
    rw [hk, pow_add]
    exact dvd_mul_left _ _

omit [Fintype G] in
theorem choose_good {m : ℕ} (hm : 4 ∣ m) : 2 ∣ m.choose 2 := by
  have h : 4 ∣ 2 * m.choose 2 := by
    rw [mul_comm, show m.choose 2 * 2 = m * (m - 1) from
      (Nat.choose_succ_right_eq m 1).trans (by rw [Nat.choose_one_right])]
    exact dvd_mul_of_dvd_left hm _
  exact (Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide)).mp h

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E : Subgroup G}

theorem gen_at_two (hi : E.index = 2) : ∃ x, E ⊔ zpowers x = ⊤ := by
  have hn := normal_of_index_eq_two hi
  have ht : E ≠ ⊤ := fun h => by rw [h, index_top] at hi; contradiction
  obtain ⟨x, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr ht)
  refine ⟨x, Elem.gen_iff.mpr ?_⟩
  apply eq_top_of_card_eq
  rw [Nat.card_zpowers, ← index_eq_card, hi]
  apply orderOf_eq_prime
  · rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', ← hi]
    exact E.pow_index_mem x
  rw [Ne, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact hx.2

variable [E.Normal]

theorem dihedral_other (A : Trans.Action 2 E) (hn : ¬ IsMulCommutative G)
    (hx : ∃ x, E ⊔ zpowers x = ⊤) (hi : E.index = 2) :
    ∃ F : Subgroup G, F ≠ E ∧ Nat.card F = 4 ∧ ∀ b : F, b ^ 2 = 1 := by
  let _ := A.comm
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,hy2⟩ := A.adjust hn hx hi.symm (by decide) 1 (map_one _)
  have hg : E ⊔ zpowers y = ⊤ := Elem.gen_iff.mpr (by rw [hy]; exact Elem.gen_iff.mp hx)
  have hne : y ∉ E := by
    intro h
    rw [sup_eq_left.mpr (zpowers_le.mpr h)] at hg
    rw [hg, index_top] at hi
    contradiction
  obtain ⟨a, _, ha, han⟩ := (A.plane hn hg).fixed_in_range
  have hac : Commute (a : G) y :=
    (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val ha : y * (a : G) * y⁻¹ = a)).symm
  obtain ⟨F, _, hF⟩ := other_four a.property (fun h => han (Subtype.ext h))
    (congrArg Subtype.val (A.exponent a)) hne hy2 hac
  exact ⟨F, hF⟩

theorem dihedral_bound (hp : IsPGroup 2 G) (A : Trans.Action 2 E)
    (hn : ¬ IsMulCommutative G) (hx : ∃ x, E ⊔ zpowers x = ⊤) (hi : E.index = 2) :
    8 * E.index.totient ≤ Nat.card (MulAut G) := by
  obtain ⟨F, hne, hr, he⟩ := dihedral_other A hn hx hi
  have hfi : F.index = 2 := by
    have h := F.index_mul_card.trans E.index_mul_card.symm
    rw [hr, hi, A.size] at h
    omega
  have hfn := normal_of_index_eq_two hfi
  have D := action hp he hr
  have hpair := Elem.many E ({F, E} : Finset (Subgroup G)) (4 * E.index.totient) (by
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · have h := Trans.count Nat.prime_two hn A.size D.size A.exponent D.exponent
        A.torsion D.torsion hx (gen_at_two hfi)
      simpa [hi] using h
    have h := Trans.count Nat.prime_two hn A.size A.size A.exponent A.exponent
      A.torsion A.torsion hx hx
    simpa [hi] using h)
  simpa [hne, hi] using hpair

theorem ext_lower (hp : IsPGroup 2 G) (he : ∀ a : E, a ^ 2 = 1)
    (hr : Nat.card E = 4) (hx : ∃ x, E ⊔ zpowers x = ⊤) (hi : E.index ≠ 1) :
    8 * E.index.totient ≤ Nat.card (MulAut G) := by
  have h2 : 2 ∣ E.index := by
    rcases index_cases hp hi with h|h
    · rw [h]
    exact dvd_trans (by decide : 2 ∣ 4) h
  by_cases hn : IsMulCommutative G
  · have h := elementaryCap (isMulCommutative_iff.mp hn) Nat.prime_two E he hx {E}
      (by intro B hB; rw [Finset.mem_singleton.mp hB]; exact ⟨⟨MulEquiv.refl _⟩, hx⟩)
    rwa [if_pos ⟨rfl,hr,h2⟩, Finset.card_singleton, one_mul] at h
  have A := action hp he hr
  rcases index_cases hp hi with h | h
  · exact dihedral_bound hp A hn hx h
  have ht := Trans.count Nat.prime_two hn A.size A.size he he A.torsion A.torsion hx hx
  rw [if_pos (choose_good h)] at ht
  exact ht.trans (Finite.card_subtype_le _)

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E K : Subgroup G}

theorem ext_card (hK : K ∈ extensions E) :
    Nat.card (E.subgroupOf K) = Nat.card E :=
  Nat.card_congr (subgroupOfEquivOfLe (base_le_of_extension hK)).toEquiv

theorem ext_power (he : ∀ a : E, a ^ 2 = 1) (hK : K ∈ extensions E) :
    ∀ b : E.subgroupOf K, b ^ 2 = 1 := by
  let e := subgroupOfEquivOfLe (base_le_of_extension hK)
  intro b
  apply e.injective
  rw [map_pow, he, map_one]

theorem ext_noncyc (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (hK : K ∈ extensions E) : ¬ IsCyclic K := by
  intro hc
  have hi : IsCyclic (E.subgroupOf K) := inferInstance
  exact elemNotCyclic (by rw [ext_card hK, hr]; decide) (ext_power he hK) (by decide) hi

theorem ext_mem (E : Subgroup G) (x : NQuot E) : extension E x ∈ extensions E :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem ext_order (E : Subgroup G) (x : NQuot E) :
    (E.subgroupOf (extension E x)).index = orderOf x := by
  rw [idx_of_ext (ext_mem E x), card_extension, Nat.mul_div_cancel _ Nat.card_pos]

theorem mass_at_one (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4) :
    mass (extension E 1) / (Nat.totient (orderOf (1 : NQuot E)) : ℝ) = 6 := by
  have hE : extension E 1 = E := by
    have h := extension_nproj E 1
    rwa [map_one, coe_one, zpowers_one_eq_bot, sup_bot_eq] at h
  have hab := IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card E = 2 ^ 2 from hr)
  have hA : Nat.card (MulAut E) = 6 := elemAutPlane Nat.prime_two hab he hr
  rw [mass, if_neg (ext_noncyc he hr (ext_mem E 1)), hE, hA]
  norm_num

theorem mass_at_ne_one (hp : IsPGroup 2 G)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    {x : NQuot E} (hx : x ≠ 1) :
    8 ≤ mass (extension E x) / (Nat.totient (orderOf x) : ℝ) := by
  have hn := extension_normal E x
  have hm := ext_mem E x
  have hi : (E.subgroupOf (extension E x)).index ≠ 1 := by
    rw [ext_order, Ne, orderOf_eq_one_iff]; exact hx
  have ht : 0 < (orderOf x).totient := Nat.totient_pos.mpr (orderOf_pos x)
  have h := ext_lower (hp.to_subgroup _) (ext_power he hm)
    ((ext_card hm).trans hr) (quotient_gen hm) hi
  rw [ext_order] at h
  rw [mass, if_neg (ext_noncyc he hr hm), le_div_iff₀ (by positivity)]
  exact_mod_cast h

variable [E.Normal]

theorem target_sum (hr : Nat.card E = 4) :
    (2 : ℝ) * Nat.card G - 2 =
      ∑ x : NQuot E, if x = 1 then (6:ℝ) else 8 := by
  have hcard := card_normalizer E
  rw [normalizer_eq_top, card_top, hr] at hcard
  have he (x : NQuot E) :
      (if x = 1 then (6:ℝ) else 8) = 8 - (if x = 1 then 2 else 0) := by
    split <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcard]
  simp
  ring

theorem mass_lower (hp : IsPGroup 2 G)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4) :
    (2 : ℝ) * Nat.card G - 2 ≤ ∑ K ∈ extensions E, mass K := by
  rw [sum_extensions, target_sum hr]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · rename_i hx; rw [hx, mass_at_one he hr]
  exact mass_at_ne_one hp he hr (by assumption)

end Gauss.Two
end

section
namespace Gauss.Plane
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] {B P : Subgroup G}

/-- A nontrivial action on an invariant subgroup induces the corresponding
normalizer action on its image in the original group. -/
theorem lineAction {s : MulAut B} (hs : s ∈ B.normalizerMonoidHom.range)
    (L : Subgroup B) (hmap : L.map s.toMonoidHom = L) (hne : ∃ x ∈ L, s x ≠ x) :
    ∃ (P : Subgroup G) (u : MulAut P), Nat.card P = Nat.card L ∧
      u ∈ P.normalizerMonoidHom.range ∧ u ≠ 1 := by
  obtain ⟨a,rfl⟩ := hs
  let P := L.map B.subtype
  have hn : a.val ∈ normalizer (P : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq]
    unfold P
    rw [Subgroup.map_map]
    change L.map (B.subtype.comp (B.normalizerMonoidHom a).toMonoidHom) = _
    rw [← Subgroup.map_map, hmap]
  let y : normalizer (P : Set G) := ⟨a,hn⟩
  refine ⟨P, P.normalizerMonoidHom y, card_map_of_injective B.subtype_injective, ⟨y,rfl⟩, ?_⟩
  obtain ⟨x,hx,hne⟩ := hne
  intro h
  let z : P := ⟨x.val, x, hx, rfl⟩
  exact hne (Subtype.ext (congrArg (fun w : P => w.val) (DFunLike.congr_fun h z)))

variable [Fintype G]

theorem supportBound (h : f G < 7 / 2) (T : Finset (Subgroup G)) :
    ∑ K ∈ T, mass K < 5 / 2 * (Nat.card G : ℝ) := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (f := mass) (fun K _ _ => mass_nonneg K)
  rw [sum_mass] at hle
  have hpos : 0 < Nat.card G := Nat.card_pos
  exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_right (by linarith) (by positivity))

theorem indexBound {s : MulAut B} (hc : IsMulCommutative B) (hn : B ≠ ⊥)
    (hs : s ∈ B.normalizerMonoidHom.range) (hf : ∀ x : B, s x = x → x = 1)
    (h : f G < 7/2) : fixedIndex B s ≤ 2 := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hi := lt_of_le_of_lt (fixed_cost hc hn hs hf) (supportBound h _)
  have hle := lt_of_mul_lt_mul_right hi (by positivity : (0 : ℝ) ≤ Nat.card G)
  by_contra! hgt
  have : (3 : ℝ) ≤ fixedIndex B s := by exact_mod_cast hgt
  linarith

theorem disjointCard {s : MulAut B} {u : MulAut P}
    (hs : ∀ x : B, s x = x → x = 1) (hu : ∀ x : P, u x = x → x = 1)
    (hne : Nat.card B ≠ Nat.card P) :
    Disjoint (fixedOrbit B s) (fixedOrbit P u) := by
  apply Finset.disjoint_left.mpr
  intro K hK hK'
  obtain ⟨e⟩ := conjEquiv (fixed_derived hs hK)
  obtain ⟨d⟩ := conjEquiv (fixed_derived hu hK')
  exact hne (Nat.card_congr (e.trans d.symm).toEquiv)

theorem disjointOrder {s t : MulAut B} (hc : IsMulCommutative B)
    (hs : ∀ x : B, s x = x → x = 1) (ht : ∀ x : B, t x = x → x = 1)
    (hne : orderOf s ≠ orderOf t) :
    Disjoint (fixedOrbit B s) (fixedOrbit B t) := by
  apply Finset.disjoint_left.mpr
  intro K hK hK'
  exact hne (Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((fixed_order hc hs hK).trans (fixed_order hc ht hK').symm))

theorem costAtLeastOne {s : MulAut B} (hc : IsMulCommutative B) (hn : B ≠ ⊥)
    (hs : s ∈ B.normalizerMonoidHom.range) (hf : ∀ x : B, s x = x → x = 1) :
    (Nat.card G : ℝ) ≤ ∑ K ∈ fixedOrbit B s, mass K := by
  refine le_trans ?_ (fixed_cost hc hn hs hf)
  have hi : (1 : ℝ) ≤ fixedIndex B s :=
    by exact_mod_cast (show 1 ≤ fixedIndex B s from fixed_index_pos B s)
  exact le_mul_of_one_le_left (by positivity) hi

theorem noTriple {s t : MulAut B} {u : MulAut P}
    (hc : IsMulCommutative B) (hn : B ≠ ⊥)
    (hs : s ∈ B.normalizerMonoidHom.range) (ht : t ∈ B.normalizerMonoidHom.range)
    (hfs : ∀ x : B, s x = x → x = 1) (hft : ∀ x : B, t x = x → x = 1)
    (hne : orderOf s ≠ orderOf t)
    (hp : (Nat.card P).Prime) (hu : u ∈ P.normalizerMonoidHom.range) (hu1 : u ≠ 1)
    (hnc : Nat.card B ≠ Nat.card P) (h : f G < 7/2) : False := by
  have hfu := prime_fixed hp hu1
  have hd : Disjoint (fixedOrbit B s ∪ fixedOrbit B t) (fixedOrbit P u) :=
    Finset.disjoint_union_left.mpr ⟨disjointCard hfs hfu hnc, disjointCard hft hfu hnc⟩
  have hall := supportBound h ((fixedOrbit B s ∪ fixedOrbit B t) ∪ fixedOrbit P u)
  rw [Finset.sum_union hd, Finset.sum_union (disjointOrder hc hfs hft hne)] at hall
  have hpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos (α := G)
  linarith [costAtLeastOne hc hn hs hfs, costAtLeastOne hc hn ht hft, prime_cost hp hu hu1]

end Gauss.Plane
end

section
namespace Gauss.Eight
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical IsMulCommutative

variable {A : Type*} [Group A] [Fintype A] {p : ℕ}

/-- For a prime-order automorphism the fixed subgroup has cardinality
congruent to that of the original group modulo the prime. -/
theorem fixedMod (hp : p.Prime) (hc : IsMulCommutative A) {s : MulAut A}
    (ho : orderOf s = p) :
    Nat.card A ≡ Nat.card (s.toMonoidHom / MonoidHom.id A).ker [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h : IsPGroup p (zpowers s) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, ho, pow_one])
  have hi : fixedPoints (zpowers s) A =
      (↑(s.toMonoidHom / MonoidHom.id A).ker : Set A) := by
    ext a
    rw [mem_fixedPoints]
    change (∀ u : zpowers s, u.val a = a) ↔ s a / a = 1
    rw [div_eq_one]
    constructor
    · exact fun he => he ⟨s,mem_zpowers s⟩
    · intro he u
      obtain ⟨j,hj⟩ := mem_zpowers_iff.mp u.property
      rw [← hj]
      exact mem_fixedBy_zpow (show a ∈ fixedBy A s from he) j
  have hh := h.card_modEq_card_fixedPoints A
  rw [hi] at hh
  exact hh

theorem fixedSize (hc : IsMulCommutative A) (hr : Nat.card A = 8)
    (hp : p.Prime) (h : p = 3 ∨ p = 7) {s : MulAut A} (ho : orderOf s = p) :
    Nat.card (s.toMonoidHom / MonoidHom.id A).ker = if p = 3 then 2 else 1 := by
  let δ := s.toMonoidHom / MonoidHom.id A
  have hn : Nat.card δ.ker ≠ 8 := by
    intro h8
    have ht := δ.ker.card_eq_iff_eq_top.mp (h8.trans hr.symm)
    have hs : s = 1 := by
      apply MulEquiv.ext
      intro x
      exact div_eq_one.mp (show s x / x = 1 from (show x ∈ δ.ker from ht.symm ▸ mem_top x))
    rw [hs,orderOf_one] at ho
    exact hp.ne_one ho.symm
  have hd : Nat.card δ.ker ∣ 2^3 :=
    dvd_trans δ.ker.card_subgroup_dvd_card (dvd_of_eq hr)
  have hm : 8 ≡ Nat.card δ.ker [MOD p] := hr ▸ fixedMod hp hc ho
  obtain ⟨n,hle,hh⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  change Nat.card δ.ker = _
  rcases h with rfl|rfl <;> interval_cases n <;> rw [hh] at hn hm ⊢ <;> norm_num [Nat.ModEq] at *

theorem fixedFreeSeven (hc : IsMulCommutative A) (hr : Nat.card A = 8)
    {s : MulAut A} (ho : orderOf s = 7) : ∀ x, s x = x → x = 1 := by
  let δ := s.toMonoidHom / MonoidHom.id A
  have h1 : Nat.card δ.ker = 1 := fixedSize hc hr Nat.prime_seven (.inr rfl) ho
  intro x hx
  have hmem : x ∈ δ.ker := div_eq_one.mpr hx
  exact mem_bot.mp (Subgroup.card_eq_one.mp h1 ▸ hmem)

theorem planeOfThree (hc : IsMulCommutative A) (hr : Nat.card A = 8)
    {s : MulAut A} (ho : orderOf s = 3) :
    ∃ L : Subgroup A, Nat.card L = 4 ∧ L.map s.toMonoidHom = L ∧ ∃ x ∈ L, s x ≠ x := by
  let δ := s.toMonoidHom / MonoidHom.id A
  have hk : Nat.card δ.ker = 2 := fixedSize hc hr Nat.prime_three (.inl rfl) ho
  have h := δ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [hr, hk, Nat.card_congr (QuotientGroup.quotientKerEquivRange δ).toEquiv] at h
  have h4 : Nat.card δ.range = 4 := by omega
  refine ⟨δ.range,h4,?_,?_⟩
  · apply Subgroup.eq_of_le_of_card_ge _ (by rw [card_map_of_injective s.injective])
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨s x, (map_div s (s x) x).symm⟩
  · by_contra! htriv
    have hle : δ.range ≤ δ.ker := fun x hx => div_eq_one.mpr (htriv x hx)
    have hh := Subgroup.card_le_of_le hle
    omega

/-- A Sylow seven subgroup in a group of order 168 has normalizer order
divisible by three, since its number of conjugates is one or eight. -/
theorem sevenNorm (hA : Nat.card A = 168) {s : A} (ho : orderOf s = 7) :
    3 ∣ Nat.card (normalizer (zpowers s : Set A)) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hin : (zpowers s).index = 24 := by
    have hh := (zpowers s).index_mul_card
    rw [hA, Nat.card_zpowers, ho] at hh
    omega
  have hP : IsPGroup 7 (zpowers s) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, ho, pow_one])
  let P := hP.toSylow (by rw [hin]; decide)
  have hd : Nat.card (Sylow 7 A) ∣ 24 := P.card_dvd_index.trans (dvd_of_eq hin)
  have hm := card_sylow_modEq_one 7 A
  have hh : Nat.card (Sylow 7 A) = 1 ∨ Nat.card (Sylow 7 A) = 8 := by
    have hl := Nat.le_of_dvd (by decide) hd
    change Nat.card (Sylow 7 A) % 7 = 1 % 7 at hm
    have h' : Nat.card (Sylow 7 A) = 1 ∨ Nat.card (Sylow 7 A) = 8 ∨
        Nat.card (Sylow 7 A) = 15 ∨ Nat.card (Sylow 7 A) = 22 := by omega
    rcases h' with ha | ha | ha | ha
    · exact .inl ha
    · exact .inr ha
    · rw [ha] at hd; contradiction
    · rw [ha] at hd; contradiction
  rw [P.card_eq_index_normalizer] at hh
  have he := (normalizer (zpowers s : Set A)).index_mul_card
  rw [hA] at he
  change (normalizer (zpowers s : Set A)).index = 1 ∨
    (normalizer (zpowers s : Set A)).index = 8 at hh
  rcases hh with h|h <;> rw [h] at he <;> omega

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G}

theorem sevenToThree (hc : IsMulCommutative B) (hr : Nat.card B = 8)
    (he : ∀ a : B, a ^ 2 = 1) (h : f G < 7/2) (hd : 7 ∣ actionSize B) :
    3 ∣ actionSize B := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨d,ho⟩ := exists_prime_orderOf_dvd_card' (G := B.normalizerMonoidHom.range) 7 hd
  have ho' : orderOf d.val = 7 := (Subgroup.orderOf_coe d).trans ho
  have hn : B ≠ ⊥ := by intro hb; rw [hb,Subgroup.card_bot] at hr; omega
  have hi := Plane.indexBound hc hn d.property (fixedFreeSeven hc hr ho') h
  have hp : 0 < fixedIndex B d.val := fixed_index_pos _ _
  have h3 := sevenNorm (elemAutEight hc he hr) ho'
  let N := normalizer (zpowers d.val : Set (MulAut B))
  let D := B.normalizerMonoidHom.range
  have hm : fixedIndex B d.val * Nat.card (D ⊓ N : Subgroup (MulAut B)) = Nat.card N :=
    FF.card_rel (show (D ⊓ N : Subgroup (MulAut B)) ≤ N from inf_le_right)
  have hn3 : ¬ 3 ∣ fixedIndex B d.val := by omega
  have hd3 := (Nat.prime_three.dvd_mul.mp (h3.trans (dvd_of_eq hm.symm))).resolve_left hn3
  exact hd3.trans (Subgroup.card_dvd_of_le (show (D ⊓ N : Subgroup (MulAut B)) ≤ D from inf_le_left))

end Gauss.Eight
end

section
namespace Gauss
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G}

omit [Fintype G] in
/-- A nontrivial order-three restriction to an invariant subgroup still
has order three in the original normalizer action. -/
theorem Eight.restrictThree {s : MulAut B} (hs : s ∈ B.normalizerMonoidHom.range)
    (ho : orderOf s = 3) (L : Subgroup B) (hmap : L.map s.toMonoidHom = L)
    (hne : ∃ x ∈ L, s x ≠ x) :
    3 ∣ actionSize (L.map B.subtype) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a,rfl⟩ := hs
  let P := L.map B.subtype
  have hn : a.val ∈ normalizer (P : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq]
    unfold P
    rw [Subgroup.map_map]
    change L.map (B.subtype.comp (B.normalizerMonoidHom a).toMonoidHom) = _
    rw [← Subgroup.map_map, hmap]
  let y : normalizer (P : Set G) := ⟨a,hn⟩
  have hne' : P.normalizerMonoidHom y ≠ 1 := by
    obtain ⟨x,hx,hne⟩ := hne
    intro h
    let z : P := ⟨x.val, x, hx, rfl⟩
    exact hne (Subtype.ext (congrArg (fun w : P => w.val) (DFunLike.congr_fun h z)))
  have hc : a.val ^ 3 ∈ centralizer (B : Set G) := by
    have h : a ^ 3 ∈ B.normalizerMonoidHom.ker := by
      rw [MonoidHom.mem_ker, map_pow, ← ho, pow_orderOf_eq_one]
    rw [normalizerMonoidHom_ker] at h
    exact h
  have hle : P ≤ B := map_subtype_le _
  have hp : P.normalizerMonoidHom y ^ 3 = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, normalizerMonoidHom_ker]
    exact centralizer_le hle hc
  exact (orderOf_eq_prime hp hne') ▸
    (P.normalizerMonoidHom.range.orderOf_dvd_natCard (x := P.normalizerMonoidHom y) ⟨y,rfl⟩)

/-- The small-value range excludes all elementary abelian subgroups of order eight. -/
theorem noEight (h : f G < 7/2) (he : ∀ a : B, a ^ 2 = 1) (hr : Nat.card B = 8) : False := by
  have hc : IsMulCommutative B := isMulCommutative_iff.mpr fun x y =>
    Commute.of_orderOf_dvd_two (fun z => orderOf_dvd_iff_pow_eq_one.mpr (he z)) x y
  have hd : 3 ∣ actionSize B :=
    (eightRestriction hc he hr h).elim id (Eight.sevenToThree hc hr he h)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨d,ho⟩ := exists_prime_orderOf_dvd_card' (G := B.normalizerMonoidHom.range) 3 hd
  have ho' : orderOf d.val = 3 := (Subgroup.orderOf_coe d).trans ho
  obtain ⟨L,h4,hm,hn⟩ := Eight.planeOfThree hc hr ho'
  have hd3 := Eight.restrictThree d.property ho' L hm hn
  have h4' : Nat.card (L.map B.subtype) = 4 := by
    rw [card_map_of_injective B.subtype_injective, h4]
  have he' : ∀ x : L.map B.subtype, x ^ 2 = 1 := by
    rintro ⟨_,x,_,rfl⟩
    exact Subtype.ext (congrArg (fun a : B => a.val) (he x))
  have := klein_action h he' h4'
  omega

end Gauss
end

section
namespace Gauss.Two
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical Pointwise

variable {G : Type*} [Group G] [Fintype G] {E F : Subgroup G}

theorem low_cost (h : f G < 7/2) (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4) :
    (3 : ℝ) / 4 ≤ ccost E := by
  have hab := IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card E = 2 ^ 2 from hr)
  have ha : Nat.card (MulAut E) = 6 := elemAutPlane Nat.prime_two hab he hr
  rw [ccost_action, ha, hr]
  rcases klein_action h he hr with hd | hd <;> rw [hd] <;> norm_num

variable [E.Normal]

theorem fixed_involution (hr : Nat.card E = 4) {x : G} (hx : x ^ 2 = 1) :
    ∃ a : E, a ≠ 1 ∧ Commute (a : G) x := by
  let α : MulAut E := MulAut.conjNormal x
  have ha : α ^ 2 = 1 := by unfold α; rw [← map_pow, hx, map_one]
  have hP : IsPGroup 2 (zpowers α) :=
    IsPGroup.of_card_dvd_pow (n := 1) (by
      rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one ha)
  obtain ⟨a, hf, hn⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point E
    (by rw [hr]; decide) (show (1 : E) ∈ fixedPoints (zpowers α) E from
      fun g => map_one g.val)
  have hg : x * (a : G) * x⁻¹ = a := congrArg Subtype.val (hf ⟨α, mem_zpowers _⟩)
  exact ⟨a, hn.symm, (mul_inv_eq_iff_eq_mul.mp hg).symm⟩

theorem orbit_vanish (h : f G < 7/2)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (hne : F ≠ E) (hf : ∀ a : F, a ^ 2 = 1) (hfr : Nat.card F = 4) :
    ∀ K ∈ extensions E, ∑ C ∈ (orbit (ConjAct G) F).toFinset, row cweight C K = 0 := by
  intro K hK
  refine Finset.sum_eq_zero fun C hc => ?_
  by_cases hCK : K ∈ extensions C
  · by_cases hcomm : IsMulCommutative K
    · exfalso
      have ho := Set.mem_toFinset.mp hc
      obtain ⟨e⟩ := conjEquiv (B := F) (C := C) ho
      have hnot : ¬ C ≤ E := by
        intro hle
        have heq : C = E := eq_of_le_of_card_ge hle (by
          rw [hr, ← Nat.card_congr e.toEquiv, hfr])
        obtain ⟨g, hg⟩ := mem_orbit_iff.mp ho
        obtain ⟨t, rfl⟩ := ConjAct.toConjAct.surjective g
        have hst := (conj_stab E t).mpr (by rw [normalizer_eq_top]; exact mem_top _)
        exact hne ((MulAction.injective (ConjAct.toConjAct t))
          ((hg.trans heq).trans (mem_stabilizer_iff.mp hst).symm))
      obtain ⟨z,hz,hzE⟩ := Set.not_subset.mp (show ¬ (C : Set G) ⊆ E from hnot)
      have hz2 : z ^ 2 = 1 := by
        obtain ⟨b,hb⟩ := e.surjective ⟨z,hz⟩
        have hpow : (⟨z,hz⟩ : C) ^ 2 = 1 := by rw [← hb, ← map_pow, hf, map_one]
        exact congrArg Subtype.val hpow
      have hzc : z ∈ centralizer (E : Set G) :=
        centralizer_le (base_le_of_extension hK)
          ((le_centralizer_iff_isMulCommutative.mpr hcomm) (base_le_of_extension hCK hz))
      apply noEight h (exp_double hzc he hz2)
      rw [card_double (centralizer_le_normalizer _ hzc) hzE (by rw [hz2]; exact one_mem _), hr]
    simp [row, cweight, hcomm]
  simp [row, hCK]

/-- A normal Klein four in a small 2-group contains all involutions. -/
theorem unique (hp : IsPGroup 2 G) (h : f G < 7/2)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (x : G) (hx : x ^ 2 = 1) : x ∈ E := by
  by_contra hxE
  obtain ⟨a, hn, hc⟩ := fixed_involution hr hx
  obtain ⟨F, _, hne, hfr, hf⟩ := other_four a.property (fun he => hn (Subtype.ext he))
    (congrArg Subtype.val (he a)) hxE hx hc
  have h8 : 8 ≤ Nat.card G := by
    have hd := (E ⊔ zpowers x : Subgroup G).card_subgroup_dvd_card
    rw [card_double (by rw [normalizer_eq_top]; exact mem_top _) hxE
        (by rw [hx]; exact one_mem _), hr] at hd
    exact Nat.le_of_dvd Nat.card_pos hd
  have hmass : (7 : ℝ) / 4 * Nat.card G ≤ ∑ K ∈ extensions E, mass K := by
    refine le_trans ?_ (mass_lower hp he hr)
    have h8' : (8:ℝ) ≤ Nat.card G := by exact_mod_cast h8
    linarith
  have hnF : ¬ IsCyclic F := elemNotCyclic (by rw [hfr]; decide) hf (by decide)
  have haF := IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card F = 2 ^ 2 from hfr)
  have hbound := add_charges (universalCap Nat.prime_two hf hnF) (extensions E)
    (orbit_vanish h he hr hne hf hfr)
    (orbit_lower_total F cweight (c := ccost F) (by
      intro C ho
      obtain ⟨e⟩ := conjEquiv ho
      rw [cweight_sum (commOfEquiv e haF), ccost_conj ho])) hmass
  linarith [low_cost h hf hfr]

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] {E K : Subgroup G}

theorem induced_generator [E.Normal] [IsCyclic (G ⧸ E)] (K : Subgroup G) :
    ∃ x : K, E.subgroupOf K ⊔ zpowers x = ⊤ := by
  let π := (QuotientGroup.mk' E).domRestrict K
  obtain ⟨y,hy⟩ := π.range.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp (show y ∈ π.range from hy ▸ mem_zpowers y)
  rw [← MonoidHom.map_zpowers] at hy
  have h := congrArg (Subgroup.comap π) hy
  rw [comap_map_eq, sup_comm, MonoidHom.comap_range_self] at h
  have hker : π.ker = E.subgroupOf K := by
    unfold π
    rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']
  exact ⟨x, hker ▸ h⟩

variable [Fintype G]

theorem small_intersection (hr : Nat.card E = 4) (hn : ¬ E ≤ K) :
    Nat.card (E.subgroupOf K) ∣ 2 := by
  have hcard : Nat.card (E.subgroupOf K) = Nat.card (E ⊓ K : Subgroup G) := by
    rw [← card_map_of_injective K.subtype_injective, subgroupOf_map_subtype]
  rw [hcard]
  have hd := card_dvd_of_le (show E ⊓ K ≤ E from inf_le_left)
  have hlt : Nat.card (E ⊓ K : Subgroup G) < Nat.card E := by
    by_contra! hge
    exact hn (inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left hge))
  rw [hr] at hd hlt
  revert hd
  interval_cases Nat.card (E ⊓ K : Subgroup G) <;> decide

theorem cyclic_if_small (hp : IsPGroup 2 G) (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E)
    (hE : Nat.card E ∣ 2) (hx : ∃ x, E ⊔ zpowers x = ⊤) : IsCyclic G := by
  obtain ⟨x,hx⟩ := hx
  by_cases hn : x = 1
  · rw [hn, zpowers_one_eq_bot, sup_bot_eq] at hx
    rw [hx, card_top] at hE
    exact isCyclic_of_card_dvd_prime hE
  have hd : 2 ∣ Nat.card (zpowers x) := by
    rcases (hp.to_subgroup (zpowers x)).card_eq_or_dvd with h | h
    · exact False.elim (hn (orderOf_eq_one_iff.mp ((Nat.card_zpowers x).symm.trans h)))
    exact h
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := zpowers x) 2 hd
  have ha' : orderOf a.val = 2 := (Subgroup.orderOf_coe a).trans ha
  have hl : zpowers a.val ≤ E :=
    zpowers_le.mpr (hclean _ (orderOf_dvd_iff_pow_eq_one.mp ha'.dvd))
  have he : zpowers a.val = E := by
    apply eq_of_le_of_card_ge hl
    rw [Nat.card_zpowers, ha']
    exact Nat.le_of_dvd (by decide) hE
  have hle : E ≤ zpowers x := he ▸ zpowers_le.mpr a.property
  rw [sup_eq_right.mpr hle] at hx
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,hx⟩

theorem cyclic_or_extension [E.Normal] [IsCyclic (G ⧸ E)]
    (hp : IsPGroup 2 G) (hr : Nat.card E = 4)
    (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E) (K : Subgroup G) :
    IsCyclic K ∨ K ∈ extensions E := by
  have hx := induced_generator (E := E) K
  by_cases h : E ≤ K
  · obtain ⟨x,hx⟩ := hx
    exact Or.inr ((mem_extensions_iff E K).mpr ⟨x, by rw [normalizer_eq_top]; exact mem_top _,
      ((Z.gen_coe_iff h x).mp hx).symm⟩)
  exact Or.inl (cyclic_if_small (hp.to_subgroup K)
    (fun g hg => hclean g (congrArg Subtype.val hg)) (small_intersection hr h) hx)

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E : Subgroup G}

theorem characteristic_of_clean (he : ∀ a : E, a ^ 2 = 1)
    (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E) : E.Characteristic := by
  rw [characteristic_iff_map_eq]
  intro e
  apply eq_of_le_of_card_ge
  · rintro _ ⟨x, hx, rfl⟩
    apply hclean
    rw [← map_pow, show x ^ 2 = 1 from congrArg Subtype.val (he ⟨x,hx⟩), map_one]
  rw [card_map_of_injective e.injective]

variable [E.Normal] {x : G}

theorem power_ne_one (hm : 2 ∣ E.index)
    (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E) (hx : E ⊔ zpowers x = ⊤) :
    x ^ E.index ≠ 1 := by
  have ho : orderOf (QuotientGroup.mk' E x) = E.index := by
    rw [← Nat.card_zpowers, Elem.gen_iff.mp hx, card_top, index_eq_card]
  obtain ⟨n, hn⟩ := hm
  intro he
  have hxn := hclean (x ^ n) (by rw [← pow_mul, mul_comm, ← hn, he])
  have hq : QuotientGroup.mk' E x ^ n = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hxn
  have hn0 : 0 < n := by
    have hz : E.index ≠ 0 := index_ne_zero_of_finite
    omega
  have hl := orderOf_le_of_pow_eq_one hn0 hq
  rw [ho, hn] at hl
  omega

theorem generator_card (hx : E ⊔ zpowers x = ⊤) :
    (Finset.univ.filter (fun y : G => E ⊔ zpowers y = ⊤)).card =
      Nat.totient E.index * Nat.card E := by
  have : IsCyclic (G ⧸ E) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_,Elem.gen_iff.mp hx⟩
  have h := card_preimage (QuotientGroup.mk' E) (QuotientGroup.mk'_surjective E)
    (fun y => zpowers y = ⊤)
  have hq : Nat.card {y : G ⧸ E // zpowers y = ⊤} = E.index.totient := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, cardGenerators,
      if_pos (inferInstance : IsCyclic (⊤ : Subgroup (G ⧸ E))), IsCyclic.card_mulAut,
      card_top, index_eq_card]
  rw [hq, QuotientGroup.ker_mk'] at h
  refine Eq.trans ?_ h
  apply congrArg Finset.card
  ext y
  rw [Finset.mem_filter, Finset.mem_filter, Elem.gen_iff]

theorem aut_fiber [E.Characteristic] (hr : Nat.card E = 4)
    (he : ∀ a : E, a ^ 2 = 1) (hm : 2 ∣ E.index)
    (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E)
    (hx : E ⊔ zpowers x = ⊤) {y : G} (hy : E ⊔ zpowers y = ⊤) :
    (Finset.univ.filter fun u : MulAut G => u x = y).card ≤ 2 := by
  let c : E := ⟨x ^ E.index, E.pow_index_mem x⟩
  let c' : E := ⟨y ^ E.index, E.pow_index_mem y⟩
  have hc : c ≠ 1 := fun h => power_ne_one hm hclean hx (congrArg Subtype.val h)
  have hc' : c' ≠ 1 := fun h => power_ne_one hm hclean hy (congrArg Subtype.val h)
  have hi : (zpowers c).index = 2 := by
    have h := (zpowers c).index_mul_card
    rw [Nat.card_zpowers, orderOf_eq_prime (he c) hc, hr] at h
    omega
  obtain ⟨d, hd⟩ := gen_at_two hi
  have hdn : d ∉ zpowers c := by
    intro h
    rw [sup_eq_left.mpr (zpowers_le.mpr h)] at hd
    rw [hd, index_top] at hi
    contradiction
  have hd1 : d ≠ 1 := fun h => hdn (h.symm ▸ one_mem _)
  have hdc : d ≠ c := fun h => hdn (h.symm ▸ mem_zpowers c)
  let S := (Finset.univ.erase (1 : E)).erase c'
  have hs : S.card = 2 := by
    have ht : c' ∈ Finset.univ.erase (1 : E) := by simpa
    unfold S
    rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hr]
  let r := fun u : MulAut G => Z.restrict E u
  have huc (u : MulAut G) (hu : u x = y) : r u c = c' := by
    apply Subtype.ext
    change u (x ^ E.index) = y ^ E.index
    rw [map_pow, hu]
  apply le_trans _ hs.le
  apply Finset.card_le_card_of_injOn (fun u => r u d)
  · intro u hu
    have hmeet := (Finset.mem_filter.mp hu).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · rw [← huc u hmeet]
      exact (r u).injective.ne hdc
    exact fun h => hd1 ((r u).injective (h.trans (map_one _).symm))
  · intro u hu v hv heq
    have ux := (Finset.mem_filter.mp hu).2
    have vx := (Finset.mem_filter.mp hv).2
    have huv : r u = r v := by
      apply cyclic_extension_ext hd heq
      intro b
      obtain ⟨k,hk⟩ := mem_zpowers_iff.mp b.property
      rw [← hk, map_zpow, map_zpow, huc u ux, huc v vx]
    apply cyclic_extension_ext hx (ux.trans vx.symm)
    intro b
    exact congrArg Subtype.val (DFunLike.congr_fun huv b)

theorem ext_upper (hp : IsPGroup 2 G) (he : ∀ a : E, a ^ 2 = 1)
    (hr : Nat.card E = 4) (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E)
    (hgen : ∃ x, E ⊔ zpowers x = ⊤) (hi : E.index ≠ 1) :
    Nat.card (MulAut G) ≤ 8 * E.index.totient := by
  have hch := characteristic_of_clean he hclean
  have h2 : 2 ∣ E.index := by
    rcases index_cases hp hi with h|h
    · rw [h]
    exact dvd_trans (by decide : 2 ∣ 4) h
  obtain ⟨x,hx⟩ := hgen
  let T := Finset.univ.filter fun y : G => E ⊔ zpowers y = ⊤
  have hmaps : (↑(Finset.univ : Finset (MulAut G)) : Set (MulAut G)).MapsTo
      (fun u => u x) T := fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Z.gen_of_auto hx u⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ _y ∈ T, (2 : ℕ) := Finset.sum_le_sum fun y hy =>
      aut_fiber hr he h2 hclean hx (Finset.mem_filter.mp hy).2
    _ = _ := by
      unfold T
      rw [Finset.sum_const, smul_eq_mul, generator_card hx, hr]
      ring

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E : Subgroup G}

theorem mass_at_ne_one_eq (hp : IsPGroup 2 G)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E) {x : NQuot E} (hx : x ≠ 1) :
    mass (extension E x) / (Nat.totient (orderOf x) : ℝ) = 8 := by
  apply le_antisymm _ (mass_at_ne_one hp he hr hx)
  have hn := extension_normal E x
  have hm := ext_mem E x
  have hi : (E.subgroupOf (extension E x)).index ≠ 1 := by
    rw [ext_order, Ne, orderOf_eq_one_iff]; exact hx
  have ht : 0 < (orderOf x).totient := Nat.totient_pos.mpr (orderOf_pos x)
  have h := ext_upper (hp.to_subgroup _) (ext_power he hm)
    ((ext_card hm).trans hr) (fun g hg => hclean g (congrArg Subtype.val hg)) (quotient_gen hm) hi
  rw [ext_order] at h
  rw [mass, if_neg (ext_noncyc he hr hm), div_le_iff₀ (by positivity)]
  exact_mod_cast h

variable [E.Normal]

theorem exact_mass [IsCyclic (G ⧸ E)] (hp : IsPGroup 2 G) (h : f G < 7/2)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4) :
    (f G - 1) * Nat.card G = (2 : ℝ) * Nat.card G - 2 := by
  have hclean := unique hp h he hr
  have hs : ∑ K ∈ extensions E, mass K = ∑ K : Subgroup G, mass K := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro K _ hK
    have hcy := (cyclic_or_extension hp hr hclean K).resolve_right hK
    rw [mass, if_pos hcy]
  rw [← sum_mass, ← hs, sum_extensions, target_sum hr]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 1
  · rw [if_pos hx, hx, mass_at_one he hr]
  rw [if_neg hx, mass_at_ne_one_eq hp he hr hclean hx]

/-- The cyclic quotient includes both the abelian and the modular cases. -/
theorem cyclic_value [IsCyclic (G ⧸ E)]
    (hp : IsPGroup 2 G) (h : f G < 7/2)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4) :
    ∃ k : ℕ, 1 ≤ k ∧ f G = 3 - 1 / 2 ^ k := by
  obtain ⟨k, hk⟩ := index_power hp E
  have hm := exact_mass hp h he hr
  have hg : Nat.card G = 2 ^ (k+1) * 2 := by
    rw [← E.index_mul_card, hk, hr, pow_succ]
    ring
  have hg' : (Nat.card G : ℝ) = 2 ^ (k+1) * 2 := by exact_mod_cast hg
  rw [hg'] at hm
  refine ⟨k+1, by omega, ?_⟩
  field_simp
  linarith

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

noncomputable section
variable {G : Type*} [Group G] {L E : Subgroup G}

/-- Multiply the nontrivial coset of an index-two subgroup by a central
involution in the subgroup. -/
def shear (hi : L.index = 2) (z : G) (hz : z ∈ L)
    (hc : z ∈ center G) (ho : z ^ 2 = 1) : MulAut G where
  toFun x := if x ∈ L then x else x * z
  invFun x := if x ∈ L then x else x * z
  left_inv x := by
    by_cases hx : x ∈ L
    · simp [hx]
    have h := mt (mul_mem_cancel_right hz).mp hx
    simp [hx, h, mul_assoc, ← sq, ho]
  right_inv x := by
    by_cases hx : x ∈ L
    · simp [hx]
    have h := mt (mul_mem_cancel_right hz).mp hx
    simp [hx, h, mul_assoc, ← sq, ho]
  map_mul' x y := by
    have h := mem_center_iff.mp hc y
    have hzz : z * z = 1 := by rw [← sq, ho]
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;>
      simp [mul_mem_iff_of_index_two hi, hx, hy, mul_assoc, ← h]
    rw [h, ← mul_assoc, hzz, one_mul]

theorem shear_apply (hi : L.index = 2) (z : G) (hz : z ∈ L)
    (hc : z ∈ center G) (ho : z ^ 2 = 1) (x : G) :
    shear hi z hz hc ho x = if x ∈ L then x else x * z := rfl

variable [Fintype G] [E.Normal]

/-- If every involution is in E, every element with square in E
centralizes E. Otherwise a transvection would have an involutory lift. -/
theorem centralizes (hp : IsPGroup 2 G) (he : ∀ a : E, a ^ 2 = 1)
    (hr : Nat.card E = 4) (hclean : ∀ x : G, x ^ 2 = 1 → x ∈ E)
    {g : G} (hg : g ^ 2 ∈ E) : g ∈ centralizer (E : Set G) := by
  let A := action hp he hr
  let _ := A.comm
  let α : MulAut E := MulAut.conjNormal g
  by_cases h : α = 1
  · rw [mem_centralizer_iff]
    intro a ha
    have h' : g * a * g⁻¹ = a :=
      congrArg Subtype.val (DFunLike.congr_fun h (⟨a,ha⟩ : E))
    exact (mul_inv_eq_iff_eq_mul.mp h').symm
  have P : Trans.Plane 2 α :=
    ⟨Nat.prime_two, hr, he, orderOf_eq_prime (A.torsion g) h⟩
  let c : E := ⟨g ^ 2, hg⟩
  have hm : c ∈ (Trans.diff α).range := by
    rw [P.lines.1, Trans.mem_ker_diff]
    exact Trans.fixed_pow g hg
  obtain ⟨b, hb⟩ := hm
  have hbg : ((b : G) * g) ^ 2 = 1 := by
    rw [A.power (dvd_refl 2)]
    change (Trans.diff α b : G) ^ (Nat.choose 2 2) * (c : G) = 1
    rw [hb, Nat.choose_self, pow_one, ← sq]
    exact congrArg Subtype.val (he c)
  have hge := (mul_mem_cancel_left b.property).mp (hclean _ hbg)
  exact (h (A.trivial ⟨g,hge⟩)).elim

/-- Sixteen central shears of a group of order sixteen above a Klein four. -/
theorem sixteen (hp : IsPGroup 2 G) (he : ∀ a : E, a ^ 2 = 1)
    (hr : Nat.card E = 4) (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E)
    (hs : ∀ g : G, g ^ 2 ∈ E) (h16 : Nat.card G = 16) :
    16 ≤ Nat.card (MulAut G) := by
  have hc : E ≤ center G := by
    intro e he'
    exact mem_center_iff.mpr fun g =>
      (mem_centralizer_iff.mp (centralizes hp he hr hclean (hs g)) e he').symm
  have hn : E ≠ ⊤ := fun h => by rw [h, card_top, h16] at hr; contradiction
  obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  let A := E ⊔ zpowers x
  have hA : Nat.card A = 8 := by
    unfold A
    rw [card_double (by rw [normalizer_eq_top]; exact mem_top _) hx (hs x), hr]
  have hAt : A ≠ ⊤ := fun h => by rw [h, card_top, h16] at hA; contradiction
  obtain ⟨y, _, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hAt)
  have hEA : E ≤ A := le_sup_left
  let B := E ⊔ zpowers y
  have hB : Nat.card B = 8 := by
    unfold B
    rw [card_double (by rw [normalizer_eq_top]; exact mem_top _) (fun h => hy (hEA h)) (hs y), hr]
  have hEB : E ≤ B := le_sup_left
  have hi : A.index = 2 := by
    have h := A.index_mul_card
    rw [hA, h16] at h
    omega
  have hj : B.index = 2 := by
    have h := B.index_mul_card
    rw [hB, h16] at h
    omega
  have hxA : x ∈ A := mem_sup_right (mem_zpowers _)
  have hyB : y ∈ B := mem_sup_right (mem_zpowers _)
  have hxB : x ∉ B := by
    intro h
    have hab : A = B := eq_of_le_of_card_ge (sup_le hEB (zpowers_le.mpr h))
      (by rw [hA,hB])
    exact hy (hab.symm ▸ hyB)
  let sA := fun a : E => shear hi a.val (hEA a.property) (hc a.property)
    (congrArg Subtype.val (he a))
  let sB := fun b : E => shear hj b.val (hEB b.property) (hc b.property)
    (congrArg Subtype.val (he b))
  let f := fun t : E × E => sA t.1 * sB t.2
  have inj : Function.Injective f := by
    intro u v heq
    have hx' := DFunLike.congr_fun heq x
    have hy' := DFunLike.congr_fun heq y
    have hh : ∀ b : E, x * b.val ∈ A := fun b => A.mul_mem hxA (hEA b.property)
    simp only [f, sA, sB, MulAut.mul_apply, shear_apply, if_neg hxB, if_pos (hh _)] at hx'
    simp only [f, sA, sB, MulAut.mul_apply, shear_apply, if_pos hyB, if_neg hy] at hy'
    exact Prod.ext (Subtype.ext (mul_left_cancel hy')) (Subtype.ext (mul_left_cancel hx'))
  have h := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod, hr] at h

end
end Gauss.Two
end

section
namespace Gauss.Q8

open QuaternionGroup Subgroup
open scoped commutatorElement

abbrev Q := QuaternionGroup 2
def i : Q := a 1
def j : Q := xa 0
def z : Q := a 2

def turn : Q → Q
  | a n => match n.val with
    | 1 => xa 0
    | 3 => xa 2
    | _ => a n
  | xa n => match n.val with
    | 0 => xa 1
    | 1 => a 1
    | 2 => xa 3
    | _ => a 3

def swap : Q → Q
  | a n => match n.val with
    | 1 => xa 2
    | 3 => xa 0
    | _ => a n
  | xa n => match n.val with
    | 0 => a 3
    | 1 => xa 3
    | 2 => a 1
    | _ => xa 1

set_option maxHeartbeats 800000 in
def R : MulAut Q where
  toFun := turn
  invFun := turn ∘ turn
  left_inv := show ∀ x, turn (turn (turn x)) = x by decide +kernel
  right_inv := show ∀ x, turn (turn (turn x)) = x by decide +kernel
  map_mul' := show ∀ x y, turn (x * y) = turn x * turn y by decide +kernel

set_option maxHeartbeats 800000 in
def T : MulAut Q where
  toFun := swap
  invFun := swap
  left_inv := show ∀ x, swap (swap x) = x by decide +kernel
  right_inv := show ∀ x, swap (swap x) = x by decide +kernel
  map_mul' := show ∀ x y, swap (x * y) = swap x * swap y by decide +kernel

theorem card : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

theorem center_iff (q : Q) : q ∈ center Q ↔ q = 1 ∨ q = z := by
  rw [mem_center_iff]
  revert q
  decide +kernel

theorem z_ne : z ≠ 1 := by decide +kernel
theorem z_pow : z ^ 2 = 1 := by decide +kernel
theorem z_comm : ⁅i,j⁆ = z := by decide +kernel
theorem noncomm : i * j ≠ j * i := by decide +kernel

theorem center_card : Nat.card (center Q) = 2 := by
  let e : Bool → center Q := fun b => if b then ⟨z,(center_iff _).mpr (.inr rfl)⟩ else 1
  have hi : Function.Injective e := by
    intro b c h
    cases b <;> cases c <;> first | rfl | exact (z_ne (congrArg Subtype.val h)).elim |
      exact (z_ne (congrArg Subtype.val h.symm)).elim
  have hs : Function.Surjective e := by
    rintro ⟨q,hq⟩
    rcases (center_iff q).mp hq with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)]
  simp

theorem auto_ext {u v : MulAut Q} (hi : u i = v i) (hj : u j = v j) : u = v := by
  have ha (n : ZMod (2 * 2)) : u (a n) = v (a n) := by
    have hn : i ^ n.val = a n := by
      rw [i, a_one_pow, ZMod.natCast_zmod_val]
    rw [← hn, map_pow, map_pow, hi]
  apply MulEquiv.ext
  rintro (n | n)
  · exact ha _
  · have hn : j * a n = xa n := by rw [j, xa_mul_a, zero_add]
    rw [← hn, map_mul, map_mul, hj, ha]

theorem R_pow : R ^ 3 = 1 := by
  apply auto_ext <;> rfl
theorem T_pow : T ^ 2 = 1 := by
  apply auto_ext <;> rfl

theorem R_ne : R ≠ 1 := by
  intro h
  exact (show R i ≠ i by decide +kernel) (congrArg (fun u : MulAut Q => u i) h)

theorem T_ne : T ≠ 1 := by
  intro h
  exact (show T i ≠ i by decide +kernel) (congrArg (fun u : MulAut Q => u i) h)

theorem aut_upper : Nat.card (MulAut Q) ≤ 24 := by
  let S := (Finset.univ : Finset (Q × Q)).filter fun p => p.1 * p.2 ≠ p.2 * p.1
  have hs : S.card = 24 := by unfold S; decide +kernel
  let f : MulAut Q → S := fun u => ⟨(u i,u j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change u i * u j ≠ u j * u i
    rw [← map_mul, ← map_mul]
    exact fun h => noncomm (u.injective h)⟩⟩
  have hf : Function.Injective f := by
    intro u v h
    have he := congrArg Subtype.val h
    exact auto_ext (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hc := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card (α := S), Fintype.card_coe, hs] at hc

end Gauss.Q8
end

section
namespace Gauss.Q8

open Subgroup

noncomputable section

def inn : Subgroup (MulAut Q) := MulAut.conj.range

instance : inn.Normal := by
  refine ⟨fun x hx u => ?_⟩
  obtain ⟨g,rfl⟩ := hx
  refine ⟨u g, MulEquiv.ext fun q => ?_⟩
  change u g * q * (u g)⁻¹ = u (g * u.symm q * g⁻¹)
  rw [map_mul, map_mul, map_inv, u.apply_symm_apply]

theorem ker_inner : (MulAut.conj : Q →* MulAut Q).ker = center Q := by
  ext q
  rw [MonoidHom.mem_ker, mem_center_iff]
  constructor
  · intro h a
    have he : q * a * q⁻¹ = a := congrArg (fun u : MulAut Q => u a) h
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  · intro h
    apply MulEquiv.ext
    intro a
    exact mul_inv_eq_iff_eq_mul.mpr (h a).symm

theorem card_inn : Nat.card inn = 4 := by
  have h := (MulAut.conj : Q →* MulAut Q).ker.index_mul_card
  rw [index_ker, ker_inner, center_card, card] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h

theorem order_R : orderOf R = 3 := orderOf_eq_prime R_pow R_ne
theorem order_T : orderOf T = 2 := orderOf_eq_prime T_pow T_ne

theorem outer_R : R ∉ inn := by
  rintro ⟨q,h⟩
  exact (show ∀ r : Q, r * i * r⁻¹ ≠ R i by decide +kernel) q
    (congrArg (fun u : MulAut Q => u i) h)

theorem outer_T : T ∉ inn := by
  rintro ⟨q,h⟩
  exact (show ∀ r : Q, r * i * r⁻¹ ≠ T i by decide +kernel) q
    (congrArg (fun u : MulAut Q => u i) h)

def Pure (s : MulAut Q) : Prop := Disjoint inn (zpowers s)

theorem pure_id : Pure 1 := by simp [Pure]

theorem pure_prime {s : MulAut Q} (ho : s ∉ inn) (hp : (orderOf s).Prime) : Pure s := by
  have hc : (Nat.card (zpowers s)).Prime := by rwa [Nat.card_zpowers]
  let : Fact (Nat.card (zpowers s)).Prime := ⟨hc⟩
  rcases (inn.subgroupOf (zpowers s)).eq_bot_or_eq_top_of_prime_card with he | he
  · apply Subgroup.disjoint_def.mpr
    intro x hx hy
    have h : (⟨x,hy⟩ : zpowers s) ∈ inn.subgroupOf (zpowers s) := hx
    rw [he, mem_bot] at h
    exact congrArg Subtype.val h
  · exact (ho (show (⟨s,mem_zpowers s⟩ : zpowers s) ∈ inn.subgroupOf (zpowers s)
      from he.symm ▸ mem_top _)).elim

theorem pure_R : Pure R := pure_prime outer_R (by rw [order_R]; decide)
theorem pure_T : Pure T := pure_prime outer_T (by rw [order_T]; decide)

theorem pure_card {s : MulAut Q} (hs : Pure s) :
    Nat.card (inn ⊔ zpowers s : Subgroup (MulAut Q)) = 4 * orderOf s := by
  let E : inn × zpowers s → ↥(inn ⊔ zpowers s : Subgroup (MulAut Q)) :=
    fun p => ⟨p.1.val * p.2.val, mul_mem_sup p.1.property p.2.property⟩
  have hi : Function.Injective E := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : a.val * b.val = c.val * d.val := congrArg Subtype.val h
    have he' : c.val⁻¹ * a.val = d.val * b.val⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, he, inv_mul_cancel_left]
    have he'' : c.val⁻¹ * a.val = 1 := Subgroup.disjoint_def.mp hs
      (inn.mul_mem (inn.inv_mem c.property) a.property)
      (he'.symm ▸ (zpowers s).mul_mem d.property ((zpowers s).inv_mem b.property))
    have ha : c = a := Subtype.ext (inv_mul_eq_one.mp he'')
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  have hu : Function.Surjective E := by
    rintro ⟨x,hx⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_left.mp hx
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective E ⟨hi,hu⟩), Nat.card_prod, card_inn, Nat.card_zpowers]

theorem aut_card : Nat.card (MulAut Q) = 24 := by
  have h1 := (inn ⊔ zpowers R : Subgroup _).card_subgroup_dvd_card
  have h2 := (inn ⊔ zpowers T : Subgroup _).card_subgroup_dvd_card
  rw [pure_card pure_R, order_R] at h1
  rw [pure_card pure_T, order_T] at h2
  have hp : 0 < Nat.card (MulAut Q) := Nat.card_pos
  have hu := aut_upper
  omega

theorem fixes_center (s : MulAut Q) (a : Q) (ha : a ∈ center Q) : s a = a := by
  have h : s a ∈ center Q := by
    apply mem_center_iff.mpr
    intro b
    obtain ⟨c,rfl⟩ := s.surjective b
    rw [← map_mul, ← map_mul, mem_center_iff.mp ha]
  rcases (center_iff a).mp ha with h1 | hz
  · rw [h1, map_one]
  rcases (center_iff _).mp h with h1 | hz'
  · exact (z_ne (hz.symm.trans (s.injective (h1.trans (map_one s).symm)))).elim
  · exact hz'.trans hz.symm

end

end Gauss.Q8
end

section
namespace Gauss.Q8

open Subgroup

noncomputable section

variable {G : Type*} [Group G]

structure Label (s : MulAut Q) (u : Q →* G) (x : G) : Prop where
  inj : Function.Injective u
  act : ∀ a, u (s a) = x * u a * x⁻¹

structure Gen (s : MulAut Q) (u : Q →* G) (x : G) : Prop extends Label s u x where
  gen : u.range ⊔ zpowers x = ⊤

variable {s : MulAut Q} {u : Q →* G} {x : G}

theorem Label.norm (h : Label s u x) : x ∈ normalizer (u.range : Set G) := by
  apply mem_normalizer_iff.mpr
  intro a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,h.act b⟩
  · rintro ⟨b,hb⟩
    obtain ⟨c,rfl⟩ := s.surjective b
    rw [h.act] at hb
    exact ⟨_,mul_left_cancel (mul_right_cancel hb)⟩

theorem Gen.norm (h : Gen s u x) : u.range.Normal := by
  apply normalizer_eq_top_iff.mp
  apply top_le_iff.mp
  rw [← h.gen]
  exact sup_le u.range.le_normalizer (zpowers_le.mpr h.toLabel.norm)

def Gen.action (h : Gen s u x) : G →* MulAut Q :=
  have := h.norm
  (MulAut.congr (MonoidHom.ofInjective h.inj).symm).toMonoidHom.comp
    (MulAut.conjNormal (H := u.range))

theorem Gen.spec (h : Gen s u x) (g : G) (a : Q) :
    u (h.action g a) = g * u a * g⁻¹ := by
  have := h.norm
  let e := MonoidHom.ofInjective h.inj
  have he := e.apply_symm_apply (MulAut.conjNormal (H := u.range) g (e a))
  exact congrArg Subtype.val he

theorem Gen.act_x (h : Gen s u x) : h.action x = s :=
  MulEquiv.ext fun a => h.inj ((h.spec x a).trans (h.act a).symm)

theorem Gen.act_u (h : Gen s u x) (a : Q) : h.action (u a) = MulAut.conj a := by
  apply MulEquiv.ext
  intro b
  apply h.inj
  rw [h.spec, MulAut.conj_apply, map_mul, map_mul, map_inv]

theorem Gen.act_range (h : Gen s u x) : h.action.range = inn ⊔ zpowers s := by
  have he : u.range.map h.action = inn := by
    rw [← MonoidHom.range_comp, show h.action.comp u = MulAut.conj from
      MonoidHom.ext h.act_u]
    rfl
  rw [MonoidHom.range_eq_map, ← h.gen, Subgroup.map_sup, he, MonoidHom.map_zpowers, h.act_x]

theorem Gen.act_kernel (h : Gen s u x) (hs : Pure s) : h.action.ker = center G := by
  apply le_antisymm
  · have := h.norm
    intro g hg
    obtain ⟨a,⟨b,rfl⟩,y,hy,rfl⟩ := mem_sup_of_normal_left.mp
      (show g ∈ u.range ⊔ zpowers x from h.gen.symm ▸ mem_top g)
    have he : MulAut.conj b * h.action y = 1 := by
      rw [MonoidHom.mem_ker, map_mul, h.act_u] at hg
      exact hg
    have hm : MulAut.conj b ∈ zpowers s := by
      have hy' := Subgroup.mem_map_of_mem h.action hy
      rw [MonoidHom.map_zpowers, h.act_x] at hy'
      rw [eq_inv_of_mul_eq_one_left he]
      exact Subgroup.inv_mem _ hy'
    have hi : MulAut.conj b = 1 := Subgroup.disjoint_def.mp hs ⟨_,rfl⟩ hm
    have hc : b ∈ center Q := ker_inner ▸ MonoidHom.mem_ker.mpr hi
    rw [← centralizer_univ, ← Subgroup.coe_top, ← h.gen]
    rw [← zpowers_le, le_centralizer_iff]
    refine sup_le ?_ (zpowers_le.mpr ?_)
    · intro a ha
      rw [mem_centralizer_iff]
      intro z hz
      obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp hz
      obtain ⟨q,rfl⟩ := ha
      have hcom : Commute (u b * y) (u q) := by
        have he' := h.spec (u b * y) q
        rw [MonoidHom.mem_ker.mp hg, MulAut.one_apply] at he'
        exact mul_inv_eq_iff_eq_mul.mp he'.symm
      exact hcom.zpow_left n
    · rw [mem_centralizer_iff]
      intro z hz
      obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp hz
      have hx : Commute (u b) x := by
        have ht := h.act b
        rw [fixes_center s b hc] at ht
        exact (mul_inv_eq_iff_eq_mul.mp ht.symm).symm
      obtain ⟨m,rfl⟩ := mem_zpowers_iff.mp hy
      exact (hx.mul_left ((Commute.refl x).zpow_left m)).zpow_left n
  · intro g hg
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro b
    apply h.inj
    rw [h.spec, ← mem_center_iff.mp hg (u b), mul_inv_cancel_right]
    rfl

theorem Gen.center_index (h : Gen s u x) (hs : Pure s) :
    (4 * orderOf s) * Nat.card (center G) = Nat.card G := by
  have he := h.action.ker.index_mul_card
  rwa [index_ker, h.act_kernel hs, h.act_range, pure_card hs] at he

theorem Gen.power (h : Gen s u x) (hs : Pure s) :
    ∃ a : center Q, u a = x ^ u.range.index := by
  have := h.norm
  obtain ⟨a,ha⟩ := u.range.pow_index_mem x
  have hi : MulAut.conj a = 1 := by
    apply Subgroup.disjoint_def.mp hs ⟨_,rfl⟩
    rw [← h.act_u, ha, map_pow, h.act_x]
    exact (zpowers s).pow_mem (mem_zpowers _) _
  exact ⟨⟨a, ker_inner ▸ MonoidHom.mem_ker.mpr hi⟩,ha⟩

end

end Gauss.Q8
end

section
namespace Gauss.Q8

open Subgroup
open scoped Classical

noncomputable section

variable {G : Type*} [Group G] {s : MulAut Q} {u v : Q →* G} {x y : G}

theorem range_card (hi : Function.Injective u) : Nat.card u.range = 8 :=
  (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm.trans card

theorem iso_lift [Finite G] (h : Gen s u x) (k : Gen s v y) {a : Q}
    (hu : u a = x ^ u.range.index) (hv : v a = y ^ v.range.index) :
    ∃ e : MulAut G, e x = y ∧ ∀ q, e (u q) = v q := by
  have := h.norm
  let c := (MonoidHom.ofInjective h.inj).symm.trans (MonoidHom.ofInjective k.inj)
  have hc (q : Q) (t : u.range) (ht : t.val = u q) : (c t : G) = v q := by
    have he : t = MonoidHom.ofInjective h.inj q := Subtype.ext ht
    rw [he]
    change v ((MonoidHom.ofInjective h.inj).symm (MonoidHom.ofInjective h.inj q)) = v q
    rw [MulEquiv.symm_apply_apply]
  have hi : u.range.index = v.range.index := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8)
    calc
      _ = Nat.card G := by rw [← range_card h.inj, index_mul_card]
      _ = _ := by rw [← range_card k.inj, index_mul_card]
  have hp : ∀ t : u.range, t.val = x ^ u.range.index → (c t : G) = y ^ v.range.index :=
    fun t ht => (hc a t (ht.trans hu.symm)).trans hv
  have he : ∀ t b : u.range, b.val = x * t.val * x⁻¹ →
      (c b : G) = y * (c t : G) * y⁻¹ := by
    intro t b hb
    obtain ⟨q, hq⟩ := t.property
    rw [hc q t hq.symm, ← k.act]
    exact hc (s q) b (by rw [h.act, hq, hb])
  obtain ⟨e,hx,ht⟩ := extend_cyclic_equiv c x y h.gen k.gen hi (fun a ha => (hp a ha).trans (congrArg (y ^ ·) hi.symm)) he
  exact ⟨e,hx,fun q => (ht (MonoidHom.ofInjective h.inj q)).trans (hc q _ rfl)⟩

abbrev Pair (G : Type*) [Group G] := (Q →* G) × G

variable [Fintype G]

scoped instance homFintype (G : Type*) [Group G] [Fintype G] : Fintype (Q →* G) :=
  Fintype.ofInjective (fun f : Q →* G => (f : Q → G))
    (fun _ _ h => MonoidHom.ext (congrFun h))

def pres (G : Type*) [Group G] [Fintype G] (s : MulAut Q) : Finset (Pair G) :=
  Finset.univ.filter fun p => Gen s p.1 p.2

def sign (p : Pair G) : center Q :=
  if h : ∃ a : center Q, p.1 a = p.2 ^ p.1.range.index then h.choose else 1

omit [Fintype G] in
theorem sign_spec (hs : Pure s) (p : Pair G) (h : Gen s p.1 p.2) :
    p.1 (sign p) = p.2 ^ p.1.range.index := by
  rw [sign, dif_pos (h.power hs)]
  exact (h.power hs).choose_spec

theorem pres_bound (hs : Pure s) :
    (pres G s).card ≤ 2 * Nat.card (MulAut G) := by
  have hi (z : center Q) :
      ((pres G s).filter fun p => sign p = z).card ≤ Nat.card (MulAut G) := by
    let U := (pres G s).filter fun p => sign p = z
    by_cases hn : U.Nonempty
    · obtain ⟨p,hp⟩ := hn
      have ht (q : Pair G) (hq : q ∈ U) :
          Gen s q.1 q.2 ∧ q.1 z = q.2 ^ q.1.range.index := by
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hq
        have hg := (Finset.mem_filter.mp hm).2
        exact ⟨hg,by rw [← he]; exact sign_spec hs q hg⟩
      obtain ⟨hg,he⟩ := ht p hp
      have he' (q : U) : ∃ e : MulAut G, e p.2 = q.val.2 ∧ ∀ a, e (p.1 a) = q.val.1 a :=
        iso_lift hg (ht _ q.property).1 he (ht _ q.property).2
      choose e hy hx using he'
      have hin : Function.Injective e := by
        intro a b hab
        apply Subtype.ext
        apply Prod.ext
        · apply MonoidHom.ext
          intro q
          rw [← hx, ← hx, hab]
        · rw [← hy, ← hy, hab]
      have h := Nat.card_le_card_of_injective _ hin
      rwa [Nat.card_eq_fintype_card (α := U), Fintype.card_coe] at h
    · change U.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
      exact Nat.zero_le _
  have h := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (center Q))) => hi z)
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, center_card, smul_eq_mul] at h
  simpa only [Finset.mem_univ, Finset.filter_true] using h

end

end Gauss.Q8
end

section
namespace Gauss.Q8

open Subgroup MulAction
open scoped Classical Pointwise IsMulCommutative

noncomputable section

variable {G : Type*} [Group G] {s : MulAut Q} {B K : Subgroup G}

def host (p : Pair G) : Subgroup G := p.1.range ⊔ zpowers p.2

def push (K : Subgroup G) (q : Pair K) : Pair G := (K.subtype.comp q.1, q.2.val)

theorem host_push {q : Pair K} (h : Gen s q.1 q.2) : host (push K q) = K := by
  have he := congrArg (Subgroup.map K.subtype) h.gen
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, K.range_subtype] at he
  rw [push, host]
  change (K.subtype.comp q.1).range ⊔ _ = K
  rw [MonoidHom.range_comp]
  exact he

theorem Gen.noncomm {u : Q →* G} {x : G} (h : Gen s u x) : ¬ IsMulCommutative G := by
  intro hc
  apply Gauss.Q8.noncomm
  apply h.inj
  rw [map_mul, map_mul]
  exact (show u i * u j = u j * u i from mul_comm _ _)

theorem Gen.even_derived {u : Q →* G} {x : G} (h : Gen s u x) :
    2 ∣ Nat.card (_root_.commutator G) := by
  have hm : u z ∈ _root_.commutator G := by
    rw [← z_comm, map_commutatorElement]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have ho : orderOf (u z) = 2 := orderOf_eq_prime
    (by rw [← map_pow, z_pow, map_one]) (fun he => z_ne (h.inj (he.trans (map_one u).symm)))
  have hd := orderOf_dvd_natCard (⟨u z,hm⟩ : _root_.commutator G)
  rwa [Subgroup.orderOf_mk, ho] at hd

variable [Fintype G]

def events (B : Subgroup G) (s : MulAut Q) : Finset (Pair G) :=
  Finset.univ.filter fun p => p.1.range ∈ orbit (ConjAct G) B ∧ Label s p.1 p.2

def family (B : Subgroup G) (s : MulAut Q) : Finset (Subgroup G) :=
  (events B s).image host

theorem localize {p : Pair G} (h : Label s p.1 p.2) (he : host p = K) :
    ∃ q ∈ pres K s, push K q = p := by
  have h1 : p.1.range ≤ K := he ▸ le_sup_left
  have h2 : p.2 ∈ K := he ▸ mem_sup_right (mem_zpowers _)
  let u := p.1.codRestrict K fun a => h1 ⟨a,rfl⟩
  let x : K := ⟨_, h2⟩
  refine ⟨(u,x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  change Gen s u x
  refine ⟨⟨fun a b hab => h.inj (congrArg Subtype.val hab), fun a => Subtype.ext (h.act a)⟩, ?_⟩
  apply map_injective K.subtype_injective
  rw [Subgroup.map_sup, ← MonoidHom.range_comp, MonoidHom.map_zpowers,
    ← MonoidHom.range_eq_map, K.range_subtype]
  exact he

theorem family_gen (hK : K ∈ family B s) : ∃ q : Pair K, Gen s q.1 q.2 := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hK
  obtain ⟨q,hq,_⟩ := localize (Finset.mem_filter.mp hp).2.2 he
  exact ⟨q,(Finset.mem_filter.mp hq).2⟩

theorem family_noncomm (hK : K ∈ family B s) : ¬ IsMulCommutative K := by
  obtain ⟨q,hq⟩ := family_gen hK
  exact hq.noncomm

theorem family_even (hK : K ∈ family B s) : 2 ∣ Nat.card (⁅K,K⁆ : Subgroup G) := by
  obtain ⟨q,hq⟩ := family_gen hK
  rw [← map_subtype_commutator, card_map_of_injective K.subtype_injective]
  exact hq.even_derived

theorem family_disjoint {t : MulAut Q} (B : Subgroup G) (hs : Pure s) (ht : Pure t)
    (hne : orderOf s ≠ orderOf t) : Disjoint (family B s) (family B t) := by
  apply Finset.disjoint_left.mpr
  intro K h1 h2
  obtain ⟨p,hp⟩ := family_gen h1
  obtain ⟨q,hq⟩ := family_gen h2
  exact hne (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    (Nat.eq_of_mul_eq_mul_right Nat.card_pos
      ((hp.center_index hs).trans (hq.center_index ht).symm)))

theorem event_cap (hs : Pure s) (hK : K ∈ family B s) :
    (((events B s).filter fun p => host p = K).card : ℝ) ≤ 2 * mass K := by
  have hc : ¬IsCyclic K := fun hc => family_noncomm hK IsCyclic.isMulCommutative
  rw [mass, if_neg hc]
  have h : (events B s).filter (fun p => host p = K) ⊆ (pres K s).image (push K) := by
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr (localize (Finset.mem_filter.mp hp).2.2 he)
  have he := (Finset.card_le_card h).trans (Finset.card_image_le.trans (pres_bound hs))
  exact_mod_cast he

theorem family_bound (B : Subgroup G) (hs : Pure s) :
    ((events B s).card : ℝ) ≤ 2 * ∑ K ∈ family B s, mass K := by
  have he : (↑(events B s) : Set (Pair G)).MapsTo host (family B s) :=
    fun _ hp => Finset.mem_image_of_mem _ hp
  rw [Finset.card_eq_sum_card_fiberwise he, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun K hK => event_cap hs hK)

end

end Gauss.Q8
end

section
namespace Gauss.Q8

open Subgroup MulAction
open scoped Classical Pointwise

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {s : MulAut Q} {B C : Subgroup G}

def valid (C : Subgroup G) (s : MulAut Q) : Finset (Q ≃* C) :=
  Finset.univ.filter fun e => MulAut.congr e s ∈ C.normalizerMonoidHom.range

theorem valid_iff (e : Q ≃* C) :
    e ∈ valid C s ↔ ∃ x : normalizer (C : Set G),
      ∀ a, (e (s a) : G) = x.val * (e a : G) * x.val⁻¹ := by
  rw [valid, Finset.mem_filter, and_iff_right (Finset.mem_univ _), MonoidHom.mem_range]
  apply exists_congr
  intro x
  constructor
  · intro h a
    change (e (s a) : G) = (C.normalizerMonoidHom x (e a) : G)
    rw [h]
    change (e (s a) : G) = (e (s (e.symm (e a))) : G)
    rw [e.symm_apply_apply]
  · intro h
    apply MulEquiv.ext
    intro a
    obtain ⟨q,rfl⟩ := e.surjective a
    apply Subtype.ext
    change x.val * (e q : G) * x.val⁻¹ = (e (s (e.symm (e q))) : G)
    rw [e.symm_apply_apply,h]

theorem central_iff (B : Subgroup G) (g : G) :
    g ∈ centralizer (B : Set G) ↔ ∀ a : B, g * (a : G) * g⁻¹ = (a : G) := by
  simp only [mem_centralizer_iff, mul_inv_eq_iff_eq_mul, Subtype.forall]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

theorem event_fiber_card (hC : C ∈ orbit (ConjAct G) B) (s : MulAut Q) :
    ((events B s).filter fun p => p.1.range = C).card =
      (valid C s).card * Nat.card (centralizer (C : Set G)) := by
  let D := valid C s
  let Z := centralizer (C : Set G)
  let U := (events B s).filter fun p => p.1.range = C
  choose x hx using fun e : D => (valid_iff e.val).mp e.property
  let F : D × Z → Pair G := fun d =>
    (C.subtype.comp d.1.val.toMonoidHom, (x d.1).val * d.2.val)
  have hf (d : D × Z) : F d ∈ U := by
    rcases d with ⟨e,c⟩
    have hr : (F (e,c)).1.range = C := by
      change (C.subtype.comp e.val.toMonoidHom).range = C
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.val.surjective,
        ← MonoidHom.range_eq_map, C.range_subtype]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm ▸ hC,
      ⟨C.subtype_injective.comp e.val.injective, ?_⟩⟩,hr⟩
    intro a
    change (e.val (s a) : G) = ((x e).val * c.val) * (e.val a : G) * ((x e).val * c.val)⁻¹
    rw [mul_inv_rev, mul_assoc _ _ (e.val a : G), ← mul_assoc _ _ ((x e).val)⁻¹,
      mul_assoc _ _ c.val⁻¹, (central_iff C _).mp c.property (e.val a)]
    exact hx e a
  let F' : D × Z → U := fun d => ⟨_,hf d⟩
  have hi : Function.Injective F' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have h : F (a,b) = F (c,d) := congrArg Subtype.val he
    have hac : a = c := by
      apply Subtype.ext
      apply MulEquiv.ext
      intro t
      exact Subtype.ext (congrArg (fun p : Pair G => p.1 t) h)
    subst c
    have he' : (x a).val * b.val = (x a).val * d.val := congrArg Prod.snd h
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he'))
  have hu : Function.Surjective F' := by
    rintro ⟨⟨u,y⟩,hp⟩
    obtain ⟨h1,hr⟩ := Finset.mem_filter.mp hp
    have g : Label s u y := (Finset.mem_filter.mp h1).2.2
    change u.range = C at hr
    let e := (MonoidHom.ofInjective g.inj).trans (MulEquiv.subgroupCongr hr)
    have hy : y ∈ normalizer (C : Set G) := by rw [← hr]; exact g.norm
    let E : D := ⟨e, (valid_iff e).mpr ⟨⟨y,hy⟩,g.act⟩⟩
    have hz : (x E).val⁻¹ * y ∈ Z := by
      apply (central_iff _ _).mpr
      intro a
      obtain ⟨q,rfl⟩ := e.surjective a
      have eq : y * (e q : G) * y⁻¹ = (x E).val * (e q : G) * (x E).val⁻¹ :=
        (g.act q).symm.trans (hx E q)
      rw [mul_inv_rev, inv_inv, mul_assoc _ _ (e q : G), ← mul_assoc _ _ (x E).val,
        mul_assoc _ _ y⁻¹, eq, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
    exact ⟨(E,⟨_,hz⟩), Subtype.ext (Prod.ext rfl (mul_inv_cancel_left (x E).val y))⟩
  have h := Nat.card_congr (Equiv.ofBijective F' ⟨hi,hu⟩)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := D), Fintype.card_coe,
    Nat.card_eq_fintype_card (α := U), Fintype.card_coe] at h
  exact h.symm

end

end Gauss.Q8
end

section
namespace Gauss.Q8

open Subgroup MulAction
open scoped Classical Pointwise

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {s : MulAut Q} {B C : Subgroup G}

omit [Fintype G] in
theorem inner_mem (e : Q ≃* B) :
    inn.map (MulAut.congr e).toMonoidHom ≤ B.normalizerMonoidHom.range := by
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  refine ⟨⟨e a, B.le_normalizer (e a).property⟩,MulEquiv.ext fun b => ?_⟩
  apply Subtype.ext
  change ((e a : B) : G) * b.val * (e a : G)⁻¹ = (e (a * e.symm b * a⁻¹) : G)
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply]
  rfl

omit [Fintype G] in
theorem aut_eq (e : Q ≃* B) : Nat.card (MulAut B) = 24 :=
  (Nat.card_congr (MulAut.congr e).toEquiv).symm.trans aut_card

theorem action_cases (hq : Nonempty (B ≃* Q)) :
    actionSize B = 4 ∨ actionSize B = 8 ∨ actionSize B = 12 ∨ actionSize B = 24 := by
  obtain ⟨e⟩ := hq
  have h := action_dvd B
  rw [aut_eq e.symm] at h
  have hl := Subgroup.card_dvd_of_le (inner_mem e.symm)
  rw [card_map_of_injective (MulAut.congr e.symm).injective, card_inn] at hl
  change 4 ∣ actionSize B at hl
  have hu := Nat.le_of_dvd (by decide : 0 < 24) h
  have hp : 0 < actionSize B := Nat.card_pos
  interval_cases (actionSize B) <;> omega

theorem action_full (hq : Nonempty (B ≃* Q)) (hf : actionSize B = 24) :
    B.normalizerMonoidHom.range = ⊤ := by
  obtain ⟨e⟩ := hq
  apply Subgroup.eq_of_le_of_card_ge le_top
  rw [Subgroup.card_top, aut_eq e.symm]
  exact hf.ge

theorem valid_R (e : Q ≃* B) (h : actionSize B = 12 ∨ actionSize B = 24) :
    e ∈ valid B R := by
  rw [valid, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rcases h with h | h
  · let D := B.normalizerMonoidHom.range
    have hi : D.index = 2 := by
      have he := D.index_mul_card
      rw [aut_eq e] at he
      change Nat.card D = 12 at h
      rw [h] at he
      omega
    have := normal_of_index_eq_two hi
    have hm := D.pow_index_mem (MulAut.congr e R)
    have he : MulAut.congr e R ^ 3 = 1 := by rw [← map_pow, R_pow, map_one]
    rw [hi] at hm
    rw [pow_succ, mul_eq_one_iff_inv_eq] at he
    exact he ▸ D.inv_mem hm
  · rw [action_full ⟨e.symm⟩ h]
    exact mem_top _

theorem valid_all (hq : Nonempty (B ≃* Q)) (h : ∀ e : Q ≃* B, e ∈ valid B s) :
    (valid B s).card = 24 := by
  obtain ⟨e⟩ := hq
  let f : MulAut Q ≃ (Q ≃* B) :=
    { toFun := fun u => u.trans e.symm
      invFun := fun u => u.trans e
      left_inv := fun u => MulEquiv.ext fun x => e.apply_symm_apply _
      right_inv := fun u => MulEquiv.ext fun x => e.symm_apply_apply _ }
  rw [Finset.eq_univ_of_forall h, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr f, aut_card]

theorem valid_one (hq : Nonempty (B ≃* Q)) : (valid B 1).card = 24 :=
  valid_all hq (fun _ => by
    rw [valid, Finset.mem_filter, map_one]
    exact ⟨Finset.mem_univ _, one_mem _⟩)

theorem valid_T (hq : Nonempty (B ≃* Q)) (h : actionSize B = 8 ∨ actionSize B = 24) :
    actionSize B ≤ (valid B T).card := by
  rcases h with h | h
  · let D := B.normalizerMonoidHom.range
    obtain ⟨u⟩ := hq
    let e := u.symm
    have hD : Nat.card D = 2 ^ 3 := h
    have hi : D.index = 3 := by
      have he := D.index_mul_card
      rw [aut_eq e, hD] at he
      omega
    let P := (IsPGroup.of_card hD).toSylow (by rw [hi]; decide)
    let t := MulAut.congr e T
    have ht : IsPGroup 2 (zpowers t) := IsPGroup.of_card (n := 1) (by
      rw [Nat.card_zpowers, show t = MulAut.congr e T from rfl,
        MulEquiv.orderOf_eq, order_T, pow_one])
    obtain ⟨S,hS⟩ := ht.exists_le_sylow
    obtain ⟨g,hg⟩ := exists_smul_eq (MulAut B) S P
    have hm : g * t * g⁻¹ ∈ D := by
      change g * t * g⁻¹ ∈ (P : Subgroup (MulAut B))
      rw [← hg, Sylow.smul_def, Sylow.pointwise_smul_def]
      exact (smul_mem_pointwise_smul_iff (a := MulAut.conj g)).mpr (hS (mem_zpowers t))
    let f : D → (Q ≃* B) := fun d => e.trans (d.val * g)
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply mul_right_cancel (b := g)
      apply MulEquiv.ext
      intro c
      obtain ⟨q,rfl⟩ := e.surjective c
      exact congrArg (fun z : Q ≃* B => z q) hab
    have he : (Finset.univ.image f) ⊆ valid B T := by
      intro z hz
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hz
      rw [valid, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      have eq : MulAut.congr (f d) T = d.val * (g * t * g⁻¹) * d.val⁻¹ := rfl
      rw [eq]
      exact D.mul_mem (D.mul_mem d.property hm) (D.inv_mem d.property)
    have hle := Finset.card_le_card he
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← Nat.card_eq_fintype_card] at hle
    exact hle
  · have he : (valid B T).card = 24 :=
      valid_all hq (fun _ => by simp [valid, action_full hq h])
    exact h.trans_le he.ge

end

end Gauss.Q8
end

section
namespace Gauss.MC
open Subgroup
open scoped Classical IsMulCommutative
variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
theorem zpGen (x : G) : ∀ a : zpowers x, a ∈ zpowers (⟨x,mem_zpowers _⟩ : zpowers x) := by
  intro a
  obtain ⟨n,hn⟩ := mem_zpowers_iff.mp a.property
  exact mem_zpowers_iff.mpr ⟨n,Subtype.ext hn⟩

theorem gen_index {A : Subgroup G} (hi : A.index = 2) {x : G} (hx : x ∉ A) :
    A ⊔ zpowers x = ⊤ := by
  have hn : (A ⊔ zpowers x).index ≠ 2 := by
    intro h
    apply hx
    have hle : A ⊔ zpowers x = A := by
      symm
      apply eq_of_le_of_card_ge le_sup_left
      have ht := A.index_mul_card.trans (A ⊔ zpowers x).index_mul_card.symm
      rw [hi,h] at ht
      omega
    rw [← hle]; exact mem_sup_right (mem_zpowers _)
  have hd := index_dvd_of_le (show A ≤ A ⊔ zpowers x from le_sup_left)
  rw [hi] at hd
  exact index_eq_one.mp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_right hn)

omit [Fintype G] in
theorem eightIndex (hG : Nat.card G = 8) {t : G} (ht : orderOf t = 4) :
    (zpowers t).index = 2 := by
  have h := (zpowers t).index_mul_card
  rw [Nat.card_zpowers, ht, hG] at h
  omega

theorem quat (hG : Nat.card G = 8) {t x : G} (ht : orderOf t = 4)
    (hn : x ∉ zpowers t) (hc : x*t*x⁻¹=t⁻¹) (hs : x^2=t^2) :
    Nonempty (G ≃* Q8.Q) := by
  have hi := eightIndex hG ht
  have := normal_of_index_eq_two hi
  have ho : orderOf Q8.i = 4 := QuaternionGroup.orderOf_a_one
  have hj := eightIndex Q8.card ho
  have hjc : Q8.j*Q8.i*Q8.j⁻¹=Q8.i⁻¹ := by decide +kernel
  have hjs : Q8.j^2=Q8.i^2 := by decide +kernel
  have hjn : Q8.j ∉ zpowers Q8.i := by
    intro hm
    exact Q8.noncomm (congrArg Subtype.val (mul_comm (⟨_,mem_zpowers _⟩ : zpowers Q8.i)
      (⟨_,hm⟩ : zpowers Q8.i)))
  let T : zpowers t := ⟨_,mem_zpowers _⟩
  let I : zpowers Q8.i := ⟨_,mem_zpowers _⟩
  have hh : orderOf T = orderOf I := by rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe I]; exact ht.trans ho.symm
  let u := mulEquivOfOrderOfEq (zpGen t) (zpGen Q8.i) hh
  have hu : u T = I := mulEquivOfOrderOfEq_apply_gen _ _ _
  suffices he : ∃ e : G ≃* Q8.Q, e x = Q8.j ∧ ∀ a : zpowers t, e a = (u a : Q8.Q) from
    ⟨he.choose⟩
  apply extend_cyclic_equiv u x Q8.j (gen_index hi hn) (gen_index hj hjn) (hi.trans hj.symm)
  · rw [hi]
    intro a ha
    have he : a = T ^ 2 := Subtype.ext (ha.trans hs)
    rw [he, map_pow, hu, Subgroup.coe_pow, hjs]
  · intro a b hb
    obtain ⟨n,rfl⟩ := mem_zpowers_iff.mp (zpGen t a)
    have he : b = (T⁻¹)^n := by
      apply Subtype.ext
      rw [hb]
      change MulAut.conj x (t^n) = (t⁻¹)^n
      rw [map_zpow, MulAut.conj_apply, hc]
    change (u b : Q8.Q) = MulAut.conj Q8.j (u (T^n) : Q8.Q)
    rw [he, map_zpow, map_zpow, map_inv, hu, Subgroup.coe_zpow, Subgroup.coe_zpow,
      Subgroup.coe_inv, map_zpow, MulAut.conj_apply]
    exact congrArg (fun a => a ^ n) hjc.symm

end Gauss.MC
end

section
namespace Gauss.Plane
open Subgroup MulAction
open scoped Classical IsMulCommutative

variable {B : Type*} [Group B] [Fintype B] {p : ℕ}

/-- For a nonidentity automorphism of a plane, any nontrivial fixed
subgroup has order p. -/
theorem fixedCard (hp : p.Prime) (hc : IsMulCommutative B) (hr : Nat.card B = p^2)
    (g : MulAut B) (hg : g ≠ 1) (hf : ∃ x : B, x ≠ 1 ∧ g x = x) :
    Nat.card (g.toMonoidHom / MonoidHom.id B).ker = p := by
  let H := (g.toMonoidHom / MonoidHom.id B).ker
  have hm : ∀ x : B, x ∈ H ↔ g x = x :=
    fun x => show g x / x = 1 ↔ g x = x from div_eq_one
  have hbot : Nat.card H ≠ 1 := by
    obtain ⟨x,hx,h⟩ := hf
    intro h1
    have hmem := (hm x).mpr h
    rw [Subgroup.card_eq_one.mp h1, mem_bot] at hmem
    exact hx hmem
  have htop : Nat.card H ≠ Nat.card B := by
    intro h
    have ht := H.card_eq_iff_eq_top.mp h
    exact hg (MulEquiv.ext fun x => (hm x).mp (ht.symm ▸ mem_top x))
  have hd := H.card_subgroup_dvd_card
  rw [hr] at hd htop
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  change Nat.card H = p
  interval_cases k <;> simp_all

/-- Counting fixed points gives the divisibility without triangularizing the action. -/
theorem cardDvd (hp : p.Prime) (hc : IsMulCommutative B) (hr : Nat.card B = p^2)
    (D : Subgroup (MulAut B)) (hfix : ∀ d : D, ∃ x : B, x ≠ 1 ∧ d.val x = x) :
    Nat.card D ∣ p * (p - 1) := by
  have hsum : (∑ d : D, Fintype.card (fixedBy B d)) =
      Fintype.card D * p + p * (p-1) := by
    calc
      _ = ∑ d : D, (p + if d = 1 then p * (p-1) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro d _
        rw [← Nat.card_eq_fintype_card]
        by_cases hd : d = 1
        · subst d
          have ht : fixedBy B (1 : D) = Set.univ := Set.ext fun _ => by simp
          rw [ht, Nat.card_congr (Equiv.Set.univ B), hr, if_pos rfl]
          have he : 1 ≤ p := hp.pos
          rw [pow_two, Nat.mul_sub, mul_one]
          have := Nat.mul_le_mul_left p he
          omega
        · rw [if_neg hd, add_zero, ← fixedCard hp hc hr d.val
            (fun h => hd (Subtype.ext h)) (hfix d)]
          apply Nat.card_congr
          exact Equiv.subtypeEquivRight (fun x => show d.val x = x ↔ d.val x / x = 1
            from div_eq_one.symm)
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group] at hsum
  rw [Nat.card_eq_fintype_card, Nat.dvd_add_iff_right (dvd_mul_right (Fintype.card D) p),
    ← hsum]
  exact dvd_mul_left _ _

variable {G : Type*} [Group G] [Finite G]

theorem sylowData (hp : p.Prime) (hd : Nat.card G ∣ p*(p-1)) (hl : p ≤ Nat.card G) :
    Nat.card (Sylow p G) = 1 ∧ ∀ P : Sylow p G, Nat.card P = p := by
  let : Fact p.Prime := ⟨hp⟩
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have hd' : p ∣ Nat.card G := by
    by_contra h
    have hle := Nat.le_of_dvd hp1
      ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)
    omega
  have hP : ∀ P : Sylow p G, Nat.card P = p := by
    intro P
    have ha := P.dvd_card_of_dvd_card hd'
    have hb := dvd_trans P.1.card_subgroup_dvd_card hd
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have hn : ¬p ∣ p-1 := fun h => by have := Nat.le_of_dvd hp1 h; omega
    have he : Nat.card P ∣ p := by
      have hc : (Nat.card P).Coprime (p-1) := by
        rw [hk]
        exact (hp.coprime_pow_of_not_dvd hn).symm
      exact hc.dvd_of_dvd_mul_right hb
    exact Nat.dvd_antisymm he ha
  refine ⟨?_, hP⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  rw [← P.1.index_mul_card, hP P, mul_comm _ p] at hd
  have hm := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hle := Nat.le_of_dvd hp1 (dvd_trans P.card_dvd_index hm)
  exact (card_sylow_modEq_one p G).eq_of_lt_of_lt (by omega) hp.one_lt

theorem memSylow (hp : p.Prime) (hd : Nat.card G ∣ p*(p-1)) (hl : p ≤ Nat.card G)
    (P : Sylow p G) (g : G) : orderOf g = p ↔ g ∈ P.1 ∧ g ≠ 1 := by
  have h := sylowData hp hd hl
  have hsub := (Nat.card_eq_one_iff_unique.mp h.1).1
  constructor
  · intro ho
    have hh : IsPGroup p (zpowers g) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ho, pow_one])
    obtain ⟨Q,hQ⟩ := hh.exists_le_sylow
    rw [hsub.elim Q P] at hQ
    exact ⟨hQ (mem_zpowers g), fun he => hp.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr he))⟩
  · rintro ⟨hg,hg'⟩
    have ho := P.1.orderOf_dvd_natCard hg
    rw [h.2 P] at ho
    exact ((Nat.dvd_prime hp).mp ho).resolve_left (mt orderOf_eq_one_iff.mp hg')

theorem orderCount (hp : p.Prime) (hc : IsMulCommutative B) (hr : Nat.card B = p^2)
    (D : Subgroup (MulAut B)) (hfix : ∀ d : D, ∃ x : B, x ≠ 1 ∧ d.val x = x)
    (hle : p ≤ Nat.card D) : Nat.card {g : D // orderOf g = p} = p-1 := by
  have hd := cardDvd hp hc hr D hfix
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := D)
  have h : Nat.card P = p := (sylowData hp hd hle).2 P
  have eq : {g : D // orderOf g = p} ≃ {g : P.1 // g ≠ 1} :=
    { toFun := fun g =>
        ⟨⟨g.val, ((memSylow hp hd hle P g.val).mp g.property).1⟩, fun e =>
          ((memSylow hp hd hle P g.val).mp g.property).2 (congrArg Subtype.val e)⟩
      invFun := fun g => ⟨g.val.val, (memSylow hp hd hle P g.val.val).mpr
        ⟨g.val.property, fun h => g.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr eq, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun g : P.1 => g = 1), ← Nat.card_eq_fintype_card, h]
  simp

end Gauss.Plane

namespace Gauss.Plane
open Subgroup MulAction
open scoped Classical IsMulCommutative

variable {B : Type*} [Group B] [Fintype B] {p : ℕ}

/-- For g outside the unique Sylow subgroup, the image of g minus the identity
is a line on which g acts nontrivially. -/
theorem eigenline (hp : p.Prime) (hc : IsMulCommutative B) (hr : Nat.card B = p^2)
    (he : ∀ x : B, x ^ p = 1) (D : Subgroup (MulAut B))
    (hfix : ∀ d : D, ∃ x : B, x ≠ 1 ∧ d.val x = x)
    (hlt : p < Nat.card D) :
    ∃ (g : D) (L : Subgroup B), Nat.card L = p ∧ L.map g.val.toMonoidHom = L ∧
      ∃ x ∈ L, g.val x ≠ x := by
  let : Fact p.Prime := ⟨hp⟩
  have hd := cardDvd hp hc hr D hfix
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := D)
  have hP : Nat.card P = p := (sylowData hp hd hlt.le).2 P
  obtain ⟨g, hg⟩ : ∃ g : D, g ∉ P.1 := by
    by_contra! h
    have htop : P.1 = ⊤ := P.1.eq_top_iff'.mpr h
    have hcard := P.1.card_eq_iff_eq_top.mpr htop
    omega
  have hg1 : g ≠ 1 := fun h => hg (h.symm ▸ P.1.one_mem)
  let δ := g.val.toMonoidHom / MonoidHom.id B
  have hδ : ∀ x : B, δ x = g.val x / x := fun _ => rfl
  refine ⟨g, δ.range, ?_, ?_, ?_⟩
  · have hk : Nat.card δ.ker = p := fixedCard hp hc hr g.val
      (fun h => hg1 (Subtype.ext h)) (hfix g)
    have h := δ.ker.card_eq_card_quotient_mul_card_subgroup
    rw [hr, pow_two, hk, Nat.card_congr (QuotientGroup.quotientKerEquivRange δ).toEquiv] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h.symm
  · apply Subgroup.eq_of_le_of_card_ge _ (by rw [card_map_of_injective g.val.injective])
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨g.val x, by change δ (g.val x) = g.val (δ x); rw [hδ, hδ, map_div]⟩
  · by_contra! h
    have hit (x : B) (n : ℕ) : (g.val ^ n) x = δ x ^ n * x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow,
          h (δ x) ⟨x, rfl⟩, pow_succ, mul_assoc, hδ, div_mul_cancel]
    have hpow : g ^ p = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one]
      exact MulEquiv.ext fun x => by rw [hit, he, one_mul]; rfl
    exact hg (((memSylow hp hd hlt.le P g).mp (orderOf_eq_prime hpow hg1)).1)

end Gauss.Plane
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G} {p : ℕ}

theorem feeTimesAction (hp : p.Prime) (hp3 : 3 ≤ p)
    (hab : IsMulCommutative B) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2) :
    (3 : ℝ) / 2 * p * (p - 1 : ℝ) ≤ planeFee p B * (actionSize B : ℝ) := by
  have hd : 0 < actionSize B := Nat.card_pos
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  have h2 : p ≤ p ^ 2 := by nlinarith
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h4 : (0 : ℝ) < p := by linarith
  have h5 : (0 : ℝ) < p - 1 := by linarith
  rw [planeFee, ccost_action, elemAutPlane hp hab he hr, hr,
    if_neg (show p ≠ 2 by omega)]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub (show 1 ≤ p by omega)]
  rw [add_mul, div_mul_cancel₀ _ (by positivity), ← div_div, div_mul_cancel₀ _ (by positivity)]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  have ht : 0 ≤ ((p : ℝ)^2 - 2) * p * (p - 1 : ℝ) :=
    mul_nonneg (mul_nonneg (by nlinarith) h4.le) h5.le
  linarith

theorem oddPlaneForcesFree (hp : p.Prime) (hp3 : 3 ≤ p)
    (hab : IsMulCommutative B) (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2)
    (h : f G < 7 / 2)
    (hfix : ∀ d : B.normalizerMonoidHom.range, ∃ x : B, x ≠ 1 ∧ d.val x = x) : False := by
  have hd : actionSize B ∣ p * (p - 1) := Plane.cardDvd hp hab hr _ hfix
  have hl := planeRestriction hp hp3 hab he hr h
  have hv : p ∣ actionSize B := by
    by_contra hn
    have ht := (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hd
    have hk := Nat.le_of_dvd (by omega) ht
    omega
  have hf := feeTimesAction hp hp3 hab he hr
  have hpos : (0 : ℝ) < actionSize B := by exact_mod_cast (show 0 < actionSize B by omega)
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rcases hl.eq_or_lt with ha | ha
  · have hh := plane_bound hp hab he hr hv
    have hl' : (3 : ℝ) ≤ planeFee p B := by
      apply le_of_mul_le_mul_right _ hpos
      apply le_trans _ hf
      rw [← ha]
      nlinarith
    linarith
  · have ht := Nat.le_of_dvd (Nat.mul_pos hp.pos (by omega : 0 < p-1)) hd
    have ht' : (actionSize B : ℝ) ≤ (p : ℝ) * (p - 1) := by
      have hu : (actionSize B : ℝ) ≤ ↑(p*(p-1) : ℕ) := by exact_mod_cast ht
      push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at hu
      exact hu
    have hl' : (3 : ℝ) / 2 ≤ planeFee p B := by
      apply le_of_mul_le_mul_right _ hpos
      apply le_trans _ hf
      linarith
    obtain ⟨d,L,hL,hm,hn⟩ := Plane.eigenline hp hab hr he _ hfix ha
    obtain ⟨P,s,hP,hs,hne⟩ := Plane.lineAction d.property L hm hn
    have hh := plane_prime hp hab he hr hv (show (Nat.card P).Prime by rwa [hP,hL]) hs hne
    linarith

end Gauss
end

section
namespace Gauss.Plane

/-- A linear operator on the plane of order nine, given by its two columns. -/
def act3 (x y z : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (z.1 * x.1 + z.2 * y.1, z.1 * x.2 + z.2 * y.2)

/- Each fixed-point-free invertible operator has a power equal to negation.
This is the 81-case calculation on the two columns. -/
set_option maxHeartbeats 1500000 in
theorem classifyThree : ∀ x y : ZMod 3 × ZMod 3,
    (∀ z, act3 x y z = 0 → z = 0) →
    (∀ z, act3 x y z = z → z = 0) →
    (∀ z, act3 x y z = -z) ∨
    (∀ z, act3 x y (act3 x y z) = -z) ∨
    (∀ z, act3 x y (act3 x y (act3 x y z)) = -z) ∨
    (∀ z, act3 x y (act3 x y (act3 x y (act3 x y z))) = -z) := by
  decide +kernel

end Gauss.Plane
end

section
namespace Gauss.Plane
open Subgroup
open scoped IsMulCommutative Classical

variable {B : Type*} [Group B] [Fintype B] {p : ℕ}

theorem coords (hp : p.Prime) (hc : IsMulCommutative B) (hr : Nat.card B = p ^ 2)
    (he : ∀ x : B, x ^ p = 1) : Nonempty (Additive B ≃+ ZMod p × ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (Additive B) :=
    AddCommGroup.zmodModule (n := p) (G := Additive B) (fun a => show a.toMul ^ p = 1 from he _)
  let : Module.Finite (ZMod p) (Additive B) := Module.Finite.of_finite
  have h : Module.finrank (ZMod p) (Additive B) = 2 := by
    apply Nat.pow_right_injective hp.two_le
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive B)
    rw [Nat.card_zmod] at h
    exact h.symm.trans hr
  exact ⟨(LinearEquiv.ofFinrankEq (R := ZMod p) (Additive B) (ZMod p × ZMod p)
    (by rw [Module.finrank_prod, Module.finrank_self, h])).toAddEquiv⟩

abbrev Vec (p : ℕ) := ZMod p × ZMod p

def up (a : ZMod p) : Vec p ≃+ Vec p where
  toFun z := (z.1 + a*z.2,z.2)
  invFun z := (z.1 - a*z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by ext <;> simp; ring

def lo (a : ZMod p) : Vec p ≃+ Vec p where
  toFun z := (z.1,z.2 + a*z.1)
  invFun z := (z.1,z.2 - a*z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z w := by ext <;> simp; ring

abbrev U (a : ZMod p) : MulAut (Multiplicative (Vec p)) := (up a).toMultiplicative
abbrev L (a : ZMod p) : MulAut (Multiplicative (Vec p)) := (lo a).toMultiplicative

theorem squareU (a : ZMod p) : (U a)^2 = U (a+a) := by
  apply MulEquiv.ext
  intro z
  change up a (up a z.toAdd) = up (a+a) z.toAdd
  ext <;> simp [up]; ring

theorem squareL (a : ZMod p) : (L a)^2 = L (a+a) := by
  apply MulEquiv.ext
  intro z
  change lo a (lo a z.toAdd) = lo (a+a) z.toAdd
  ext <;> simp [lo]; ring

theorem negSquare (z : Multiplicative (Vec p)) :
    ((U (-1 : ZMod p) * L (1 : ZMod p) * U (-1 : ZMod p)) ^ 2) z = z⁻¹ := by
  change up (-1) (lo 1 (up (-1) (up (-1) (lo 1 (up (-1) z.toAdd))))) = -z.toAdd
  ext <;> simp [up,lo]

/-- The product of three elementary shears gives a quarter turn.
All three shears are squares in odd characteristic. -/
theorem quarter (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : IsMulCommutative B) (hr : Nat.card B = p ^ 2) (he : ∀ x : B, x ^ p = 1)
    (D : Subgroup (MulAut B)) (hD : ∀ s : MulAut B, s ^ 2 ∈ D) :
    ∃ j ∈ D, ∀ x : B, (j ^ 2) x = x⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨f⟩ := coords hp hc hr he
  let t : Multiplicative (Vec p) ≃* B := f.symm.toMultiplicative
  let u := MulAut.congr t
  have hn : (2 : ZMod p) ≠ 0 := by
    have hc' : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp hc'
  let r : ZMod p := 2⁻¹
  have h2 : r + r = 1 := by rw [← two_mul]; exact mul_inv_cancel₀ hn
  have hU := hD (u (U (-r)))
  have hL := hD (u (L r))
  rw [← map_pow, squareU, ← neg_add, h2] at hU
  rw [← map_pow, squareL, h2] at hL
  refine ⟨u (U (-1 : ZMod p) * L (1 : ZMod p) * U (-1 : ZMod p)), ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact D.mul_mem (D.mul_mem hU hL) hU
  · intro x
    rw [← map_pow]
    change t (((U (-1 : ZMod p) * L (1 : ZMod p) * U (-1 : ZMod p)) ^ 2) (t.symm x)) = x⁻¹
    rw [negSquare, map_inv, MulEquiv.apply_symm_apply]

theorem columns (s : Vec 3 ≃+ Vec 3) :
    ∀ z : Vec 3, act3 (s (1,0)) (s (0,1)) z = s z := by
  intro z
  have he : z.1 • ((1,0) : Vec 3) + z.2 • ((0,1) : Vec 3) = z := by ext <;> simp
  have h := congrArg s he
  rw [map_add, ZMod.map_smul, ZMod.map_smul] at h
  exact h

/-- In characteristic three, some power of a fixed-point-free automorphism is inversion. -/
theorem inversePower (hc : IsMulCommutative B)
    (hr : Nat.card B = 3 ^ 2) (he : ∀ x : B, x ^ 3 = 1)
    (g : MulAut B) (hg : ∀ x, g x = x → x = 1) :
    ∃ n : ℕ, ∀ x, (g ^ n) x = x⁻¹ := by
  obtain ⟨f⟩ := coords Nat.prime_three hc hr he
  let u : Vec 3 ≃+ Vec 3 := f.symm.trans (g.toAdditive.trans f)
  have hg' : ∀ z, u z = z → z = 0 := by
    intro z hz
    have h : g (f.symm z).toMul = (f.symm z).toMul :=
      f.injective (hz.trans (f.apply_symm_apply _).symm)
    have : f.symm z = 0 := hg _ h
    exact f.symm.injective (this.trans (map_zero f.symm).symm)
  have h := classifyThree (u (1,0)) (u (0,1))
  simp_rw [columns u] at h
  specialize h (fun z hz => u.injective (hz.trans (map_zero u).symm)) hg'
  have hu (x : B) : u (f (Additive.ofMul x)) = f (Additive.ofMul (g x)) := by
    simp [u]
  have hf (x : B) : -f (Additive.ofMul x) = f (Additive.ofMul (x⁻¹)) :=
    (map_neg f (Additive.ofMul x)).symm
  rcases h with h|h|h|h
  · refine ⟨1, fun x => ?_⟩
    have hx := h (f (Additive.ofMul x))
    rw [hu,hf] at hx
    exact f.injective hx
  · refine ⟨2, fun x => ?_⟩
    have hx := h (f (Additive.ofMul x))
    rw [hu,hu,hf] at hx
    exact f.injective hx
  · refine ⟨3, fun x => ?_⟩
    have hx := h (f (Additive.ofMul x))
    rw [hu,hu,hu,hf] at hx
    exact f.injective hx
  · refine ⟨4, fun x => ?_⟩
    have hx := h (f (Additive.ofMul x))
    rw [hu,hu,hu,hu,hf] at hx
    exact f.injective hx

end Gauss.Plane
end

section
namespace Gauss.Plane
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical IsMulCommutative

variable {A : Type*} [Group A] [Finite A]

theorem squareMem (H : Subgroup A) (h : H.index ≤ 2) (x : A) : x ^ 2 ∈ H := by
  have hn : H.index ≠ 0 := index_ne_zero_of_finite
  rcases (show H.index = 1 ∨ H.index = 2 by omega) with h1|h2
  · rw [index_eq_one.mp h1]
    exact mem_top _
  · exact sq_mem_of_index_two h2 x

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G} {p : ℕ}

theorem centralSquare {s c : MulAut B} (hi : fixedIndex B s ≤ 2)
    (hc : c ∈ center (MulAut B)) : c ^ 2 ∈ B.normalizerMonoidHom.range := by
  let N := normalizer (zpowers s : Set (MulAut B))
  let H := B.normalizerMonoidHom.range ⊓ N
  let z : N := ⟨c, center_le_normalizer _ hc⟩
  have hh : (c ^ 2) ∈ H := squareMem (H.subgroupOf N) hi z
  exact hh.1

theorem allSquares {c : MulAut B} (hi : fixedIndex B c ≤ 2)
    (hc : c ∈ center (MulAut B)) : ∀ x : MulAut B, x ^ 2 ∈ B.normalizerMonoidHom.range := by
  have ht : normalizer (zpowers c : Set (MulAut B)) = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro x
    rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    change zpowers (x * c * x⁻¹) = _
    rw [mem_center_iff.mp hc x, mul_inv_cancel_right]
  rw [fixedIndex, ht, inf_top_eq, relIndex_top_right] at hi
  exact squareMem _ hi

omit [Fintype G] in
theorem noSquareOne (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : ∀ x : B, x ^ p = 1) (x : B) (h : x ^ 2 = 1) : x = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra hn
  have hs := orderOf_le_of_pow_eq_one (by decide) h
  rw [orderOf_eq_prime (he x) hn] at hs
  omega

omit [Fintype G] in
theorem invFixed (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : ∀ x : B, x ^ p = 1) {t : MulAut B} (ht : ∀ x, t x = x⁻¹) :
    ∀ x, t x = x → x = 1 := by
  intro x h
  apply noSquareOne hp hp3 he x
  rw [pow_two]
  exact (congrArg (x * ·) (h.symm.trans (ht x))).trans (mul_inv_cancel x)

/-- The characteristic-three calculation and the square of the scalar two in
larger characteristics both supply a central fixed-point-free automorphism. -/
theorem centralElement (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : IsMulCommutative B) (hr : Nat.card B = p^2)
    (he : ∀ x : B, x ^ p = 1) {s : MulAut B}
    (hs : s ∈ B.normalizerMonoidHom.range) (hf : ∀ x, s x = x → x = 1)
    (hi : fixedIndex B s ≤ 2) :
    ∃ c ∈ B.normalizerMonoidHom.range, c ∈ center (MulAut B) ∧ ∀ x, c x = x → x = 1 := by
  by_cases h3 : p = 3
  · subst p
    obtain ⟨n,hn⟩ := inversePower hc hr he s hf
    refine ⟨s ^ n, Subgroup.pow_mem _ hs _, ?_, invFixed hp hp3 he hn⟩
    apply mem_center_iff.mpr
    intro a
    apply MulEquiv.ext
    intro x
    rw [MulAut.mul_apply, MulAut.mul_apply, hn, hn, map_inv]
  let : Fact p.Prime := ⟨hp⟩
  have hinj : Function.Injective (powMonoidHom (α := B) 2) := by
    intro x y h
    change x ^ 2 = y ^ 2 at h
    exact div_eq_one.mp (noSquareOne hp hp3 he (x/y) (by rw [div_pow, h, div_self']))
  let c : MulAut B := MulEquiv.ofBijective (powMonoidHom (α := B) 2)
    ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hc' : c ∈ center (MulAut B) :=
    mem_center_iff.mpr (fun a => MulEquiv.ext (fun x => map_pow a x 2))
  refine ⟨c ^ 2, centralSquare hi hc', Subgroup.pow_mem _ hc' _, ?_⟩
  intro x hx
  by_contra hn
  have heq : x ^ (2 * 2) = x := (pow_mul x 2 2).trans hx
  have hpow : x ^ 3 = 1 := mul_right_cancel
    (show x ^ 3 * x = 1 * x from (pow_succ x 3).symm.trans (heq.trans (one_mul x).symm))
  have ho := orderOf_le_of_pow_eq_one (by decide) hpow
  rw [orderOf_eq_prime (he x) hn] at ho
  omega

theorem noQuarter (hp : p.Prime) (hp3 : 3 ≤ p)
    (hc : IsMulCommutative B) (hr : Nat.card B = p^2) (he : ∀ x : B, x ^ p = 1)
    {j : MulAut B} (hj : j ∈ B.normalizerMonoidHom.range)
    (hneg : ∀ x, (j ^ 2) x = x⁻¹) (h : f G < 7/2) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p < Nat.card B := by rw [hr]; nlinarith
  have hn : B ≠ ⊥ := by intro hb; rw [hb, Subgroup.card_bot] at hp2; omega
  have : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne (1 : B)
  have hft := invFixed hp hp3 he hneg
  have hfs : ∀ a, j a = a → a = 1 := by
    intro a ha
    apply hft a
    rw [pow_two, MulAut.mul_apply, ha, ha]
  have hne : (j ^ 2) x ≠ x := fun heq => hx (hft _ heq)
  have h2 : j ^ 2 ≠ 1 := fun heq => hne (by rw [heq]; rfl)
  have h4 : (j ^ 2) ^ 2 = 1 := by
    apply MulEquiv.ext
    intro a
    rw [pow_two (j ^ 2), MulAut.mul_apply, hneg, hneg, inv_inv]
    rfl
  have ho : orderOf j = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
    (by simpa using h2) (by rw [pow_succ, pow_mul, pow_one]; exact h4)
  have hot : orderOf (j ^ 2) = 2 := orderOf_eq_prime h4 h2
  have ht := B.normalizerMonoidHom.range.pow_mem hj 2
  obtain ⟨P,u,hP,hu,hu1⟩ := lineAction ht (zpowers x)
    (by rw [MonoidHom.map_zpowers]; change zpowers ((j ^ 2) x) = _; rw [hneg, zpowers_inv])
    ⟨x, mem_zpowers x, hne⟩
  rw [Nat.card_zpowers, orderOf_eq_prime (he x) hx] at hP
  exact noTriple hc hn hj ht hfs hft (by omega) (hP.symm ▸ hp) hu hu1 (by omega) h

/-- The elementary plane admits no fixed-point-free normalizer action at an odd prime. -/
theorem hasFixed (hp : p.Prime) (hp3 : 3 ≤ p) (hc : IsMulCommutative B)
    (hr : Nat.card B = p^2) (he : ∀ x : B, x ^ p = 1) (h : f G < 7/2) :
    ∀ d : B.normalizerMonoidHom.range, ∃ x : B, x ≠ 1 ∧ d.val x = x := by
  intro d
  by_contra! hm
  have hf : ∀ x, d.val x = x → x = 1 := fun x hx => by_contra (fun hn => hm x hn hx)
  have hn : B ≠ ⊥ := by intro hb; rw [hb,Subgroup.card_bot] at hr; nlinarith
  obtain ⟨c,hm,hc',hf'⟩ := centralElement hp hp3 hc hr he d.property hf
    (indexBound hc hn d.property hf h)
  obtain ⟨j,hj,hneg⟩ := quarter hp hp3 hc hr he B.normalizerMonoidHom.range
    (allSquares (indexBound hc hn hm hf' h) hc')
  exact noQuarter hp hp3 hc hr he hj hneg h

end Gauss.Plane
end

section
namespace Gauss

open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

theorem noOddPlane (hp : p.Prime) (hp3 : 3 ≤ p) (h : f G < 7 / 2)
    {B : Subgroup G} (he : ∀ a : B, a ^ p = 1) (hr : Nat.card B = p ^ 2) : False := by
  let : Fact p.Prime := ⟨hp⟩
  let : CommGroup B := IsPGroup.commGroupOfCardEqPrimeSq hr
  have hc : IsMulCommutative B := isMulCommutative_iff.mpr mul_comm
  exact oddPlaneForcesFree hp hp3 hc he hr h (Plane.hasFixed hp hp3 hc hr he h)

theorem noOddPlaneSub (hp : p.Prime) (hp3 : 3 ≤ p) (h : f G < 7 / 2)
    {P : Subgroup G} {B : Subgroup P} (he : ∀ a : B, a ^ p = 1)
    (hr : Nat.card B = p ^ 2) : False := by
  refine noOddPlane hp hp3 h (B := B.map P.subtype) ?_
    ((card_map_of_injective P.subtype_injective).trans hr)
  intro a
  obtain ⟨x, rfl⟩ := P.subtype.subgroupMap_surjective B a
  rw [← map_pow, he, map_one]

theorem primeOrderP (hp : p.Prime) (hG : IsPGroup p G) [Nontrivial G] :
    ∃ z : G, orderOf z = p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  have hlt : 1 < Nat.card G := Finite.one_lt_card
  apply exists_prime_orderOf_dvd_card' p
  rw [hk] at hlt ⊢
  cases k with
  | zero => simp at hlt
  | succ k => exact dvd_pow_self p (by omega)

theorem centralLine (hp : p.Prime) (hP : IsPGroup p G) [Nontrivial G]
    (hno : ∀ B : Subgroup G, (∀ a : B, a ^ p = 1) → Nat.card B = p ^ 2 → False) :
    ∃ Z : Subgroup G, Nat.card Z = p ∧ Z ≤ center G ∧ ∀ x : G, x ^ p = 1 → x ∈ Z := by
  let : Fact p.Prime := ⟨hp⟩
  have := hP.center_nontrivial
  obtain ⟨z,hz⟩ := primeOrderP hp (hP.to_subgroup (center G))
  let Z := zpowers (z : G)
  have hzC : Z ≤ center G := zpowers_le.mpr z.property
  have hzP : Nat.card Z = p := by unfold Z; rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
  refine ⟨Z, hzP, hzC, ?_⟩
  intro x hx
  by_contra hn
  have hzN : Z.Normal := by
    constructor
    intro a ha b
    rw [mem_center_iff.mp (hzC ha) b, mul_inv_cancel_right]
    exact ha
  let y : normalizer (Z : Set G) := ⟨x, by rw [Z.normalizer_eq_top]; trivial⟩
  have ho : orderOf (nproj Z y) = p := by
    apply orderOf_eq_prime
    · rw [← map_pow, ← MonoidHom.mem_ker, ker_nproj, mem_subgroupOf, Subgroup.coe_pow]
      change x ^ p ∈ Z
      rw [hx]
      exact Z.one_mem
    · rw [Ne, ← MonoidHom.mem_ker, ker_nproj]
      exact hn
  apply hno (extension Z (nproj Z y)) _ (by rw [card_extension, ho, hzP, pow_two])
  rw [extension_nproj]
  intro a
  obtain ⟨b,hb,c,hc,ha⟩ := mem_sup_of_normal_left.mp a.property
  apply Subtype.ext
  rw [Subgroup.coe_pow, ← ha,
    (show Commute b c from (mem_center_iff.mp (hzC hb) c).symm).mul_pow]
  have hb' : b ^ p = 1 := by
    rw [← hzP]
    exact congrArg Subtype.val (show (⟨b,hb⟩ : Z) ^ Nat.card Z = 1 from pow_card_eq_one')
  rw [hb',one_mul]
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hc
  change (x ^ n) ^ p = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]

theorem outsideP (hp : p.Prime) (hP : IsPGroup p G)
    (A : Subgroup G) (hne : A ≠ ⊤) :
    ∃ g : G, g ∈ normalizer (A : Set G) ∧ g ∉ A ∧ g^p ∈ A := by
  let : Fact p.Prime := ⟨hp⟩
  have := hP.isNilpotent
  have hlt := Group.normalizerCondition_of_isNilpotent A (lt_top_iff_ne_top.mpr hne)
  have hq : (A.subgroupOf (normalizer (A : Set G))) ≠ ⊤ :=
    fun h => hlt.not_ge (subgroupOf_eq_top.mp h)
  have hn : Nontrivial (NQuot A) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    have h1 : Nat.card (NQuot A) ≠ 1 := fun h => hq (index_eq_one.mp (by rw [index_eq_card]; exact h))
    have h2 : 0 < Nat.card (NQuot A) := Nat.card_pos
    omega
  obtain ⟨q,hq⟩ := primeOrderP hp
    ((hP.to_subgroup (normalizer (A : Set G))).to_quotient (A.subgroupOf _))
  obtain ⟨g,rfl⟩ := nproj_surjective A q
  refine ⟨g,g.property,?_,?_⟩
  · intro hg
    have hh : nproj A g = 1 := by rw [← MonoidHom.mem_ker, ker_nproj]; exact hg
    exact hp.ne_one (hq.symm.trans (orderOf_eq_one_iff.mpr hh))
  · have hh := pow_orderOf_eq_one (nproj A g)
    rw [hq, ← map_pow, ← MonoidHom.mem_ker, ker_nproj, mem_subgroupOf, Subgroup.coe_pow] at hh
    exact hh

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

theorem root_of_maximal (hp : p.Prime) {a g : G} {n : ℕ}
    (ha : orderOf a = p ^ (n+1)) (h : orderOf g ∣ orderOf a)
    (hg : g^p ∈ zpowers a) :
    ∃ b ∈ zpowers a, b ^ p = g ^ p := by
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hg)
  have hf : orderOf a ∣ k * p ^ n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hk, ← pow_mul, ← pow_succ', ← ha]
    exact orderOf_dvd_iff_pow_eq_one.mp h
  rw [ha, pow_succ', mul_dvd_mul_iff_right (pow_pos hp.pos n).ne'] at hf
  obtain ⟨m, rfl⟩ := hf
  exact ⟨a ^ m, pow_mem (mem_zpowers a) m, by rw [← pow_mul, mul_comm m, hk]⟩

theorem odd_cyclic_of_no_plane (hp : p.Prime) (hp3 : 3 ≤ p) (hP : IsPGroup p G)
    (hno : ∀ B : Subgroup G, (∀ a : B, a ^ p = 1) → Nat.card B = p ^ 2 → False) :
    IsCyclic G := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases ht : Subsingleton G
  · exact ⟨⟨1, fun x => (Subsingleton.elim x 1).symm ▸ (zpowers (1 : G)).one_mem⟩⟩
  let : Nontrivial G := not_subsingleton_iff_nontrivial.mp ht
  obtain ⟨Z,hZ,hzc,hz⟩ := centralLine hp hP hno
  obtain ⟨a,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset G) orderOf Finset.univ_nonempty
  obtain ⟨n,ha⟩ := hP.exists_orderOf_eq_pow a
  have hn : n ≠ 0 := by
    obtain ⟨u,hu⟩ := primeOrderP hp hP
    have h := hm u (Finset.mem_univ _)
    rintro rfl
    rw [ha,hu,pow_zero] at h
    exact hp.one_lt.not_ge h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let z := a ^ (p ^ n)
  have hzp : z ^ p = 1 := by
    unfold z
    rw [← pow_mul, ← pow_succ, ← ha, pow_orderOf_eq_one]
  have hzn : z ≠ 1 := by
    intro he
    have h := orderOf_dvd_of_pow_eq_one he
    rw [ha, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h
    omega
  have hZA : Z ≤ zpowers a := by
    have hEq : zpowers z = Z := eq_of_le_of_card_ge (zpowers_le.mpr (hz _ hzp))
      (by rw [hZ, Nat.card_zpowers, orderOf_eq_prime hzp hzn])
    rw [← hEq]
    exact zpowers_le.mpr (pow_mem (mem_zpowers a) _)
  by_contra hc
  obtain ⟨g,hg,hgn,hgp⟩ := outsideP hp hP (zpowers a)
    (fun ht => hc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a,ht⟩))
  have hdiv : orderOf g ∣ orderOf a := by
    have hh := hm g (Finset.mem_univ _)
    obtain ⟨m,he⟩ := hP.exists_orderOf_eq_pow g
    rw [ha,he,Nat.pow_le_pow_iff_right hp.one_lt] at hh
    rwa [ha,he,Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  obtain ⟨b,hb,hbp⟩ := root_of_maximal hp ha hdiv hgp
  let d := (g * b⁻¹ * g⁻¹) * b
  have hd : d^p = 1 := by
    have hgb := (mem_normalizer_iff.mp hg b⁻¹).mp ((zpowers a).inv_mem hb)
    have hc' : Commute (g * b⁻¹ * g⁻¹) b :=
      mem_centralizer_iff.mp (le_centralizer_iff_isMulCommutative.mpr
        (IsCyclic.isMulCommutative (α := zpowers a)) hb) _ hgb
    unfold d
    rw [hc'.mul_pow]
    change (MulAut.conj g b⁻¹) ^ p * b ^ p = 1
    rw [← map_pow, inv_pow, hbp, MulAut.conj_apply]
    rw [((Commute.refl g).pow_right p).inv_right.eq]
    group
  have hdc : ∀ x, Commute d x := fun x => (mem_center_iff.mp (hzc (hz d hd)) x).symm
  have h0 : (b⁻¹ * g)^p = 1 := by
    rw [Trans.power_collect (d := d) (by unfold d; group) (hdc _) (hdc _),
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hd).trans (forceDvdTwo hp (by omega) (dvd_refl p))),
      inv_pow, hbp, mul_one, inv_mul_cancel]
  have hg' := (zpowers a).mul_mem hb (hZA (hz _ h0))
  exact hgn (by simpa using hg')

theorem oddSubgroups (h : f G < 7 / 2) (hp : p.Prime) (hp3 : 3 ≤ p)
    (P : Subgroup G) (hP : IsPGroup p P) : IsCyclic P :=
  odd_cyclic_of_no_plane hp hp3 hP (fun _ he hr => noOddPlaneSub hp hp3 h he hr)

theorem oddSylow (h : f G < 7 / 2) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (P : Sylow p G) : IsCyclic P :=
  oddSubgroups h hp.out hp3 P P.isPGroup'

end Gauss
end

section
namespace Gauss

open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {p : ℕ}

def QuietOdd (G : Type*) [Group G] : Prop :=
  ∀ (B : Subgroup G), (Nat.card B).Prime → Nat.card B ≠ 2 →
    ∀ s ∈ B.normalizerMonoidHom.range, s = 1

theorem fix_prime_line (hq : QuietOdd G) (hp : p.Prime) (hp3 : 3 ≤ p)
    {B : Subgroup G} [IsCyclic B] (x : B) (hx : orderOf x = p)
    {d : MulAut B} (hd : d ∈ B.normalizerMonoidHom.range) : d x = x := by
  by_contra hn
  have hm : (zpowers x).map d.toMonoidHom = zpowers x := by
    apply eq_of_le_of_card_ge
    · rw [MonoidHom.map_zpowers, zpowers_le]
      obtain ⟨k, hk⟩ := Z.auto_power d
      exact mem_zpowers_iff.mpr ⟨k, (hk x).symm⟩
    rw [card_map_of_injective d.injective]
  obtain ⟨P,s,hP,hs,hne⟩ := Plane.lineAction hd _ hm ⟨x,mem_zpowers _,hn⟩
  rw [Nat.card_zpowers, hx] at hP
  exact hne (hq P (hP.symm ▸ hp) (by omega) _ hs)

theorem quietSylow (hq : QuietOdd G) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (P : Sylow p G) [IsCyclic P] :
    normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  let B := P.1
  let D := B.normalizerMonoidHom.range
  have hd : Nat.card D ∣ B.index := by
    change Nat.card B.normalizerMonoidHom.range ∣ B.index
    rw [← index_ker, normalizerMonoidHom_ker, ← relIndex]
    exact (relIndex_dvd_of_le_left _ B.le_centralizer).trans
      (relIndex_dvd_index_of_le B.le_normalizer)
  have hcop : (Nat.card B).Coprime (Nat.card D) := P.card_coprime_index.coprime_dvd_right hd
  have hid : ∀ g : B, ∀ d : D, d • g * g⁻¹ = 1 := by
    rcases P.2.smul_mul_inv_trivial_or_surjective hcop with h | h
    · exact h
    by_cases ht : Subsingleton B
    · exact fun _ _ => Subsingleton.elim _ _
    let : Nontrivial B := not_subsingleton_iff_nontrivial.mp ht
    obtain ⟨x,hx⟩ := primeOrderP hp.out P.2
    obtain ⟨u,hu⟩ := IsCyclic.exists_generator (α := B)
    obtain ⟨d,g,hg⟩ := h u
    obtain ⟨l,hl⟩ := Z.auto_power d.val
    have hug : u ∈ zpowers g := by
      rw [← hg]
      exact mul_mem (show d.val g ∈ zpowers g from mem_zpowers_iff.mpr ⟨l,(hl _).symm⟩)
        (inv_mem (mem_zpowers _))
    have hxt : x ∈ zpowers g := zpowers_le.mpr hug (hu _)
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hxt
    have hs := fix_prime_line hq hp.out hp3 x hx d.property
    have hu1 : u ^ k = 1 := by
      change d.val g * g⁻¹ = u at hg
      rw [← hg, mul_zpow, ← map_zpow, inv_zpow, hk, hs, mul_inv_cancel]
    obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (hu g)
    have hx1 : x = 1 := by
      rw [← hk, ← hj, ← zpow_mul, mul_comm, zpow_mul, hu1, one_zpow]
    exact False.elim (hp.out.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr hx1)))
  intro a ha
  rw [mem_centralizer_iff]
  intro b hb
  have hh := mul_inv_eq_one.mp (hid ⟨b,hb⟩ (B.normalizerMonoidHom.rangeRestrict ⟨a,ha⟩))
  have hh' : a * b * a⁻¹ = b := congrArg Subtype.val hh
  exact (mul_inv_eq_iff_eq_mul.mp hh').symm

theorem quiet_commutator (hq : QuietOdd G) (h : f G < 7/2)
    [hp : Fact p.Prime] (hp3 : 3 ≤ p) : ¬p ∣ Nat.card (_root_.commutator G) := by
  obtain ⟨P⟩ := Sylow.nonempty (G := G) (p := p)
  have := oddSylow h hp3 P
  let T := MonoidHom.transferSylow P (quietSylow hq hp3 P)
  intro hh
  exact MonoidHom.not_dvd_card_ker_transferSylow P (quietSylow hq hp3 P)
    (hh.trans (card_dvd_of_le (Abelianization.commutator_subset_ker T)))

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G}

theorem klein_ab_bound (h : f G < 7/2) (he : ∀ a : B, a^2=1) (hr : Nat.card B = 4) :
    (3 : ℝ)/4 ≤ ccost B := by
  let : CommGroup B := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) hr
  rw [ccost_action, Elem.cardAutFour he hr,hr]
  rcases klein_action h he hr with ha | ha <;> rw [ha] <;> norm_num

theorem elementary_ab_sum {p : ℕ} (hp : p.Prime) (hab : IsMulCommutative B)
    (he : ∀ a : B, a ^ p = 1) (hn : p < Nat.card B) :
    ccost B * Nat.card G ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => IsMulCommutative K), mass K := by
  apply le_trans (orbit_lower_total B cweight ?_)
  · rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro K _
    split
    · exact universalCap hp he (elemNotCyclic hn he hp.pos) _
    · rename_i hn
      simp [row, cweight, hn]
  · intro C hc
    obtain ⟨e⟩ := conjEquiv hc
    rw [cweight_sum (commOfEquiv e hab), ccost_conj hc]

theorem klein_abelian_cost (h : f G < 7/2) (he : ∀ a : B, a^2=1) (hr : Nat.card B = 4) :
    (3:ℝ)/4 * Nat.card G ≤
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => IsMulCommutative K), mass K := by
  let : CommGroup B := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) hr
  apply le_trans (mul_le_mul_of_nonneg_right (klein_ab_bound h he hr) (by positivity))
  exact elementary_ab_sum Nat.prime_two (isMulCommutative_iff.mpr mul_comm) he (by omega)

end Gauss
end

section
namespace Gauss
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G]

theorem comm_le_two (hq : QuietOdd G) (h : f G < 7/2) (P : Sylow 2 G) :
    _root_.commutator G ≤ P := by
  have ht : IsPGroup 2 (_root_.commutator G) := by
    refine IsPGroup.iff_card.mpr ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    have h2 := hp.two_le
    by_contra hn
    exact quiet_commutator hq h (by omega : 3 ≤ p) hd
  exact ht.le_sylow_of_normal P

theorem normal_two (hq : QuietOdd G) (h : f G < 7/2) (P : Sylow 2 G) : P.Normal := by
  apply commutator_top_left_le_iff.mp
  exact (commutator_mono le_rfl le_top).trans (comm_le_two hq h P)

theorem cyclic_odd_quotient (hq : QuietOdd G) (h : f G < 7/2) (P : Sylow 2 G) [P.Normal] :
    IsCyclic (G ⧸ P.toSubgroup) := by
  let π := QuotientGroup.mk' P.toSubgroup
  have : IsMulCommutative (G ⧸ P.toSubgroup) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (comm_le_two hq h P)
  have hz : IsZGroup (G ⧸ P.toSubgroup) := by
    refine ⟨?_⟩
    intro p hp Q
    let : Fact p.Prime := ⟨hp⟩
    by_cases ht : p = 2
    · subst p
      have hq' : ¬2 ∣ Nat.card (G ⧸ P.toSubgroup) := by rw [← index_eq_card]; exact P.not_dvd_index
      have hh : Nat.card Q = 1 := Q.2.card_eq_or_dvd.resolve_right
        fun hh => hq' (hh.trans Q.1.card_subgroup_dvd_card)
      have := (Nat.card_eq_one_iff_unique.mp hh).1
      infer_instance
    · obtain ⟨R,rfl⟩ := Sylow.mapSurjective_surjective
        (QuotientGroup.mk'_surjective P.toSubgroup) p Q
      have h2 := hp.two_le
      have := oddSylow h (by omega : 3 ≤ p) R
      exact isCyclic_of_surjective _ (π.subgroupMap_surjective R)
  infer_instance

theorem z_of_cyclic_two (h : f G < 7/2) (hc : ∀ P : Sylow 2 G, IsCyclic P) :
    IsZGroup G := by
  refine ⟨?_⟩
  intro p hp P
  let : Fact p.Prime := ⟨hp⟩
  rcases hp.two_le.eq_or_lt with he | he
  · subst p
    exact hc P
  · exact oddSylow h (by omega) P

theorem spectrum_of_two
    (hb : ∀ (H : Type) [Group H] [Fintype H], f H < 7 / 2 →
      ∀ P : Sylow 2 H, ¬IsCyclic P →
      f H = 3 ∨ ∃ k : ℕ, 1 ≤ k ∧ f H = 3 - 1 / 2 ^ k) :
    I ∩ Set.Ico 1 (7 / 2) = {1, 2, 3} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} ∧
      IsLeast (derivedSet I) 3 := by
  apply spectrum_of_nonZ
  intro H g t hn h
  have hc := mt (z_of_cyclic_two h) hn
  obtain ⟨P,hP⟩ := not_forall.mp hc
  exact .inr (.inr (hb H h P hP))

end Gauss
end

section
namespace Gauss.MC
open Subgroup MulAction
open scoped Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G]

theorem centralTwo (hp : IsPGroup 2 G) {H : Subgroup G} [H.Normal] (hn : H ≠ ⊥) :
    ∃ z ∈ H, z ∈ center G ∧ orderOf z = 2 := by
  have hd := (hp.to_subgroup H).card_eq_or_dvd.resolve_left (mt card_eq_one.mp hn)
  let _ : MulDistribMulAction G H :=
    MulDistribMulAction.compHom H (MulAut.conjNormal (H := H))
  obtain ⟨b, hb, h1⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point H hd
    (show (1 : H) ∈ fixedPoints G H by intro g; exact smul_one g)
  have hC : (b : G) ∈ center G := by
    apply mem_center_iff.mpr
    intro g
    have ht : g * (b : G) * g⁻¹ = (b : G) := congrArg Subtype.val (hb g)
    exact mul_inv_eq_iff_eq_mul.mp ht
  have hh : Nontrivial (H ⊓ center G : Subgroup G) :=
    ⟨⟨1, ⟨b, b.property, hC⟩, fun h => h1 (Subtype.ext (congrArg (fun t : (H ⊓ center G : Subgroup G) => t.val) h))⟩⟩
  obtain ⟨z,hz⟩ := primeOrderP Nat.prime_two (hp.to_subgroup (H ⊓ center G))
  exact ⟨z,z.property.1,z.property.2,(Subgroup.orderOf_coe z).trans hz⟩

theorem maximal (hp : IsPGroup 2 G) (hn : ¬IsCyclic G) :
    ∃ A : Subgroup G, A.Normal ∧ IsCyclic A ∧ 2 ∣ Nat.card A ∧
      ∀ K : Subgroup G, K.Normal → IsCyclic K → Nat.card K ≤ Nat.card A := by
  let T := Finset.univ.filter (fun A : Subgroup G => A.Normal ∧ IsCyclic A)
  have ht : (⊥ : Subgroup G) ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, inferInstance, inferInstance⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image T (fun U : Subgroup G => Nat.card U) ⟨_,ht⟩
  obtain ⟨_, hN, hc⟩ := Finset.mem_filter.mp hA
  refine ⟨A,hN,hc,?_,fun K k l => hmax K (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,l⟩)⟩
  have hu : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have h1 : Nat.card G = 1 := by rw [← card_top (G := G), h, card_bot]
    have := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hn inferInstance
  obtain ⟨z,_,hz,ho⟩ := centralTwo hp hu
  have hzN : (zpowers z).Normal := by
    constructor
    intro x hx y
    rw [mem_center_iff.mp (zpowers_le.mpr hz hx) y, mul_inv_cancel_right]
    exact hx
  have he := hmax (zpowers z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzN,inferInstance⟩)
  change Nat.card (zpowers z) ≤ Nat.card A at he
  rw [Nat.card_zpowers, ho] at he
  exact (hp.to_subgroup A).card_eq_or_dvd.resolve_left (by omega)

variable (A : Subgroup G) [A.Normal] [IsCyclic A]

theorem smallAction :
    ∃ J : Subgroup G, J.Normal ∧ A ≤ J ∧ J.index ≤ 2 ∧
      ∀ g ∈ J, ∀ a ∈ A, a^4 = 1 → g*a = a*g := by
  let T := RankTwo.tor A 4
  let B := T.map A.subtype
  have hb : B ≤ A := map_subtype_le _
  have : B.Normal := Z.normal_le_cyclic hb
  let d := MulAut.conjNormal (H := B)
  have ha : ∀ g : G, g ∈ d.ker ↔ ∀ b ∈ B, g*b=b*g := by
    intro g
    rw [MonoidHom.mem_ker]
    constructor
    · intro h b hB
      have he := DFunLike.congr_fun h (⟨b,hB⟩ : B)
      exact mul_inv_eq_iff_eq_mul.mp (show g*b*g⁻¹=b from congrArg Subtype.val he)
    · intro h
      ext b
      exact mul_inv_eq_iff_eq_mul.mpr (h b b.property)
  refine ⟨d.ker, inferInstance, ?_, ?_, ?_⟩
  · intro g hg
    rw [ha]
    intro b hB
    exact congrArg Subtype.val (mul_comm (⟨g,hg⟩ : A) (⟨b,hb hB⟩ : A))
  · have h4 : Nat.card B ≤ 4 := by
      unfold B
      rw [card_map_of_injective A.subtype_injective]
      change Nat.card {x : A // x ^ 4 = 1} ≤ 4
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_pow_eq_one_le (by decide)
    have : IsCyclic B := Subgroup.isCyclic_of_le hb
    rw [index_ker]
    apply le_trans (card_le_of_le (show d.range ≤ ⊤ from le_top))
    rw [card_top, IsCyclic.card_mulAut]
    interval_cases Nat.card B <;> decide
  · intro g hg a ha' h4
    apply (ha g).mp hg a
    exact ⟨⟨a,ha'⟩, show (⟨a,ha'⟩ : A)^4 = 1 from Subtype.ext h4,rfl⟩

theorem outerTwo (hp : IsPGroup 2 G) (hlt : 2 < A.index) :
    ∃ g : G, g ∉ A ∧ g^2 ∈ A ∧
      (∀ a ∈ A, a^4 = 1 → g*a = a*g) ∧
      (∀ y : G, (y*g*y⁻¹) * g⁻¹ ∈ A) := by
  obtain ⟨J,hJ,hle,hj,hc⟩ := smallAction A
  let π := QuotientGroup.mk' A
  have hn : J.map π ≠ ⊥ := by
    intro h
    have ht := (map_eq_bot_iff J).mp h
    rw [show π.ker = A from QuotientGroup.ker_mk' A] at ht
    rw [le_antisymm ht hle] at hj
    omega
  have := hJ.map π (QuotientGroup.mk'_surjective A)
  obtain ⟨_,⟨g,hg,rfl⟩,hz,ho⟩ := centralTwo (hp.to_quotient A) hn
  have hk := QuotientGroup.ker_mk' A
  change π.ker = A at hk
  refine ⟨g,?_,?_, hc g hg, ?_⟩
  · intro h
    have hf : π g = 1 := MonoidHom.mem_ker.mp (hk.symm ▸ h)
    rw [hf, orderOf_one] at ho
    omega
  · exact hk.le (MonoidHom.mem_ker.mpr (by rw [map_pow, ← ho, pow_orderOf_eq_one]))
  · intro y
    apply hk.le
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      mem_center_iff.mp hz (π y), mul_inv_cancel_right, mul_inv_cancel]

end Gauss.MC
end

section
namespace Gauss.MC
open Subgroup
open scoped Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G]

theorem noInvertedFour (hp : IsPGroup 2 G) (s : MulAut G)
    (hf : ∀ a : G, a^4 = 1 → s a = a) {a : G} (ha : s a = a⁻¹) : a^2 = 1 := by
  obtain ⟨k, hk⟩ := hp.exists_orderOf_eq_pow a
  rcases k with _ | _ | k
  · rw [pow_zero, orderOf_eq_one_iff] at hk
    rw [hk, one_pow]
  · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hk]; decide)
  let b := a ^ (2 ^ k)
  have hb : b ^ 4 = 1 := by
    unfold b
    rw [← pow_mul, show 2 ^ k * 4 = 2 ^ (k+2) by rw [pow_add]; rfl,
      ← hk, pow_orderOf_eq_one]
  have h1 : b * b = 1 := by
    have he : b = b⁻¹ := (hf b hb).symm.trans (by unfold b;rw [map_pow,ha,inv_pow])
    exact mul_eq_one_iff_eq_inv.mpr he
  rw [← pow_two] at h1
  have h2 : orderOf a ∣ 2 ^ k * 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact h1)
  rw [hk, ← pow_succ, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at h2
  omega

variable (A : Subgroup G) [A.Normal] [IsCyclic A]

noncomputable def norm (g : G) : A →* A :=
  (MonoidHom.id A) * (MulAut.conjNormal g : MulAut A).toMonoidHom

theorem norm_val (g : G) (b : A) :
    (norm A g b : G) = b.val * (g*b.val*g⁻¹) := rfl

theorem sq_norm (g : G) (b : A) :
    ((b : G) * g) ^ 2 = (norm A g b : G) * g ^ 2 := by
  rw [norm_val, pow_two, pow_two]
  group

theorem norm_ker (hp : IsPGroup 2 G) (g : G)
    (hf : ∀ a ∈ A, a^4 = 1 → g*a = a*g) :
    (norm A g).ker ≤ RankTwo.tor A 2 := by
  intro a ha
  have he : a * MulAut.conjNormal g a = 1 := MonoidHom.mem_ker.mp ha
  apply noInvertedFour (hp.to_subgroup A) (MulAut.conjNormal g) _
    (eq_inv_of_mul_eq_one_right he)
  intro b hb
  apply Subtype.ext
  exact mul_inv_eq_iff_eq_mul.mpr (hf _ b.property (congrArg Subtype.val hb))

theorem norm_square (hp : IsPGroup 2 G) (g : G)
    (hf : ∀ a ∈ A, a^4 = 1 → g*a = a*g) (h2 : 2 ∣ Nat.card A)
    (a : A) : a ^ 2 ∈ (norm A g).range := by
  let s := norm A g
  have hn : Nat.card s.ker ≤ 2 := by
    simpa only [RankTwo.cardTor (by decide : 0 < 2) h2] using
      card_le_of_le (norm_ker A hp g hf)
  have hr : s.range.index = Nat.card s.ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := s.range))
    rw [index_mul_card, mul_comm, ← index_ker, index_mul_card]
  have hd : s.range.index ∣ 2 := by
    have hl : 0 < s.range.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    rw [hr] at hl ⊢
    interval_cases Nat.card s.ker <;> decide
  obtain ⟨m,hm⟩ := hd
  rw [hm,pow_mul]
  exact s.range.pow_mem (s.range.pow_index_mem a) _

end Gauss.MC
end

section
namespace Gauss.MC
open Subgroup
open scoped Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G]
variable (A : Subgroup G) [A.Normal] [IsCyclic A]

theorem normal_join {g : G} (hz : ∀ y : G, (y*g*y⁻¹)*g⁻¹ ∈ A) :
    (A ⊔ zpowers g).Normal := by
  constructor
  intro a ha y
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup_of_normal_left.mp ha
  have hg : y * g * y⁻¹ ∈ A ⊔ zpowers g := by
    have h := mul_mem_sup (hz y) (mem_zpowers g)
    simpa using h
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hc
  change MulAut.conj y (b * g ^ k) ∈ A ⊔ zpowers g
  rw [map_mul, map_zpow]
  exact (A ⊔ zpowers g).mul_mem (mem_sup_left (Subgroup.Normal.conj_mem (H := A) inferInstance b hb y))
    ((A ⊔ zpowers g).zpow_mem hg _)

theorem maximal_ge (hp : IsPGroup 2 G)
    (hmax : ∀ K : Subgroup G, K.Normal → IsCyclic K → Nat.card K ≤ Nat.card A)
    {g : G} (hs : g ^ 2 ∈ A) (hz : ∀ y : G, (y*g*y⁻¹)*g⁻¹ ∈ A) :
    orderOf g ≤ Nat.card A := by
  by_contra! h
  obtain ⟨m,hm⟩ := (hp.to_subgroup A).exists_card_eq
  obtain ⟨n,hn⟩ := hp.exists_orderOf_eq_pow g
  rw [hm, hn, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at h
  have hk : zpowers (g^2) = A := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr hs)
    rw [Nat.card_zpowers, orderOf_pow, hn, hm,
      Nat.gcd_eq_right (dvd_pow_self 2 (by omega))]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) h)
  have ha : A ≤ zpowers g := by
    rw [← hk]
    exact zpowers_le.mpr (pow_mem (mem_zpowers _) _)
  have hh := normal_join A hz
  rw [sup_eq_right.mpr ha] at hh
  have hmax' := hmax _ hh (show IsCyclic (zpowers g) by infer_instance)
  rw [Nat.card_zpowers, hn, hm, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hmax'
  omega

end Gauss.MC
end

section
namespace Gauss
open Subgroup MC
open scoped Classical IsMulCommutative

section
variable {G : Type*} [Group G] [Fintype G]
variable (A : Subgroup G) [A.Normal] [IsCyclic A]

theorem MC.adjustAny (hp : IsPGroup 2 G) (h2 : 2 ∣ Nat.card A)
    (hmax : ∀ K : Subgroup G, K.Normal → IsCyclic K → Nat.card K ≤ Nat.card A)
    (hex : ∃ g : G, g ∉ A ∧ g^2 ∈ A ∧
      (∀ a ∈ A, a^4 = 1 → g*a = a*g) ∧
      (∀ y : G, (y*g*y⁻¹) * g⁻¹ ∈ A)) :
    ∃ x : G, x ∉ A ∧ x^2 = 1 ∧
      (∀ a ∈ A, a^4 = 1 → x*a = a*x) ∧ (∀ y : G, (y*x*y⁻¹)*x⁻¹ ∈ A) := by
  obtain ⟨g,hn,hs,hf,hz⟩ := hex
  obtain ⟨a, ha⟩ := A.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
  obtain ⟨n,han⟩ := (hp.to_subgroup A).exists_card_eq
  rcases n with _ | n
  · rw [han] at h2; exact False.elim (by norm_num at h2)
  have ho : orderOf a = 2^(n+1) := by rw [← Nat.card_zpowers, ha, han]
  have hg : orderOf g ∣ orderOf a := by
    have hl := maximal_ge A hp hmax hs hz
    obtain ⟨m,hm⟩ := hp.exists_orderOf_eq_pow g
    rw [hm, han, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hl
    rw [hm, ho]
    exact pow_dvd_pow 2 hl
  obtain ⟨b,hb,he⟩ := root_of_maximal Nat.prime_two ho hg (by rwa [ha])
  let t : A := ⟨b,ha.le hb⟩
  obtain ⟨u,hu⟩ := norm_square A hp g hf h2 t⁻¹
  have hu' : (norm A g u : G) = (g ^ 2)⁻¹ := by
    rw [hu, Subgroup.coe_pow, Subgroup.coe_inv, inv_pow]
    change (b ^ 2)⁻¹ = _
    rw [he]
  refine ⟨(u : G)*g, ?_, by rw [sq_norm, hu', inv_mul_cancel], ?_, ?_⟩
  · intro hh
    exact hn (by simpa using A.mul_mem (A.inv_mem u.property) hh)
  · intro c hc hc4
    have huC : (u : G)*c=c*(u : G) := congrArg Subtype.val (mul_comm u (⟨c,hc⟩ : A))
    rw [mul_assoc, hf c hc hc4, ← mul_assoc, huC, mul_assoc]
  · intro y
    have hh := A.mul_mem (A.mul_mem (Subgroup.Normal.conj_mem (H := A) inferInstance (u : G) u.property y) (hz y))
      (A.inv_mem u.property)
    convert hh using 1
    group

end

variable {P : Type*} [Group P] [Fintype P]

theorem MC.notCentral (hp : IsPGroup 2 P)
    (hno : ∀ B : Subgroup P, B.Normal → (∀ a : B, a^2=1) → Nat.card B = 4 → False)
    (A : Subgroup P) [A.Normal] [IsCyclic A] (h2 : 2 ∣ Nat.card A)
    (hmax : ∀ K : Subgroup P, K.Normal → IsCyclic K → Nat.card K ≤ Nat.card A)
    (hex : ∃ g : P, g ∉ A ∧ g^2 ∈ A ∧
      (∀ a ∈ A, a^4 = 1 → g*a = a*g) ∧
      (∀ y : P, (y*g*y⁻¹) * g⁻¹ ∈ A)) : False := by
  obtain ⟨x,hx,hx2,hc,hz⟩ := adjustAny A hp h2 hmax hex
  let Z := (RankTwo.tor A 2).map A.subtype
  have hZA : Z ≤ A := map_subtype_le _
  have hZ : Z.Normal := Gauss.Z.normal_le_cyclic hZA
  have hCZ : IsCyclic Z := Subgroup.isCyclic_of_le hZA
  have hZ2 : Nat.card Z = 2 := by
    unfold Z
    rw [card_map_of_injective A.subtype_injective, RankTwo.cardTor (by decide) h2]
  have hZp : ∀ z ∈ Z, z ^ 2 = 1 := by
    rintro _ ⟨z,hz',rfl⟩
    exact congrArg Subtype.val (RankTwo.mem_tor.mp hz')
  have hcx : ∀ z ∈ Z, x*z = z*x := fun z hz' =>
    hc z (hZA hz') (by rw [show 4 = 2*2 by decide, pow_mul, hZp z hz', one_pow])
  have hnorm : (Z ⊔ zpowers x).Normal := by
    apply normal_join Z
    intro y
    let b : A := ⟨y*x*y⁻¹*x⁻¹,hz y⟩
    have he : (b : P) * x = MulAut.conj y x := inv_mul_cancel_right (y*x*y⁻¹) x
    have hs : ((b : P)*x)^2 = 1 := by rw [he, ← map_pow, hx2, map_one]
    rw [sq_norm, hx2, mul_one] at hs
    have hm : b ∈ (MC.norm A x).ker := MonoidHom.mem_ker.mpr (Subtype.ext hs)
    exact ⟨b,norm_ker A hp x hc hm,rfl⟩

  have hz4 := Two.card_double (A := Z) (x := x) (by rw [Z.normalizer_eq_top]; trivial)
    (fun h => hx (hZA h)) (by rw [hx2]; exact Z.one_mem)
  rw [hZ2] at hz4
  exact hno _ hnorm (Two.exp_double (mem_centralizer_iff.mpr (fun z hz' => (hcx z hz').symm))
    (fun z => Subtype.ext (hZp z z.property)) hx2) hz4

theorem MC.indexTwo (hp : IsPGroup 2 P) (hn : ¬IsCyclic P)
    (hno : ∀ B : Subgroup P, B.Normal → (∀ a : B, a^2=1) → Nat.card B = 4 → False) :
    ∃ A : Subgroup P, A.Normal ∧ IsCyclic A ∧ 2 ∣ Nat.card A ∧ A.index = 2 ∧
      ∀ x ∉ A, ∃ t ∈ A, t^4 = 1 ∧ x*t ≠ t*x := by
  obtain ⟨A,hN,hC,h2,hmax⟩ := MC.maximal hp hn
  have hne : A ≠ ⊤ := by
    intro he
    subst A
    exact hn (isCyclic_of_surjective (topEquiv (G := P)) topEquiv.surjective)
  have h0 : A.index ≠ 0 := index_ne_zero_of_finite
  have h1 : A.index ≠ 1 := mt index_eq_one.mp hne

  have hi : A.index = 2 := by
    by_contra hk
    exact notCentral hp hno A h2 hmax (outerTwo A hp (by omega))
  refine ⟨A,hN,hC,h2,hi,?_⟩
  intro x hx
  by_contra! hf
  refine notCentral hp hno A h2 hmax ⟨x,hx,by rw [← hi]; exact A.pow_index_mem _,hf,?_⟩
  have hcard : Nat.card (P ⧸ A) = 2 := hi
  have hq := isCyclic_of_prime_card (p := 2) hcard
  intro y
  rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_comm (QuotientGroup.mk' A y), mul_inv_cancel_right, mul_inv_cancel]

end Gauss
end

section
namespace Gauss.MC
open Subgroup
open scoped Classical IsMulCommutative
variable {G : Type*} [Group G] [Fintype G]

theorem tor_le [IsCyclic G] {t v : G} {d : ℕ} (ht : orderOf t = d)
    (hv : v ^ d = 1) : v ∈ zpowers t := by
  have he : zpowers t = RankTwo.tor G d := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr (RankTwo.mem_tor.mpr (by rw [← ht, pow_orderOf_eq_one])))
    rw [Nat.card_zpowers, ← ht, RankTwo.cardTor (orderOf_pos t) (orderOf_dvd_natCard t)]
  rw [he]
  exact hv

theorem fixed_two [IsCyclic G] (s : MulAut G) {t : G} (ht : t ^ 2 = 1) : s t = t := by
  by_cases hn : t = 1
  · simp [hn]
  have ho := orderOf_eq_prime ht hn
  have hm := tor_le ho (show s t ^ 2 = 1 by rw [← map_pow, ht, map_one])
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  rw [Finset.mem_range, ho] at hk
  interval_cases k
  · exact False.elim (hn (s.injective (by rw [← he, pow_zero, map_one])))
  · simpa using he.symm

theorem inversion_four [IsCyclic G] (s : MulAut G) {t : G}
    (ht : t^4=1) (hne : s t ≠ t) : orderOf t = 4 ∧ s t = t⁻¹ := by
  have h2 : t^2 ≠ 1 := fun h => hne (fixed_two s h)
  have ho : orderOf t = 4 := by
    have hd := orderOf_dvd_of_pow_eq_one ht
    have hh := mt orderOf_dvd_iff_pow_eq_one.mp h2
    have hl := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases orderOf t <;> first | rfl | contradiction
  have hm := tor_le ho (show s t ^ 4 = 1 by rw [← map_pow, ht, map_one])
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hm)
  rw [Finset.mem_range, ho] at hk
  refine ⟨ho,?_⟩
  have hh : (s t)^2 ≠ 1 := by rw [← map_pow, ne_eq, EmbeddingLike.map_eq_one_iff]; exact h2
  rw [← he] at hh ⊢
  interval_cases k
  · simp at hh
  · exact False.elim (hne (by simpa using he.symm))
  · rw [← pow_mul] at hh; exact False.elim (hh ht)
  · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ht)

theorem fixed_small [IsCyclic G] (hp : IsPGroup 2 G) (s : MulAut G)
    {t : G} (ht : orderOf t = 4) (hne : s t ≠ t) {a : G} (ha : s a = a) :
    a = 1 ∨ a = t^2 := by
  have h : a^2 = 1 := by
    obtain ⟨k,hk⟩ := hp.exists_orderOf_eq_pow a
    rcases k with _ | _ | k
    · rw [pow_zero, orderOf_eq_one_iff] at hk; rw [hk, one_pow]
    · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hk];decide)
    have h4 : orderOf (a ^ (2^k)) = 4 := by
      rw [orderOf_pow, hk, Nat.gcd_eq_right (pow_dvd_pow 2 (by omega)),
        pow_add 2 k 2, Nat.mul_div_cancel_left _ (by positivity)]
      rfl
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (tor_le h4 (show t^4=1 by rw [← ht, pow_orderOf_eq_one]))
    exact False.elim (hne (by rw [← hi, map_zpow, map_pow, ha]))
  have h2 : orderOf (t^2) = 2 := by rw [orderOf_pow, ht];decide
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (tor_le h2 h))
  rw [Finset.mem_range, h2] at hi
  interval_cases i
  · left; simpa using he.symm
  · right; simpa using he.symm

end Gauss.MC
end

section
namespace Gauss.MC
open Subgroup
open scoped Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G]

def Outside (A : Subgroup G) := ∀ x ∉ A, ∃ t ∈ A, t^4 = 1 ∧ x*t ≠ t*x

theorem step (hp : IsPGroup 2 G) {A : Subgroup G} [A.Normal] [IsCyclic A]
    (hi : A.index = 2) (hf : Outside A) {x : G} (hx : x ∉ A) :
    ∃ t ∈ A, orderOf t = 4 ∧ x * t ≠ t * x ∧ x*t*x⁻¹=t⁻¹ ∧ (x^2=1 ∨ x^2=t^2) := by
  obtain ⟨t,ht,h4,hnt⟩ := hf x hx
  let T : A := ⟨t,ht⟩
  let s : MulAut A := MulAut.conjNormal x
  have hne : s T ≠ T := fun h => hnt (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val h))
  obtain ⟨ho,hc⟩ := inversion_four s (t := T) (Subtype.ext h4) hne
  have hxs : x^2 ∈ A := by rw [← hi]; exact A.pow_index_mem _
  have hm : s (⟨x^2,hxs⟩ : A) = ⟨x^2,hxs⟩ := by
    apply Subtype.ext
    change x * x^2 * x⁻¹ = x^2
    group
  refine ⟨t,ht,(Subgroup.orderOf_coe T).trans ho,hnt,congrArg Subtype.val hc,?_⟩
  exact (fixed_small (hp.to_subgroup A) s ho hne hm).imp
    (congrArg Subtype.val) (congrArg Subtype.val)

theorem blocks (hp : IsPGroup 2 G) {A : Subgroup G} [A.Normal] [IsCyclic A]
    (hi : A.index = 2) (hf : Outside A) {x : G} (hx : x ∉ A) :
    ∃ H : Subgroup G, x ∈ H ∧ Nat.card H = 8 ∧ ¬IsCyclic H ∧
    (Nonempty (H ≃* Q8.Q) ∨
    (x^2 = 1 ∧ 8 ≤ Nat.card (MulAut H) ∧
      ∃ E : Subgroup G, x ∈ E ∧ Nat.card E = 4 ∧ ∀ a : E, a^2=1)) := by
  obtain ⟨t,ht,ho,hn,hc,hs⟩ := step hp hi hf hx
  have htA : zpowers t ≤ A := zpowers_le.mpr ht
  have hT := Gauss.Z.normal_le_cyclic htA
  have h2 : x^2 ∈ zpowers t := by
    rcases hs with h|h
    · rw [h]; exact one_mem _
    · rw [h]; exact pow_mem (mem_zpowers _) _
  let H := zpowers t ⊔ zpowers x
  have hH : Nat.card H = 8 := by
    unfold H
    rw [Two.card_double (by rw [(zpowers t).normalizer_eq_top]; trivial)
        (fun h => hx (htA h)) h2, Nat.card_zpowers, ho]
  let X : H := ⟨x,mem_sup_right (mem_zpowers _)⟩
  let T : H := ⟨t,mem_sup_left (mem_zpowers _)⟩
  refine ⟨H,X.property,hH,fun h => hn (congrArg Subtype.val (mul_comm X T)),?_⟩
  rcases hs with hs|hs
  · right
    let Z := zpowers (t^2)
    let E := Z ⊔ zpowers x
    have hz : Z ≤ zpowers t := zpowers_le.mpr (pow_mem (mem_zpowers _) _)
    have hz2 : Nat.card Z = 2 := by unfold Z; rw [Nat.card_zpowers, orderOf_pow,ho]; decide
    have : Z.Normal := Gauss.Z.normal_le_cyclic (hz.trans htA)
    have he4 : Nat.card E = 4 := by
      unfold E
      rw [Two.card_double (by rw [Z.normalizer_eq_top]; trivial) (fun h => hx (htA (hz h)))
        (by rw [hs];exact Z.one_mem),hz2]
    have hzpow : ∀ a : Z, a^2=1 := by
      intro a
      have ha : a ^ Nat.card Z = 1 := pow_card_eq_one'
      rwa [hz2] at ha
    have he : ∀ a : E, a^2=1 := by
      apply Two.exp_double _ _ hs
      · apply mem_centralizer_iff.mpr
        intro a ha
        exact (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val
          (fixed_two (MulAut.conjNormal x : MulAut Z) (t := ⟨a,ha⟩)
          (hzpow _)))).symm
      · exact hzpow
    refine ⟨hs,?_,E,mem_sup_right (mem_zpowers _),he4,he⟩
    have hle : E ≤ H := sup_le_sup_right hz _
    have hd : Nat.card (E.subgroupOf H) = 4 := (Nat.card_congr
      (subgroupOfEquivOfLe hle).toEquiv).trans he4
    have hd2 : ∀ a : E.subgroupOf H, a^2=1 := by
      intro a
      exact Subtype.ext (Subtype.ext (congrArg (fun a : E => a.val) (he ⟨a.val,a.property⟩)))
    have hind : (E.subgroupOf H).index = 2 := by
      have h := (E.subgroupOf H).index_mul_card
      rw [hH, hd] at h
      omega
    have := normal_of_index_eq_two hind
    have h := Two.ext_lower (hp.to_subgroup H) hd2 hd (Two.gen_at_two hind) (by omega)
    rw [hind] at h
    exact h
  · left
    apply quat hH ((Subgroup.orderOf_coe T).symm.trans ho) (x := X) _ (Subtype.ext hc) (Subtype.ext hs)
    intro hm
    obtain ⟨i,he⟩ := mem_zpowers_iff.mp hm
    exact hx (by simpa only [show x = (X : G) from rfl, ← he, Subgroup.coe_zpow] using A.zpow_mem ht i)

end Gauss.MC
end

section
namespace Gauss.MC
open Subgroup Finset
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] {E : Subgroup G} [E.Normal]

noncomputable abbrev pre (E : Subgroup G) [E.Normal] (H : Subgroup (G ⧸ E)) :=
  H.comap (QuotientGroup.mk' E)

theorem sub_pre (H : Subgroup (G ⧸ E)) : E ≤ pre E H := by
  intro x hx
  exact (show QuotientGroup.mk' E x ∈ H by
    rw [show QuotientGroup.mk' E x = 1 from MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' E).ge hx)]
    exact H.one_mem)

theorem pre_equiv (H : Subgroup (G ⧸ E)) :
    Nonempty ((pre E H ⧸ E.subgroupOf (pre E H)) ≃* H) := by
  let K := pre E H
  let d : K →* H := ((QuotientGroup.mk' E).comp K.subtype).codRestrict H (fun x => x.property)
  have hk : E.subgroupOf K = d.ker := by
    ext x
    rw [mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
    change (x : G) ∈ E ↔ QuotientGroup.mk' E x.val = 1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  have hs : Function.Surjective d := by
    intro y
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective E y.val
    exact ⟨⟨x,show QuotientGroup.mk' E x ∈ H by rw [hx];exact y.property⟩,Subtype.ext hx⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivOfSurjective d hs)⟩

noncomputable def extra (E : Subgroup G) [E.Normal] (H : Subgroup (G ⧸ E)) : ℝ :=
  if IsCyclic H then 0 else mass (pre E H)

omit [Fintype G] in
theorem extra_pos (H : Subgroup (G ⧸ E)) : 0 ≤ extra E H := by
  unfold extra; split
  · exact le_rfl
  · exact mass_nonneg _

theorem extra_sum (E : Subgroup G) [E.Normal] :
    (∑ K ∈ extensions E, mass K) + (∑ H, extra E H) ≤ ∑ K : Subgroup G, mass K := by
  let S := univ.filter (fun H : Subgroup (G ⧸ E) => ¬ IsCyclic H)
  have he : ∑ H, extra E H = ∑ K ∈ S.image (pre E), mass K := by
    have hinj : Function.Injective (pre E) := by
      intro B C h
      have := congrArg (Subgroup.map (QuotientGroup.mk' E)) h
      simpa only [pre,map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective E)] using this
    rw [sum_image hinj.injOn]
    unfold S
    rw [sum_filter]
    simp [extra,ite_not]
  have hd : Disjoint (extensions E) (S.image (pre E)) := by
    rw [disjoint_left]
    intro K hk hK
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hK
    obtain ⟨x,_,hx⟩ := (mem_extensions_iff _ _).mp hk
    apply (mem_filter.mp hH).2
    have hh := congrArg (Subgroup.map (QuotientGroup.mk' E)) hx
    rw [pre,map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective E), Subgroup.map_sup,
      MonoidHom.map_zpowers, (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' E).ge, bot_sup_eq] at hh
    rw [hh]; infer_instance
  rw [he, ← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun K _ _ => mass_nonneg K)

end Gauss.MC
end

section
namespace Gauss.MC
open Subgroup Finset
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

theorem outside_size {X : Type*} [Fintype X] (P : X → Prop) :
    Nat.card {x : X // ¬ P x} = Nat.card X - Nat.card {x : X // P x} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

theorem bound_outside {A : Subgroup G} [A.Normal] (hi : A.index = 2) (H : Subgroup G) :
    2 * ((univ.filter fun x : G => x ∉ A).filter fun x => x ∈ H).card ≤ Nat.card H := by
  have hrel : (A.subgroupOf H).index ≤ 2 :=
    Nat.le_of_dvd (by decide) (hi ▸ (relIndex_dvd_index_of_normal (H := A) (K := H)))
  have h := Nat.mul_le_mul_right (Nat.card (A.subgroupOf H)) hrel
  rw [index_mul_card] at h
  have he : ((univ.filter fun x : G => x ∉ A).filter fun x => x ∈ H).card =
      Nat.card {x : H // x.val ∉ A} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine ⟨fun x => ⟨⟨x.val, (mem_filter.mp x.property).2⟩,
      (mem_filter.mp (mem_filter.mp x.property).1).2⟩,
      fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,x.property⟩,x.val.property⟩⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [he, outside_size (fun x : H => x.val ∈ A)]
  change 2 * (Nat.card H - Nat.card (A.subgroupOf H)) ≤ Nat.card H
  omega

noncomputable def share (w : Subgroup G → ℝ) (x : G) (H : Subgroup G) : ℝ :=
  if x ∈ H then 2 * w H / Nat.card H else 0

omit [Fintype G] in
theorem pos_share {w : Subgroup G → ℝ} (hw : ∀ H, 0 ≤ w H) (x : G) (H : Subgroup G) :
    0 ≤ share w x H := by
  unfold share
  have := hw H
  split <;> positivity

theorem count {A : Subgroup G} [A.Normal] (hi : A.index = 2)
    {w : Subgroup G → ℝ} (hw : ∀ H, 0 ≤ w H)
    (h : ∀ x ∉ A, 5 ≤ ∑ H : Subgroup G, share w x H) :
    (5/2 : ℝ) * Nat.card G ≤ ∑ H, w H := by
  let V := univ.filter (fun x : G => x ∉ A)
  have hv : 2 * V.card = Nat.card G := by
    have ht := A.index_mul_card
    rw [hi] at ht
    have he : V.card = Nat.card {x : G // x ∉ A} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [he, outside_size (fun x : G => x ∈ A)]
    change 2 * (Nat.card G - Nat.card A) = Nat.card G
    omega
  calc
    _ = ∑ _x ∈ V, (5 : ℝ) := by rw [← hv, sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ x ∈ V, ∑ H : Subgroup G, share w x H :=
      sum_le_sum fun x hx => h x (mem_filter.mp hx).2
    _ = ∑ H : Subgroup G, ∑ x ∈ V, share w x H := sum_comm
    _ ≤ ∑ H, w H := by
      apply sum_le_sum
      intro H _
      simp only [share, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply (div_le_iff₀ (by exact_mod_cast (Nat.card_pos (α := H)) : (0 : ℝ) < Nat.card H)).mpr
      have hh : 2 * ((V.filter (· ∈ H)).card : ℝ) ≤ Nat.card H := by exact_mod_cast bound_outside hi H
      nlinarith [mul_le_mul_of_nonneg_left hh (hw H)]

end Gauss.MC
end

section
namespace Gauss.MC
open Subgroup Finset OMA.S_gauss_group_values_below_seven_halves
open scoped Classical
variable {G : Type*} [Group G] [Fintype G]

theorem bound (hp : IsPGroup 2 G) (hn : ¬ IsCyclic G)
    (hno : ∀ B : Subgroup G, B.Normal → (∀ a : B, a^2=1) → Nat.card B = 4 → False)
    {w : Subgroup G → ℝ} (hw : ∀ H, 0 ≤ w H)
    (hq : ∀ H : Subgroup G, ¬IsCyclic H → Nonempty (H ≃* Q8.Q) → 20 ≤ w H)
    (hd : ∀ E H : Subgroup G, Nat.card E = 4 → (∀ a : E, a^2=1) →
      ¬IsCyclic H → 8 ≤ Nat.card (MulAut H) → 20 ≤ 2 * w E + w H) :
    (5/2 : ℝ) * Nat.card G ≤ ∑ H, w H := by
  obtain ⟨A,hN,hC,_,hi,hf⟩ := indexTwo hp hn hno
  apply count hi hw
  intro x hx
  obtain ⟨H,hxH,hH,hnH,h⟩ := blocks hp hi hf hx
  rcases h with h|⟨_,ha,E,hxE,hE,he⟩
  · apply le_trans _ (single_le_sum (f := share w x) (fun i _ => pos_share hw x i) (mem_univ H))
    rw [share,if_pos hxH,hH]
    norm_num
    linarith [hq H hnH h]
  have hne : E ≠ H := fun he' => by rw [he',hH] at hE; contradiction
  have hu : ∑ K ∈ ({E,H} : Finset (Subgroup G)), share w x K ≤ ∑ K, share w x K :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos_share hw x i)
  apply le_trans _ hu
  rw [sum_pair hne,share, share,if_pos hxH,if_pos hxE,hE,hH]
  norm_num
  linarith [hd E H hE he hnH ha]

theorem planar (hp : IsPGroup 2 G) (hn : ¬ IsCyclic G) (h : f G < 7/2) :
    ∃ E : Subgroup G, E.Normal ∧ (∀ a : E, a^2=1) ∧ Nat.card E = 4 := by
  by_contra! hno
  have hu := bound hp hn (fun B hB he hc => hno B hB he hc) mass_nonneg
    (fun H nh ⟨e⟩ => by rw [mass,if_neg nh,Q8.aut_eq e.symm];norm_num)
    (fun E H hE he nh ha => by
      have hnc := elemNotCyclic (E := E) (by rw [hE];decide) he (by decide)
      have hab := IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card E = 2 ^ 2 from hE)
      have hA : Nat.card (MulAut E) = 6 := elemAutPlane Nat.prime_two hab he hE
      rw [mass,mass,if_neg nh,if_neg hnc,hA]
      exact_mod_cast (show 20 ≤ 2 * 6 + Nat.card (MulAut H) by omega))
  rw [sum_mass] at hu
  have hpos : (0:ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  nlinarith

end Gauss.MC
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] {E F : Subgroup G}

/-- The preimage of a Klein four in the quotient by the group of involutions. -/
structure Layer (E F : Subgroup G) : Prop where
  hp : IsPGroup 2 G
  exp : ∀ a : E, a ^ 2 = 1
  four : Nat.card E = 4
  clean : ∀ g : G, g ^ 2 = 1 → g ∈ E
  le : E ≤ F
  square : ∀ g ∈ F, g ^ 2 ∈ E
  size : Nat.card F = 16

namespace Layer

theorem square_one (T : Layer E F) {g : G} (hg : g ∈ E) : g ^ 2 = 1 :=
  congrArg Subtype.val (T.exp ⟨g,hg⟩)

theorem fourth (T : Layer E F) {g : G} (hg : g ∈ F) : g ^ 4 = 1 := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
  exact T.square_one (T.square g hg)

variable [Fintype G] [E.Normal]

theorem central (T : Layer E F) : F ≤ centralizer (E : Set G) :=
  fun g hg => centralizes T.hp T.exp T.four T.clean (T.square g hg)

theorem comm (T : Layer E F) {x y : G} (hx : x ∈ E) (hy : y ∈ F) :
    Commute x y := mem_centralizer_iff.mp (T.central hy) x hx

theorem quotient_card (T : Layer E F) : Nat.card (F.map (QuotientGroup.mk' E)) = 4 := by
  let π := QuotientGroup.mk' E
  let V := F.map π
  have hpre : V.comap π = F := by
    unfold V π
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr T.le]
  have hi : V.index = F.index := by
    rw [← V.index_comap_of_surjective (QuotientGroup.mk'_surjective E)]
    exact congrArg Subgroup.index hpre
  have h := V.index_mul_card
  rw [hi, ← index_eq_card] at h
  have he := E.index_mul_card.trans F.index_mul_card.symm
  rw [T.four,T.size] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := F)))
  change F.index * Nat.card V = _
  omega

theorem square_comm (T : Layer E F) (g : G) {e : G} (he : e ∈ E) :
    Commute (g ^ 2) e := by
  have ha := (action T.hp T.exp T.four).torsion g
  rw [← map_pow] at ha
  have h : g ^ 2 * e * (g ^ 2)⁻¹ = e :=
    congrArg Subtype.val (DFunLike.congr_fun ha (⟨e, he⟩ : E))
  exact mul_inv_eq_iff_eq_mul.mp h

variable [F.Normal]

theorem square_comm_mod (T : Layer E F) (g : G) {f : G} (hf : f ∈ F) :
    g ^ 2 * f * (g ^ 2)⁻¹ / f ∈ E := by
  let π := QuotientGroup.mk' E
  let V := F.map π
  have hn : V.Normal := Normal.map inferInstance π (QuotientGroup.mk'_surjective E)
  have hv : ∀ a : V, a ^ 2 = 1 := by
    rintro ⟨_, x, hx, rfl⟩
    apply Subtype.ext
    change π x ^ 2 = 1
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact T.square x hx
  have ha := (action (T.hp.to_quotient E) hv T.quotient_card).torsion (π g)
  rw [← map_pow] at ha
  let v : V := ⟨π f, f,hf,rfl⟩
  have h : π g ^ 2 * π f * (π g ^ 2)⁻¹ = π f :=
    congrArg Subtype.val (DFunLike.congr_fun ha v)
  have hker : π.ker = E := QuotientGroup.ker_mk' E
  apply hker.le
  rw [MonoidHom.mem_ker, map_div, div_eq_one, map_mul, map_mul, map_inv, map_pow]
  exact h

theorem alpha_four (T : Layer E F) (g : G) :
    (MulAut.conjNormal g : MulAut F) ^ 4 = 1 := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, ← map_pow, sq]
  apply MulEquiv.ext
  intro f
  let a : MulAut G := MulAut.conj (g ^ 2)
  let d := a f.val / f.val
  have hd : d ∈ E := T.square_comm_mod g f.property
  have had : a d = d := by
    rw [show a = MulAut.conj (g ^ 2) from rfl, MulAut.conj_apply, (T.square_comm g hd).eq,
      mul_inv_cancel_right]
  have hdf : a f.val = d * f.val := (div_mul_cancel _ _).symm
  apply Subtype.ext
  change a (a f.val) = f.val
  rw [hdf, map_mul, had, hdf, ← mul_assoc, ← sq, T.square_one hd, one_mul]

end Layer
end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E F K : Subgroup G}

omit [Fintype G] in
/-- The layer hypotheses persist on restriction to any overgroup of F. -/
theorem Layer.restrict (T : Layer E F) (hK : F ≤ K) :
    Layer (E.subgroupOf K) (F.subgroupOf K) := by
  let e := subgroupOfEquivOfLe (T.le.trans hK)
  refine ⟨T.hp.to_subgroup _, ?_, (Nat.card_congr e.toEquiv).trans T.four, ?_, ?_,
    ?_, (Nat.card_congr (subgroupOfEquivOfLe hK).toEquiv).trans T.size⟩
  · intro a
    apply e.injective
    rw [map_pow,T.exp,map_one]
  · exact fun g hg => T.clean g (congrArg Subtype.val hg)
  · exact fun _ h => T.le (mem_subgroupOf.mp h)
  exact fun g hg => T.square g (mem_subgroupOf.mp hg)

theorem Layer.noncyclic (T : Layer E F) (hK : F ≤ K) : ¬ IsCyclic K := by
  intro h
  have R := T.restrict hK
  have hc : IsCyclic (E.subgroupOf K) := inferInstance
  exact elemNotCyclic (by rw [R.four]; decide) R.exp (by decide) hc

theorem Layer.sixteen (T : Layer E F) [E.Normal] : 16 ≤ Nat.card (MulAut F) := by
  have R := T.restrict (le_refl F)
  exact Two.sixteen R.hp R.exp R.four R.clean (fun g => T.square _ g.property) T.size

variable [E.Normal]

theorem preimage_card (D : Subgroup (G ⧸ E)) :
    Nat.card (D.comap (QuotientGroup.mk' E)) = Nat.card E * Nat.card D := by
  have h := (D.comap (QuotientGroup.mk' E)).index_mul_card
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective E)] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := D)))
  rw [h, mul_left_comm, index_mul_card, ← index_eq_card, card_mul_index]

theorem layer_of_quot (hp : IsPGroup 2 G) (h : f G < 7/2)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (D : Subgroup (G ⧸ E)) (hd : ∀ a : D, a ^ 2 = 1) (hd4 : Nat.card D = 4) :
    Layer E (D.comap (QuotientGroup.mk' E)) := by
  refine ⟨hp, he, hr, unique hp h he hr, ?_, ?_, ?_⟩
  · exact (QuotientGroup.ker_mk' E).symm.le.trans (ker_le_comap _ D)
  · intro g hg
    rw [← QuotientGroup.ker_mk' E, MonoidHom.mem_ker, map_pow]
    exact congrArg Subtype.val (hd ⟨_, mem_comap.mp hg⟩)
  rw [preimage_card, hr, hd4]

theorem map_cyclic (hK : K ∈ extensions E) : IsCyclic (K.map (QuotientGroup.mk' E)) := by
  obtain ⟨x,_,rfl⟩ := (mem_extensions_iff E K).mp hK
  have hk : E.map (QuotientGroup.mk' E) = ⊥ :=
    (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' E).symm.le
  rw [Subgroup.map_sup, hk, bot_sup_eq, MonoidHom.map_zpowers]
  infer_instance

theorem disjoint_over (D : Subgroup (G ⧸ E)) (hn : ¬ IsCyclic D)
    (hF : F = D.comap (QuotientGroup.mk' E)) :
    Disjoint (extensions E) (extensions F) := by
  rw [Finset.disjoint_left]
  intro K hK hK'
  have hc := map_cyclic hK
  have hl := base_le_of_extension hK'
  rw [hF] at hl
  have hmap := Subgroup.map_mono (f := QuotientGroup.mk' E) hl
  rw [map_comap_eq, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective E), top_inf_eq] at hmap
  exact hn (isCyclic_of_le hmap)

end Gauss.Two
end

section
namespace Gauss.MC
open Subgroup Finset OMA.S_gauss_group_values_below_seven_halves
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] {E : Subgroup G} [E.Normal]

theorem no_outer (hp : IsPGroup 2 G) (h : f G < 7/2) (he : ∀ a : E, a^2=1)
    (hr : Nat.card E = 4) (hn : ¬IsCyclic (G ⧸ E))
    (hno : ∀ B : Subgroup (G ⧸ E), B.Normal → (∀ a : B, a^2=1) → Nat.card B = 4 → False)
    (hq : ∀ H : Subgroup (G ⧸ E), Nonempty (H ≃* Q8.Q) → 20 ≤ Nat.card (MulAut (pre E H))) : False := by
  have hq' (H : Subgroup (G ⧸ E)) (nh : ¬ IsCyclic H) (heq : Nonempty (H ≃* Q8.Q)) :
      20 ≤ extra E H := by
    have hc : ¬ IsCyclic (pre E H) := by
      intro hc
      obtain ⟨e⟩ := pre_equiv H
      exact nh (isCyclic_of_surjective (e.toMonoidHom.comp (QuotientGroup.mk' _))
        (e.surjective.comp (QuotientGroup.mk'_surjective _)))
    rw [extra,if_neg nh,mass,if_neg hc]
    exact_mod_cast hq H heq
  have hd (D H : Subgroup (G ⧸ E)) (hD : Nat.card D = 4) (hd : ∀ a : D, a^2=1)
      (_ : ¬IsCyclic H) (_ : 8 ≤ Nat.card (MulAut H)) :
      20 ≤ 2 * extra E D + extra E H := by
    have hnc := elemNotCyclic (E := D) (by rw [hD];decide) hd (by decide)
    have T := Two.layer_of_quot hp h he hr D hd hD
    have h16 : (16:ℝ) ≤ extra E D := by
      rw [extra,if_neg hnc,mass,if_neg (T.noncyclic (le_refl _))]
      exact_mod_cast T.sixteen
    linarith [extra_pos H]
  have hb := bound (hp.to_quotient E) hn hno extra_pos hq' hd
  have h8 : 8 ≤ Nat.card (G ⧸ E) := by
    obtain ⟨A,hN,hC,_,hi,hf⟩ := indexTwo (hp.to_quotient E) hn hno
    have hA : A ≠ ⊤ := fun ha => by rw [ha,index_top] at hi; contradiction
    obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hA)
    obtain ⟨H,_,hc,_⟩ := blocks (hp.to_quotient E) hi hf hx
    rw [← hc]; exact H.card_le_card_group
  have hu := extra_sum E
  rw [sum_mass] at hu
  have hs := Two.mass_lower hp he hr
  have hcard : (Nat.card G : ℝ) = Nat.card (G ⧸ E) * (4 : ℝ) := by
    exact_mod_cast (show Nat.card G = Nat.card (G ⧸ E) * 4 by rw [← index_eq_card,← hr,index_mul_card])
  have hl : (8 : ℝ) ≤ Nat.card (G ⧸ E) := by exact_mod_cast h8
  have hg : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  nlinarith

end Gauss.MC
end

section
namespace Gauss

open Subgroup MulAction
open scoped Pointwise Classical

namespace Q8

variable {G : Type*} [Group G] [Fintype G] {s : MulAut Q} {B C : Subgroup G}

theorem family_subset (hq : Nonempty (B ≃* Q)) (s : MulAut Q) :
    family B s ⊆ Finset.univ.filter (fun K : Subgroup G =>
      ∃ L : Subgroup G, L ≤ K ∧ Nonempty (L ≃* Q)) := by
  intro K hK
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨e⟩ := conjEquiv (Finset.mem_filter.mp hp).2.1
  obtain ⟨u⟩ := hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.1.range, le_sup_left,⟨e.symm.trans u⟩⟩

theorem event_bound {n : ℕ}
    (h : ∀ C ∈ orbit (ConjAct G) B, n ≤ (valid C s).card) :
    n * Nat.card G ≤ (events B s).card * actionSize B := by
  have hm : (↑(events B s) : Set (Pair G)).MapsTo (fun p => p.1.range)
      (orbit (ConjAct G) B).toFinset :=
    fun _ hp => Set.mem_toFinset.mpr (Finset.mem_filter.mp hp).2.1
  rw [Finset.card_eq_sum_card_fiberwise hm, Finset.sum_mul, ← card_conj B, mul_comm n,
    mul_assoc]
  have he : Nat.card (orbit (ConjAct G) B) = (orbit (ConjAct G) B).toFinset.card := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  rw [he, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro C hc
  have hx := Set.mem_toFinset.mp hc
  rw [event_fiber_card hx, conj_centralizer hx, ← action_card B]
  calc
    _ = n * Nat.card (centralizer (B : Set G)) * actionSize B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h C hx))

theorem family_lower (hs : Pure s) {n : ℕ}
    (h : ∀ C ∈ orbit (ConjAct G) B, n ≤ (valid C s).card) :
    (n : ℝ) * Nat.card G ≤ 2 * (∑ K ∈ family B s, mass K) * actionSize B := by
  have h1 := event_bound h
  apply le_trans _ (mul_le_mul_of_nonneg_right (family_bound B hs)
    (Nat.cast_nonneg (actionSize B)))
  exact_mod_cast h1

omit [Fintype G] in
theorem orbit_q (hq : Nonempty (B ≃* Q)) (hC : C ∈ orbit (ConjAct G) B) :
    Nonempty (C ≃* Q) := by
  obtain ⟨u⟩ := hq
  obtain ⟨v⟩ := conjEquiv hC
  exact ⟨v.symm.trans u⟩

theorem cost_one (hq : Nonempty (B ≃* Q)) :
    (24 : ℝ) * Nat.card G ≤ 2 * (∑ K ∈ family B 1, mass K) * actionSize B := by
  exact_mod_cast family_lower pure_id (n := 24)
    (B := B) (fun _ h => (valid_one (orbit_q hq h)).ge)

theorem cost_R (hq : Nonempty (B ≃* Q)) (ha : actionSize B = 12 ∨ actionSize B = 24) :
    (24 : ℝ) * Nat.card G ≤ 2 * (∑ K ∈ family B R, mass K) * actionSize B := by
  have hv : ∀ C ∈ orbit (ConjAct G) B, 24 ≤ (valid C R).card := by
    intro C hc
    apply (valid_all (orbit_q hq hc) (fun e => valid_R e (by rwa [actionSize_conj hc]))).ge
  exact_mod_cast family_lower pure_R hv

theorem cost_T (hq : Nonempty (B ≃* Q)) (ha : actionSize B = 8 ∨ actionSize B = 24) :
    (Nat.card G : ℝ) ≤ 2 * ∑ K ∈ family B T, mass K := by
  have hv : ∀ C ∈ orbit (ConjAct G) B, actionSize B ≤ (valid C T).card := by
    intro C hc
    rw [← actionSize_conj hc]
    exact valid_T (orbit_q hq hc) (by rwa [actionSize_conj hc])
  have h := family_lower pure_T hv
  rw [mul_comm] at h
  have hp : 0 < actionSize B := Nat.card_pos
  exact le_of_mul_le_mul_right h (by positivity)

end Q8

open Q8

theorem q8_cost_no_three {G : Type*} [Group G] [Fintype G] {H : Subgroup G}
    (hq : Nonempty (H ≃* QuaternionGroup 2)) (h3 : ¬ 3 ∣ actionSize H) :
    (2 : ℝ) * Nat.card G ≤ ∑ K ∈ Finset.univ.filter
      (fun K : Subgroup G => ∃ L : Subgroup G, L ≤ K ∧ Nonempty (L ≃* QuaternionGroup 2)),
      mass K := by
  have h1 := cost_one hq
  rcases action_cases hq with h | h | h | h
  · apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (family_subset hq 1)
      (fun _ _ _ => mass_nonneg _))
    rw [h] at h1
    have := Nat.cast_nonneg (α := ℝ) (Nat.card G)
    push_cast at h1
    linarith
  · have ht := cost_T hq (Or.inl h)
    have hs := Finset.union_subset (family_subset hq 1) (family_subset hq T)
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mass_nonneg _))
    rw [Finset.sum_union (family_disjoint H pure_id pure_T (by rw [orderOf_one, order_T]; decide))]
    rw [h] at h1
    push_cast at h1
    linarith
  · omega
  · omega

end Gauss
end

section
namespace Gauss

open OMA.S_gauss_group_values_below_seven_halves
open Subgroup MulAction
open scoped Pointwise Classical

namespace Q8

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {B C K : Subgroup G}

def twoFamilies (B : Subgroup G) := family B 1 ∪ family B R

theorem two_sum (B : Subgroup G) :
    ∑ K ∈ twoFamilies B, mass K =
      (∑ K ∈ family B 1, mass K) + ∑ K ∈ family B R, mass K :=
  Finset.sum_union (family_disjoint B pure_id pure_R (by rw [orderOf_one, order_R]; decide))

theorem two_bound (hq : Nonempty (B ≃* Q)) (ha : actionSize B = 12) :
    2 * (Nat.card G : ℝ) ≤ ∑ K ∈ twoFamilies B, mass K := by
  have h1 := cost_one hq
  have h2 := cost_R hq (.inl ha)
  rw [two_sum]
  rw [ha] at h1 h2
  push_cast at h1 h2
  linarith

theorem two_even (hk : K ∈ twoFamilies B) : 2 ∣ Nat.card (⁅K,K⁆ : Subgroup G) := by
  rcases Finset.mem_union.mp hk with h | h <;> exact family_even h

theorem two_noncomm (hk : K ∈ twoFamilies B) : ¬ IsMulCommutative K := by
  rcases Finset.mem_union.mp hk with h | h <;> exact family_noncomm h

theorem three_bound (hq : Nonempty (B ≃* Q)) (ha : actionSize B = 24) :
    3 / 2 * (Nat.card G : ℝ) ≤ ∑ K ∈ twoFamilies B ∪ family B T, mass K := by
  have hd : Disjoint (twoFamilies B) (family B T) := by
    rw [twoFamilies, Finset.disjoint_union_left]
    exact ⟨family_disjoint B pure_id pure_T (by rw [orderOf_one, order_T]; decide),
      family_disjoint B pure_R pure_T (by rw [order_R, order_T]; decide)⟩
  have h1 := cost_one hq
  have h2 := cost_R hq (.inr ha)
  have h3 := cost_T hq (.inr ha)
  rw [Finset.sum_union hd, two_sum]
  rw [ha] at h1 h2
  push_cast at h1 h2
  linarith

theorem add_budget (h : f G < 7/2) (U V : Finset (Subgroup G)) (hd : Disjoint U V) :
    (∑ K ∈ U, mass K) + ∑ K ∈ V, mass K < 5 / 2 * Nat.card G := by
  rw [← Finset.sum_union hd]
  apply lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mass_nonneg _))
  rw [sum_mass]
  have hp : 0 < Nat.card G := Nat.card_pos
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

theorem odd_disjoint {s : MulAut C} (ho : Odd (Nat.card C))
    (hs : ∀ a : C, s a = a → a = 1) (U : Finset (Subgroup G))
    (hu : ∀ K ∈ U, 2 ∣ Nat.card (⁅K,K⁆ : Subgroup G)) :
    Disjoint U (fixedOrbit C s) := by
  apply Finset.disjoint_left.mpr
  intro K hK hC
  obtain ⟨e⟩ := conjEquiv (fixed_derived hs hC)
  exact ho.not_two_dvd_nat (by rw [Nat.card_congr e.toEquiv]; exact hu _ hK)

theorem signed_inversion : T * R * T⁻¹ = R⁻¹ := by
  apply auto_ext <;> rfl

end

end Q8

open Q8

variable {G : Type*} [Group G] [Fintype G] {B C : Subgroup G}

theorem q8_not_full (hq : Nonempty (B ≃* Q)) (h : f G < 7/2) : actionSize B ≠ 24 := by
  intro ha
  have hb := three_bound hq ha
  have hf := action_full hq ha
  obtain ⟨e⟩ := hq
  let c := MulAut.congr e.symm
  obtain ⟨x,hx⟩ := (show c T ∈ B.normalizerMonoidHom.range from hf.symm ▸ mem_top _)
  obtain ⟨y,hy⟩ := (show c R ∈ B.normalizerMonoidHom.range from hf.symm ▸ mem_top _)
  have hy' : orderOf (B.normalizerMonoidHom y) = 3 := by rw [hy,c.orderOf_eq,order_R]
  have he : B.normalizerMonoidHom x * B.normalizerMonoidHom y * (B.normalizerMonoidHom x)⁻¹ =
      (B.normalizerMonoidHom y)⁻¹ := by
    rw [hx, hy, ← map_inv, ← map_mul, ← map_mul, signed_inversion, map_inv]
  obtain ⟨L,s,hL,hs,hn,_⟩ := inversion_lift Nat.prime_three (by decide)
    (normalizer (B : Set G)) B.normalizerMonoidHom hy' he
  have hp : (Nat.card L).Prime := by rw [hL]; decide
  have ho : Odd (Nat.card L) := by rw [hL]; decide
  have ht := prime_cost hp hs hn
  have hd := odd_disjoint ho (prime_fixed hp hn) (twoFamilies B ∪ family B T) (by
    intro K hk
    rcases Finset.mem_union.mp hk with h | h
    · exact two_even h
    · exact family_even h)
  have := add_budget h _ _ hd
  linarith

theorem q8_no_odd_action (hq : Nonempty (B ≃* Q)) (h : f G < 7/2)
    (ha : actionSize B = 12) (hp : (Nat.card C).Prime) (ho : Odd (Nat.card C))
    {s : MulAut C} (hs : s ∈ C.normalizerMonoidHom.range) : s = 1 := by
  by_contra hn
  have ht := prime_cost hp hs hn
  have hb := two_bound hq ha
  have hd := odd_disjoint ho (prime_fixed hp hn) (twoFamilies B) (fun _ hk => two_even hk)
  have := add_budget h _ _ hd
  have hh := Nat.cast_nonneg (α := ℝ) (Nat.card G)
  linarith

theorem q8_no_klein (hq : Nonempty (B ≃* Q)) (h : f G < 7/2)
    (ha : actionSize B = 12) (he : ∀ a : C, a^2=1) (hr : Nat.card C = 4) : False := by
  have ht := klein_abelian_cost h he hr
  have hb := two_bound hq ha
  have hd : Disjoint (twoFamilies B) (Finset.univ.filter (fun K : Subgroup G =>
      IsMulCommutative K)) := Finset.disjoint_left.mpr fun _ hK hL =>
        two_noncomm hK (Finset.mem_filter.mp hL).2
  have := add_budget h _ _ hd
  have hh := Nat.cast_nonneg (α := ℝ) (Nat.card G)
  linarith

end Gauss
end

section
namespace Gauss

open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical Pointwise

variable {G : Type*} [Group G] [Fintype G] {E F K : Subgroup G}

omit [Fintype G] in
theorem loud_witness (hq : ¬ QuietOdd G) :
    ∃ (B : Subgroup G) (s : MulAut B), (Nat.card B).Prime ∧ Odd (Nat.card B) ∧
      s ∈ B.normalizerMonoidHom.range ∧ s ≠ 1 := by
  unfold QuietOdd at hq
  push Not at hq
  obtain ⟨B,hp,hn,s,hs,he⟩ := hq
  exact ⟨B,s,hp,hp.odd_of_ne_two hn,hs,he⟩

theorem not_quaternion {H : Subgroup G} (h : f G < 7/2) (hq : ¬ QuietOdd G)
    (he : Nonempty (H ≃* QuaternionGroup 2)) : False := by
  obtain ⟨B,s,hp,ho,hs,hn⟩ := loud_witness hq
  have hd := Q8.odd_disjoint ho (prime_fixed hp hn) (Q8.family H 1)
    (fun _ hk => Q8.family_even hk)
  have hsum := Q8.add_budget h _ _ hd
  have hl := prime_cost hp hs hn
  have hu := Q8.cost_one he
  have hm : 0 ≤ ∑ K ∈ Q8.family H 1, mass K :=
    Finset.sum_nonneg fun _ _ => mass_nonneg _
  rcases Q8.action_cases he with ha | ha | ha | ha
  · rw [ha] at hu
    push_cast at hu
    linarith
  · rw [ha] at hu
    push_cast at hu
    linarith
  · exact hn (q8_no_odd_action he h ha hp ho hs)
  · exact q8_not_full he h ha

namespace Two

noncomputable def abCharge (E K : Subgroup G) : ℝ :=
  ∑ C ∈ (orbit (ConjAct G) E).toFinset, row cweight C K

theorem charge_cost (h : f G < 7/2) (he : ∀ a : E, a^2=1) (hr : Nat.card E=4) :
    (3 : ℝ) / 4 * Nat.card G ≤ ∑ K : Subgroup G, abCharge E K := by
  have hc := IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card E = 2 ^ 2 from hr)
  apply orbit_lower_total
  intro C hC
  obtain ⟨e⟩ := conjEquiv hC
  rw [cweight_sum (commOfEquiv e hc), ccost_conj hC]
  exact klein_ab_bound h he hr

theorem charge_witness (h : abCharge E K ≠ 0) :
    IsMulCommutative K ∧ ∃ C ∈ orbit (ConjAct G) E, C ≤ K := by
  constructor
  · by_contra hn
    exact h (by simp [abCharge,row,cweight,hn])
  · by_contra! hn
    apply h
    apply Finset.sum_eq_zero
    intro C hC
    have hm : K ∉ extensions C := fun he =>
      hn C (Set.mem_toFinset.mp hC) (base_le_of_extension he)
    simp [row,hm]

theorem charge_overlap (h : f G < 7/2)
    (he : ∀ a : E, a^2=1) (hr : Nat.card E=4) (hf : ∀ a : F, a^2=1) (hs : Nat.card F=4)
    (hk : abCharge E K ≠ 0) (hl : abCharge F K ≠ 0) :
    F ∈ orbit (ConjAct G) E := by
  obtain ⟨hc,C,hC,hCK⟩ := charge_witness hk
  obtain ⟨_,D,hD,hDK⟩ := charge_witness hl
  obtain ⟨u⟩ := conjEquiv hC
  obtain ⟨v⟩ := conjEquiv hD
  have h4 : Nat.card C = 4 := (Nat.card_congr u.toEquiv).symm.trans hr
  have hd : D ≤ C := by
    by_contra hn
    obtain ⟨z,hz,hzC⟩ := Set.not_subset.mp (show ¬(D : Set G) ⊆ C from hn)
    have hz2 : z ^ 2 = 1 := by
      obtain ⟨d,hd⟩ := v.surjective ⟨z,hz⟩
      have heq := congrArg v (hf d)
      rw [map_pow,hd,map_one] at heq
      exact congrArg Subtype.val heq
    have hcc : z ∈ centralizer (C : Set G) :=
      centralizer_le hCK ((le_centralizer_iff_isMulCommutative.mpr hc) (hDK hz))
    have hpow (x : C) : x ^ 2 = 1 := by
      obtain ⟨e,rfl⟩ := u.surjective x
      rw [← map_pow,he,map_one]
    apply noEight h (exp_double hcc hpow hz2)
    rw [card_double (centralizer_le_normalizer _ hcc) hzC (by rw [hz2];exact one_mem _),h4]
  have heq := eq_of_le_of_card_ge hd (by rw [h4,← Nat.card_congr v.toEquiv,hs])
  apply orbit_eq_iff.mp
  exact (orbit_eq_iff.mpr hD).symm.trans (heq.symm ▸ orbit_eq_iff.mpr hC)

end Two

open Two in
theorem klein_conj (h : f G < 7/2) (hq : ¬ QuietOdd G)
    (he : ∀ a : E, a^2=1) (hr : Nat.card E=4) (hf : ∀ a : F, a^2=1) (hs : Nat.card F=4) :
    F ∈ orbit (ConjAct G) E := by
  by_contra hn
  obtain ⟨B,s,hp,ho,hx,hy⟩ := loud_witness hq
  let w := fun K => abCharge E K + abCharge F K
  have hw (K) : w K ≤ mass K := by
    by_cases ha : abCharge E K = 0
    · change abCharge E K + abCharge F K ≤ _
      rw [ha, zero_add]
      exact universalCap Nat.prime_two hf (elemNotCyclic (by omega) hf (by decide)) K
    · have hb : abCharge F K = 0 := by
        by_contra hne
        exact hn (charge_overlap h he hr hf hs ha hne)
      change abCharge E K + abCharge F K ≤ _
      rw [hb,add_zero]
      exact universalCap Nat.prime_two he (elemNotCyclic (by omega) he (by decide)) K
  have hz (K) (hk : K ∈ fixedOrbit B s) : w K = 0 := by
    have hc : ¬ IsMulCommutative K := by
      intro hc
      have ht : B ≠ ⊥ := by
        intro h
        rw [h,card_bot] at hp
        exact Nat.not_prime_one hp
      exact (fixed_noncentral ht (prime_fixed hp hy) hk).2
        (commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff_isMulCommutative.mpr hc))
    simp [w,abCharge,row,cweight,hc]
  have htot : (3:ℝ)/2 * Nat.card G ≤ ∑ K, w K := by
    unfold w
    rw [Finset.sum_add_distrib]
    linarith [charge_cost h he hr,charge_cost h hf hs]
  have := add_charges hw _ hz htot (prime_cost hp hx hy)
  linarith

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical Pointwise

variable {G : Type*} [Group G] [Fintype G]

def OneOrbit (G : Type*) [Group G] : Prop :=
  ∀ E F : Subgroup G, (∀ a : E, a^2=1) → Nat.card E=4 →
    (∀ a : F, a^2=1) → Nat.card F=4 → F ∈ orbit (ConjAct G) E

omit [Fintype G] in
theorem orbit_inside {E F M : Subgroup G} [M.Normal] (hle : E ≤ M)
    (ho : F ∈ orbit (ConjAct G) E) : F ≤ M := by
  obtain ⟨g,rfl⟩ := ho
  have h : g • M = M := by
    apply mem_stabilizer_iff.mp
    apply (conj_stab M (ConjAct.ofConjAct g)).mpr
    rw [M.normalizer_eq_top]
    trivial
  intro y hy
  rw [← h]
  obtain ⟨x,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun x : G => g • x)).surjective y
  exact smul_mem_pointwise_smul_iff.mpr (hle (smul_mem_pointwise_smul_iff.mp hy))

theorem loud_normal (hp : IsPGroup 2 G) (hn : ¬ IsCyclic G) (hu : OneOrbit G)
    (hq : ∀ H : Subgroup G, Nonempty (H ≃* QuaternionGroup 2) → False) :
    ∃ E : Subgroup G, E.Normal ∧ (∀ a : E, a^2=1) ∧ Nat.card E=4 := by
  by_contra! hno
  obtain ⟨A,hN,hC,_,hi,hf⟩ := MC.indexTwo hp hn (fun B hB he hc => hno B hB he hc)
  have hA : A ≠ ⊤ := fun ha => by rw [ha,index_top] at hi; contradiction
  obtain ⟨x,_,hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hA)
  obtain ⟨H,_,hH,_,hd⟩ := MC.blocks hp hi hf hx
  obtain ⟨_,_,E,hxE,hE,he⟩ := hd.resolve_left (hq H)
  have hne : E ≠ ⊤ := by
    intro hh
    rw [hh,card_top] at hE
    have := H.card_le_card_group
    omega
  obtain ⟨M,hM,hEM⟩ := (eq_top_or_exists_le_coatom E).resolve_left hne
  have := hp.isNilpotent
  have hMN := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hm : ∀ y ∉ A, y ∈ M := by
    intro y hy
    obtain ⟨L,_,_,_,hl⟩ := MC.blocks hp hi hf hy
    obtain ⟨_,_,F,hyF,hF,hf'⟩ := hl.resolve_left (hq L)
    exact orbit_inside hEM (hu E F he hE hf' hF) hyF
  apply hM.1
  apply eq_top_iff.mpr
  intro y _
  by_cases hy : y ∈ A
  · have hxy : x*y ∉ A := fun h => hx ((A.mul_mem_cancel_right hy).mp h)
    exact (M.mul_mem_cancel_left (hm x hx)).mp (hm (x*y) hxy)
  exact hm y hy

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical IsMulCommutative
variable {G : Type*} [Group G] [Fintype G]

def Clean (G : Type*) [Group G] : Prop :=
  ∀ E : Subgroup G, (∀ a : E, a^2=1) → Nat.card E = 4 →
    ∀ x ∈ normalizer (E : Set G), x^2=1 → x ∈ E

theorem Clean.sub (h : Clean G) (K : Subgroup G) : Clean K := by
  intro E he hr x hn hx
  let B := E.map K.subtype
  have hB : ∀ a : B, a^2=1 := by
    rintro ⟨_,y,hy,rfl⟩
    exact Subtype.ext (congrArg (fun a : E => (a.val : G)) (he ⟨y,hy⟩))
  have h4 : Nat.card B = 4 := by rw [show B = E.map K.subtype from rfl,card_map_of_injective K.subtype_injective,hr]
  have hnm : (x : G) ∈ normalizer (B : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq]
    apply eq_of_le_of_card_ge
    · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨x*y*x⁻¹,(mem_normalizer_iff.mp hn y).mp hy,rfl⟩
    exact (card_map_of_injective (K := B) (f := (MulAut.conj (x : G)).toMonoidHom) (MulAut.conj (x : G)).injective).ge
  obtain ⟨y,hy,heq⟩ := h B hB h4 x hnm (congrArg Subtype.val hx)
  exact (show y=x from Subtype.ext heq) ▸ hy

theorem good_binomial (h : Clean G) {E : Subgroup G} [E.Normal]
    (A : Trans.Action 2 E) (hn : ¬IsMulCommutative G) {x : G} (hx : E ⊔ zpowers x = ⊤) :
    2 ∣ E.index.choose 2 := by
  by_contra hbad
  obtain ⟨y,hy,hym⟩ := A.adjust hn hx rfl hbad 1 (map_one _)
  obtain ⟨k,hk⟩ := A.dvd hn hx
  have hs : (y ^ k)^2 = 1 := by rw [← pow_mul,mul_comm,← hk];exact hym
  have hm := h E A.exponent A.size (y^k) (by rw [E.normalizer_eq_top]; trivial) hs
  have hp : (QuotientGroup.mk' E x)^k = 1 := by
    rw [← hy, ← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hm
  have ho := orderOf_eq_card_of_zpowers_eq_top (Elem.gen_iff.mp hx)
  rw [← index_eq_card] at ho
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [ho] at hd
  have h0 : E.index ≠ 0 := index_ne_zero_of_finite
  have := Nat.le_of_dvd (by omega : 0 < k) hd
  omega

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B C K : Subgroup G}

noncomputable def strongWeight (B K : Subgroup G) : ℝ :=
  cweight B K + 2 * tweight 2 B K

theorem strong_row (h : Clean G) (hn : ¬ IsMulCommutative K)
    (he : ∀ a : B, a^2=1) (hr : Nat.card B = 4)
    (hv : C ∈ orbit (ConjAct G) B) (hm : K ∈ extensions C) :
    row strongWeight C K ≤ mass K := by
  have hc : ¬ IsCyclic K := fun _ => hn IsCyclic.isMulCommutative
  by_cases ht : actsTrivPow 2 C K
  · have := norm_of_ext hm
    let A := act_of_ext Nat.prime_two he hr hv hm ht
    obtain ⟨x,hx⟩ := quotient_gen hm
    have hu := Trans.count Nat.prime_two hn A.size A.size A.exponent A.exponent
      A.torsion A.torsion ⟨x,hx⟩ ⟨x,hx⟩
    rw [if_pos (good_binomial (h.sub K) A hn hx),idx_of_ext hm] at hu
    have hh := hu.trans (Finite.card_subtype_le _)
    have h4 : Nat.card C = 4 := (Nat.card_congr (conjEquiv hv).some.toEquiv).symm.trans hr
    have hv' : 2 * (Nat.card C * (Nat.card K / Nat.card C).totient) ≤ Nat.card (MulAut K) := by
      rw [h4] at hh ⊢
      linarith
    simp only [row, strongWeight, tweight, cweight, if_pos hm, if_neg hn, if_pos (And.intro ht hn),
      if_true,zero_add,one_mul,mass,if_neg hc]
    exact_mod_cast hv'
  · simpa [row, strongWeight,cweight,tweight,hn,ht] using mass_nonneg K

theorem strong_cap (h : Clean G) (he : ∀ a : B, a^2=1) (hr : Nat.card B = 4)
    (K : Subgroup G) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, row strongWeight C K ≤ mass K := by
  by_cases hn : IsMulCommutative K
  · have heq : ∀ C : Subgroup G, row strongWeight C K = row cweight C K := by
      intro C; simp [row,strongWeight,tweight,hn]
    simp_rw [heq]
    exact universalCap Nat.prime_two he (elemNotCyclic (by omega) he (by decide)) K
  by_cases hf : ∃ C ∈ orbit (ConjAct G) B, K ∈ extensions C
  · obtain ⟨C,hC,hk⟩ := hf
    rw [Finset.sum_eq_single_of_mem C (Set.mem_toFinset.mpr hC)]
    · exact strong_row h hn he hr hC hk
    intro D hD hd
    have hd' : K ∉ extensions D := by
      intro hdK
      obtain ⟨d⟩ := conjEquiv (B := B) (C := D) (Set.mem_toFinset.mp hD)
      obtain ⟨c⟩ := conjEquiv hC
      apply hd
      apply eq_of_le_of_card_ge
      · intro g hg
        have hN := norm_of_ext hk
        have hX := ext_equiv hC hk
        obtain ⟨e⟩ := hX
        let x : K := ⟨g,base_le_of_extension hdK hg⟩
        have hE : ∀ a : C.subgroupOf K, a^2=1 := by
          intro a; obtain ⟨b,rfl⟩ := e.surjective a;rw [← map_pow,he,map_one]
        apply h.sub K _ hE ((Nat.card_congr e.toEquiv).symm.trans hr) x
          (by rw [normalizer_eq_top];trivial)
        obtain ⟨b,hb⟩ := d.surjective (⟨g,hg⟩ : D)
        have hz : d b ^ 2 = 1 := by rw [← map_pow,he,map_one]
        rw [hb] at hz
        exact Subtype.ext (congrArg (fun u : D => u.val) hz)
      · rw [← Nat.card_congr d.toEquiv,← Nat.card_congr c.toEquiv]
    simp [row,hd']
  · push Not at hf
    have hh : ∑ C ∈ (orbit (ConjAct G) B).toFinset, row strongWeight C K = 0 :=
      Finset.sum_eq_zero fun C hC => by simp [row,hf C (Set.mem_toFinset.mp hC)]
    rw [hh];exact mass_nonneg _

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Pointwise Classical IsMulCommutative

variable {G : Type*} [Group G] [Fintype G] {B C K : Subgroup G} {p : ℕ}

theorem strong_vanish (he : ∀ a : B, a ^ 2 = 1) (hr : Nat.card B = 4)
    (h : ⁅K,⁅K,K⁆⁆ ≠ ⊥) :
    ∑ C ∈ (orbit (ConjAct G) B).toFinset, row strongWeight C K = 0 := by
  have hn : ¬IsMulCommutative K := by
    intro hc
    have hz : ⁅K,K⁆ = ⊥ :=
      commutator_eq_bot_iff_le_centralizer.mpr (le_centralizer_iff_isMulCommutative.mpr hc)
    exact h (by rw [hz]; simp)
  apply Finset.sum_eq_zero
  intro C hC
  obtain ⟨e⟩ := conjEquiv (B := B) (C := C) (Set.mem_toFinset.mp hC)
  by_cases hm : K ∈ extensions C
  · have ht : ¬ actsTrivPow 2 C K := by
      intro ha
      refine h (trans_support Nat.prime_two ?_ ((Nat.card_congr e.toEquiv).symm.trans hr) hm ha)
      intro a
      obtain ⟨b, rfl⟩ := e.surjective a
      rw [← map_pow, he, map_one]
    simp [row, strongWeight, cweight, tweight, hn, ht]
  · simp [row, hm]


theorem strong_local (h : f G < 7/2) (he : ∀ a : B, a^2=1) (hr : Nat.card B = 4)
    (hv : C ∈ orbit (ConjAct G) B) :
    (3/2:ℝ) ≤ (∑ x : NQuot C, strongWeight C (extension C x) /
        ((Nat.card C : ℝ) * Nat.totient (orderOf x))) / (Nat.card (NQuot C) : ℝ) := by
  let : CommGroup B := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) hr
  have hc := commOfEquiv (conjEquiv hv).some (isMulCommutative_iff.mpr mul_comm)
  simp only [strongWeight, add_div, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    cweight_sum hc, tweight_sum Nat.prime_two hc, ccost_conj hv, actionSize_conj hv]
  rw [ccost_action,Elem.cardAutFour he hr,hr]
  rcases klein_action h he hr with ha|ha
  · rw [ha]; norm_num
  · have ht : 1 ≤ elemCount 2 C :=
      count_lower Nat.prime_two (by rw [actionSize_conj hv,ha])
    have ht' : (1:ℝ) ≤ elemCount 2 C := by exact_mod_cast ht
    rw [ha]
    norm_num
    linarith

theorem not_clean (h : f G < 7/2) (hq : ¬QuietOdd G)
    (he : ∀ a : B, a^2=1) (hr : Nat.card B = 4) (hc : Clean G) : False := by
  unfold QuietOdd at hq
  push Not at hq
  obtain ⟨P,hP,_,s,hs,hne⟩ := hq
  have hb : P ≠ ⊥ := fun h => hP.ne_one (by rw [h,card_bot])
  have hd : ∀ K ∈ fixedOrbit P s,
      ∑ C ∈ (orbit (ConjAct G) B).toFinset, row strongWeight C K = 0 := by
    intro K hk
    apply strong_vanish he hr
    obtain ⟨heq,hbot⟩ := fixed_noncentral hb (prime_fixed hP hne) hk
    rwa [heq]
  have hu := add_charges (strong_cap hc he hr) _ hd
    (orbit_lower_total B strongWeight (fun _ hv => strong_local h he hr hv))
    (prime_cost hP hs hne)
  linarith

end Gauss
end

section
namespace Gauss.MinOdd
open Subgroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] {q : ℕ} {s : MulAut H}

noncomputable def fixed (s : MulAut H) : Subgroup H :=
  s.toMonoidHom.eqLocus (MonoidHom.id H)

theorem mem_fixed {x : H} : x ∈ fixed s ↔ s x = x := Iff.rfl

/-- A minimal invariant subgroup on which an odd-prime automorphism acts nontrivially. -/
structure Minimal (s : MulAut H) (q : ℕ) : Prop where
  two : IsPGroup 2 H
  prime : q.Prime
  odd : q ≠ 2
  ord : orderOf s = q
  min : ∀ L : Subgroup H, L.map s.toMonoidHom = L → L ≠ ⊤ → L ≤ fixed s

namespace Minimal

theorem moved (h : Minimal s q) : ∃ x : H, x ∉ fixed s := by
  by_contra! hf
  have hs : s = 1 := MulEquiv.ext fun x => hf x
  exact h.prime.ne_one (h.ord.symm.trans (orderOf_eq_one_iff.mpr hs))

theorem nontriv (h : Minimal s q) : Nontrivial H := by
  obtain ⟨x,hx⟩ := h.moved
  exact ⟨x,1,fun e => hx (e.symm ▸ (fixed s).one_mem)⟩

/-- A moved element has moved difference. -/
theorem delta (h : Minimal s q) {x : H} (hx : x ∉ fixed s) :
    s x / x ∉ fixed s := by
  intro he
  let a := s x / x
  have ha : s a = a := he
  have hn : a ≠ 1 := fun h => hx (div_eq_one.mp h)
  have hit (n : ℕ) : (s ^ n) x = a ^ n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, ha,
        pow_succ, mul_assoc, show a * x = s x from div_mul_cancel _ _]
  have hp : a ^ q = 1 := by
    have hq := hit q
    rw [← h.ord,pow_orderOf_eq_one,MulAut.one_apply,h.ord] at hq
    exact mul_right_cancel (hq.symm.trans (one_mul _).symm)
  let : Fact q.Prime := ⟨h.prime⟩
  have ho := orderOf_eq_prime hp hn
  obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp h.two a
  have hd : q ∣ 2^k := dvd_of_eq (ho.symm.trans hk)
  exact h.odd ((Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_two).mp
    (h.prime.dvd_of_dvd_pow hd))

variable [Finite H]

theorem full (h : Minimal s q) (K : Subgroup H) (hi : ∀ y ∈ K, s y ∈ K)
    {x : H} (hx : x ∈ K) (hn : x ∉ fixed s) : K = ⊤ := by
  by_contra he
  have hi' : K.map s.toMonoidHom = K := by
    apply eq_of_le_of_card_ge
    · rintro _ ⟨z,hz,rfl⟩
      exact hi z hz
    · rw [card_map_of_injective s.injective]
  exact hn (h.min K hi' he hx)

theorem normal (h : Minimal s q) : (fixed s).Normal := by
  have := h.two.isNilpotent
  obtain ⟨x,hx⟩ := h.moved
  have ht : fixed s < ⊤ := lt_top_iff_ne_top.mpr (fun e => hx (e.symm ▸ mem_top x))
  have hlt := Group.normalizerCondition_of_isNilpotent _ ht
  have hi : (fixed s).map s.toMonoidHom = fixed s := by
    apply eq_of_le_of_card_ge
    · rintro _ ⟨z,hz,rfl⟩
      exact mem_fixed.mpr (congrArg s (mem_fixed.mp hz))
    · rw [card_map_of_injective s.injective]
  apply normalizer_eq_top_iff.mp
  by_contra he
  exact hlt.not_ge (h.min _ (by rw [map_equiv_normalizer_eq, hi]) he)

theorem central (h : Minimal s q) : fixed s ≤ center H := by
  have := h.normal
  obtain ⟨x,hx⟩ := h.moved
  have hz : s x / x ∈ centralizer (fixed s : Set H) := by
    rw [mem_centralizer_iff]
    intro c hc
    have hm : x⁻¹ * c * x ∈ fixed s := by
      simpa using h.normal.conj_mem c hc x⁻¹
    have hh := mem_fixed.mp hm
    rw [map_mul, map_mul, map_inv, mem_fixed.mp hc] at hh
    calc
      c * (s x / x) = s x * ((s x)⁻¹ * c * s x) * x⁻¹ := by rw [div_eq_mul_inv]; group
      _ = s x * (x⁻¹ * c * x) * x⁻¹ := by rw [hh]
      _ = s x / x * c := by rw [div_eq_mul_inv]; group
  apply centralizer_eq_top_iff_subset.mp
  apply h.full _ _ hz (h.delta hx)
  intro y hy
  apply mem_centralizer_iff.mpr
  intro c hc
  have hh := congrArg s (mem_centralizer_iff.mp hy c hc)
  rwa [map_mul, map_mul, mem_fixed.mp hc] at hh

theorem comm_le (h : Minimal s q) : _root_.commutator H ≤ fixed s := by
  have := h.nontriv
  have := h.two.isNilpotent
  apply h.min
  · change (⁅⊤,⊤⁆ : Subgroup H).map _ = ⁅⊤,⊤⁆
    rw [Subgroup.map_commutator, map_top_of_surjective _ s.surjective]
  · exact (Group.IsSolvable.commutator_lt_top_of_nontrivial H).ne

/-- The difference map surjects onto the abelianization, so its fixed elements
are exactly the derived subgroup. -/
theorem derived (h : Minimal s q) : _root_.commutator H = fixed s := by
  let π : H →* Abelianization H := Abelianization.of
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have : Finite (Abelianization H) := Finite.of_surjective π hπ
  let φ := (π.comp s.toMonoidHom) / π
  have hφ : ∀ x, φ x = π (s x / x) := fun x => (map_div π _ _).symm
  have hs : Function.Surjective φ := by
    let K := φ.range.comap π
    obtain ⟨x,hx⟩ := h.moved
    have ht : K = ⊤ := by
      apply h.full K _ (show s x / x ∈ K from ⟨x,hφ x⟩) (h.delta hx)
      intro y hy
      have hm : φ y * π y ∈ φ.range := φ.range.mul_mem ⟨y,rfl⟩ hy
      rwa [hφ, map_div, div_mul_cancel] at hm
    intro a
    obtain ⟨y,rfl⟩ := hπ a
    exact show y ∈ K from ht.symm ▸ mem_top y
  have ht : Function.Surjective (Abelianization.lift φ) := by
    intro a
    obtain ⟨x,rfl⟩ := hs a
    exact ⟨π x, Abelianization.lift_apply_of _ _⟩
  apply le_antisymm h.comm_le
  intro x hx
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  apply Finite.injective_iff_surjective.mpr ht
  rw [Abelianization.lift_apply_of, hφ, mem_fixed.mp hx, div_self', map_one, map_one]

theorem sq (h : Minimal s q) (x : H) : x ^ 2 ∈ fixed s := by
  let π : H →* Abelianization H := Abelianization.of
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have : Finite (Abelianization H) := Finite.of_surjective π hπ
  have hm : ∀ y : H, π y = 1 ↔ y ∈ fixed s := by
    intro y
    change Abelianization.of y = 1 ↔ y ∈ fixed s
    rw [← MonoidHom.mem_ker, Abelianization.ker_of, h.derived]
  obtain ⟨a,ha⟩ := h.moved
  have : Nontrivial (Abelianization H) := ⟨π a, 1, mt (hm a).mp ha⟩
  obtain ⟨n, hn, he⟩ := (h.two.of_surjective π hπ).nontrivial_iff_card.mp this
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G := Abelianization H) 2
    (by rw [he]; exact dvd_pow_self _ hn.ne')
  obtain ⟨b,rfl⟩ := hπ z
  have hb : b ∉ fixed s := fun e => by
    rw [(hm b).mpr e, orderOf_one] at hz
    omega
  let K := (powMonoidHom 2).ker.comap π
  have hK : ∀ y : H, y ∈ K ↔ y ^ 2 ∈ fixed s := by
    intro y
    change π y ^ 2 = 1 ↔ y ^ 2 ∈ fixed s
    rw [← map_pow, hm]
  have ht : K = ⊤ := by
    apply h.full K _ (show b ∈ K from orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz)) hb
    intro y hy
    rw [hK, ← map_pow, mem_fixed.mp ((hK y).mp hy)]
    exact (hK y).mp hy
  exact (hK x).mp (ht.symm ▸ mem_top x)

end Minimal
end Gauss.MinOdd
end

section
namespace Gauss.MinOdd
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] {B : Subgroup G} {s : MulAut B} {q : ℕ}

theorem induce (hq : q.Prime) (hs : s ∈ B.normalizerMonoidHom.range)
    (ho : orderOf s = q) (L : Subgroup B) (hmap : L.map s.toMonoidHom = L)
    (hne : ∃ x ∈ L, s x ≠ x) :
    ∃ u : MulAut (L.map B.subtype), u ∈ (L.map B.subtype).normalizerMonoidHom.range ∧
      orderOf u = q := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨a,rfl⟩ := hs
  let P := L.map B.subtype
  have hn : a.val ∈ normalizer (P : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq]
    unfold P
    rw [Subgroup.map_map]
    change L.map (B.subtype.comp (B.normalizerMonoidHom a).toMonoidHom) = _
    rw [← Subgroup.map_map, hmap]
  let y : normalizer (P : Set G) := ⟨a,hn⟩
  have hne' : P.normalizerMonoidHom y ≠ 1 := by
    obtain ⟨x,hx,hne⟩ := hne
    intro h
    let z : P := ⟨x.val, x, hx, rfl⟩
    exact hne (Subtype.ext (congrArg (fun w : P => w.val) (DFunLike.congr_fun h z)))
  have hc : a.val ^ q ∈ centralizer (B : Set G) := by
    have h : a ^ q ∈ B.normalizerMonoidHom.ker := by
      rw [MonoidHom.mem_ker, map_pow, ← ho, pow_orderOf_eq_one]
    rw [normalizerMonoidHom_ker] at h
    exact h
  have hle : P ≤ B := map_subtype_le _
  have hp : P.normalizerMonoidHom y ^ q = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, normalizerMonoidHom_ker]
    exact centralizer_le hle hc
  exact ⟨_,⟨y,rfl⟩,orderOf_eq_prime hp hne'⟩

theorem pick [Fintype G] (hp : IsPGroup 2 B) (hq : q.Prime) (hod : q ≠ 2)
    (hs : s ∈ B.normalizerMonoidHom.range) (ho : orderOf s = q) :
    ∃ (H : Subgroup G) (t : MulAut H), Minimal t q ∧ t ∈ H.normalizerMonoidHom.range := by
  let T := Finset.univ.filter (fun H : Subgroup G => IsPGroup 2 H ∧ H ≤ B ∧
    ∃ t : MulAut H, t ∈ H.normalizerMonoidHom.range ∧ orderOf t = q)
  have ht : B ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,le_rfl,s,hs,ho⟩
  obtain ⟨H,hH,hmin⟩ := T.exists_min_image (fun K => Nat.card K) ⟨B,ht⟩
  obtain ⟨hh,hb,t,hm,ht⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H,t,⟨hh,hq,hod,ht,?_⟩,hm⟩
  intro L hL hne x hx
  by_contra hn
  have hi : L.map H.subtype ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(hh.to_subgroup L).map H.subtype,(map_subtype_le L).trans hb,
      induce hq hm ht L hL ⟨x,hx,hn⟩⟩
  have hl : Nat.card H ≤ Nat.card (L.map H.subtype) := hmin _ hi
  rw [card_map_of_injective H.subtype_injective] at hl
  exact hne (L.card_eq_iff_eq_top.mp (le_antisymm (Nat.le_of_dvd Nat.card_pos L.card_subgroup_dvd_card) hl))

end Gauss.MinOdd
end

section
namespace Gauss.MinOdd.Minimal
open Subgroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] [Finite H] {q : ℕ} {s : MulAut H}

theorem comm_fixed (h : Minimal s q) (x y : H) : ⁅x,y⁆ ∈ fixed s :=
  h.comm_le (commutator_mem_commutator (mem_top x) (mem_top y))

theorem comm_central (h : Minimal s q) (x y z : H) : z * ⁅x,y⁆ = ⁅x,y⁆ * z :=
  mem_center_iff.mp (h.central (h.comm_fixed x y)) z

noncomputable def commHom (h : Minimal s q) (x : H) : H →* H where
  toFun y := ⁅x,y⁆
  map_one' := by simp
  map_mul' a b := by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ a,
      h.comm_central x b a, ← mul_assoc, mul_inv_cancel_right]

theorem comm_sq (h : Minimal s q) (x y : H) : ⁅x,y⁆ ^ 2 = 1 := by
  have he : ⁅x,y^2⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_center_iff.mp (h.central (h.sq y)) x)
  exact (map_pow (h.commHom x) y 2).symm.trans he

theorem square_fixed (h : Minimal s q) {x : H} (hx : x ∈ fixed s) : x ^ 2 = 1 := by
  let R : Subgroup H := {
    carrier := {a : H | a ∈ fixed s ∧ a ^ 2 = 1}
    one_mem' := ⟨one_mem _, one_pow _⟩
    mul_mem' := by
      rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
      refine ⟨(fixed s).mul_mem ha hb, ?_⟩
      have hc : Commute a b := mem_center_iff.mp (h.central hb) a
      rw [hc.mul_pow, ha', hb', one_mul]
    inv_mem' := by
      rintro a ⟨ha,ha'⟩
      exact ⟨(fixed s).inv_mem ha, by rw [inv_pow,ha',inv_one]⟩ }
  have hh : _root_.commutator H ≤ R :=
    Subgroup.commutator_le.mpr (fun a _ b _ => ⟨h.comm_fixed a b,h.comm_sq a b⟩)
  rw [h.derived] at hh
  exact (hh hx).2

theorem fourth (h : Minimal s q) (x : H) : x^4 = 1 :=
  (pow_mul x 2 2).trans (h.square_fixed (h.sq x))

/-- Each nonfixed element has the whole fixed subgroup as its commutator
image. The radical modulo a proper image would be a proper invariant
subgroup containing that element. -/
theorem comm_range (h : Minimal s q) {x : H} (hx : x ∉ fixed s) :
    (h.commHom x).range = fixed s := by
  let R := (h.commHom x).range
  let K : Subgroup H := ⨅ a : H, R.comap (h.commHom a)
  have hK : ∀ z, z ∈ K ↔ ∀ a : H, ⁅a,z⁆ ∈ R := by
    intro z
    rw [show K = _ from rfl, Subgroup.mem_iInf]
    rfl
  have hxK : x ∈ K := by
    rw [hK]
    intro a
    rw [← commutatorElement_inv]
    exact R.inv_mem ⟨a, rfl⟩
  have hi : ∀ z ∈ K, s z ∈ K := by
    intro z hz
    rw [hK] at hz ⊢
    intro b
    obtain ⟨a,rfl⟩ := s.surjective b
    rw [← map_commutatorElement, mem_fixed.mp (h.comm_fixed a z)]
    exact hz a
  have ht := h.full K hi hxK hx
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact h.comm_fixed x a
  · rw [← h.derived]
    exact Subgroup.commutator_le.mpr (fun a _ b _ =>
      (hK b).mp (ht.symm ▸ mem_top b) a)

theorem centre (h : Minimal s q) (hn : fixed s ≠ ⊥) : center H = fixed s := by
  apply le_antisymm _ h.central
  intro x hx
  by_contra he
  apply hn
  rw [← h.comm_range he, eq_bot_iff]
  rintro _ ⟨y,rfl⟩
  exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_center_iff.mp hx y).symm)

theorem centralizerCard (h : Minimal s q) {x : H} (hx : x ∉ fixed s) :
    Nat.card (fixed s) * Nat.card (h.commHom x).ker = Nat.card H := by
  have hc := (h.commHom x).ker.card_eq_card_quotient_mul_card_subgroup
  rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv,
    h.comm_range hx, eq_comm] at hc

omit [Finite H] in
theorem squareAgree {x y : H} : (x*y)^2 = y^2 ↔ ⁅x,y⁆ = x^2 := by
  rw [pow_two, pow_two, ← mul_assoc (x*y), mul_right_cancel_iff, commutatorElement_def,
    pow_two, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc x x y,
    mul_assoc x (x*y), mul_left_cancel_iff, eq_comm]

end Gauss.MinOdd.Minimal
end

section
namespace Gauss.MinOdd.Minimal
open Subgroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] [Fintype H] {q : ℕ} {s : MulAut H}

/-- Number of square roots of a given fixed element. -/
noncomputable def roots (z : fixed s) : ℕ := Nat.card {x : H // x^2 = z.val}

theorem roots_filter (z : fixed s) :
    roots z = (Finset.univ.filter fun x : H => x^2 = z.val).card := by
  rw [roots, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem weighted (h : Minimal s q) (f : fixed s → ℕ) :
    ∑ z : fixed s, roots z * f z = ∑ x : H, f ⟨x^2,h.sq x⟩ := by
  let g : H → fixed s := fun x => ⟨x^2,h.sq x⟩
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => f (g x))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hm : (Finset.univ.filter fun x : H => g x = z) =
      Finset.univ.filter fun x => x^2 = z.val := by
    ext
    simp only [Finset.mem_filter, Subtype.ext_iff, g]
  rw [Finset.sum_congr rfl (fun x hx => congrArg f (Finset.mem_filter.mp hx).2),
    Finset.sum_const, smul_eq_mul, hm, roots_filter]

theorem roots_sum (h : Minimal s q) : ∑ z : fixed s, roots z = Nat.card H := by
  simpa using h.weighted (fun _ => 1)

theorem fiberCard (h : Minimal s q) (x : H) :
    Nat.card (fixed s) * Nat.card {y : H // (x*y)^2 = y^2} =
      Nat.card H + (if x ∈ fixed s then (Nat.card (fixed s) - 1) * Nat.card H else 0) := by
  by_cases hx : x ∈ fixed s
  · have hx2 := h.square_fixed hx
    have hh : ∀ y : H, (x*y)^2 = y^2 := by
      intro y
      have hc : Commute x y := (mem_center_iff.mp (h.central hx) y).symm
      rw [hc.mul_pow, hx2, one_mul]
    rw [if_pos hx, Nat.card_congr (Equiv.subtypeUnivEquiv hh)]
    have he : Nat.card (fixed s) - 1 + 1 = Nat.card (fixed s) :=
      Nat.sub_add_cancel Nat.card_pos
    rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, he]
  obtain ⟨a,ha⟩ := show x ^ 2 ∈ (h.commHom x).range from
    (h.comm_range hx).symm ▸ h.sq x
  let e : {y : H // (x*y)^2 = y^2} ≃ (h.commHom x).ker :=
    (Equiv.subtypeEquivRight (q := fun y => (h.commHom x) y = (h.commHom x) a)
      (fun y => by rw [ha]; exact squareAgree)).trans ((h.commHom x).fiberEquivKer a)
  rw [Nat.card_congr e, h.centralizerCard hx, if_neg hx, add_zero]

/-- Count ordered pairs with equal squares. For fixed x, the pairs
(xy,y) satisfy a single commutator equation. -/
theorem energy (h : Minimal s q) :
    Nat.card (fixed s) * (∑ z : fixed s, (roots z)^2) =
      Nat.card H ^ 2 + Nat.card (fixed s) * ((Nat.card (fixed s)-1) * Nat.card H) := by
  have hh : ∀ z : fixed s, roots z =
      ∑ y : H, if y ^ 2 = z.val then 1 else 0 := by
    intro z
    rw [roots_filter, Finset.sum_boole, Nat.cast_id]
  have he : ∀ y : H, roots (s := s) ⟨y^2,h.sq y⟩ =
      ∑ x : H, if (x*y)^2 = y^2 then 1 else 0 := by
    intro y
    rw [hh]
    exact (Equiv.sum_comp (Equiv.mulRight y) (fun a => if a ^ 2 = y ^ 2 then 1 else 0)).symm
  simp_rw [pow_two (roots _)]
  rw [h.weighted roots]
  simp_rw [he]
  rw [Finset.sum_comm, Finset.mul_sum]
  have ht (x : H) :
      Nat.card (fixed s) * (∑ y : H, if (x*y)^2 = y^2 then 1 else 0) =
        Nat.card H + (if x ∈ fixed s then (Nat.card (fixed s) - 1) * Nat.card H else 0) := by
    rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact h.fiberCard x
  rw [Finset.sum_congr rfl (fun x _ => ht x), Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    ← Fintype.card_subtype, smul_eq_mul, smul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, pow_two]


theorem cauchy (h : Minimal s q) :
    ∃ a b : ℕ, a + roots (1 : fixed s) = Nat.card H ∧
      b + (roots (1 : fixed s)) ^ 2 = ∑ z : fixed s, (roots z)^2 ∧
      a ^ 2 ≤ (Nat.card (fixed s) - 1) * b := by
  let T := (Finset.univ : Finset (fixed s)).erase 1
  refine ⟨∑ z ∈ T, roots z, ∑ z ∈ T, (roots z)^2, ?_, ?_, ?_⟩
  · rw [← h.roots_sum]
    exact Finset.sum_erase_add _ roots (Finset.mem_univ _)
  · exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have ht : T.card = Nat.card (fixed s) - 1 := by
    rw [show T = _ from rfl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => 1) roots
  simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one, ht] using hh

end Gauss.MinOdd.Minimal
end

section
namespace Gauss.MinOdd
open Subgroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] [Fintype H] {q : ℕ} {s : MulAut H}

/-- Every elementary abelian subgroup has rank at most two. -/
def Small (H : Type*) [Group H] : Prop :=
  ∀ A : Subgroup H, (∀ x : A, x^2 = 1) → Nat.card A ≤ 4

namespace Minimal

theorem smallJoin (hb : Small H) {A : Subgroup H} (he : ∀ a : A, a^2 = 1)
    (h4 : Nat.card A = 4) {x : H} (hc : x ∈ centralizer (A : Set H))
    (hx : x ^ 2 = 1) : x ∈ A := by
  by_contra hn
  have h := hb _ (Two.exp_double hc he hx)
  rw [Two.card_double (centralizer_le_normalizer _ hc) hn (by rw [hx]; exact one_mem _), h4] at h
  omega

theorem fixed_exp (h : Minimal s q) (a : fixed s) : a ^ 2 = 1 :=
  Subtype.ext (h.square_fixed a.property)

theorem centralize (h : Minimal s q) (x : H) : x ∈ centralizer (fixed s : Set H) :=
  mem_centralizer_iff.mpr fun _ ha => (mem_center_iff.mp (h.central ha) x).symm

theorem roots_one (h : Minimal s q) (hx : ∀ x : H, x ^ 2 = 1 → x ∈ fixed s) :
    roots (1 : fixed s) = Nat.card (fixed s) := by
  rw [roots]
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun x => ⟨hx x, fun hy => h.square_fixed hy⟩))

theorem roots_four (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 4) :
    roots (1 : fixed s) = 4 := by
  rw [h.roots_one (fun x => smallJoin hb h.fixed_exp hw (h.centralize x)), hw]

theorem size_four (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 4) :
    Nat.card H ≤ 64 := by
  obtain ⟨a,b,ha,hb',hc⟩ := h.cauchy
  have hh := h.energy
  rw [h.roots_four hb hw] at ha hb'
  rw [hw, ← hb'] at hh
  rw [hw] at hc
  norm_num only at hh hc
  by_contra! hgt
  nlinarith

/-- If x is a noncentral involution, at most four solutions of y²=1
commute with it. Outside its centralizer each pair y,xy contains at most one. -/
theorem roots_two (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 2) :
    4 * roots (1 : fixed s) ≤ Nat.card H + 16 := by
  by_cases hex : ∀ x : H, x^2 = 1 → x ∈ fixed s
  · rw [h.roots_one hex, hw]; omega
  push Not at hex
  obtain ⟨x,hx,hx'⟩ := hex
  let A := fixed s ⊔ zpowers x
  have hA : Nat.card A = 4 := by
    rw [show A = _ from rfl, Two.card_double (centralizer_le_normalizer _ (h.centralize x))
      hx' (by rw [hx]; exact one_mem _), hw]
  let K := (h.commHom x).ker
  have hK : 2 * Nat.card K = Nat.card H := hw ▸ h.centralizerCard hx'
  have hmc (y : H) (hy : y ∈ K) : x*y = y*x :=
    commutatorElement_eq_one_iff_mul_comm.mp hy
  let a := fun y : H => if y^2 = 1 then (1 : ℕ) else 0
  have hf : ∀ y : H,
      a y + a (x*y) + (if y ∈ K then 1 else 0) ≤ 1 + (if y ∈ A then 2 else 0) := by
    intro y
    by_cases hy : y ∈ K
    · have hc : y ∈ centralizer (A : Set H) := by
        have h' : A ≤ centralizer ({y} : Set H) := by
          apply sup_le
          · intro z hz
            exact mem_centralizer_iff.mpr (by
              rintro _ (rfl : _ = y)
              exact mem_center_iff.mp (h.central hz) _)
          · exact zpowers_le.mpr (mem_centralizer_iff.mpr (by
              rintro _ (rfl : _ = y)
              exact (hmc _ hy).symm))
        exact mem_centralizer_iff.mpr (fun z hz => (mem_centralizer_iff.mp (h' hz) y rfl).symm)
      have he : (x*y)^2 = y^2 := by rw [(show Commute x y from hmc y hy).mul_pow,hx,one_mul]
      by_cases hy2 : y^2 = 1
      · have hm := smallJoin hb (Two.exp_double (h.centralize x) h.fixed_exp hx) hA hc hy2
        simp [a,he,hy2,hy,show y ∈ A from hm]
      · simp [a,he,hy2,hy]
    · have hne : (x*y)^2 ≠ y^2 :=
        fun he => hy ((squareAgree.mp he).trans hx)
      unfold a
      split_ifs <;> first | omega | grind
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hf y)
  have ht : ∑ y : H, a (x*y) = ∑ y : H, a y := Equiv.sum_comp (Equiv.mulLeft x) a
  have hr : ∑ y : H, a y = roots (1 : fixed s) := by
    unfold a
    rw [Finset.sum_boole, Nat.cast_id, roots_filter]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ht, hr, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hsum
  change roots (1 : fixed s) + roots (1 : fixed s) + Nat.card K • (1 : ℕ) ≤
    Nat.card H • (1 : ℕ) + Nat.card A • (2 : ℕ) at hsum
  simp only [smul_eq_mul, mul_one, hA] at hsum
  omega

theorem size_two (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 2) :
    Nat.card H ≤ 32 := by
  obtain ⟨a,b,ha,hb',hc⟩ := h.cauchy
  have hh := h.energy
  have ht := h.roots_two hb hw
  rw [hw, ← hb'] at hh
  rw [hw] at hc
  norm_num only at hh hc
  by_contra! hgt
  have hl : Nat.card H + 2 * roots (1 : fixed s) ≤ 2 * a + 16 := by omega
  have hk : (Nat.card H - 16)^2 ≤
      (2 * (a - roots (1 : fixed s)))^2 := by
    exact Nat.pow_le_pow_left (by omega) _
  have hn : Nat.card H - 16 + 16 = Nat.card H := by omega
  have hm : a - roots (1 : fixed s) + roots (1 : fixed s) = a := by omega
  nlinarith

end Minimal
end Gauss.MinOdd
end

section
namespace Gauss.MinOdd.Minimal
open Subgroup MulAction
open scoped Classical

variable {H : Type*} [Group H] [Fintype H] {q : ℕ} {s : MulAut H}

theorem ltCard (h : Minimal s q) : Nat.card (fixed s) < Nat.card H := by
  obtain ⟨x,hx⟩ := h.moved
  exact Finite.card_subtype_lt hx

omit [Fintype H] in
theorem fixPow {x : H} (hx : x ∈ fixed s) (g : zpowers s) : g.val x = x := by
  have hu : zpowers s ≤ stabilizer (MulAut H) x := zpowers_le.mpr (mem_stabilizer_iff.mpr hx)
  exact mem_stabilizer_iff.mp (hu g.property)

theorem dvd_size (h : Minimal s q) : q ∣ Nat.card H - Nat.card (fixed s) := by
  let : Fact q.Prime := ⟨h.prime⟩
  have hp : IsPGroup q (zpowers s) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, h.ord, pow_one])
  have hi : fixedPoints (zpowers s) H = (fixed s : Set H) := by
    ext x
    exact ⟨fun hf => hf ⟨s,mem_zpowers s⟩, fixPow⟩
  have hh := hp.card_modEq_card_fixedPoints H
  rw [hi] at hh
  exact (Nat.modEq_iff_dvd' h.ltCard.le).mp hh.symm

theorem dvd_roots (h : Minimal s q) {z : fixed s} (hz : z ≠ 1) : q ∣ roots z := by
  let : Fact q.Prime := ⟨h.prime⟩
  have hp : IsPGroup q (zpowers s) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, h.ord, pow_one])
  let Y := {x : H // x^2 = z.val}
  let : MulAction (zpowers s) Y := {
    smul := fun g x => ⟨g.val x.val, by rw [← map_pow, x.property]; exact fixPow z.property g⟩
    one_smul := fun _ => Subtype.ext rfl
    mul_smul := fun _ _ _ => Subtype.ext rfl }
  have hi : fixedPoints (zpowers s) Y = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he : x.val ∈ fixed s := congrArg Subtype.val (hx ⟨s,mem_zpowers s⟩)
    exact hz (Subtype.ext (x.property.symm.trans (h.square_fixed he)))
  have hh := hp.card_modEq_card_fixedPoints Y
  rw [hi, show Nat.card (∅ : Set Y) = 0 by simp] at hh
  exact Nat.modEq_zero_iff_dvd.mp hh

set_option maxHeartbeats 1600000 in
private theorem numericFour :
    ∀ k : Fin 7, ∀ r : Fin 61, r.val.Prime → r.val ≠ 2 → 4 < 2^k.val →
      r.val ∣ (2^k.val - 4) → r.val^2 ∣ ((2^k.val)^2 + 12 * 2^k.val - 64) →
      2^k.val = 64 ∧ r.val = 5 := by decide +kernel

theorem caseFour (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 4) :
    Nat.card H = 64 ∧ q = 5 := by
  have hlt := h.ltCard
  have hd := h.dvd_size
  have hh := h.energy
  let T := (Finset.univ : Finset (fixed s)).erase 1
  have hn : q^2 ∣ ∑ z ∈ T, (roots z)^2 := by
    exact Finset.dvd_sum fun z hz => pow_dvd_pow_of_dvd
      (h.dvd_roots (Finset.mem_erase.mp hz).1) _
  rw [hw, ←Finset.sum_erase_add _ _ (Finset.mem_univ (1 : fixed s)), h.roots_four hb hw] at hh
  norm_num only at hh
  have he : q^2 ∣ (Nat.card H^2 + 12 * Nat.card H - 64) := by
    have h' : Nat.card H^2 + 12 * Nat.card H - 64 = 4 * ∑ z ∈ T, (roots z)^2 := by
      unfold T
      omega
    rw [h']
    exact dvd_mul_of_dvd_right hn _
  rw [hw] at hlt hd
  have hk := h.size_four hb hw
  have hq := Nat.le_of_dvd (by omega : 0 < Nat.card H - 4) hd
  obtain ⟨k,hk'⟩ := h.two.exists_card_eq
  rw [hk'] at hk hd hlt he ⊢
  have hl : k ≤ 6 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^k ≤ 2^6 from hk)
  apply numericFour ⟨k,by omega⟩ ⟨q,by rw [←hk'] at hk; omega⟩ h.prime h.odd hlt hd he

set_option maxHeartbeats 1600000 in
private theorem numericTwo :
    ∀ k : Fin 6, ∀ a : Fin 33, 2 < 2^k.val → a.val ≤ 2^k.val →
      4 * a.val ≤ 2^k.val + 16 →
      2 * (a.val^2 + (2^k.val - a.val)^2) = (2^k.val)^2 + 2 * 2^k.val →
      (2^k.val = 8 ∧ (a.val = 2 ∨ a.val = 6)) ∨
      (2^k.val = 32 ∧ a.val = 12) := by decide +kernel

theorem caseTwo (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 2) :
    (Nat.card H = 8 ∧ roots (1 : fixed s) = 2) ∨
    (Nat.card H = 32 ∧ roots (1 : fixed s) = 12) := by
  obtain ⟨z,hz,hz'⟩ := (Nat.card_eq_two_iff' (1 : fixed s)).mp hw
  have hu : (Finset.univ : Finset (fixed s)) = {1,z} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact or_iff_not_imp_left.mpr (hz' x)
  have hr := h.roots_sum
  have hh := h.energy
  have hd := h.dvd_roots hz
  have hl := h.ltCard
  have hn := h.size_two hb hw
  have hb' := h.roots_two hb hw
  rw [hw] at hl hh
  rw [hu, Finset.sum_insert (by simp [hz.symm]), Finset.sum_singleton] at hr hh
  norm_num only [one_mul] at hh
  have ht : roots z = Nat.card H - roots (1 : fixed s) := by omega
  rw [ht] at hh
  obtain ⟨k,hk⟩ := h.two.exists_card_eq
  rw [hk] at hn hr hl hh hb' ⊢
  have hl' : k ≤ 5 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^k ≤ 2^5 from hn)
  rcases numericTwo ⟨k,by omega⟩ ⟨roots (1 : fixed s),by omega⟩ hl
      (show roots (1 : fixed s) ≤ 2 ^ k by omega) hb' hh with ⟨he,he'|he'⟩|ha
  · exact .inl ⟨he,he'⟩
  · change 2 ^ k = 8 at he
    change roots (1 : fixed s) = 6 at he'
    rw [show roots z = 2 by omega] at hd
    exact (h.odd ((Nat.prime_dvd_prime_iff_eq h.prime Nat.prime_two).mp hd)).elim
  exact .inr ha

end Gauss.MinOdd.Minimal
end

section
namespace Gauss.MinOdd
open Subgroup QuaternionGroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] {q : ℕ} {s : MulAut H}

theorem q8_embed {x y : H} (hx : x^4 = 1) (hn : x^2 ≠ 1)
    (hy : y^2 = x^2) (hc : x*y = y*x⁻¹) :
    ∃ u : Q8.Q →* H, Function.Injective u := by
  let r : ZMod (2*2) → H := fun n => x ^ n.val
  have ha (i j) : r (i+j) = r i * r j := by
    unfold r
    rw [ZMod.val_add, ← pow_add]
    have ht := congrArg (x ^ ·) (Nat.mod_add_div (i.val+j.val) 4)
    rw [pow_add, pow_mul, hx, one_pow, mul_one] at ht
    exact ht
  have h0 : r 0 = 1 := by simp [r]
  have hs (i j) : r (j-i) = (r i)⁻¹ * r j := by
    rw [eq_inv_mul_iff_mul_eq, ← ha, add_sub_cancel]
  have hm (i) : r i * y = y * (r i)⁻¹ := by
    suffices ∀ n : ℕ, x^n * y = y * (x^n)⁻¹ from this i.val
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc,
        ← pow_succ, pow_succ', mul_inv_rev]
  let u : Q8.Q →* H := {
    toFun a := match a with
      | .a i => r i
      | .xa i => y * r i
    map_one' := h0
    map_mul' := by
      rintro (i|i) (j|j)
      · exact ha i j
      · change y * r (j-i) = r i * (y * r j)
        rw [hs, ← mul_assoc, ← hm, mul_assoc]
      · change y * r (i+j) = y * r i * r j
        rw [ha, mul_assoc]
      · change r ((2 : ZMod (2*2)) + j - i) = y * r i * (y * r j)
        rw [add_sub_assoc, ha, hs, show r 2 = y^2 from hy.symm, pow_two, mul_assoc,
          ← mul_assoc y ((r i)⁻¹), ← hm, mul_assoc (r i), mul_assoc] }
  refine ⟨u,(injective_iff_map_eq_one u).mpr ?_⟩
  intro a he
  have hv : ∀ b : Q8.Q, b = 1 ∨ b = Q8.z ∨ b^2 = Q8.z := by decide +kernel
  rcases hv a with h|h|h
  · exact h
  · exact (hn ((congrArg u h.symm).trans he)).elim
  · exact (hn ((congrArg u h.symm).trans (by rw [map_pow,he,one_pow]))).elim

namespace Minimal
variable [Fintype H]

theorem q8_of_two (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 2) :
    ∃ u : Q8.Q →* H, Function.Injective u := by
  have hn : 2 * roots (1 : fixed s) < Nat.card H := by
    rcases h.caseTwo hb hw with hh|hh <;> omega
  let T := Finset.univ.filter fun x : H => x^2 = 1
  have ht : T.card = roots (1 : fixed s) := (roots_filter (1 : fixed s)).symm
  obtain ⟨x,hx⟩ : ∃ x : H, x^2 ≠ 1 := by
    by_contra! hf
    have hu : T = Finset.univ := Finset.filter_true_of_mem fun a _ => hf a
    rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card] at ht
    omega
  let K := (h.commHom x).ker
  have hk : 2 * Nat.card K = Nat.card H := hw ▸ h.centralizerCard (mt h.square_fixed hx)
  obtain ⟨y,hy,hk'⟩ : ∃ y : H, y^2 ≠ 1 ∧ y ∉ K := by
    by_contra! hf
    let U := Finset.univ.filter fun a : H => a ∈ K
    have hu : U.card = Nat.card K := by
      rw [show U = _ from rfl, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hl : Finset.univ ⊆ T ∪ U := by
      intro a _
      by_cases he : a^2 = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf a he⟩)
    have hm := (Finset.card_le_card hl).trans (Finset.card_union_le T U)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hu, ht] at hm
    omega
  obtain ⟨z,_,hz⟩ := (Nat.card_eq_two_iff' (1 : fixed s)).mp hw
  have hz' {a : H} (ha : a ∈ fixed s) (ha1 : a ≠ 1) : a = z.val :=
    congrArg Subtype.val (hz ⟨a,ha⟩ fun e => ha1 (congrArg Subtype.val e))
  have he : ⁅x,y⁆ = x^2 :=
    (hz' (h.comm_fixed x y) hk').trans (hz' (h.sq x) hx).symm
  refine q8_embed (h.fourth x) hx ((hz' (h.sq y) hy).trans (hz' (h.sq x) hx).symm) ?_
  have hh := squareAgree.mpr he
  rw [pow_two, pow_two, ← mul_assoc, mul_right_cancel_iff] at hh
  exact eq_mul_inv_of_mul_eq hh

theorem klein_of_two (h : Minimal s q) (hb : Small H) (hw : Nat.card (fixed s) = 2)
    (hn : Nat.card H = 32) :
    ∃ A : Subgroup H, Nat.card A = 4 ∧ ∀ a : A, a^2 = 1 := by
  have hu : ¬ ∀ x : H, x^2 = 1 → x ∈ fixed s := by
    intro he
    have hr := h.roots_one he
    rcases h.caseTwo hb hw with hh|hh <;> omega
  push Not at hu
  obtain ⟨x,hx,hx'⟩ := hu
  refine ⟨_,?_,Two.exp_double (h.centralize x) h.fixed_exp hx⟩
  rw [Two.card_double (centralizer_le_normalizer _ (h.centralize x)) hx'
    (by rw [hx]; exact one_mem _), hw]

end Minimal
end Gauss.MinOdd
end

section
namespace Gauss.MinOdd
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G} {s : MulAut B} {q : ℕ}

theorem small (h : f G < 7/2) (ht : IsPGroup 2 B) : Small B := by
  intro A he
  by_contra! hgt
  obtain ⟨k,hk⟩ := (ht.to_subgroup A).exists_card_eq
  have h8 : 2^3 ≤ Nat.card A := by
    rw [hk] at hgt ⊢
    exact Nat.pow_le_pow_right (by decide)
      (show 3 ≤ k from (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        (show 2^2 < 2^k from hgt))
  obtain ⟨F,hle,hf⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card Nat.prime_two ht h8
  have he' : ∀ x : F.map B.subtype, x ^ 2 = 1 := by
    rintro ⟨_,x,hx,rfl⟩
    exact Subtype.ext (congrArg (fun a : A => (a.val : G)) (he ⟨x,hle hx⟩))
  exact noEight h he' (by rw [card_map_of_injective B.subtype_injective,hf]; decide)

theorem noKleinQ8 (h : f G < 7/2) {A : Subgroup G}
    (hr : Nat.card A = 4) (he : ∀ a : A, a^2 = 1)
    (hq : Nonempty (B ≃* Q8.Q)) (hd : ¬ 3 ∣ actionSize B) : False := by
  have hn := elemNotCyclic (by rw [hr]; decide) he (by decide)
  have ha := IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card A = 2 ^ 2 from hr)
  have hbound := add_charges (universalCap Nat.prime_two he hn) _ (by
    intro K hk
    obtain ⟨L,hle,⟨e⟩⟩ := (Finset.mem_filter.mp hk).2
    have hnc : ¬ IsMulCommutative K := by
      intro hc
      let u := (inclusion hle).comp e.symm.toMonoidHom
      have hi : Function.Injective u := (inclusion_injective hle).comp e.symm.injective
      apply Q8.noncomm
      apply hi
      rw [map_mul,map_mul]
      exact isMulCommutative_iff.mp hc _ _
    exact Finset.sum_eq_zero (fun C _ => by simp [row, cweight, hnc]))
    (orbit_lower_total A cweight (c := ccost A) (by
      intro C ho
      obtain ⟨e⟩ := conjEquiv ho
      rw [cweight_sum (commOfEquiv e ha), ccost_conj ho]))
    (q8_cost_no_three hq hd)
  linarith [Two.low_cost h he hr]

theorem q8_case (h : f G < 7/2) (hm : Minimal s q) (hs : s ∈ B.normalizerMonoidHom.range)
    (hw : Nat.card (fixed s) = 2) :
    ∃ L : Subgroup G, Nonempty (L ≃* Q8.Q) ∧ 3 ∣ actionSize L := by
  have hb := small h hm.two
  obtain ⟨u,hi⟩ := hm.q8_of_two hb hw
  rcases hm.caseTwo hb hw with ⟨hc,_⟩ | ⟨hc,_⟩
  · have he : Function.Bijective u :=
      (Nat.bijective_iff_injective_and_card u).mpr ⟨hi,Q8.card.trans hc.symm⟩
    refine ⟨B,⟨(MulEquiv.ofBijective u he).symm⟩,?_⟩
    have hd := hm.dvd_size
    rw [hw,hc] at hd
    have hq : q = 3 := by
      have hd' : q ∣ 2 * 3 := hd
      exact (Nat.prime_dvd_prime_iff_eq hm.prime Nat.prime_three).mp
        ((hm.prime.dvd_mul.mp hd').resolve_left
          (fun ha => hm.odd ((Nat.prime_dvd_prime_iff_eq hm.prime Nat.prime_two).mp ha)))
    rw [← hq, ← hm.ord]
    exact B.normalizerMonoidHom.range.orderOf_dvd_natCard hs
  obtain ⟨A,hr,ha⟩ := hm.klein_of_two hb hw hc
  let v := B.subtype.comp u
  have hv : Nonempty (v.range ≃* Q8.Q) :=
    ⟨(MonoidHom.ofInjective (show Function.Injective v from B.subtype_injective.comp hi)).symm⟩
  refine ⟨v.range,hv,?_⟩
  by_contra hd
  refine noKleinQ8 h (A := A.map B.subtype)
    (by rw [card_map_of_injective B.subtype_injective,hr]) ?_ hv hd
  rintro ⟨_,x,hx,rfl⟩
  exact Subtype.ext (congrArg (fun a : A => (a.val : G)) (ha ⟨x,hx⟩))

theorem reduce (h : f G < 7/2) (hm : Minimal s q) (hs : s ∈ B.normalizerMonoidHom.range) :
    (∃ L : Subgroup G, Nonempty (L ≃* Q8.Q) ∧ 3 ∣ actionSize L) ∨
    Nat.card (fixed s) = 4 ∧ Nat.card B = 64 ∧ q = 5 := by
  have hb := small h hm.two
  have h4 := hb _ hm.fixed_exp
  obtain ⟨k,hk⟩ := (hm.two.to_subgroup (fixed s)).exists_card_eq
  have hk' : k ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (show 2^k ≤ 2^2 by rw [← hk]; exact h4)
  interval_cases k
  · have he : ∀ x : B, x^2 = 1 := by
      intro x
      exact mem_bot.mp ((Subgroup.card_eq_one.mp hk) ▸ hm.sq x)
    have hle : Nat.card B ≤ 4 := by
      have ht := hb ⊤ (fun a => Subtype.ext (he a.val))
      rwa [card_top] at ht
    have hd := hm.dvd_size
    have hlt := hm.ltCard
    have hp := hm.prime.two_le
    have hq := hm.odd
    have hq' := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
    rw [hk, pow_zero] at hq'
    have hc : Nat.card B = 4 := by omega
    have hd' : q ∣ actionSize B := hm.ord ▸ B.normalizerMonoidHom.range.orderOf_dvd_natCard hs
    rcases klein_action h he hc with hh|hh <;> have := Nat.le_of_dvd
      (show 0 < actionSize B from Nat.card_pos) hd' <;> omega
  · exact .inl (q8_case h hm hs hk)
  exact .inr ⟨hk,hm.caseFour hb hk⟩

end Gauss.MinOdd
end

section
namespace Gauss.MinOdd
open Subgroup
open scoped Classical commutatorElement

variable {M : Type*} [Group M] [Fintype M]

theorem smallGraph {u v a b c d : M}
    (hu : u ∈ center M) (hv : v ∈ center M) (hu2 : u^2 = 1) (hv2 : v^2 = 1)
    (ha : a^2 = u*v) (hb : b^2 = a^2) (hc : c^2 = a^2) (hd : d^2 = a^2)
    (hba : ⁅b,a⁆ = u) (hcb : ⁅c,b⁆ = u) (hdc : ⁅d,c⁆ = u)
    (hca : ⁅c,a⁆ = v) (hdb : ⁅d,b⁆ = v) (hda : ⁅d,a⁆ = v) :
    ∃ L : Subgroup M, Nat.card L ≤ 64 ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ d ∈ L := by
  let Z := zpowers u ⊔ zpowers v
  have hZ : Z ≤ center M := sup_le (zpowers_le.mpr hu) (zpowers_le.mpr hv)
  have hvz : v ∈ centralizer (zpowers u : Set M) :=
    mem_centralizer_iff.mpr (fun _ _ => mem_center_iff.mp hv _)
  have h0 : Nat.card Z ≤ 4 := by
    have hm : Nat.card (zpowers u) ≤ 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one (by decide) hu2
    exact (card_join_cyclic_le (by decide : 0<2) (centralizer_le_normalizer _ hvz)
      (by rw [hv2]; exact one_mem _)).trans (Nat.mul_le_mul_left 2 hm)
  have huz : u ∈ Z := mem_sup_left (mem_zpowers _)
  have hvz' : v ∈ Z := mem_sup_right (mem_zpowers _)
  have hzz : u*v ∈ Z := Z.mul_mem huz hvz'
  let A := Z ⊔ zpowers a
  let B := A ⊔ zpowers b
  let C := B ⊔ zpowers c
  let D := C ⊔ zpowers d
  have hza : Z ≤ A := le_sup_left
  have hab : A ≤ B := le_sup_left
  have hbc : B ≤ C := le_sup_left
  have hcd : C ≤ D := le_sup_left
  have hzb := hza.trans hab
  have hzc := hzb.trans hbc
  have hma : a ∈ A := mem_sup_right (mem_zpowers _)
  have hmb : b ∈ B := mem_sup_right (mem_zpowers _)
  have hmc : c ∈ C := mem_sup_right (mem_zpowers _)
  have hz {P : Subgroup M} (hp : Z ≤ P) (x : M) :
      Z ≤ P.comap (MulAut.conj x).toMonoidHom := by
    intro y hy
    change x * y * x⁻¹ ∈ P
    rw [mem_center_iff.mp (hZ hy), mul_inv_cancel_right]
    exact hp hy
  have hg {P : Subgroup M} {x y : M} (hp : Z ≤ P) (hy : y ∈ P) (he : ⁅x,y⁆ ∈ Z) :
      zpowers y ≤ P.comap (MulAut.conj x).toMonoidHom := by
    apply zpowers_le.mpr
    change x * y * x⁻¹ ∈ P
    have hh := P.mul_mem (hp he) hy
    rwa [commutatorElement_def,inv_mul_cancel_right] at hh
  have grow {P : Subgroup M} {x : M} (hp : Z ≤ P) (hx : x^2 = u*v)
      (hi : P ≤ P.comap (MulAut.conj x).toMonoidHom) :
      Nat.card (P ⊔ zpowers x : Subgroup M) ≤ 2 * Nat.card P := by
    apply card_join_cyclic_le (by decide : 0<2) _ (hx.symm ▸ hp hzz)
    rw [mem_normalizer_iff_map_conj_eq]
    apply eq_of_le_of_card_ge (Subgroup.map_le_iff_le_comap.mpr hi)
    rw [card_map_of_injective (MulAut.conj x).injective]
  have h1 : Nat.card A ≤ 2 * Nat.card Z := grow le_rfl ha (hz le_rfl a)
  have h2 : Nat.card B ≤ 2 * Nat.card A := grow hza (hb.trans ha)
    (sup_le (hz hza b) (hg hza hma (hba.symm ▸ huz)))
  have h3 : Nat.card C ≤ 2 * Nat.card B := grow hzb (hc.trans ha)
    (sup_le (sup_le (hz hzb c) (hg hzb (hab hma) (hca.symm ▸ hvz')))
      (hg hzb hmb (hcb.symm ▸ huz)))
  have h4 : Nat.card D ≤ 2 * Nat.card C := grow hzc (hd.trans ha)
    (sup_le (sup_le (sup_le (hz hzc d) (hg hzc (hbc (hab hma)) (hda.symm ▸ hvz')))
      (hg hzc (hbc hmb) (hdb.symm ▸ hvz'))) (hg hzc hmc (hdc.symm ▸ huz)))
  exact ⟨D,by omega,hcd (hbc (hab hma)),hcd (hbc hmb),hcd hmc,mem_sup_right (mem_zpowers _)⟩

end Gauss.MinOdd
end

section
namespace Gauss.MinOdd
open Subgroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] [Fintype H] {s t : MulAut H}

def prodFive (s : MulAut H) (x : H) := x * s x * s (s x) * s (s (s x)) * s (s (s (s x)))

def Good (s : MulAut H) (x : H) := prodFive s x = 1 ∧ x ≠ 1

namespace Minimal

theorem gen_eq (h : Minimal s 5) (ht : t ∈ zpowers s) (hn : t ≠ 1) :
    zpowers t = zpowers s := by
  apply eq_of_le_of_card_ge (zpowers_le.mpr ht)
  have hd : orderOf t ∣ 5 := h.ord ▸ orderOf_dvd_of_mem_zpowers ht
  rw [Nat.card_zpowers, Nat.card_zpowers, h.ord, (h.prime.eq_one_or_self_of_dvd _ hd).resolve_left
    (mt orderOf_eq_one_iff.mp hn)]

omit [Fintype H] in
theorem gen_fix (he : zpowers t = zpowers s) : fixed t = fixed s := by
  have hs : s ∈ zpowers t := by rw [he]; exact mem_zpowers _
  have ht : t ∈ zpowers s := by rw [← he]; exact mem_zpowers _
  exact le_antisymm (fun _ hx => fixPow hx ⟨s,hs⟩) (fun _ hx => fixPow hx ⟨t,ht⟩)

theorem gen_min (h : Minimal s 5) (he : zpowers t = zpowers s) : Minimal t 5 := by
  refine ⟨h.two,h.prime,h.odd,?_,?_⟩
  · rw [← Nat.card_zpowers,he,Nat.card_zpowers,h.ord]
  intro L hL hne
  rw [gen_fix he]
  apply h.min L _ hne
  have hs : s ∈ zpowers t := by rw [he]; exact mem_zpowers _
  obtain ⟨n,hl,hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hs)
  rw [← hn]
  clear hn hl
  induction n with
  | zero => exact L.map_id
  | succ n ih =>
    rw [pow_succ']
    change L.map (t.toMonoidHom.comp (t^n).toMonoidHom) = L
    rw [← Subgroup.map_map,ih,hL]

omit [Fintype H] in
theorem step (h : Minimal s 5) (x : H) : s (s (s (s (s x)))) = x :=
  DFunLike.congr_fun (show s^5 = 1 by rw [← h.ord,pow_orderOf_eq_one]) x

theorem prod_fixed (h : Minimal s 5) (x : H) : prodFive s x ∈ fixed s := by
  by_contra hn
  apply h.delta hn
  have he : s (prodFive s x) / prodFive s x = ⁅x⁻¹,prodFive s x⁆ := by
    unfold prodFive
    rw [map_mul,map_mul,map_mul,map_mul,h.step,commutatorElement_def,div_eq_mul_inv]
    group
  rw [he]
  exact h.comm_fixed _ _

theorem prod_mul (h : Minimal s 5) (x : H) {a : H} (ha : a ∈ fixed s) :
    prodFive s (x*a) = prodFive s x * a := by
  have hh (x y : H) : (x*a)*(y*a) = x*y := by
    rw [mul_assoc, ← mul_assoc a, ← mem_center_iff.mp (h.central ha), mul_assoc _ a,
      ← pow_two,h.square_fixed ha,mul_one]
  unfold prodFive
  simp only [map_mul, mem_fixed.mp ha]
  rw [hh, mul_assoc (x * s x) _ (s (s (s x)) * a), hh, ← mul_assoc, ← mul_assoc]

theorem prod_self (h : Minimal s 5) {x : H} (hx : x ∈ fixed s) : prodFive s x = x := by
  unfold prodFive
  simp only [mem_fixed.mp hx, ← pow_two,h.square_fixed hx,one_mul]

theorem good_moved (h : Minimal s 5) {x : H} (hx : Good s x) : x ∉ fixed s :=
  fun he => hx.2 ((h.prod_self he).symm.trans hx.1)

theorem good_card (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) (hn : Nat.card H = 64) :
    Nat.card {x : H // Good s x} = 15 := by
  let Z := {x : H // prodFive s x = 1}
  let e : H ≃ Z × (fixed s) := {
    toFun x := ⟨⟨x * prodFive s x, by rw [h.prod_mul x (h.prod_fixed x),
      ← pow_two,h.square_fixed (h.prod_fixed x)]⟩,⟨_,h.prod_fixed x⟩⟩
    invFun y := y.1.val * y.2.val
    left_inv x := by
      change x * prodFive s x * prodFive s x = x
      rw [mul_assoc,← pow_two,h.square_fixed (h.prod_fixed x),mul_one]
    right_inv y := by
      have hh := h.prod_mul y.1.val y.2.property
      rw [y.1.property,one_mul] at hh
      apply Prod.ext
      · apply Subtype.ext
        change y.1.val * y.2.val * prodFive s (y.1.val * y.2.val) = y.1.val
        rw [hh,mul_assoc,← pow_two,h.square_fixed y.2.property,mul_one]
      exact Subtype.ext hh }
  have hc := Nat.card_congr e
  rw [hn,Nat.card_prod,hw] at hc
  let U := Finset.univ.filter fun x : H => prodFive s x = 1
  have hh : U.card = Nat.card Z := by
    rw [show U = _ from rfl,← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have h1 : 1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.prod_self (one_mem _)⟩
  have hu : (Finset.univ.filter fun x : H => Good s x) = U.erase 1 := by
    ext x
    simp only [U,Good,Finset.mem_filter,Finset.mem_univ,true_and, Finset.mem_erase,and_comm]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,hu,Finset.card_erase_of_mem h1,hh]
  omega

end Minimal
end Gauss.MinOdd
end

section
namespace Gauss.MinOdd
open Subgroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] [Fintype H] {s : MulAut H}

namespace Minimal

theorem comm_swap (h : Minimal s 5) (x y : H) : ⁅y,x⁆ = ⁅x,y⁆ := by
  rw [← commutatorElement_inv, inv_eq_of_mul_eq_one_right
    (show ⁅x,y⁆ * ⁅x,y⁆ = 1 by rw [← pow_two, h.comm_sq])]

theorem comm_step (h : Minimal s 5) (x y : H) : ⁅s x,s y⁆ = ⁅x,y⁆ :=
  (map_commutatorElement _ _ _).symm.trans (mem_fixed.mp (h.comm_fixed _ _))

theorem comm_skip (h : Minimal s 5) (x : H) : ⁅x,s (s (s x))⁆ = ⁅x,s (s x)⁆ := by
  rw [← h.comm_step, ← h.comm_step, h.step, h.comm_swap]

theorem sq_step (h : Minimal s 5) (x : H) : (s x)^2 = x^2 := by
  rw [← map_pow,mem_fixed.mp (h.sq x)]

theorem sq_mul (h : Minimal s 5) (x y : H) : (x*y)^2 = ⁅x,y⁆ * x^2 * y^2 := by
  have he : x*y = ⁅x,y⁆ * (y*x) := by rw [commutatorElement_def]; group
  calc
    (x*y)^2 = ⁅x,y⁆ * (y*x) * (x*y) := by rw [pow_two]; exact congrArg (· * (x*y)) he
    _ = ⁅x,y⁆ * (y*x^2) * y := by rw [pow_two]; group
    _ = _ := by rw [mem_center_iff.mp (h.central (h.sq x)),pow_two y]; group

theorem sq_relation (h : Minimal s 5) {x : H} (hx : Good s x) :
    x ^ 2 = ⁅x,s x⁆ * ⁅x,s (s x)⁆ := by
  have hmul (x y z : H) : ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := map_mul (h.commHom x) y z
  let a := x * s x
  let b := s (s x) * s (s (s x))
  have he : a*b = (s (s (s (s x))))⁻¹ := by
    unfold a b
    rw [← mul_assoc]
    exact eq_inv_of_mul_eq_one_left hx.1
  have hu : b^2 = a^2 := by
    unfold a b
    rw [← map_mul, h.sq_step, ← map_mul,h.sq_step]
  have hv : (a*b)^2 = x^2 := by
    rw [he, inv_pow, h.sq_step, h.sq_step, h.sq_step, h.sq_step, inv_eq_of_mul_eq_one_right]
    exact (pow_two (x^2)).symm.trans (h.square_fixed (h.sq x))
  rw [h.sq_mul a b, hu,mul_assoc,← pow_two,h.square_fixed (h.sq a),mul_one] at hv
  rw [← hv]
  unfold a b
  rw [hmul,h.comm_swap _ (x * s x),h.comm_swap _ (x * s x),hmul,hmul,
    h.comm_swap x (s (s x)),h.comm_swap x (s (s (s x))),
    h.comm_swap (s x) (s (s x)),h.comm_swap (s x) (s (s (s x))),
    h.comm_step,h.comm_step,h.comm_skip, ← pow_two, h.comm_sq, mul_one]
  exact (h.comm_central x (s (s x)) ⁅x,s x⁆).symm

theorem orbitTop (h : Minimal s 5) {x : H} (hx : Good s x) {L : Subgroup H}
    (h₀ : x ∈ L) (h₁ : s x ∈ L) (h₂ : s (s x) ∈ L) (h₃ : s (s (s x)) ∈ L) :
    L = ⊤ := by
  let P := zpowers x ⊔ zpowers (s x) ⊔ zpowers (s (s x)) ⊔ zpowers (s (s (s x)))
  have hl : P ≤ L := sup_le (sup_le (sup_le (zpowers_le.mpr h₀) (zpowers_le.mpr h₁))
    (zpowers_le.mpr h₂)) (zpowers_le.mpr h₃)
  have hm : x ∈ P ∧ s x ∈ P ∧ s (s x) ∈ P ∧ s (s (s x)) ∈ P := by
    have ht : P ≤ P := le_rfl
    unfold P at ht
    rw [sup_le_iff,sup_le_iff,sup_le_iff,zpowers_le,zpowers_le,zpowers_le,zpowers_le] at ht
    exact ⟨ht.1.1.1,ht.1.1.2,ht.1.2,ht.2⟩
  obtain ⟨ha,hb,hc,hd⟩ := hm
  have he : s (s (s (s x))) ∈ P := by
    rw [eq_inv_of_mul_eq_one_right hx.1]
    exact P.inv_mem (P.mul_mem (P.mul_mem (P.mul_mem ha hb) hc) hd)
  have hi : P ≤ P.comap s.toMonoidHom :=
    sup_le (sup_le (sup_le (zpowers_le.mpr hb) (zpowers_le.mpr hc))
      (zpowers_le.mpr hd)) (zpowers_le.mpr he)
  exact top_le_iff.mp ((h.full P (fun _ hy => hi hy) ha (h.good_moved hx)) ▸ hl)

end Minimal
end Gauss.MinOdd
end

section
namespace Gauss.MinOdd.Minimal
open Subgroup
open scoped Classical commutatorElement

variable {H : Type*} [Group H] [Fintype H] {s t : MulAut H}

theorem graph (h : Minimal s 5) (k : Minimal t 5) {x y : H}
    (hx : Good s x) (hy : Good t y) :
    ∃ L : Subgroup (H × H), Nat.card L ≤ 64 ∧ (x,y) ∈ L ∧ (s x,t y) ∈ L ∧
      (s (s x), t (t y)) ∈ L ∧ (s (s (s x)), t (t (t y))) ∈ L := by
  refine smallGraph (u := (⁅x,s x⁆,⁅y,t y⁆)) (v := (⁅x,s (s x)⁆,⁅y,t (t y)⁆))
    (mem_center_iff.mpr fun z => Prod.ext (h.comm_central _ _ z.1) (k.comm_central _ _ z.2))
    (mem_center_iff.mpr fun z => Prod.ext (h.comm_central _ _ z.1) (k.comm_central _ _ z.2))
    (Prod.ext (h.comm_sq _ _) (k.comm_sq _ _)) (Prod.ext (h.comm_sq _ _) (k.comm_sq _ _))
    (Prod.ext (h.sq_relation hx) (k.sq_relation hy)) (Prod.ext (h.sq_step x) (k.sq_step y))
    (Prod.ext ((h.sq_step _).trans (h.sq_step x)) ((k.sq_step _).trans (k.sq_step y)))
    (Prod.ext ((h.sq_step _).trans ((h.sq_step _).trans (h.sq_step x)))
      ((k.sq_step _).trans ((k.sq_step _).trans (k.sq_step y))))
    (Prod.ext (h.comm_swap x _) (k.comm_swap y _))
    (Prod.ext ((h.comm_swap _ _).trans (h.comm_step _ _))
      ((k.comm_swap _ _).trans (k.comm_step _ _)))
    (Prod.ext ((h.comm_swap _ _).trans ((h.comm_step _ _).trans (h.comm_step _ _)))
      ((k.comm_swap _ _).trans ((k.comm_step _ _).trans (k.comm_step _ _))))
    (Prod.ext (h.comm_swap x _) (k.comm_swap y _))
    (Prod.ext ((h.comm_swap _ _).trans (h.comm_step _ _))
      ((k.comm_swap _ _).trans (k.comm_step _ _)))
    (Prod.ext ((h.comm_swap _ _).trans (h.comm_skip _))
      ((k.comm_swap _ _).trans (k.comm_skip _)))

theorem intertwine (h : Minimal s 5) (k : Minimal t 5) {x y : H}
    (hx : Good s x) (hy : Good t y) (hn : Nat.card H = 64) :
    ∃ e : MulAut H, e x = y ∧ e * s * e⁻¹ = t := by
  obtain ⟨L,hL,h₀,h₁,h₂,h₃⟩ := h.graph k hx hy
  let p := (MonoidHom.fst H H).comp L.subtype
  let q := (MonoidHom.snd H H).comp L.subtype
  have hp : Function.Surjective p := MonoidHom.range_eq_top.mp (h.orbitTop hx
    ⟨⟨_,h₀⟩,rfl⟩ ⟨⟨_,h₁⟩,rfl⟩ ⟨⟨_,h₂⟩,rfl⟩ ⟨⟨_,h₃⟩,rfl⟩)
  have hq : Function.Surjective q := MonoidHom.range_eq_top.mp (k.orbitTop hy
    ⟨⟨_,h₀⟩,rfl⟩ ⟨⟨_,h₁⟩,rfl⟩ ⟨⟨_,h₂⟩,rfl⟩ ⟨⟨_,h₃⟩,rfl⟩)
  have hcard : Nat.card L = Nat.card H :=
    le_antisymm (hL.trans hn.ge) (Nat.card_le_card_of_surjective p hp)
  let l := MulEquiv.ofBijective p ((Nat.bijective_iff_surjective_and_card p).mpr ⟨hp,hcard⟩)
  let r := MulEquiv.ofBijective q ((Nat.bijective_iff_surjective_and_card q).mpr ⟨hq,hcard⟩)
  let e : MulAut H := l.symm.trans r
  have he {a b : H} (ha : (a,b) ∈ L) : e a = b := by
    change r (l.symm (l ⟨_,ha⟩)) = r ⟨_,ha⟩
    rw [l.symm_apply_apply]
  have h₄ : e (s (s (s (s x)))) = t (t (t (t y))) := by
    rw [eq_inv_of_mul_eq_one_right hx.1, eq_inv_of_mul_eq_one_right hy.1, map_inv,
      map_mul,map_mul,map_mul,he h₀,he h₁,he h₂,he h₃]
  have htop : (e*s).toMonoidHom.eqLocus (t*e).toMonoidHom = ⊤ := by
    apply h.orbitTop hx
    · exact (he h₁).trans (congrArg t (he h₀).symm)
    · exact (he h₂).trans (congrArg t (he h₁).symm)
    · exact (he h₃).trans (congrArg t (he h₂).symm)
    exact h₄.trans (congrArg t (he h₃).symm)
  exact ⟨e,he h₀,mul_inv_eq_iff_eq_mul.mpr (MulEquiv.ext fun z =>
    show z ∈ (e*s).toMonoidHom.eqLocus (t*e).toMonoidHom from htop.symm ▸ mem_top z)⟩

theorem normLarge (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) (hn : Nat.card H = 64) :
    60 ≤ Nat.card (normalizer (zpowers s : Set (MulAut H))) := by
  let T := {t : zpowers s // t ≠ 1}
  have ht : Nat.card T = 4 := by
    rw [show T = _ from rfl, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun g : zpowers s => g = 1), ← Nat.card_eq_fintype_card,
      Nat.card_zpowers,h.ord]
    simp
  have he (t : T) : zpowers t.val.val = zpowers s :=
    h.gen_eq t.val.property (fun e => t.property (Subtype.ext e))
  let r (t : T) : Fin 15 ≃ {y : H // Good t.val.val y} := (Fintype.equivFinOfCardEq
    (show Fintype.card {y : H // Good t.val.val y} = 15 by
      rw [← Nat.card_eq_fintype_card]
      exact (h.gen_min (he t)).good_card (by rw [gen_fix (he t), hw]) hn)).symm
  have hex : Nonempty {x : H // Good s x} :=
    Nat.card_pos_iff.mp (by rw [h.good_card hw hn]; decide) |>.1
  obtain ⟨x,hx⟩ := hex.some
  let N := normalizer (zpowers s : Set (MulAut H))
  have hall (w : T × Fin 15) : ∃ e : N, e.val x = (r w.1 w.2).val ∧
      e.val * s * e.val⁻¹ = w.1.val.val := by
    obtain ⟨e,hx',he'⟩ := h.intertwine (h.gen_min (he w.1)) hx (r w.1 w.2).property hn
    have hmem : e ∈ N := by
      rw [show N = _ from rfl,mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
      exact (congrArg zpowers he').trans (he w.1)
    exact ⟨⟨e,hmem⟩,hx',he'⟩
  choose f hf hg using hall
  have hi : Function.Injective f := by
    rintro ⟨t,i⟩ ⟨u,j⟩ hh
    have htu : t = u := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← hg (t,i), ← hg (u,j), hh]
    subst u
    congr 1
    apply (r t).injective
    apply Subtype.ext
    rw [← hf (t,i), ← hf (t,j), hh]
  have hl := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,ht,Nat.card_fin] at hl
  exact hl

end Gauss.MinOdd.Minimal
end

section
namespace Gauss.MinOdd.Minimal
open Subgroup MulAction
open scoped Classical

variable {H : Type*} [Group H] [Fintype H] {s t : MulAut H} {D : Subgroup (MulAut H)}

theorem eval_inj (h : Minimal s 5) {x : H} (hx : Good s x)
    (hc : ∀ t ∈ D, Commute t s) : Function.Injective (fun d : D => d.val x) := by
  intro a b he
  have hm (u : D) (y : H) : u.val (s y) = s (u.val y) :=
    DFunLike.congr_fun (hc _ u.property).eq y
  change a.val x = b.val x at he
  have htop : a.val.toMonoidHom.eqLocus b.val.toMonoidHom = ⊤ := by
    apply h.orbitTop hx
    · exact he
    · exact show a.val (s x) = b.val (s x) by rw [hm,hm,he]
    · exact show a.val (s (s x)) = b.val (s (s x)) by simp only [hm,he]
    exact show a.val (s (s (s x))) = b.val (s (s (s x))) by simp only [hm,he]
  apply Subtype.ext
  exact MulEquiv.ext fun z => show z ∈ a.val.toMonoidHom.eqLocus b.val.toMonoidHom
    from htop.symm ▸ mem_top z

theorem odd_card (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) (hn : Nat.card H = 64)
    (hc : ∀ t ∈ D, Commute t s) : ¬ 2 ∣ Nat.card D := by
  intro hd
  obtain ⟨d,ho⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 hd
  let T := {x : H // Good s x}
  have hT (g : zpowers d) (x : T) : Good s (g.val.val x.val) := by
    have hm (y : H) : g.val.val (s y) = s (g.val.val y) :=
      DFunLike.congr_fun (hc _ g.val.property).eq y
    refine ⟨?_,fun he => x.property.2 (g.val.val.injective (he.trans (map_one _).symm))⟩
    have hh := congrArg g.val.val x.property.1
    unfold prodFive at hh ⊢
    simpa only [map_mul,map_one,hm] using hh
  let : MulAction (zpowers d) T := {
    smul := fun g x => ⟨_,hT g x⟩
    one_smul := fun _ => Subtype.ext rfl
    mul_smul := fun _ _ _ => Subtype.ext rfl }
  have hp : IsPGroup 2 (zpowers d) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers,ho,pow_one])
  have he : fixedPoints (zpowers d) T = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h1 : d = 1 := h.eval_inj x.property hc
      (congrArg Subtype.val (hx ⟨d,mem_zpowers d⟩))
    rw [h1,orderOf_one] at ho
    contradiction
  have hm := hp.card_modEq_card_fixedPoints T
  rw [show Nat.card T = 15 from h.good_card hw hn,he,
    show Nat.card (∅ : Set T) = 0 by simp] at hm
  exact (by decide : ¬ 15 ≡ 0 [MOD 2]) hm

theorem root_count (h : Minimal s 5) (hb : Small H) (hw : Nat.card (fixed s) = 4)
    (hn : Nat.card H = 64) {z : fixed s} (hz : z ≠ 1) : roots z = 20 := by
  let T := ((Finset.univ : Finset (fixed s)).erase 1).erase z
  have hc : T.card = 2 := by
    rw [show T = _ from rfl,Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      ← Nat.card_eq_fintype_card,hw]
  have hh (f : fixed s → ℕ) :
      ∑ a ∈ T, f a + f z + f 1 = ∑ a : fixed s, f a := by
    rw [show T = _ from rfl,Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩),Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have ha := h.roots_sum
  have he := h.energy
  rw [← hh roots,h.roots_four hb hw,hn] at ha
  rw [← hh (fun a => (roots a)^2),h.roots_four hb hw,hw,hn] at he
  have hl := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => 1) roots
  simp only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one,hc] at hl
  nlinarith

theorem smallD (h : Minimal s 5) (hb : Small H) (hw : Nat.card (fixed s) = 4)
    (hn : Nat.card H = 64) (hc : ∀ t ∈ D, Commute t s)
    (hf : ∀ t ∈ D, ∀ x ∈ fixed s, t x = x) : Nat.card D ≤ 5 := by
  have hex : Nonempty {x : H // Good s x} :=
    (Nat.card_pos_iff.mp (by rw [h.good_card hw hn]; decide)).1
  obtain ⟨x,hx⟩ := hex.some
  let z : fixed s := ⟨x^2,h.sq x⟩
  have hz : z ≠ 1 := fun e => h.good_moved hx
    (smallJoin hb h.fixed_exp hw (h.centralize x) (congrArg Subtype.val e))
  have ha (t : D) (a : fixed s) : (t.val x * a.val)^2 = x^2 := by
    have hcomm : Commute (t.val x) a.val := mem_center_iff.mp (h.central a.property) _
    rw [hcomm.mul_pow, h.square_fixed a.property,mul_one, ← map_pow]
    exact hf _ t.property _ (h.sq x)
  let φ : D × fixed s → {y : H // y^2 = z.val} := fun p => ⟨_,ha p.1 p.2⟩
  have hm (t : D) (a : fixed s) : prodFive s (t.val x * a.val) = a.val := by
    have ht (y : H) : t.val (s y) = s (t.val y) := DFunLike.congr_fun (hc _ t.property).eq y
    have he := congrArg t.val hx.1
    rw [h.prod_mul _ a.property]
    unfold prodFive at he ⊢
    simp only [map_mul,map_one,ht] at he
    rw [he,one_mul]
  have hi : Function.Injective φ := by
    rintro ⟨t,a⟩ ⟨u,b⟩ he
    have he' : t.val x * a.val = u.val x * b.val := congrArg Subtype.val he
    have hab : a = b := Subtype.ext (by rw [← hm t a,he',hm])
    subst b
    exact Prod.ext (h.eval_inj hx hc (mul_right_cancel he')) rfl
  have hle : Nat.card (D × fixed s) ≤ roots z := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,hw,h.root_count hb hw hn hz] at hle
  omega

end Gauss.MinOdd.Minimal
end

section
namespace Gauss

open Subgroup MulAction
open scoped Pointwise Classical

noncomputable section

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G} {s t : MulAut B}

/-- A support depending only on the conjugacy class of the derived subgroup. -/
def prime_support (B : Subgroup G) : Finset (Subgroup G) :=
  Finset.univ.filter fun K => ⁅K,K⁆ ∈ orbit (ConjAct G) B ∧ ⁅K,⁅K,K⁆⁆ = ⁅K,K⁆

theorem fixed_subset_prime_support (hp : (Nat.card B).Prime) (hne : s ≠ 1) :
    fixedOrbit B s ⊆ prime_support B := by
  intro K hK
  have hn : B ≠ ⊥ := by
    intro h
    rw [h, card_bot] at hp
    exact Nat.not_prime_one hp
  have hf := prime_fixed hp hne
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fixed_derived hf hK,
    (fixed_noncentral hn hf hK).1⟩

theorem fixed_disjoint (hB : IsMulCommutative B) (hs : ∀ b : B, s b = b → b = 1)
    (ht : ∀ b : B, t b = b → b = 1) (hne : orderOf s ≠ orderOf t) :
    Disjoint (fixedOrbit B s) (fixedOrbit B t) := by
  apply Finset.disjoint_left.mpr
  intro K hk hl
  exact hne (Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((fixed_order hB hs hk).trans (fixed_order hB ht hl).symm))

theorem cyclic_fixed_index [IsCyclic B] (s : MulAut B) :
    fixedIndex B s * Nat.card B.normalizerMonoidHom.range = Nat.card (MulAut B) := by
  have hn : normalizer (zpowers s : Set (MulAut B)) = ⊤ := by
    apply top_le_iff.mp
    intro u _
    apply mem_normalizer_iff.mpr
    intro v
    have he : u * v = v * u := MulEquiv.ext (Z.auto_comm u v)
    rw [he, mul_inv_cancel_right]
  have h := FF.card_rel (show B.normalizerMonoidHom.range ⊓
      normalizer (zpowers s : Set (MulAut B)) ≤ normalizer (zpowers s : Set (MulAut B))
      from inf_le_right)
  change fixedIndex B s * Nat.card (B.normalizerMonoidHom.range ⊓
      normalizer (zpowers s : Set (MulAut B)) : Subgroup (MulAut B)) = _ at h
  rw [hn, inf_top_eq, Subgroup.card_top] at h
  exact h

theorem five_cost (h5 : Nat.card B = 5)
    (hs : s ∈ B.normalizerMonoidHom.range) (hne : s ≠ 1) :
    (2 : ℝ) * Nat.card G ≤ ∑ K ∈ prime_support B, mass K := by
  have hp : (Nat.card B).Prime := h5 ▸ (show Nat.Prime 5 by decide)
  let : Fact (Nat.card B).Prime := ⟨hp⟩
  have : IsCyclic B := isCyclic_of_prime_card rfl
  by_cases h : 2 ≤ fixedIndex B s
  · apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (fixed_subset_prime_support hp hne) (fun _ _ _ => mass_nonneg _))
    apply le_trans _ (prime_cost_index hp hs hne)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have h1 : fixedIndex B s = 1 := by have := fixed_index_pos B s; omega
  have h4 := cyclic_fixed_index s
  rw [h1, one_mul, IsCyclic.card_mulAut, Nat.totient_prime hp, h5] at h4
  have : IsCyclic (MulAut B) :=
    isCyclic_of_surjective _ (IsCyclic.mulAutMulEquiv B).symm.surjective
  obtain ⟨u,hu⟩ := (_root_.isCyclic_iff_exists_zpowers_eq_top
    (α := B.normalizerMonoidHom.range)).mp inferInstance
  let v := u.val
  have hv : orderOf v = 4 := by
    rw [show v = u.val from rfl, Subgroup.orderOf_coe, orderOf_eq_card_of_zpowers_eq_top hu, h4]
  have hw : orderOf (v ^ 2) = 2 := by rw [orderOf_pow, hv]; decide
  have nv : v ≠ 1 := by intro h; rw [h, orderOf_one] at hv; contradiction
  have nw : v ^ 2 ≠ 1 := by intro h; rw [h, orderOf_one] at hw; contradiction
  have hv' : v ∈ B.normalizerMonoidHom.range := u.property
  have hd := fixed_disjoint IsCyclic.isMulCommutative (prime_fixed hp nv) (prime_fixed hp nw)
    (by rw [hv, hw]; decide)
  have hs' := Finset.union_subset (fixed_subset_prime_support hp nv)
    (fixed_subset_prime_support hp nw)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => mass_nonneg _))
  rw [Finset.sum_union hd]
  have c := prime_cost hp hv' nv
  have d := prime_cost hp (B.normalizerMonoidHom.range.pow_mem hv' 2) nw
  linarith

end

end Gauss
end

section
namespace Gauss.MinOdd.Minimal
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G} {s t : MulAut B}

theorem fixedKlein (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) :
    (∀ x : (fixed s).map B.subtype, x ^ 2 = 1) ∧
      Nat.card ((fixed s).map B.subtype) = 4 := by
  refine ⟨?_,by rw [card_map_of_injective B.subtype_injective,hw]⟩
  rintro ⟨_,x,hx,rfl⟩
  exact Subtype.ext (congrArg (fun z : B => z.val) (h.square_fixed hx))

theorem budget (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) (hf : f G < 7/2) :
    (∑ K ∈ Finset.univ.filter (fun K : Subgroup G => ¬IsMulCommutative K), mass K) <
      2 * Nat.card G := by
  obtain ⟨he,hr⟩ := h.fixedKlein hw
  have ha := klein_abelian_cost hf he hr
  have hb := Q8.add_budget hf
    (Finset.univ.filter (fun K : Subgroup G => IsMulCommutative K))
    (Finset.univ.filter (fun K : Subgroup G => ¬IsMulCommutative K))
    (Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
      (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2))
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.card G)]

theorem noInvert (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) (hf : f G < 7/2)
    (hs : s ∈ B.normalizerMonoidHom.range) (ht : t ∈ B.normalizerMonoidHom.range) :
    t * s * t⁻¹ ≠ s⁻¹ := by
  intro hi
  obtain ⟨x,rfl⟩ := ht
  obtain ⟨y,rfl⟩ := hs
  obtain ⟨P,u,hp,hu,hne,_⟩ := inversion_lift h.prime (by decide) _ B.normalizerMonoidHom
    (x := x) (y := y) h.ord hi
  refine (h.budget hw hf).not_ge ((five_cost hp hu hne).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mass_nonneg _)))
  intro K hK
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hc
  obtain ⟨e⟩ := conjEquiv (Finset.mem_filter.mp hK).2.1
  have he : ⁅K,K⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
    (le_centralizer_iff_isMulCommutative.mpr hc)
  have hh := Nat.card_congr e.toEquiv
  rw [he,card_bot,hp] at hh
  contradiction

theorem centralD (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) (hf : f G < 7/2)
    (hs : s ∈ B.normalizerMonoidHom.range)
    (t : MulAut B) (ht : t ∈ B.normalizerMonoidHom.range ⊓
      normalizer (zpowers s : Set (MulAut B))) : Commute t s := by
  have hu : t*s*t⁻¹ ∈ zpowers s := (mem_normalizer_iff.mp ht.2 s).mp (mem_zpowers _)
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hu)
  rw [Finset.mem_range,h.ord] at hi
  have ha : s^4 = s⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← pow_succ,show 4+1 = 5 by decide,← h.ord,pow_orderOf_eq_one])
  have hb : t^2 * s * (t^2)⁻¹ = s ^ (i*i) := by
    calc
      _ = MulAut.conj t (t*s*t⁻¹) := by rw [MulAut.conj_apply,pow_two]; group
      _ = _ := by rw [← he,map_pow,MulAut.conj_apply,← he,pow_mul]
  have hne := h.noInvert hw hf hs (B.normalizerMonoidHom.range.pow_mem ht.1 2)
  interval_cases i
  · have he' : MulAut.conj t s = MulAut.conj t 1 := by
      rw [MulAut.conj_apply,← he,pow_zero,map_one]
    have ho := h.ord
    rw [(MulAut.conj t).injective he',orderOf_one] at ho
    contradiction
  · exact mul_inv_eq_iff_eq_mul.mp (he.symm.trans (pow_one _))
  · exact (hne (hb.trans ha)).elim
  · have h9 : s^(3*3) = s^4 :=
      (pow_mod_orderOf s (3*3)).symm.trans (by rw [h.ord])
    exact (hne (hb.trans (h9.trans ha))).elim
  exact (h.noInvert hw hf hs ht.1 (he.symm.trans ha)).elim

theorem fixesW (h : Minimal s 5) (hw : Nat.card (fixed s) = 4) (hf : f G < 7/2)
    (ht : t ∈ B.normalizerMonoidHom.range) (hc : Commute t s)
    (ho : ¬2 ∣ orderOf t) : ∀ x ∈ fixed s, t x = x := by
  have hi : (fixed s).map t.toMonoidHom = fixed s := by
    apply eq_of_le_of_card_ge _ (by rw [card_map_of_injective t.injective])
    rintro _ ⟨x,hx,rfl⟩
    exact (DFunLike.congr_fun hc.eq.symm x).trans (congrArg t (mem_fixed.mp hx))
  obtain ⟨a,rfl⟩ := ht
  let P := (fixed s).map B.subtype
  have hn : a.val ∈ normalizer (P : Set G) := by
    rw [mem_normalizer_iff_map_conj_eq]
    unfold P
    rw [Subgroup.map_map]
    change (fixed s).map (B.subtype.comp (B.normalizerMonoidHom a).toMonoidHom) = _
    rw [← Subgroup.map_map, hi]
  let y : normalizer (P : Set G) := ⟨a,hn⟩
  let m := orderOf (B.normalizerMonoidHom a)
  have hp : P.normalizerMonoidHom y ^ m = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, normalizerMonoidHom_ker]
    have hb : a ^ m ∈ B.normalizerMonoidHom.ker := by
      rw [MonoidHom.mem_ker, map_pow]; exact pow_orderOf_eq_one _
    rw [normalizerMonoidHom_ker] at hb
    exact centralizer_le (show P ≤ B from map_subtype_le _) hb
  have hd : orderOf (P.normalizerMonoidHom y) ∣ actionSize P :=
    P.normalizerMonoidHom.range.orderOf_dvd_natCard ⟨y,rfl⟩
  obtain ⟨he,hr⟩ := h.fixedKlein hw
  have h2 : actionSize P ∣ 2 := by
    rcases klein_action hf he hr with h1|h1
    · rw [show P = _ from rfl,h1]; decide
    rw [show P = _ from rfl,h1]
  have h1 := (Nat.dvd_prime Nat.prime_two).mp (hd.trans h2)
  have ho' : P.normalizerMonoidHom y = 1 := by
    apply orderOf_eq_one_iff.mp
    exact h1.resolve_right (fun he' => ho (he' ▸ orderOf_dvd_of_pow_eq_one hp))
  intro x hx
  let z : P := ⟨x.val,x,hx,rfl⟩
  exact Subtype.ext (congrArg (fun w : P => w.val) (DFunLike.congr_fun ho' z))

end Gauss.MinOdd.Minimal
end

section
namespace Gauss.Raw

open Subgroup MulAction MinOdd
open scoped Classical Pointwise

noncomputable section

variable {G A : Type*} [Group G] [Group A]

structure Label (s : MulAut A) (u : A →* G) (x : G) : Prop where
  inj : Function.Injective u
  act : ∀ a, u (s a) = x * u a * x⁻¹

structure Gen (s : MulAut A) (u : A →* G) (x : G) : Prop extends Label s u x where
  gen : u.range ⊔ zpowers x = ⊤

variable {s : MulAut A} {u v : A →* G} {x y : G}

theorem Label.norm (h : Label s u x) : x ∈ normalizer (u.range : Set G) := by
  apply mem_normalizer_iff.mpr
  intro a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,h.act b⟩
  · rintro ⟨b,hb⟩
    obtain ⟨c,rfl⟩ := s.surjective b
    rw [h.act] at hb
    exact ⟨_,mul_left_cancel (mul_right_cancel hb)⟩

theorem Gen.norm (h : Gen s u x) : u.range.Normal := by
  apply normalizer_eq_top_iff.mp
  apply top_le_iff.mp
  rw [← h.gen]
  exact sup_le u.range.le_normalizer (zpowers_le.mpr h.toLabel.norm)

theorem Gen.power (h : Gen s u x) : ∃ a : fixed s, u a = x ^ u.range.index := by
  have := h.norm
  obtain ⟨a,ha⟩ := u.range.pow_index_mem x
  refine ⟨⟨a, h.inj ?_⟩,ha⟩
  change u (s a) = u a
  rw [h.act,ha,((Commute.refl x).pow_right _).eq,mul_inv_cancel_right]

theorem range_card (hi : Function.Injective u) : Nat.card u.range = Nat.card A :=
  (Nat.card_congr (MonoidHom.ofInjective hi).toEquiv).symm

variable [Fintype A]

theorem iso_lift [Finite G] (h : Gen s u x) (k : Gen s v y) {a : A}
    (hu : u a = x ^ u.range.index) (hv : v a = y ^ v.range.index) :
    ∃ e : MulAut G, e x = y ∧ ∀ q, e (u q) = v q := by
  have := h.norm
  let c := (MonoidHom.ofInjective h.inj).symm.trans (MonoidHom.ofInjective k.inj)
  have hc (q : A) (t : u.range) (ht : t.val = u q) : (c t : G) = v q := by
    have he : t = MonoidHom.ofInjective h.inj q := Subtype.ext ht
    rw [he]
    change v ((MonoidHom.ofInjective h.inj).symm (MonoidHom.ofInjective h.inj q)) = v q
    rw [MulEquiv.symm_apply_apply]
  have hi : u.range.index = v.range.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card A)
    calc
      _ = Nat.card G := by rw [← range_card h.inj, index_mul_card]
      _ = _ := by rw [← range_card k.inj, index_mul_card]
  have hp : ∀ t : u.range, t.val = x ^ u.range.index → (c t : G) = y ^ v.range.index :=
    fun t ht => (hc a t (ht.trans hu.symm)).trans hv
  have he : ∀ t b : u.range, b.val = x * t.val * x⁻¹ →
      (c b : G) = y * (c t : G) * y⁻¹ := by
    intro t b hb
    obtain ⟨q, hq⟩ := t.property
    rw [hc q t hq.symm, ← k.act]
    exact hc (s q) b (by rw [h.act, hq, hb])
  obtain ⟨e,hx,ht⟩ := extend_cyclic_equiv c x y h.gen k.gen hi (fun a ha => (hp a ha).trans (congrArg (y ^ ·) hi.symm)) he
  exact ⟨e,hx,fun q => (ht (MonoidHom.ofInjective h.inj q)).trans (hc q _ rfl)⟩

abbrev Pair (A G : Type*) [Group A] [Group G] := (A →* G) × G

variable [Fintype G]

scoped instance homFintype (A G : Type*) [Group A] [Group G] [Fintype A] [Fintype G] : Fintype (A →* G) :=
  Fintype.ofInjective (fun f : A →* G => (f : A → G))
    (fun _ _ h => MonoidHom.ext (congrFun h))

def pres (G : Type*) [Group G] [Fintype G] (s : MulAut A) : Finset (Pair A G) :=
  Finset.univ.filter fun p => Gen s p.1 p.2

def sign (s : MulAut A) (p : Pair A G) : fixed s :=
  if h : ∃ a : fixed s, p.1 a = p.2 ^ p.1.range.index then h.choose else 1

omit [Fintype G] in
theorem sign_spec (p : Pair A G) (h : Gen s p.1 p.2) :
    p.1 (sign s p) = p.2 ^ p.1.range.index := by
  rw [sign, dif_pos h.power]
  exact h.power.choose_spec

theorem pres_bound (s : MulAut A) :
    (pres G s).card ≤ Nat.card (fixed s) * Nat.card (MulAut G) := by
  have hi (z : fixed s) :
      ((pres G s).filter fun p => sign s p = z).card ≤ Nat.card (MulAut G) := by
    let U := (pres G s).filter fun p => sign s p = z
    by_cases hn : U.Nonempty
    · obtain ⟨p,hp⟩ := hn
      have ht (q : Pair A G) (hq : q ∈ U) :
          Gen s q.1 q.2 ∧ q.1 z = q.2 ^ q.1.range.index := by
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hq
        have hg := (Finset.mem_filter.mp hm).2
        exact ⟨hg,by rw [← he]; exact sign_spec q hg⟩
      obtain ⟨hg,he⟩ := ht p hp
      have he' (q : U) : ∃ e : MulAut G, e p.2 = q.val.2 ∧ ∀ a, e (p.1 a) = q.val.1 a :=
        iso_lift hg (ht _ q.property).1 he (ht _ q.property).2
      choose e hy hx using he'
      have hin : Function.Injective e := by
        intro a b hab
        apply Subtype.ext
        apply Prod.ext
        · apply MonoidHom.ext
          intro q
          rw [← hx, ← hx, hab]
        · rw [← hy, ← hy, hab]
      have h := Nat.card_le_card_of_injective _ hin
      rwa [Nat.card_eq_fintype_card (α := U), Fintype.card_coe] at h
    · change U.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
      exact Nat.zero_le _
  have h := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (fixed s))) => hi z)
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul] at h
  simpa only [Finset.mem_univ, Finset.filter_true] using h


variable {K : Subgroup G}

def host (p : Pair A G) : Subgroup G := p.1.range ⊔ zpowers p.2

def push (K : Subgroup G) (q : Pair A K) : Pair A G := (K.subtype.comp q.1, q.2.val)

omit [Fintype A] [Fintype G] in
theorem Gen.noncomm (h : Gen s u x) (hne : s ≠ 1) : ¬ IsMulCommutative G := by
  intro hc
  apply hne
  apply MulEquiv.ext
  intro a
  apply h.inj
  rw [h.act,hc.is_comm.comm x (u a),mul_inv_cancel_right]
  rfl

def events (G : Type*) [Group G] [Fintype G] (s : MulAut A) : Finset (Pair A G) :=
  Finset.univ.filter fun p => Label s p.1 p.2

theorem localize {p : Pair A G} (h : Label s p.1 p.2) (he : host p = K) :
    ∃ q ∈ pres K s, push K q = p := by
  have h1 : p.1.range ≤ K := he ▸ le_sup_left
  have h2 : p.2 ∈ K := he ▸ mem_sup_right (mem_zpowers _)
  let u := p.1.codRestrict K fun a => h1 ⟨a,rfl⟩
  let x : K := ⟨_, h2⟩
  refine ⟨(u,x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  change Gen s u x
  refine ⟨⟨fun a b hab => h.inj (congrArg Subtype.val hab), fun a => Subtype.ext (h.act a)⟩, ?_⟩
  apply map_injective K.subtype_injective
  rw [Subgroup.map_sup, ← MonoidHom.range_comp, MonoidHom.map_zpowers,
    ← MonoidHom.range_eq_map, K.range_subtype]
  exact he

theorem cap (hne : s ≠ 1) (K : Subgroup G) :
    (((events G s).filter fun p => host p = K).card : ℝ) ≤
      Nat.card (fixed s) * (if IsMulCommutative K then 0 else mass K) := by
  by_cases hn : ((events G s).filter fun p => host p = K).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,hq,_⟩ := localize (Finset.mem_filter.mp hp).2 he
    have hg : Gen s q.1 q.2 := (Finset.mem_filter.mp hq).2
    have hc : ¬ IsCyclic K := fun _ => hg.noncomm hne IsCyclic.isMulCommutative
    rw [if_neg (hg.noncomm hne),mass,if_neg hc]
    have h : (events G s).filter (fun p => host p = K) ⊆ (pres K s).image (push K) := by
      intro r hr
      obtain ⟨hr, h⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_image.mpr (localize (Finset.mem_filter.mp hr).2 h)
    exact_mod_cast (Finset.card_le_card h).trans
      (Finset.card_image_le.trans (pres_bound s))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]
    apply mul_nonneg (by positivity)
    split
    · exact le_rfl
    · exact mass_nonneg _

theorem upper (G : Type*) [Group G] [Fintype G] (hne : s ≠ 1) :
    ((events G s).card : ℝ) ≤ Nat.card (fixed s) *
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => ¬ IsMulCommutative K), mass K := by
  have he : (↑(events G s) : Set (Pair A G)).MapsTo host
      (Finset.univ : Finset (Subgroup G)) := fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise he, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro K _
  simp only [ite_not]
  exact cap hne _

end

end Gauss.Raw
end

section
namespace Gauss

open Subgroup MinOdd
open scoped Classical

namespace Raw

variable {G : Type*} [Group G] {B : Subgroup G} {s : MulAut B}

theorem transport {g : G} {u : MulAut B}
    (hu : u ∈ normalizer (zpowers s : Set (MulAut B)))
    (h : ∀ a : B, (u a : G) = g * a * g⁻¹) :
    g ∈ (FF.preNorm B s).map (normalizer (B : Set G)).subtype := by
  have hn := (show Label u B.subtype g from ⟨B.subtype_injective,h⟩).norm
  rw [B.range_subtype] at hn
  refine ⟨⟨g,hn⟩, ?_,rfl⟩
  change B.normalizerMonoidHom ⟨g,hn⟩ ∈ normalizer (zpowers s : Set (MulAut B))
  rwa [show B.normalizerMonoidHom ⟨g,hn⟩ = u from
    MulEquiv.ext fun a => Subtype.ext (h a).symm]

variable [Fintype G]

theorem lower (hs : s ∈ B.normalizerMonoidHom.range) :
    fixedIndex B s * Nat.card G ≤ (events G s).card := by
  let N := normalizer (B : Set G)
  let θ := B.normalizerMonoidHom
  let U := normalizer (zpowers s : Set (MulAut B))
  let T := G × U × θ.ker
  have hX (u : U) : ∃ x : N, θ x = u.val * s * u.val⁻¹ :=
    (show u.val * s * u.val⁻¹ ∈ θ.range from (zpowers_le.mpr hs)
      ((mem_normalizer_iff.mp u.property s).mp (mem_zpowers s)))
  choose x hx using hX
  let a (p : T) := p.1
  let b (p : T) := p.2.1
  let y (p : T) := x (b p) * p.2.2.val
  let F : T → Pair B G := fun p =>
    ((MulAut.conj (a p)).toMonoidHom.comp (B.subtype.comp (b p).val.toMonoidHom),
      MulAut.conj (a p) (y p).val)
  have hf (p : T) : F p ∈ events G s := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨(MulAut.conj (a p)).injective.comp
      (B.subtype_injective.comp (b p).val.injective),?_⟩⟩
    intro t
    have ht : θ (y p) * (b p).val = (b p).val * s := by
      dsimp only [y]
      rw [map_mul,MonoidHom.mem_ker.mp p.2.2.property,mul_one,hx,inv_mul_cancel_right]
    have he : ((b p).val (s t) : G) =
        (y p).val * ((b p).val t : G) * (y p).val⁻¹ :=
      congrArg (fun z : MulAut B => (z t : G)) ht.symm
    change MulAut.conj (a p) ((b p).val (s t) : G) = MulAut.conj (a p) (y p).val *
      MulAut.conj (a p) ((b p).val t : G) * (MulAut.conj (a p) (y p).val)⁻¹
    rw [he,map_mul,map_mul,map_inv]
  let D := (FF.preNorm B s).map N.subtype
  have hd (p q : T) (h : F p = F q) : (a q)⁻¹ * a p ∈ D := by
    apply transport (U.mul_mem (b q).property (U.inv_mem (b p).property))
    intro t
    let d := (b p).val.symm t
    have ht : MulAut.conj (a p) ((b p).val d : G) =
        MulAut.conj (a q) ((b q).val d : G) := congrArg (fun r : Pair B G => r.1 d) h
    have h' := congrArg (MulAut.conj (a q)⁻¹) ht
    rw [show (b p).val d = t from (b p).val.apply_symm_apply t, ← MulAut.mul_apply,
      ← MulAut.mul_apply G (MulAut.conj (a q)⁻¹) (MulAut.conj (a q)),
      ← map_mul, ← map_mul, inv_mul_cancel,map_one, MulAut.one_apply, MulAut.conj_apply] at h'
    exact h'.symm
  have hi {p q : T} (h : F p = F q) (he : a p = a q) : p = q := by
    rcases p with ⟨g,u,z⟩
    rcases q with ⟨g',u',z'⟩
    change g = g' at he
    subst g'
    have hu : u = u' := by
      apply Subtype.ext
      apply MulEquiv.ext
      intro t
      exact Subtype.ext ((MulAut.conj g).injective (congrArg (fun r : Pair B G => r.1 t) h))
    subst u'
    have hz : (x u * z.val).val = (x u * z'.val).val :=
      (MulAut.conj g).injective (congrArg Prod.snd h)
    have hzz : z = z' := Subtype.ext (mul_left_cancel (Subtype.ext hz))
    rw [hzz]
  have bound (r : Pair B G) :
      (Finset.univ.filter fun p => F p = r).card ≤ Nat.card D := by
    let W := Finset.univ.filter fun p => F p = r
    by_cases hn : W.Nonempty
    · obtain ⟨q,hq⟩ := hn
      let c : W → D := fun p => ⟨_,hd p q ((Finset.mem_filter.mp p.property).2.trans
        (Finset.mem_filter.mp hq).2.symm)⟩
      have inj : Function.Injective c := by
        intro p p' h
        exact Subtype.ext (hi ((Finset.mem_filter.mp p.property).2.trans
          (Finset.mem_filter.mp p'.property).2.symm) (mul_left_cancel (congrArg Subtype.val h)))
      have hc := Nat.card_le_card_of_injective _ inj
      rwa [Nat.card_eq_fintype_card (α := W), Fintype.card_coe] at hc
    · change W.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
      exact Nat.zero_le _
  have he : Nat.card T ≤ (events G s).card * Nat.card D := by
    have hm : (↑(Finset.univ : Finset T) : Set T).MapsTo F (events G s) := fun p _ => hf p
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p _ => bound p
  rw [show Nat.card T = Nat.card G * (Nat.card U * Nat.card θ.ker) by
      dsimp only [T]; rw [Nat.card_prod,Nat.card_prod], card_map_of_injective N.subtype_injective,
    ← FF.card_preNorm,← mul_assoc,mul_comm (Nat.card G)] at he
  exact Nat.le_of_mul_le_mul_right he Nat.card_pos

end Raw

open scoped Raw in
theorem label_bound {G : Type*} [Group G] [Fintype G] {B : Subgroup G} {s : MulAut B}
    (hs : s ∈ B.normalizerMonoidHom.range) (hne : s ≠ 1) :
    (fixedIndex B s : ℝ) * Nat.card G ≤ Nat.card (fixed s) *
      ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => ¬ IsMulCommutative K), mass K := by
  exact le_trans (by exact_mod_cast Raw.lower hs) (Raw.upper G hne)

end Gauss
end

section
namespace Gauss
open Subgroup MinOdd OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G} {s : MulAut B}

/-- A minimal action of order five with four fixed points in a group of
order 64 forces too much mass. -/
theorem MinOdd.Minimal.exclude64 (h : Minimal s 5) (hf : f G < 7/2)
    (hs : s ∈ B.normalizerMonoidHom.range)
    (hw : Nat.card (fixed s) = 4) (hn : Nat.card B = 64) : False := by
  let N := normalizer (zpowers s : Set (MulAut B))
  let D := B.normalizerMonoidHom.range ⊓ N
  have hc : ∀ t ∈ D, Commute t s := h.centralD hw hf hs
  have ho := h.odd_card hw hn hc
  have h5 : Nat.card D ≤ 5 := h.smallD (small hf h.two) hw hn hc
    (fun t ht => h.fixesW hw hf ht.1 (hc t ht) (fun hd =>
      ho (hd.trans (D.orderOf_dvd_natCard ht))))
  have h60 : 60 ≤ Nat.card N := h.normLarge hw hn
  have hmul : fixedIndex B s * Nat.card D = Nat.card N :=
    FF.card_rel (show D ≤ N from inf_le_right)
  have h12 : 12 ≤ fixedIndex B s := by
    have := Nat.mul_le_mul_left (fixedIndex B s) h5
    omega
  have hne : s ≠ 1 := fun e => h.prime.ne_one (h.ord.symm.trans (orderOf_eq_one_iff.mpr e))
  have hcost := label_bound hs hne
  rw [hw] at hcost
  push_cast at hcost
  have hlo := mul_le_mul_of_nonneg_right
    (show (12:ℝ) ≤ fixedIndex B s by exact_mod_cast h12)
    (Nat.cast_nonneg (α := ℝ) (Nat.card G))
  linarith [h.budget hw hf, Nat.cast_nonneg (α := ℝ) (Nat.card G)]

/-- Any odd-prime action on a 2-subgroup in the small range forces a
quaternion subgroup with a normalizer action divisible by three. -/
theorem oddActionQ8 {U : Subgroup G} {s : MulAut U} {q : ℕ}
    (h : f G < 7/2) (hp : IsPGroup 2 U) (hq : q.Prime) (hod : q ≠ 2)
    (hs : s ∈ U.normalizerMonoidHom.range) (ho : orderOf s = q) :
    ∃ L : Subgroup G, Nonempty (L ≃* QuaternionGroup 2) ∧ 3 ∣ actionSize L := by
  obtain ⟨H,t,hm,ht⟩ := pick hp hq hod hs ho
  rcases reduce h hm ht with hex|⟨hw,hn,rfl⟩
  · exact hex
  exact (hm.exclude64 h ht hw hn).elim

end Gauss
end

section
namespace Gauss.Q8

open Subgroup MulAction
open scoped Classical Pointwise

noncomputable section

variable {G : Type*} [Group G] {u : Q →* G} {s : MulAut Q} {x : G} {B K : Subgroup G}

theorem adjust {A : Subgroup G} {y : G} (hy : y ∈ A) :
    A ⊔ zpowers (y * x) = A ⊔ zpowers x := by
  apply le_antisymm (sup_le le_sup_left (zpowers_le.mpr (mul_mem_sup hy (mem_zpowers x))))
  apply sup_le le_sup_left (zpowers_le.mpr _)
  have h := mul_mem_sup (A.inv_mem hy) (mem_zpowers (y * x))
  rwa [inv_mul_cancel_left] at h

theorem Gen.change (h : Gen s u x) (e : MulAut G) (a : center Q) :
    Gen s (e.toMonoidHom.comp u) (e (u a * x)) := by
  have h1 : ∀ b : Q, u (s b) = (u a * x) * u b * (u a * x)⁻¹ := by
    intro b
    have hc : u (s b) * u a = u a * u (s b) := by
      rw [← map_mul, ← map_mul, mem_center_iff.mp a.property]
    rw [mul_inv_rev, mul_assoc _ _ (u b), ← mul_assoc _ _ (u a)⁻¹, mul_assoc _ _ x⁻¹,
      ← h.act, ← hc, mul_inv_cancel_right]
  refine ⟨⟨e.injective.comp h.inj, ?_⟩, ?_⟩
  · intro b
    change e (u (s b)) = e (u a * x) * e (u b) * (e (u a * x))⁻¹
    rw [h1, map_mul, map_mul, map_inv]
  · rw [MonoidHom.range_comp]
    change u.range.map e.toMonoidHom ⊔ zpowers (e.toMonoidHom (u a * x)) = ⊤
    rw [← MonoidHom.map_zpowers, ← Subgroup.map_sup, adjust (show u a ∈ u.range from ⟨a,rfl⟩),
      h.gen, map_top_of_surjective _ e.surjective]

theorem Gen.odd_pow (h : Gen s u x) (ho : Odd u.range.index) (a : center Q) :
    (u a * x) ^ u.range.index = u a * x ^ u.range.index := by
  have hc : Commute (u a) x := by
    have he := h.act a
    rw [fixes_center s a a.property] at he
    exact (mul_inv_eq_iff_eq_mul.mp he.symm).symm
  have ha : (a : Q) ^ 2 = 1 := by
    rcases (center_iff _).mp a.property with h1|h1
    · rw [h1,one_pow]
    · rw [h1,z_pow]
  obtain ⟨n,hn⟩ := ho
  rw [hc.mul_pow, ← map_pow, hn, pow_succ, pow_mul, ha, one_pow, one_mul]

variable [Fintype G]

theorem pres_double (h : Gen s u x) (ho : Odd u.range.index) :
    2 * Nat.card (MulAut G) ≤ (pres G s).card := by
  let F : center Q × MulAut G → ↥(pres G s) :=
    fun p => ⟨(p.2.toMonoidHom.comp u, p.2 (u p.1 * x)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.change p.2 p.1⟩⟩
  have hi : Function.Injective F := by
    rintro ⟨a,e⟩ ⟨b,d⟩ he
    have h0 := congrArg Subtype.val he
    have hu (q : Q) : e (u q) = d (u q) := congrArg (fun p : Pair G => p.1 q) h0
    have hx : e (u a * x) = d (u b * x) := congrArg Prod.snd h0
    have := h.norm
    obtain ⟨q,hq⟩ := u.range.pow_index_mem x
    have h1 := congrArg (fun g => g ^ u.range.index) hx
    rw [← map_pow, ← map_pow, h.odd_pow ho, h.odd_pow ho, ← hq,
      map_mul,map_mul,hu,hu] at h1
    have hab : a = b := Subtype.ext (h.inj (d.injective (mul_right_cancel h1)))
    subst b
    rw [map_mul,map_mul,hu] at hx
    have hed : e = d := cyclic_extension_ext h.gen (mul_left_cancel hx) (by
      rintro ⟨g,⟨t,rfl⟩⟩
      exact hu t)
    exact Prod.ext rfl hed
  have hc := Nat.card_le_card_of_injective _ hi
  rwa [Nat.card_prod, center_card, Nat.card_eq_fintype_card (α := ↥(pres G s)),
    Fintype.card_coe] at hc

theorem range_unique [B.Normal] (hb : Nat.card B = 8) (hi : Odd B.index)
    (hu : Function.Injective u) : u.range = B := by
  have hb' : IsPGroup 2 B := IsPGroup.of_card (n := 3) hb
  let P := hb'.toSylow hi.not_two_dvd_nat
  have : P.Normal := (inferInstance : B.Normal)
  have hp : IsPGroup 2 u.range := IsPGroup.of_card (n := 3) (range_card hu)
  obtain ⟨S,hS⟩ := hp.exists_le_sylow
  obtain ⟨g,hg⟩ := exists_smul_eq G P S
  rw [Sylow.smul_eq_of_normal] at hg
  rw [← hg] at hS
  apply Subgroup.eq_of_le_of_card_ge (show u.range ≤ B from hS)
  rw [range_card hu, hb]

theorem event_lower [B.Normal] (hb : Nat.card B = 8) (hi : Odd B.index) (hK : K ∈ family B s) :
    2 * mass K ≤ (((events B s).filter fun p => host p = K).card : ℝ) := by
  obtain ⟨q,hq⟩ := family_gen hK
  have ho : Odd q.1.range.index := by
    have he : q.1.range.index ∣ B.index := by
      apply (mul_dvd_mul_iff_right (by decide : (8 : ℕ) ≠ 0)).mp
      rw [← range_card hq.inj, index_mul_card, range_card hq.inj, ← hb, index_mul_card]
      exact K.card_subgroup_dvd_card
    exact Odd.of_dvd_nat hi he
  have hi' : Function.Injective (push K) := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    apply Prod.ext
    · apply MonoidHom.ext
      intro a
      exact Subtype.ext (congrArg (fun p : Pair G => p.1 a) h)
    · exact Subtype.ext (congrArg Prod.snd h)
  have ht : (pres K s).image (push K) ⊆ (events B s).filter (fun p => host p = K) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hg : Gen s a.1 a.2 := (Finset.mem_filter.mp ha).2
    have hl : Label s (push K a).1 (push K a).2 :=
      ⟨K.subtype_injective.comp hg.inj, fun t => congrArg Subtype.val (hg.act t)⟩
    have hm : (push K a).1.range ∈ orbit (ConjAct G) B := by
      rw [range_unique hb hi hl.inj]
      exact mem_orbit_self _
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,hl⟩,host_push hg⟩
  have hh := Finset.card_le_card ht
  rw [Finset.card_image_of_injective _ hi'] at hh
  have hn : ¬ IsCyclic K := fun _ => hq.noncomm IsCyclic.isMulCommutative
  rw [mass,if_neg hn]
  exact_mod_cast (pres_double hq ho).trans hh

theorem family_upper [B.Normal] (hb : Nat.card B = 8) (hi : Odd B.index) (s : MulAut Q) :
    2 * (∑ K ∈ family B s, mass K) ≤ ((events B s).card : ℝ) := by
  have he : (↑(events B s) : Set (Pair G)).MapsTo host (family B s) :=
    fun _ hp => Finset.mem_image_of_mem _ hp
  rw [Finset.card_eq_sum_card_fiberwise he, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun K hK => event_lower hb hi hK)

end

end Gauss.Q8
end

section
namespace Gauss

open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

namespace Q8

variable {G : Type*} [Group G]

theorem two_involutions {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hne : a ≠ b)
    (ha' : a ^ 2 = 1) (hb' : b ^ 2 = 1) (hc : Commute a b) :
    ∃ C : Subgroup G, (∀ x : C, x ^ 2 = 1) ∧ Nat.card C = 4 := by
  let S : Finset G := {1,a,b,a*b}
  have mem (x : G) : x ∈ S ↔ x = 1 ∨ x = a ∨ x = b ∨ x = a*b := by simp [S]
  have haa : a * a = 1 := by rwa [← sq]
  have hbb : b * b = 1 := by rwa [← sq]
  have hac : a * (a * b) = b := by rw [← mul_assoc, haa, one_mul]
  have hbc : b * (a * b) = a := by rw [← mul_assoc, hc.symm.eq, mul_assoc, hbb, mul_one]
  have hca : (a * b) * a = b := by rw [mul_assoc,hc.symm.eq,hac]
  have hcb : (a * b) * b = a := by rw [mul_assoc,hbb,mul_one]
  have hcc : (a * b) * (a * b) = 1 := by rw [← mul_assoc,hca,hbb]
  have pow (x : G) (hx : x ∈ S) : x ^ 2 = 1 := by
    rcases (mem x).mp hx with rfl | rfl | rfl | rfl
    · exact one_pow _
    · exact ha'
    · exact hb'
    · exact (sq _).trans hcc
  let C : Subgroup G :=
    { carrier := S
      one_mem' := (mem 1).mpr (.inl rfl)
      mul_mem' := by
        intro x y hx hy
        apply (mem _).mpr
        rcases (mem x).mp hx with rfl | rfl | rfl | rfl <;>
          rcases (mem y).mp hy with rfl | rfl | rfl | rfl <;>
          simp only [one_mul, mul_one, haa, hbb, hac, hbc, hca, hcb, hcc, hc.symm.eq] <;> tauto
      inv_mem' := by
        intro x hx
        have hi : x⁻¹ = x := inv_eq_of_mul_eq_one_right ((sq x).symm.trans (pow x hx))
        rwa [hi] }
  refine ⟨C,fun x => Subtype.ext (pow x x.property),?_⟩
  change Nat.card ↥S = 4
  have hne1 : a*b ≠ 1 := fun h => hne (mul_left_cancel (haa.trans h.symm))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  simp [S,ha,hb,hne,ha.symm,hb.symm,hne1.symm]

theorem center_image {B : Subgroup G} (e : Q ≃* B) (q : Q) :
    (e q : G) ∈ centralizer (B : Set G) ↔ q ∈ center Q := by
  rw [mem_centralizer_iff,mem_center_iff]
  constructor
  · intro h a
    apply e.injective
    rw [map_mul,map_mul]
    exact Subtype.ext (h (e a) (e a).property)
  · intro h b hb
    obtain ⟨t,ht⟩ := e.surjective ⟨b,hb⟩
    have he := congrArg e (h t)
    rw [map_mul,map_mul,ht] at he
    exact congrArg Subtype.val he

theorem center_inter {B : Subgroup G} (e : Q ≃* B) :
    Nat.card (B.subgroupOf (centralizer (B : Set G))) = 2 := by
  let C := centralizer (B : Set G)
  let f : center Q → B.subgroupOf C := fun q =>
    ⟨⟨e q, (center_image e q).mpr q.property⟩, (e q).property⟩
  have hi : Function.Injective f := by
    intro a b h
    have he : (e a : G) = (e b : G) := congrArg (fun t : B.subgroupOf C => ((t : C) : G)) h
    exact Subtype.ext (e.injective (Subtype.ext he))
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨q,hq⟩ := e.surjective ⟨(x.val : G),x.property⟩
    have hm : q ∈ center Q := (center_image e q).mp (by rw [hq]; exact x.val.property)
    exact ⟨⟨q,hm⟩, Subtype.ext (Subtype.ext (congrArg (fun t : B => (t : G)) hq))⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans center_card

variable [Fintype G]

theorem center_four {B : Subgroup G} (e : Q ≃* B)
    (h4 : 4 ∣ Nat.card (centralizer (B : Set G))) :
    ∃ y : G, y ∈ centralizer (B : Set G) ∧ y ∉ B ∧ y ^ 2 ∈ B := by
  let C := centralizer (B : Set G)
  let D := B.subgroupOf C
  have : D.Normal := normal_subgroupOf_of_le_normalizer (centralizer_le_normalizer _)
  have hc : Nat.card D = 2 := center_inter e
  have he := D.card_eq_card_quotient_mul_card_subgroup
  rw [hc] at he
  change 4 ∣ Nat.card C at h4
  have hd : 2 ∣ Nat.card (C ⧸ D) := by omega
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 hd
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective D x
  refine ⟨y,y.property,fun hy => ?_,?_⟩
  · have h : QuotientGroup.mk' D y = 1 := MonoidHom.mem_ker.mp
      (by rw [QuotientGroup.ker_mk']; exact hy)
    rw [h, orderOf_one] at hx
    contradiction
  · change y ^ 2 ∈ D
    rw [← QuotientGroup.ker_mk' D, MonoidHom.mem_ker,map_pow,← hx]
    exact pow_orderOf_eq_one _

theorem klein_of_center {B : Subgroup G} (e : Q ≃* B)
    (h4 : 4 ∣ Nat.card (centralizer (B : Set G))) :
    ∃ C : Subgroup G, (∀ a : C, a ^ 2 = 1) ∧ Nat.card C = 4 := by
  obtain ⟨y,hc,hn,hy⟩ := center_four e h4
  let a : G := e z
  have ha : a ∈ B := (e z).property
  have ha' : a ∈ centralizer (B : Set G) :=
    (center_image e z).mpr ((center_iff _).mpr (.inr rfl))
  have h2 : a ^ 2 = 1 := by
    change (↑(e z) : G) ^ 2 = 1
    rw [← Subgroup.coe_pow, ← map_pow, z_pow, map_one, coe_one]
  have h1 : a ≠ 1 := fun h => z_ne (e.injective ((Subtype.ext h).trans (map_one e).symm))
  have mk (w : G) (hw : w ∈ B) (he : (w * y) ^ 2 = 1) :
      ∃ C : Subgroup G, (∀ b : C, b ^ 2 = 1) ∧ Nat.card C = 4 := by
    have hnot : w * y ∉ B := fun h => hn ((B.mul_mem_cancel_left hw).mp h)
    have hcomm : Commute a w := (mem_centralizer_iff.mp ha' w hw).symm
    exact two_involutions (b := w * y) h1 (fun h => hnot (h.symm ▸ B.one_mem)) (fun h => hnot (h ▸ ha))
      h2 he (hcomm.mul_right (mem_centralizer_iff.mp hc a ha))
  obtain ⟨q,hq⟩ := e.surjective ⟨_,hy⟩
  have hq' : q ∈ center Q :=
    (center_image e q).mp (by rw [hq]; exact Subgroup.pow_mem _ hc 2)
  rcases (center_iff q).mp hq' with rfl | rfl
  · have he : y ^ 2 = 1 := Subtype.ext_iff.mp (hq.symm.trans (map_one e))
    exact mk 1 B.one_mem (by rw [one_mul,he])
  · have he : y ^ 2 = a := congrArg Subtype.val hq.symm
    apply mk (e i) (e i).property
    have hcomm : Commute (e i : G) y := mem_centralizer_iff.mp hc _ (e i).property
    rw [hcomm.mul_pow, he, ← Subgroup.coe_pow, ← map_pow, show i ^ 2 = z by decide +kernel]
    exact (sq a).symm.trans h2

end Q8

open Q8

theorem q8_index_odd {G : Type*} [Group G] [Fintype G] {B : Subgroup G}
    (hq : Nonempty (B ≃* Q)) (h : f G < 7/2) (ha : actionSize B = 12) :
    Odd B.index := by
  have hb : Nat.card B = 2 ^ 3 := (Nat.card_congr hq.some.toEquiv).trans Q8.card
  apply Nat.not_even_iff_odd.mp
  intro he
  have hd : 2 ^ (3 + 1) ∣ Nat.card G := by
    rw [← B.index_mul_card, hb, pow_succ', mul_comm 2, mul_comm B.index]
    exact mul_dvd_mul_left _ (even_iff_two_dvd.mp he)
  have hn := Sylow.prime_pow_dvd_card_normalizer hd hb
  rw [← action_card B, ha] at hn
  have hc : 4 ∣ Nat.card (centralizer (B : Set G)) := by omega
  obtain ⟨C,he,hr⟩ := klein_of_center hq.some.symm hc
  exact q8_no_klein hq h ha he hr

end Gauss
end

section
namespace Gauss.Q8

open Subgroup
open scoped Classical

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

theorem cyclic_small (e : G →* Q) (he : Function.Injective e) (h4 : Nat.card G ≤ 4) :
    IsCyclic G := by
  by_cases h : ∀ x, e x ∈ center Q
  · let f := e.codRestrict (center Q) h
    have : IsCyclic (center Q) := isCyclic_of_prime_card center_card
    exact isCyclic_of_injective f (fun a b h => he (congrArg Subtype.val h))
  push Not at h
  obtain ⟨x,hx⟩ := h
  have h1 : x ^ 2 ≠ 1 := by
    intro heq
    apply hx
    rw [center_iff]
    apply (show ∀ q : Q, q ^ 2 = 1 → q = 1 ∨ q = z by decide +kernel)
    rw [← map_pow, heq, map_one]
  have h2 : 0 < orderOf x := orderOf_pos x
  have h3 := orderOf_dvd_natCard x
  have h5 : orderOf x ≤ 4 := (Nat.le_of_dvd Nat.card_pos h3).trans h4
  have h6 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one (by
    apply he
    rw [map_pow, map_one]
    exact (show ∀ q : Q, q ^ 4 = 1 by decide +kernel) _)
  have h7 : ¬orderOf x ∣ 2 := fun h => h1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have h8 : orderOf x = 4 := by interval_cases (orderOf x) <;> omega
  exact isCyclic_of_orderOf_eq_card x (le_antisymm (Nat.le_of_dvd Nat.card_pos h3)
    (by omega))

theorem small_central (A : Subgroup G) [A.Normal] [IsCyclic A]
    (h4 : Nat.card A ≤ 4) (ho : Odd A.index) : A ≤ center G := by
  let θ := MulAut.conjNormal (H := A)
  have ha : A ≤ θ.ker := by
    apply (Subgroup.map_eq_bot_iff A).mp
    simpa using Z.map_gen (A := A) (1 : G)
  have hodd := Odd.of_dvd_nat ho (Subgroup.index_dvd_of_le ha)
  have hc : Nat.card (MulAut A) ≤ 2 := by
    rw [IsCyclic.card_mulAut]
    interval_cases (Nat.card A) <;> decide
  have hi : θ.ker.index ≤ 2 := by
    rw [index_ker]
    exact (Nat.le_of_dvd Nat.card_pos θ.range.card_subgroup_dvd_card).trans hc
  have ht : θ.ker = ⊤ := index_eq_one.mp (by obtain ⟨k,hk⟩ := hodd; omega)
  intro a ha
  rw [mem_center_iff]
  intro x
  have hx : θ x = 1 := MonoidHom.mem_ker.mp (ht.symm ▸ mem_top _)
  have he : x * a * x⁻¹ = a := congrArg (fun u : MulAut A => (u ⟨a,ha⟩ : G)) hx
  exact mul_inv_eq_iff_eq_mul.mp he

theorem cyclic_omitting {B : Subgroup G} [B.Normal] (hq : Nonempty (B ≃* Q))
    (hi : Odd B.index) (hc : IsCyclic (G ⧸ B)) {K : Subgroup G} (hk : ¬ B ≤ K) :
    IsCyclic K := by
  let π := (QuotientGroup.mk' B).comp K.subtype
  have hker : π.ker = B.subgroupOf K := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']; rfl
  have hmap : π.ker.map K.subtype = B ⊓ K := by
    rw [hker, subgroupOf_map_subtype]
  have hb : Nat.card B = 8 := (Nat.card_congr hq.some.toEquiv).trans card
  have hd : Nat.card π.ker ∣ 8 := by
    have h := Subgroup.card_dvd_of_le (show B ⊓ K ≤ B from inf_le_left)
    rwa [← hmap, card_map_of_injective K.subtype_injective, hb] at h
  have hn : Nat.card π.ker < 8 := by
    by_contra! hge
    have he : (B ⊓ K : Subgroup G) = B := by
      apply Subgroup.eq_of_le_of_card_ge inf_le_left
      rwa [← hmap, card_map_of_injective K.subtype_injective, hb]
    exact hk (inf_eq_left.mp he)
  have h4 : Nat.card π.ker ≤ 4 := by interval_cases (Nat.card π.ker) <;> omega
  let i := K.subtype.comp π.ker.subtype
  have hm : ∀ x, i x ∈ B := by
    intro x
    have h : i x ∈ π.ker.map K.subtype := ⟨x.val,x.property,rfl⟩
    rw [hmap] at h
    exact h.1
  let e := hq.some.toMonoidHom.comp (i.codRestrict B hm)
  have he : Function.Injective e := by
    intro a b h
    have h' := hq.some.injective h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : B => (w : G)) h'))
  have := cyclic_small e he h4
  have ho : Odd (Nat.card π.range) := Odd.of_dvd_nat hi (by
    rw [index_eq_card]; exact π.range.card_subgroup_dvd_card)
  have hcent := small_central π.ker h4 (by rwa [index_ker])
  let : CommGroup K := commGroupOfCyclicCenterQuotient π hcent
  apply Group.isCyclic_of_coprime_card_range_card_ker π
  have hcop : Nat.Coprime 2 (Nat.card π.range) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat
  exact (hcop.pow_left 3).of_dvd_left hd

end

end Gauss.Q8
end

section
namespace Gauss

open OMA.S_gauss_group_values_below_seven_halves
open Subgroup MulAction
open scoped Classical Pointwise

namespace Q8

variable {G : Type*} [Group G] [Fintype G] {B K : Subgroup G}

omit [Fintype G] in
theorem range_generator [B.Normal] (hc : IsCyclic (G ⧸ B)) (hk : B ≤ K) :
    ∃ x, B ⊔ zpowers x = K := by
  let π := QuotientGroup.mk' B
  have h : IsCyclic (K.map π) := inferInstance
  obtain ⟨g,hg⟩ := (K.map π).isCyclic_iff_exists_zpowers_eq_top.mp h
  obtain ⟨x,hx,rfl⟩ := (show g ∈ K.map π from hg ▸ mem_zpowers _)
  have he := congrArg (Subgroup.comap π) hg
  rw [← MonoidHom.map_zpowers, comap_map_eq, comap_map_eq, QuotientGroup.ker_mk',
    sup_eq_left.mpr hk, sup_comm] at he
  exact ⟨x,he⟩

theorem represented (e : Q ≃* B) (ha : actionSize B = 12) :
    B.normalizerMonoidHom.range =
      (inn ⊔ zpowers R).map (MulAut.congr e).toMonoidHom := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.map_sup, MonoidHom.map_zpowers]
    exact sup_le (inner_mem e) (zpowers_le.mpr (Finset.mem_filter.mp (valid_R e (.inl ha))).2)
  · rw [card_map_of_injective (MulAut.congr e).injective, pure_card pure_R, order_R]
    exact ha.le

theorem cover [B.Normal] (hq : Nonempty (B ≃* Q)) (ha : actionSize B = 12)
    (hc : IsCyclic (G ⧸ B)) (hk : B ≤ K) : K ∈ twoFamilies B := by
  obtain ⟨x,hx⟩ := range_generator hc hk
  let e := hq.some.symm
  let u := B.subtype.comp e.toMonoidHom
  have hi : Function.Injective u := B.subtype_injective.comp e.injective
  have hr : u.range = B := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective,
      ← MonoidHom.range_eq_map, B.range_subtype]
  let X : normalizer (B : Set G) := ⟨x,by rw [B.normalizer_eq_top]; exact mem_top _⟩
  have hm : B.normalizerMonoidHom X ∈ B.normalizerMonoidHom.range := ⟨X,rfl⟩
  rw [represented e ha] at hm
  obtain ⟨v,hv,he⟩ := hm
  obtain ⟨_,⟨b,rfl⟩,t,ht,rfl⟩ := mem_sup_of_normal_left.mp hv
  let y := (u b)⁻¹ * x
  have hy : B ⊔ zpowers y = K :=
    (adjust (B.inv_mem (show u b ∈ B from (e b).property))).trans hx
  have hy' (q : Q) : u (t q) = y * u q * y⁻¹ := by
    have hxq : x * u q * x⁻¹ = u b * u (t q) * (u b)⁻¹ := by
      change (B.normalizerMonoidHom X (e q) : G) = _
      rw [← he]
      change (e (b * t (e.symm (e q)) * b⁻¹) : G) = _
      rw [e.symm_apply_apply, map_mul, map_mul, map_inv]
      rfl
    change u (t q) = ((u b)⁻¹ * x) * u q * ((u b)⁻¹ * x)⁻¹
    rw [mul_inv_rev,inv_inv,mul_assoc _ _ (u q),← mul_assoc _ _ (u b),mul_assoc _ _ x⁻¹,
      hxq, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  have hf (s : MulAut Q) (z : G) (hz : B ⊔ zpowers z = K)
      (hs : ∀ q, u (s q) = z * u q * z⁻¹) : K ∈ family B s := by
    refine Finset.mem_image.mpr ⟨(u,z),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hr.symm ▸ mem_orbit_self _, ⟨hi,hs⟩⟩,?_⟩
    change u.range ⊔ zpowers z = K
    rwa [hr]
  obtain ⟨n,hn⟩ := (isOfFinOrder_of_finite R).mem_powers_iff_mem_zpowers.mpr ht
  change R ^ n = t at hn
  rw [← pow_mod_orderOf, order_R] at hn
  have hn' : n % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases (n % 3)
  · rw [pow_zero] at hn
    exact Finset.mem_union.mpr (.inl (hf 1 y hy (hn.symm ▸ hy')))
  · rw [pow_one] at hn
    exact Finset.mem_union.mpr (.inr (hf R y hy (hn.symm ▸ hy')))
  · have heq (q : Q) : t (R q) = q := by
      rw [← hn]
      change (R ^ 2 * R) q = q
      rw [← pow_succ, show 2+1 = 3 from rfl, R_pow]
      rfl
    apply Finset.mem_union.mpr
    right
    apply hf R y⁻¹ (by rwa [zpowers_inv])
    intro q
    have h1 := hy' (R q)
    rw [heq] at h1
    rw [h1]
    group

theorem total_family [B.Normal] (hb : Nat.card B = 8) (hi : Odd B.index)
    (ha : actionSize B = 12) {s : MulAut Q} (hv : (valid B s).card = 24) :
    ∑ K ∈ family B s, mass K ≤ (Nat.card G : ℝ) := by
  have he : (events B s).card = 2 * Nat.card G := by
    have h0 : (events B s).filter (fun p => p.1.range = B) = events B s :=
      Finset.filter_true_of_mem (fun p hp => range_unique hb hi (Finset.mem_filter.mp hp).2.2.inj)
    have h1 := action_card B
    rw [ha, normalizer_eq_top, Subgroup.card_top] at h1
    rw [← h0, event_fiber_card (mem_orbit_self B), hv, ← h1]
    ring
  have hu := family_upper hb hi s
  rw [he, Nat.cast_mul, Nat.cast_ofNat] at hu
  linarith

end Q8

open Q8

variable {G : Type*} [Group G] [Fintype G] {B : Subgroup G}

theorem q8_exact [B.Normal] (hq : Nonempty (B ≃* Q)) (ha : actionSize B = 12)
    (hi : Odd B.index) (hc : IsCyclic (G ⧸ B)) : f G = 3 := by
  have hb : Nat.card B = 8 := (Nat.card_congr hq.some.toEquiv).trans Q8.card
  have hu := total_family hb hi ha (valid_one hq)
  have hv := total_family hb hi ha (valid_all hq (fun e => valid_R e (.inl ha)))
  have he : ∑ K ∈ twoFamilies B, mass K = (f G - 1) * Nat.card G := by
    rw [← sum_mass]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro K _ hk
    have hle : ¬ B ≤ K := fun h => hk (cover hq ha hc h)
    rw [mass, if_pos (cyclic_omitting hq hi hc hle)]
  have h := two_bound hq ha
  have hp : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [two_sum] at he h
  apply mul_right_cancel₀ hp
  linarith

theorem q8_exceptional (hq : Nonempty (B ≃* Q)) (h : f G < 7/2) (ha : 3 ∣ actionSize B) :
    f G = 3 := by
  have ha' : actionSize B = 12 := by
    have := q8_not_full hq h
    rcases action_cases hq with h1 | h1 | h1 | h1 <;> omega
  have ho := q8_index_odd hq h ha'
  have hp : IsPGroup 2 B := IsPGroup.of_card (n := 3)
    ((Nat.card_congr hq.some.toEquiv).trans Q8.card)
  let P := hp.toSylow ho.not_two_dvd_nat
  have hquiet : QuietOdd G := fun _ p hn _ hs =>
    q8_no_odd_action hq h ha' p (p.odd_of_ne_two hn) hs
  have hnorm := normal_two hquiet h P
  have : B.Normal := hnorm
  exact q8_exact hq ha' ho (cyclic_odd_quotient hquiet h P)

end Gauss
end

section
namespace Gauss

open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

namespace Coprime

variable {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]

omit [Fintype G] [Fintype H] in
theorem trivial (hc : Nat.Coprime (Nat.card G) (Nat.card H)) (φ : G →* H) (g : G) :
    φ g = 1 := by
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_one
  rw [← hc.gcd_eq_one]
  exact Nat.dvd_gcd ((orderOf_map_dvd φ g).trans (orderOf_dvd_natCard g))
    (orderOf_dvd_natCard _)

theorem aut (hc : Nat.Coprime (Nat.card G) (Nat.card H)) :
    Nat.card (MulAut (G × H)) = Nat.card (MulAut G) * Nat.card (MulAut H) := by
  let F := fun p : MulAut G × MulAut H => p.1.prodCongr p.2
  have hi : Function.Injective F := by
    intro a b h
    exact Prod.ext (MulEquiv.ext fun x => congrArg (fun e : MulAut (G × H) => (e (x,1)).1) h)
      (MulEquiv.ext fun y => congrArg (fun e : MulAut (G × H) => (e (1,y)).2) h)
  have hs : Function.Surjective F := by
    intro e
    let l := e.toMonoidHom.comp (MonoidHom.inl G H)
    let r := e.toMonoidHom.comp (MonoidHom.inr G H)
    have hl (x : G) : (e (x,1)).2 = 1 := trivial hc ((MonoidHom.snd G H).comp l) x
    have hr (y : H) : (e (1,y)).1 = 1 := trivial hc.symm ((MonoidHom.fst G H).comp r) y
    have i : Function.Injective ((MonoidHom.fst G H).comp l) := by
      intro a b h
      exact congrArg Prod.fst (e.injective (Prod.ext h ((hl a).trans (hl b).symm)))
    have j : Function.Injective ((MonoidHom.snd G H).comp r) := by
      intro a b h
      exact congrArg Prod.snd (e.injective (Prod.ext ((hr a).trans (hr b).symm) h))
    let u := MulEquiv.ofBijective _ ⟨i, Finite.surjective_of_injective i⟩
    let v := MulEquiv.ofBijective _ ⟨j, Finite.surjective_of_injective j⟩
    refine ⟨(u,v), MulEquiv.ext ?_⟩
    rintro ⟨x,y⟩
    have he : e (x,y) = e (x,1) * e (1,y) := by rw [← map_mul]; simp
    change ((e (x,1)).1,(e (1,y)).2) = e (x,y)
    rw [he]
    exact Prod.ext (by simp [hr]) (by simp [hl])
  exact (Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)).symm.trans (Nat.card_prod _ _)

omit [Fintype G] [Fintype H] in
theorem prod_bijective (hc : Nat.Coprime (Nat.card G) (Nat.card H)) :
    Function.Bijective (fun p : Subgroup G × Subgroup H => p.1.prod p.2) := by
  constructor
  · rintro ⟨A,B⟩ ⟨C,D⟩ h
    change A.prod B = C.prod D at h
    exact Prod.ext (SetLike.ext fun x => by simpa [Subgroup.mem_prod] using (show (x,(1:H)) ∈ A.prod B ↔
      (x,1) ∈ C.prod D from h ▸ Iff.rfl))
      (SetLike.ext fun y => by simpa [Subgroup.mem_prod] using (show ((1:G),y) ∈ A.prod B ↔
      (1,y) ∈ C.prod D from h ▸ Iff.rfl))
  · intro K
    have h (x : G) (y : H) (hxy : (x,y) ∈ K) : (x,(1:H)) ∈ K ∧ ((1:G),y) ∈ K := by
      obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime (x := x)
        (hc.symm.of_dvd_right (orderOf_dvd_natCard x))
      have hm := K.pow_mem (K.pow_mem hxy (Nat.card H)) n
      have hx : (x,(1:H)) ∈ K := by
        simpa only [Prod.pow_mk, pow_card_eq_one', one_pow, hn] using hm
      exact ⟨hx, by simpa using K.mul_mem (K.inv_mem hx) hxy⟩
    refine ⟨(K.map (MonoidHom.fst G H), K.map (MonoidHom.snd G H)), le_antisymm ?_
      (le_prod_iff.mpr ⟨le_rfl,le_rfl⟩)⟩
    rw [prod_le_iff]
    constructor
    · rintro _ ⟨_,⟨⟨a,b⟩,hm,rfl⟩,rfl⟩
      exact (h a b hm).1
    · rintro _ ⟨_,⟨⟨a,b⟩,hm,rfl⟩,rfl⟩
      exact (h a b hm).2

theorem sum (hc : Nat.Coprime (Nat.card G) (Nat.card H)) :
    S (G × H) = S G * S H := by
  let E := Equiv.ofBijective _ (prod_bijective hc)
  rw [S, ← Equiv.sum_comp E, Fintype.sum_prod_type, S, S, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  exact (Nat.card_congr (MulAut.congr (A.prodEquiv B)).toEquiv).trans
    (aut (hc.of_dvd A.card_subgroup_dvd_card B.card_subgroup_dvd_card))

theorem equiv (e : G ≃* H) : f G = f H := by
  have hs : Function.Surjective (Subgroup.map e.toMonoidHom) := by
    intro B
    exact ⟨B.comap e.toMonoidHom, by
      rw [map_comap_eq, MonoidHom.range_eq_top.mpr e.surjective, top_inf_eq]⟩
  let E := Equiv.ofBijective _ ⟨map_injective (f := e.toMonoidHom) e.injective,hs⟩
  have he : S G = S H := by
    rw [S, S, ← Equiv.sum_comp E]
    exact Finset.sum_congr rfl fun A _ =>
      Nat.card_congr (MulAut.congr (e.subgroupMap A)).toEquiv
  rw [f,f,he,Nat.card_congr e.toEquiv]

theorem product (hc : Nat.Coprime (Nat.card G) (Nat.card H)) :
    f (G × H) = f G * f H := by
  rw [f, sum hc, Nat.card_prod, Nat.cast_mul, Nat.cast_mul, f, f, div_mul_div_comm]

end Coprime

universe u

theorem quiet_value {G : Type u} [Group G] [Fintype G] (hq : QuietOdd G)
    (h : f G < 7/2) (ha : ∀ U : Subgroup G, IsPGroup 2 U →
      IsPGroup 2 U.normalizerMonoidHom.range) (P : Sylow 2 G) : f G = f P := by
  have := normal_two hq h P
  have := cyclic_odd_quotient hq h P
  let B : Subgroup G := P
  have hp : IsPGroup 2 B := P.isPGroup'
  have hi : ¬ 2 ∣ B.index := P.not_dvd_index
  have hcop {U : Type u} [Group U] [Finite U] (ht : IsPGroup 2 U) :
      Nat.Coprime (Nat.card U) B.index := by
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp ht
    rw [hk]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hi).pow_left _
  obtain ⟨J,hJ⟩ := exists_right_complement'_of_coprime (N := B) (hcop hp)
  have : IsCyclic J := isCyclic_of_surjective _ hJ.symm.QuotientMulEquiv.surjective
  have hc : Nat.Coprime (Nat.card B) (Nat.card J) := by rw [← hJ.symm.index_eq_card]; exact hcop hp
  let i : J →* normalizer (B : Set G) :=
    inclusion (show J ≤ normalizer (B : Set G) by rw [normalizer_eq_top]; exact le_top)
  have ht := hcop (ha B hp)
  rw [hJ.symm.index_eq_card] at ht
  have comm (x : B) (y : J) : (y : G) * x = x * (y : G) := by
    have he := Coprime.trivial ht.symm (B.normalizerMonoidHom.rangeRestrict.comp i) y
    have hy : B.normalizerMonoidHom (i y) = 1 := congrArg Subtype.val he
    have hm : (i y) ∈ B.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hy
    rw [normalizerMonoidHom_ker] at hm
    exact (mem_centralizer_iff.mp (show (y : G) ∈ centralizer (B : Set G) from hm)
      x x.property).symm
  let e : B × J ≃* G :=
    { hJ.equiv.symm with
      map_mul' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        change ((a:G) * c) * ((b:G) * d) = ((a:G) * b) * ((c:G) * d)
        rw [mul_assoc,mul_assoc,← mul_assoc (b:G),comm, mul_assoc] }
  rw [← Coprime.equiv e,Coprime.product hc,f_cyclic J,mul_one]

end Gauss
end

section
namespace Gauss.Two

open Subgroup
open scoped Classical
variable {G : Type*} [Group G] [Fintype G] {E F : Subgroup G} [E.Normal] [F.Normal]
  {x : G}

theorem fixed_by_lift (A : Trans.Action 2 E) (x : G) :
    ∃ a ∈ E, a ≠ (1 : G) ∧ Commute a x := by
  let α : MulAut E := MulAut.conjNormal x
  have hP : IsPGroup 2 (zpowers α) :=
    IsPGroup.of_card_dvd_pow (n := 1) (by
      rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one (A.torsion x))
  obtain ⟨a, hf, hn⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point E
    (by rw [A.size]; decide) (show (1 : E) ∈ MulAction.fixedPoints (zpowers α) E from
      fun g => map_one g.val)
  have hg : x * (a : G) * x⁻¹ = a := congrArg Subtype.val (hf ⟨α, mem_zpowers _⟩)
  exact ⟨a, a.property, fun h => hn (Subtype.ext h.symm), (mul_inv_eq_iff_eq_mul.mp hg).symm⟩

def fixE (E : Subgroup G) (x : G) := E ⊓ centralizer ({x} : Set G)

omit [Fintype G] [E.Normal] in
theorem fixE_comm {z : G} (hz : z ∈ fixE E x) : Commute z x :=
  (mem_centralizer_iff.mp hz.2 _ (Set.mem_singleton _)).symm

omit [F.Normal] in
theorem Layer.two_fixed (T : Layer E F) (x : G) : 2 ≤ Nat.card (fixE E x) := by
  obtain ⟨a, ha, hn, hc⟩ := fixed_by_lift (action T.hp T.exp T.four) x
  have h : a ∈ fixE E x := by
    refine ⟨ha, mem_centralizer_iff.mpr ?_⟩
    rintro _ (rfl : _ = _)
    exact hc.symm
  apply Nat.le_of_dvd Nat.card_pos
  have hd := card_dvd_of_le (zpowers_le.mpr h)
  rwa [Nat.card_zpowers, orderOf_eq_prime (T.square_one ha) hn] at hd

omit [F.Normal] in
theorem Layer.twist_pow (T : Layer E F) (x : G) {e : G} (he : e ∈ E) :
    (e * x) ^ 4 = x ^ 4 := by
  let d := e * (x * e * x⁻¹)
  have hd : d ∈ E := E.mul_mem he ((inferInstance : E.Normal).conj_mem _ he x)
  have h2 : (e * x) ^ 2 = d * x ^ 2 := by
    unfold d
    rw [sq, sq]
    group
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, pow_mul, h2,
    (T.square_comm x hd).symm.mul_pow, T.square_one hd, one_mul]

theorem Layer.valid_twist (T : Layer E F) {e : G} (he : e ∈ E)
    (he2 : F.index = 2 → Commute e x) (hi : F.index ≠ 1) (j : ℕ) :
    (e * x ^ (4*j+1)) ^ F.index = x ^ F.index := by
  have hpow : (x ^ (4*j+1)) ^ F.index = x ^ F.index := by
    rw [← pow_mul, mul_comm _ F.index, pow_mul, pow_succ, pow_mul,
      T.fourth (F.pow_index_mem x), one_pow, one_mul]
  apply Eq.trans _ hpow
  rcases index_cases T.hp hi with h2|⟨d,hd⟩
  · rw [h2, ((he2 h2).pow_right _).mul_pow, T.square_one he, one_mul]
  rw [hd, pow_mul, pow_mul, T.twist_pow _ he]

/-- For every exponent congruent to one modulo four and allowed central twist,
the prescribed generator image extends while fixing F pointwise. -/
theorem Layer.twist (T : Layer E F) (hx : F ⊔ zpowers x = ⊤) (hi : F.index ≠ 1)
    {e : G} (he : e ∈ E) (he2 : F.index = 2 → Commute e x) (j : ℕ) :
    ∃ u : MulAut G, u x = e * x ^ (4*j+1) ∧ ∀ f ∈ F, u f = f := by
  let π := QuotientGroup.mk' F
  have hπ : π e = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact T.le he
  have hgen : F ⊔ zpowers (e * x ^ (4*j+1)) = ⊤ := by
    have hz : zpowers (π x) = ⊤ := Elem.gen_iff.mp hx
    have ho : orderOf (π x) = F.index := by rw [← Nat.card_zpowers, hz, card_top, index_eq_card]
    have hc : Nat.Coprime (4*j+1) F.index := by
      obtain ⟨n, hn⟩ := index_power T.hp F
      rw [hn]
      exact (show Nat.Coprime (4*j+1) 2 by
        rw [Nat.coprime_two_right, Nat.odd_iff]; omega).pow_right _
    rw [Elem.gen_iff, map_mul, show QuotientGroup.mk' F e = 1 from hπ, one_mul, map_pow]
    apply top_unique
    exact hz ▸ (zpowers_le.mpr (mem_zpowers_pow_iff.mpr (by rw [ho]; exact hc.gcd_eq_one)))
  have hpow : ∀ a : F, (a : G) = x ^ F.index →
      (MulEquiv.refl F a : G) = (e * x ^ (4*j+1)) ^ F.index :=
    fun a ha => ha.trans (T.valid_twist he he2 hi j).symm
  have ha : (MulAut.conjNormal (e * x ^ (4*j+1)) : MulAut F) = MulAut.conjNormal x := by
    have he1 : (MulAut.conjNormal e : MulAut F) = 1 := by
      apply MulEquiv.ext
      intro f
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, (T.comm he f.property).eq, mul_inv_cancel_right]
      rfl
    rw [map_mul, he1, one_mul, map_pow, pow_succ, pow_mul, T.alpha_four, one_pow, one_mul]
  have hconj : ∀ a b : F, b.val = x * a.val * x⁻¹ →
      (MulEquiv.refl F b : G) =
        (e * x ^ (4*j+1)) * (MulEquiv.refl F a : G) * (e * x ^ (4*j+1))⁻¹ := by
    intro a b hb
    rw [← MulAut.conjNormal_apply, ha, MulAut.conjNormal_apply]
    exact hb
  obtain ⟨u,hu,hf⟩ := extend_cyclic_equiv (MulEquiv.refl F) x _ hx hgen rfl hpow hconj
  exact ⟨u,hu,fun f h => hf ⟨f,h⟩⟩

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] {E F : Subgroup G} {x : G} {I : Type*}

/-- Automorphisms separated by their restriction to F and their effect on x modulo E. -/
structure Variants (E F : Subgroup G) (x : G) (u : I → MulAut G) : Prop where
  stable : ∀ i a, a ∈ F → u i a ∈ F
  inside : ∀ i, u i x / x ∈ F
  separate : ∀ i k, (∀ a ∈ F, u i a = u k a) → u i x / u k x ∈ E → i = k

variable [Fintype G] [E.Normal] [F.Normal]

theorem Layer.fiber_count (T : Layer E F) (hx : F ⊔ zpowers x = ⊤)
    (hi : F.index ≠ 1) {u : I → MulAut G} (hu : Variants E F x u)
    (S : Subgroup G) (hs : S ≤ E) (h2 : F.index = 2 → ∀ z ∈ S, Commute z x)
    (n : ℕ) (hn : ∀ j : Fin n, 4*j.val+1 < F.index) :
    Nat.card I * (Nat.card S * n) ≤ Nat.card (MulAut G) := by
  have h : ∀ (b : S) (j : Fin n), ∃ v : MulAut G,
      v x = b.val * x ^ (4*j.val+1) ∧ ∀ a ∈ F, v a = a :=
    fun b j => T.twist hx hi (hs b.property) (fun h' => h2 h' _ b.property) _
  choose v hxv hv using h
  let Y := I × S × Fin n
  let f := fun y : Y => v y.2.1 y.2.2 * u y.1
  have hfx (i : I) (b : S) (j : Fin n) :
      f (i,b,j) x = u i x / x * (b.val * x ^ (4*j.val+1)) := by
    change v b j (u i x) = _
    calc
      _ = v b j (u i x / x * x) := by rw [div_mul_cancel]
      _ = _ := by rw [map_mul, hv _ _ _ (hu.inside i), hxv]
  let π := QuotientGroup.mk' F
  have hπ (a : G) (ha : a ∈ F) : π a = 1 := by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact ha
  have hπx (i : I) (b : S) (j : Fin n) : π (f (i,b,j) x) = (π x) ^ (4*j.val+1) := by
    rw [hfx, map_mul, hπ _ (hu.inside i), one_mul, map_mul,
      hπ _ (T.le (hs b.property)), one_mul, map_pow]
  have ho : orderOf (π x) = F.index := by
    rw [← Nat.card_zpowers, show zpowers (π x) = ⊤ from Elem.gen_iff.mp hx,
      card_top, index_eq_card]
  have hbound (j : Fin n) : 4*j.val+1 ∈ Set.Iio (orderOf (π x)) := by
    rw [Set.mem_Iio, ho]
    exact hn j
  have inj : Function.Injective f := by
    rintro ⟨i,b,j⟩ ⟨k,c,l⟩ heq
    have hel : (π x) ^ (4*j.val+1) = (π x) ^ (4*l.val+1) := by rw [← hπx i b, heq, hπx]
    have hejl := pow_injOn_Iio_orderOf (hbound j) (hbound l) hel
    have hj : j = l := by omega
    subst l
    have hea (a : G) (ha : a ∈ F) : u i a = u k a := by
      have hfc : f (k,c,j) a = v c j (u k a) := rfl
      have hfb : f (i,b,j) a = v b j (u i a) := rfl
      rw [← hv b j _ (hu.stable i a ha), ← hfb, heq, hfc, hv _ _ _ (hu.stable k a ha)]
    have hmul := (hfx i b j).symm.trans (by rw [heq, hfx k c j])
    rw [← mul_assoc, ← mul_assoc, mul_right_cancel_iff] at hmul
    rw [← (T.comm (hs b.property) (hu.inside i)).eq,
      ← (T.comm (hs c.property) (hu.inside k)).eq] at hmul
    have hk : i = k := by
      apply hu.separate i k hea
      have hcross : b.val * u i x = c.val * u k x := by
        rw [← mul_div_assoc, ← mul_div_assoc] at hmul
        exact div_left_inj.mp hmul
      have hdiv : u i x / u k x = b.val⁻¹ * c.val := by
        rw [div_eq_iff_eq_mul, mul_assoc, ← hcross, inv_mul_cancel_left]
      rw [hdiv]
      exact E.mul_mem (E.inv_mem (hs b.property)) (hs c.property)
    subst k
    have hb : b = c := Subtype.ext (mul_right_cancel hmul)
    rw [hb]
  have ht := Nat.card_le_card_of_injective f inj
  unfold Y at ht
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_fin] at ht


theorem Layer.variants_bound (T : Layer E F) (hx : F ⊔ zpowers x = ⊤)
    (hi : F.index ≠ 1) {u : I → MulAut G} (hu : Variants E F x u) (hc : 4 ≤ Nat.card I) :
    4 * F.index ≤ Nat.card (MulAut G) := by
  rcases index_cases T.hp hi with h|⟨n,hn⟩
  · apply le_trans _ (T.fiber_count hx hi hu (fixE E x) inf_le_left
      (fun _ _ hz => fixE_comm hz) 1 (fun j => by omega))
    exact Nat.mul_le_mul hc (by rw [h, mul_one]; exact T.two_fixed x)
  · apply le_trans _ (T.fiber_count hx hi hu E le_rfl (fun h => by omega) n (fun j => by omega))
    exact Nat.mul_le_mul hc (by rw [T.four,hn])

end Gauss.Two
end

section
namespace Gauss.Two.Layer
open Subgroup
open scoped Classical

noncomputable section
variable {G : Type*} [Group G] {E F : Subgroup G}

/-- On an abelian F every element of E is a square, with kernel E. -/
def sqMap (T : Layer E F) (hab : IsMulCommutative F) : F →* E where
  toFun a := ⟨a.val ^ 2, T.square _ a.property⟩
  map_one' := Subtype.ext (one_pow 2)
  map_mul' a b := by
    have hc : Commute a.val b.val := congrArg Subtype.val (isMulCommutative_iff.mp hab a b)
    exact Subtype.ext (hc.mul_pow 2)

theorem sq_surj [Fintype G] (T : Layer E F) (hab : IsMulCommutative F) :
    Function.Surjective (T.sqMap hab) := by
  let σ := T.sqMap hab
  have hk : σ.ker = E.subgroupOf F := by
    ext a
    rw [MonoidHom.mem_ker, mem_subgroupOf]
    exact ⟨fun h => T.clean _ (congrArg Subtype.val h), fun h => Subtype.ext (T.square_one h)⟩
  have h := σ.ker.card_mul_index
  rw [index_ker, hk, Nat.card_congr (subgroupOfEquivOfLe T.le).toEquiv, T.four, T.size] at h
  apply MonoidHom.range_eq_top.mp
  apply eq_top_of_card_eq
  change Nat.card σ.range = _
  rw [T.four]
  omega

variable [Fintype G] [E.Normal] [F.Normal]

/-- A line through the square of the distinguished power, fixed by x. -/
theorem preferred (T : Layer E F) (x : G) :
    ∃ w : E, w ≠ 1 ∧ MulAut.conjNormal x w = w ∧
      (⟨(x ^ F.index) ^ 2, T.square _ (F.pow_index_mem x)⟩ : E) ∈ zpowers w := by
  let c : E := ⟨(x ^ F.index) ^ 2, T.square _ (F.pow_index_mem x)⟩
  by_cases hc : c = 1
  · obtain ⟨a,ha,hn,hax⟩ := fixed_by_lift (action T.hp T.exp T.four) x
    refine ⟨⟨a,ha⟩, fun h => hn (congrArg Subtype.val h), ?_, ?_⟩
    · apply Subtype.ext
      change x * a * x⁻¹ = a
      rw [← hax.eq, mul_inv_cancel_right]
    change c ∈ _
    rw [hc]
    exact one_mem _
  refine ⟨c,hc,?_,mem_zpowers _⟩
  apply Subtype.ext
  change x * (x ^ F.index) ^ 2 * x⁻¹ = _
  rw [((Commute.refl x).pow_right _ |>.pow_right _).eq, mul_inv_cancel_right]

theorem invariant_half (T : Layer E F) (hab : IsMulCommutative F) (x : G) :
    ∃ L : Subgroup F, L.index = 2 ∧ E.subgroupOf F ≤ L ∧
      (⟨x ^ F.index, F.pow_index_mem x⟩ : F) ∈ L ∧
      ∀ a : F, MulAut.conjNormal x a ∈ L ↔ a ∈ L := by
  obtain ⟨w, hn, hw, hc⟩ := T.preferred x
  let σ := T.sqMap hab
  let α : MulAut E := MulAut.conjNormal x
  refine ⟨(zpowers w).comap σ, ?_, ?_, hc, ?_⟩
  · rw [index_comap_of_surjective _ (T.sq_surj hab)]
    have h := (zpowers w).index_mul_card
    rw [Nat.card_zpowers, orderOf_eq_prime (T.exp w) hn, T.four] at h
    omega
  · intro a ha
    have h : σ a = 1 := Subtype.ext (T.square_one (mem_subgroupOf.mp ha))
    rw [mem_comap,h]
    exact one_mem _
  intro a
  have hmap : σ (MulAut.conjNormal x a) = α (σ a) := by
    apply Subtype.ext
    change (MulAut.conj x a.val) ^ 2 = MulAut.conj x (a.val ^ 2)
    exact (map_pow _ _ _).symm
  have hfix (k : ℤ) : α (w ^ k) = w ^ k := by rw [map_zpow, show α w = w from hw]
  rw [mem_comap, mem_comap, hmap, mem_zpowers_iff, mem_zpowers_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, α.injective ((hfix k).trans hk)⟩
  rintro ⟨k, hk⟩
  exact ⟨k, hk ▸ (hfix k).symm⟩

omit [F.Normal] in
theorem extra_move (T : Layer E F) (hab : IsMulCommutative F) {x : G}
    (hn : fixE E x ≠ E) : ∃ y : F, MulAut.conj (y : G) x / x ∉ E := by
  by_contra! h
  apply hn
  apply le_antisymm inf_le_left
  intro a ha
  refine ⟨ha, mem_centralizer_iff.mpr ?_⟩
  intro z hz
  have hzx : z = x := hz
  subst z
  obtain ⟨y,hy⟩ := T.sq_surj hab ⟨a, ha⟩
  have hy2 : y.val ^ 2 = a := congrArg Subtype.val hy
  let d := MulAut.conj (y : G) x / x
  have hdy : d⁻¹ * y.val = x * y.val * x⁻¹ := by
    unfold d
    rw [MulAut.conj_apply, div_eq_mul_inv]
    group
  have hcom : Commute d⁻¹ y.val := T.comm (E.inv_mem (h y)) y.property
  have hq : MulAut.conj x a = a := by
    rw [← hy2, map_pow, MulAut.conj_apply, ← hdy, hcom.mul_pow,
      T.square_one (show d⁻¹ ∈ E from E.inv_mem (h y)), one_mul]
  exact mul_inv_eq_iff_eq_mul.mp hq

end
end Gauss.Two.Layer
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] {E F : Subgroup G} {x : G}

theorem move_inside [F.Normal] (h : F) (x : G) :
    (MulAut.conj (h : G) x) / x ∈ F := by
  rw [MulAut.conj_apply, div_eq_mul_inv, mul_assoc (h : G) x, mul_assoc (h : G) _ x⁻¹]
  exact F.mul_mem h.property
    ((inferInstance : F.Normal).conj_mem _ (F.inv_mem h.property) x)

variable [Fintype G] [E.Normal] [F.Normal]

omit [Fintype G] [E.Normal] [F.Normal] in
theorem Layer.inner_card (T : Layer E F) (hn : ¬ IsMulCommutative F) :
    4 ≤ Nat.card (MulAut.conj : F →* MulAut F).range := by
  let θ := (MulAut.conj : F →* MulAut F)
  change 4 ≤ Nat.card θ.range
  by_contra! h
  have hd := Subgroup.card_range_dvd θ
  rw [T.size] at hd
  have hd' : Nat.card θ.range ∣ 2 := by
    revert hd
    interval_cases Nat.card θ.range <;> decide
  have : IsCyclic θ.range := isCyclic_of_card_dvd_prime hd'
  apply hn
  apply θ.rangeRestrict.isMulCommutative_of_isCyclic_of_ker_le_center
  intro f hf
  have he : θ f = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hf)
  rw [mem_center_iff]
  intro b
  have hfb : f * b * f⁻¹ = b := DFunLike.congr_fun he b
  exact (mul_inv_eq_iff_eq_mul.mp hfb).symm

theorem Layer.nonabelian (T : Layer E F) (hn : ¬ IsMulCommutative F)
    (hx : F ⊔ zpowers x = ⊤) (hi : F.index ≠ 1) :
    4 * F.index ≤ Nat.card (MulAut G) := by
  let θ := (MulAut.conj : F →* MulAut F)
  choose r hr using (show ∀ i : θ.range, ∃ f : F, θ f = i.val from fun i => i.property)
  let u := fun i : θ.range => MulAut.conj (r i : G)
  apply T.variants_bound hx hi (u := u) _ (T.inner_card hn)
  refine ⟨?_, fun i => move_inside (r i) x, ?_⟩
  · exact fun i a ha => (inferInstance : F.Normal).conj_mem _ ha _
  intro i k he _
  apply Subtype.ext
  rw [← hr, ← hr]
  apply MulEquiv.ext
  intro a
  exact Subtype.ext (he a a.property)

end Gauss.Two
end

section
namespace Gauss.Two.Layer
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E F : Subgroup G}
    [E.Normal] [F.Normal] {x : G}

/-- The distinguished line permits a shear by each fixed element of E. -/
theorem shears (T : Layer E F) (hab : IsMulCommutative F)
    (hx : F ⊔ zpowers x = ⊤) :
    ∃ v : fixE E x → MulAut G, (∀ i, v i x = x) ∧ (∀ i a, a ∈ F → v i a ∈ F) ∧
      ∀ i j, (∀ a ∈ F, v i a = v j a) → i = j := by
  obtain ⟨L, hi, hl, hc, hinv⟩ := T.invariant_half hab x
  let z := fun i : fixE E x => (⟨i.val,T.le i.property.1⟩ : F)
  have hm (i : fixE E x) : z i ∈ L := hl (show z i ∈ E.subgroupOf F from i.property.1)
  have hcent (i : fixE E x) : z i ∈ center F :=
    mem_center_iff.mpr fun a => isMulCommutative_iff.mp hab a _
  have ho (i : fixE E x) : (z i)^2 = 1 := Subtype.ext (T.square_one i.property.1)
  let α : MulAut F := MulAut.conjNormal x
  have hz (i : fixE E x) : α (z i) = z i := by
    apply Subtype.ext
    change x * i.val * x⁻¹ = i.val
    rw [← (fixE_comm i.property).eq, mul_inv_cancel_right]
  let u := fun i => shear hi (z i) (hm i) (hcent i) (ho i)
  have h (i : fixE E x) : ∃ e : MulAut G, e x = x ∧ ∀ a : F, e a = (u i a : G) := by
    apply extend_cyclic_equiv (u i) x x hx hx rfl
    · intro a ha
      have haL : a ∈ L := by
        rw [show a = ⟨x^F.index,F.pow_index_mem x⟩ from Subtype.ext ha]
        exact hc
      unfold u
      rw [shear_apply, if_pos haL, ha]
    intro a b hb
    have hba : b = α a := Subtype.ext hb
    rw [← MulAut.conjNormal_apply, hba]
    apply congrArg Subtype.val
    change u i (α a) = α (u i a)
    unfold u
    rw [shear_apply, shear_apply, show α a ∈ L ↔ a ∈ L from hinv a]
    split
    · rfl
    rw [map_mul, hz]
  choose v hv hu using h
  refine ⟨v,hv,?_,?_⟩
  · intro i a ha
    rw [hu i ⟨a,ha⟩]
    exact (u i _).property
  intro i j he
  have hlt : L < ⊤ := lt_top_iff_ne_top.mpr (fun h => by rw [h,index_top] at hi; contradiction)
  obtain ⟨a, _, ha⟩ := SetLike.exists_of_lt hlt
  have hij := he a a.property
  rw [hu i a,hu j a] at hij
  have huu : u i a = u j a := Subtype.ext hij
  unfold u at huu
  rw [shear_apply, shear_apply, if_neg ha, if_neg ha] at huu
  exact Subtype.ext (congrArg (fun a : F => a.val) (mul_left_cancel huu))

theorem abelian (T : Layer E F) (hab : IsMulCommutative F)
    (hx : F ⊔ zpowers x = ⊤) (hi : F.index ≠ 1) :
    4 * F.index ≤ Nat.card (MulAut G) := by
  obtain ⟨v, hv, hst, hinj⟩ := T.shears hab hx
  by_cases heq : fixE E x = E
  · apply T.variants_bound hx hi (u := v) _ (by rw [heq,T.four])
    exact ⟨hst, fun i => by rw [hv,div_eq_mul_inv,mul_inv_cancel]; exact one_mem _,
      fun i j h _ => hinj i j h⟩
  obtain ⟨y, hy⟩ := T.extra_move hab heq
  let w := MulAut.conj (y : G)
  let u := fun z : fixE E x × Bool => if z.2 then w * v z.1 else v z.1
  have hw (a : G) (ha : a ∈ F) : w a = a := by
    have hc : y.val * a = a * y.val :=
      congrArg Subtype.val (isMulCommutative_iff.mp hab y (⟨a,ha⟩ : F))
    unfold w
    rw [MulAut.conj_apply, hc, mul_inv_cancel_right]
  have hu (z : fixE E x × Bool) (a : G) (ha : a ∈ F) : u z a = v z.1 a := by
    unfold u
    split
    · rw [MulAut.mul_apply, hw _ (hst _ _ ha)]
    rfl
  have hx' (z : fixE E x × Bool) : u z x = if z.2 then w x else x := by
    unfold u
    split <;> simp only [MulAut.mul_apply,hv]
  have hcard : 4 ≤ Nat.card (fixE E x × Bool) := by
    rw [Nat.card_prod, show Nat.card Bool = 2 by simp]
    have := T.two_fixed x
    omega
  apply T.variants_bound hx hi (u := u) _ hcard
  refine ⟨fun i a ha => by rw [hu i _ ha]; exact hst _ _ ha, ?_, ?_⟩
  · intro i
    rw [hx']
    split
    · exact move_inside y x
    rw [div_eq_mul_inv, mul_inv_cancel]
    exact one_mem _
  intro i j he hdiv
  refine Prod.ext (hinj _ _ (fun a ha => by rw [← hu i a ha, ← hu j a ha]; exact he a ha)) ?_
  rw [hx', hx'] at hdiv
  by_cases zi : i.2 = true <;> by_cases zj : j.2 = true
  · exact zi.trans zj.symm
  · rw [if_pos zi, if_neg zj] at hdiv
    exact (hy hdiv).elim
  · rw [if_neg zi, if_pos zj] at hdiv
    exact (hy (by rw [← inv_div]; exact E.inv_mem hdiv)).elim
  exact (Bool.eq_false_iff.mpr zi).trans (Bool.eq_false_iff.mpr zj).symm

theorem bound (T : Layer E F) (hx : ∃ x, F ⊔ zpowers x = ⊤) (hi : F.index ≠ 1) :
    4 * F.index ≤ Nat.card (MulAut G) := by
  obtain ⟨x,hx⟩ := hx
  by_cases hab : IsMulCommutative F
  · exact T.abelian hab hx hi
  exact T.nonabelian hab hx hi

end Gauss.Two.Layer
end

section
namespace Gauss.Two
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {E F : Subgroup G} [E.Normal]

theorem layer_more [F.Normal] (T : Layer E F) :
    (Nat.card G : ℝ)/2 + 8 ≤ ∑ K ∈ extensions F, mass K := by
  rw [sum_extensions]
  have hcard := card_normalizer F
  rw [normalizer_eq_top,card_top,T.size] at hcard
  calc
    _ = ∑ x : NQuot F, ((8:ℝ) + if x=1 then 8 else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
        ← Nat.card_eq_fintype_card,hcard]
      simp
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [mass, if_neg (T.noncyclic (le_extension F x))]
      by_cases hx : x = 1
      · have hF : extension F 1 = F := by
          have h := extension_nproj F 1
          rwa [map_one,coe_one,zpowers_one_eq_bot,sup_bot_eq] at h
        rw [if_pos hx,hx,hF,orderOf_one,Nat.totient_one,Nat.cast_one,div_one]
        exact_mod_cast T.sixteen
      rw [if_neg hx,add_zero]
      have hn := extension_normal F x
      have hm := ext_mem F x
      have hi : (F.subgroupOf (extension F x)).index ≠ 1 := by
        rw [ext_order,Ne,orderOf_eq_one_iff]; exact hx
      have R := T.restrict (le_extension F x)
      have H := R.bound (quotient_gen hm) hi
      have ht : 0 < Nat.totient (orderOf x) := Nat.totient_pos.mpr (orderOf_pos x)
      rw [le_div_iff₀ (by positivity)]
      have b : 8 * (F.subgroupOf (extension F x)).index.totient ≤
          Nat.card (MulAut (extension F x)) := by
        apply le_trans _ H
        obtain ⟨n, hpow⟩ := index_power R.hp (F.subgroupOf (extension F x))
        cases n with
        | zero => exact (hi hpow).elim
        | succ n =>
          rw [hpow,Nat.totient_prime_pow_succ Nat.prime_two,pow_succ]
          simp
          omega
      rw [ext_order] at b
      exact_mod_cast b

theorem no_second (hp : IsPGroup 2 G) (h : f G < 7/2)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (D : Subgroup (G ⧸ E)) [D.Normal] (hd : ∀ a : D, a ^ 2 = 1)
    (hd4 : Nat.card D = 4) : False := by
  let F := D.comap (QuotientGroup.mk' E)
  have T : Layer E F := layer_of_quot hp h he hr D hd hd4
  have hn : ¬ IsCyclic D := elemNotCyclic (by rw [hd4]; decide) hd (by decide)
  have hdj : Disjoint (extensions E) (extensions F) := disjoint_over D hn rfl
  have hsum : ∑ K ∈ extensions E ∪ extensions F, mass K ≤ ∑ K : Subgroup G, mass K :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => mass_nonneg _)
  rw [Finset.sum_union hdj,sum_mass] at hsum
  have hsmall := mul_lt_mul_of_pos_right h (by exact_mod_cast Nat.card_pos : (0:ℝ) < Nat.card G)
  linarith [mass_lower hp he hr, layer_more T]

end Gauss.Two
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical

variable {G : Type*} [Group G] {E : Subgroup G} {x y : G}

/-- Two lifts of a quaternion generating pair. The first centralizes E. -/
structure QLift (E : Subgroup G) (x y : G) : Prop where
  exp : ∀ a : E, a ^ 2 = 1
  four : Nat.card E = 4
  clean : ∀ g : G, g ^ 2 = 1 → g ∈ E
  size : Nat.card G = 32
  comm : ∀ a ∈ E, Commute a x
  sq_ne : x ^ 2 ∉ E
  pow_mem : x ^ 4 ∈ E
  shift : y ^ 2 / x ^ 2 ∈ E
  flip : y * x * y⁻¹ * x ∈ E

theorem QLift.choose [Fintype G] [E.Normal] (hp : IsPGroup 2 G)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E)
    (hq : Nonempty ((G ⧸ E) ≃* QuaternionGroup 2)) :
    ∃ x y : G, QLift E x y := by
  obtain ⟨e⟩ := hq
  let π := e.toMonoidHom.comp (QuotientGroup.mk' E)
  have hπ : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective E)
  have hk : π.ker = E := by
    ext g
    rw [MonoidHom.mem_ker]
    change e (QuotientGroup.mk' E g) = 1 ↔ _
    rw [← map_one e,e.injective.eq_iff,← MonoidHom.mem_ker,QuotientGroup.ker_mk']
  have hg : Nat.card G = 32 := by
    rw [← E.index_mul_card,index_eq_card,Nat.card_congr e.toEquiv,Q8.card,hr]
  let θ := MulAut.conjNormal (H := E)
  have hh (x y : G) (hc : θ x = 1) (h : π x ^ 2 ≠ 1 ∧ π x ^ 4 = 1 ∧
      π y ^ 2 = π x ^ 2 ∧ π y * π x * (π y)⁻¹ * π x = 1) : ∃ x y, QLift E x y := by
    refine ⟨x,y,he,hr,hclean,hg,?_,?_,?_,?_,?_⟩
    · intro a ha
      have h : x * a * x⁻¹ = a :=
        congrArg Subtype.val (DFunLike.congr_fun hc (⟨a,ha⟩ : E))
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    · rw [← hk, MonoidHom.mem_ker,map_pow]
      exact h.1
    · rw [← hk, MonoidHom.mem_ker,map_pow]
      exact h.2.1
    · rw [← hk, MonoidHom.mem_ker,map_div,map_pow,map_pow,div_eq_one]
      exact h.2.2.1
    rw [← hk, MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv]
    exact h.2.2.2
  obtain ⟨p,hp'⟩ := hπ Q8.i
  obtain ⟨q,hq'⟩ := hπ Q8.j
  by_cases hp1 : θ p = 1
  · apply hh p q hp1
    rw [hp',hq']
    decide +kernel
  by_cases hq1 : θ q = 1
  · apply hh q p hq1
    rw [hp',hq']
    decide +kernel
  have ha : Nat.card (MulAut E) = 6 := elemAutPlane Nat.prime_two
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (show Nat.card E = 2 ^ 2 from hr)) he hr
  have h1 := Subgroup.card_range_dvd θ
  have h2 := θ.range.card_subgroup_dvd_card
  rw [hg] at h1
  rw [ha] at h2
  have hd : Nat.card θ.range ∣ 2 := Nat.dvd_gcd h1 h2
  have hn : θ.rangeRestrict p ≠ 1 := fun h => hp1 (congrArg Subtype.val h)
  have hn' : θ.rangeRestrict q ≠ 1 := fun h => hq1 (congrArg Subtype.val h)
  have : Nontrivial θ.range := ⟨θ.rangeRestrict p,1,hn⟩
  have hc : Nat.card θ.range = 2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left
    (Finite.one_lt_card_iff_nontrivial.mpr this).ne'
  obtain ⟨a,_,hu⟩ := (Nat.card_eq_two_iff' (1 : θ.range)).mp hc
  have heq : θ q = θ p := congrArg Subtype.val ((hu _ hn').trans (hu _ hn).symm)
  have ht : θ (p*q) = 1 := by
    rw [map_mul,heq,←sq]
    exact (action hp he hr).torsion p
  apply hh (p*q) q ht
  rw [map_mul,hp',hq']
  decide +kernel

namespace QLift

theorem sq_one (T : QLift E x y) {a : G} (ha : a ∈ E) : a ^ 2 = 1 :=
  congrArg Subtype.val (T.exp ⟨a,ha⟩)

theorem pow_ne (T : QLift E x y) : x ^ 4 ≠ 1 := by
  intro h
  exact T.sq_ne (T.clean _ (by rw [← pow_mul]; exact h))

theorem order (T : QLift E x y) : orderOf x = 8 := by
  have h : x ^ (2 ^ (2+1) : ℕ) = 1 := by
    change x ^ (4*2 : ℕ) = 1
    rw [pow_mul,T.sq_one T.pow_mem]
  exact orderOf_eq_prime_pow T.pow_ne h

theorem equal_fourth (T : QLift E x y) : y ^ 4 = x ^ 4 := by
  have h : y ^ 2 = (y ^ 2 / x ^ 2) * x ^ 2 := (div_mul_cancel _ _).symm
  rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,h,((T.comm _ T.shift).pow_right _).mul_pow,
    T.sq_one T.shift,one_mul,pow_mul]

theorem flip_square (T : QLift E x y) : MulAut.conj y (x ^ 2) = (x ^ 2)⁻¹ := by
  let d := y * x * y⁻¹ * x
  have h : MulAut.conj y x = d * x⁻¹ := (mul_inv_cancel_right _ _).symm
  rw [map_pow,h,(T.comm _ T.flip).inv_right.mul_pow,T.sq_one T.flip,one_mul,inv_pow]

theorem shift_not_fixed (T : QLift E x y) : ¬ Commute (y ^ 2 / x ^ 2) y := by
  intro h
  have hc : Commute (x ^ 2) y := by
    have ha := (h.inv_left.mul_left ((Commute.refl y).pow_left 2))
    rwa [inv_div,div_mul_cancel] at ha
  have h1 := T.flip_square
  rw [MulAut.conj_apply, hc.symm.eq,mul_inv_cancel_right] at h1
  apply T.pow_ne
  rw [show (4 : ℕ) = 2*2 from rfl, pow_mul,sq]
  exact eq_inv_iff_mul_eq_one.mp h1

end QLift
end Gauss.Two
end

section
namespace Gauss.Two.QLift
open Subgroup
open scoped Classical
variable {G : Type*} [Group G] {E : Subgroup G} {x y : G}

theorem flip_fixed (T : QLift E x y) : y * x * y⁻¹ * x ∈ fixE E y := by
  have hc : Commute (y ^ 2) x := by
    have h := (T.comm _ T.shift).mul_left ((Commute.refl x).pow_left 2)
    rwa [div_mul_cancel] at h
  have hd : Commute (y * x * y⁻¹) x := by
    have h := (T.comm _ T.flip).mul_left (Commute.refl x).inv_left
    rwa [mul_inv_cancel_right] at h
  have ha : MulAut.conj y (y * x * y⁻¹) = x := by
    calc
      _ = y ^ 2 * x * (y ^ 2)⁻¹ := by rw [MulAut.conj_apply,sq]; group
      _ = x := by rw [hc.eq,mul_inv_cancel_right]
  have h : MulAut.conj y (y * x * y⁻¹ * x) = y * x * y⁻¹ * x := by
    rw [map_mul,ha,MulAut.conj_apply,hd.eq]
  refine ⟨T.flip,mem_centralizer_iff.mpr ?_⟩
  rintro _ (rfl : _ = _)
  exact mul_inv_eq_iff_eq_mul.mp h

variable [Fintype G]

theorem fixed (T : QLift E x y) : zpowers (x ^ 4) = fixE E y := by
  have hc : x ^ 4 ∈ fixE E y := by
    refine ⟨T.pow_mem,mem_centralizer_iff.mpr ?_⟩
    rintro _ (rfl : _ = _)
    rw [← T.equal_fourth]
    exact (Commute.refl _).pow_right _
  have hl : fixE E y ≤ E := inf_le_left
  have hd := card_dvd_of_le hl
  have hn : Nat.card (fixE E y) < 4 := by
    by_contra! h
    have hEq := eq_of_le_of_card_ge hl (T.four.le.trans h)
    exact T.shift_not_fixed (fixE_comm (by rw [hEq]; exact T.shift))
  rw [T.four] at hd
  apply eq_of_le_of_card_ge (zpowers_le.mpr hc)
  rw [Nat.card_zpowers,orderOf_eq_prime (T.sq_one T.pow_mem) T.pow_ne]
  revert hd
  interval_cases Nat.card (fixE E y) <;> decide

theorem normalizes (T : QLift E x y) : y ∈ normalizer (zpowers x : Set G) := by
  have hd := T.flip_fixed
  rw [← T.fixed] at hd
  have hl : zpowers (x ^ 4) ≤ zpowers x := zpowers_le.mpr ((zpowers x).pow_mem (mem_zpowers x) 4)
  have hy := (zpowers x).mul_mem (hl hd) ((zpowers x).inv_mem (mem_zpowers x))
  rw [mul_inv_cancel_right] at hy
  rw [mem_normalizer_iff_map_conj_eq]
  apply eq_of_le_of_card_ge
  · rw [MonoidHom.map_zpowers]
    exact zpowers_le.mpr hy
  rw [card_map_of_injective (MulAut.conj y).injective]

theorem involution (T : QLift E x y) {a : G} (ha : a ∈ zpowers x) (hs : a ^ 2 = 1) :
    a = 1 ∨ a = x ^ 4 := by
  obtain ⟨k,hk,h⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp ha)
  rw [Finset.mem_range,T.order] at hk
  rw [← h,← pow_mul,← orderOf_dvd_iff_pow_eq_one,T.order] at hs
  have : k = 0 ∨ k = 4 := by omega
  rw [← h]
  rcases this with rfl|rfl
  · exact .inl (pow_zero _)
  exact .inr rfl

theorem square_outside (T : QLift E x y) : y ^ 2 ∉ zpowers x := by
  intro h
  have hm := (zpowers x).div_mem h ((zpowers x).pow_mem (mem_zpowers _) 2)
  apply T.shift_not_fixed
  rcases T.involution hm (T.sq_one T.shift) with h|h
  · rw [h]; exact Commute.one_left _
  rw [h,← T.equal_fourth]
  exact (Commute.refl _).pow_left _

theorem gen (T : QLift E x y) : zpowers x ⊔ zpowers y = ⊤ := by
  let A := zpowers x
  let Y : normalizer (A : Set G) := ⟨y,T.normalizes⟩
  have hn : ¬ (nproj A Y) ^ (2 ^ 1 : ℕ) = 1 := by
    rw [← map_pow,← MonoidHom.mem_ker,ker_nproj]
    exact T.square_outside
  have hs : (nproj A Y) ^ (2 ^ (1+1) : ℕ) = 1 := by
    rw [← map_pow,← MonoidHom.mem_ker,ker_nproj]
    change y ^ 4 ∈ zpowers x
    rw [T.equal_fourth]
    exact (zpowers x).pow_mem (mem_zpowers x) _
  have h := card_extension A (nproj A Y)
  rw [extension_nproj,orderOf_eq_prime_pow hn hs,show Nat.card A = 8 from
    (Nat.card_zpowers _).trans T.order] at h
  apply eq_top_of_card_eq
  exact h.trans T.size.symm

theorem normal (T : QLift E x y) : (zpowers x).Normal := by
  apply normalizer_eq_top_iff.mp
  apply top_unique
  rw [← T.gen]
  exact sup_le (zpowers x).le_normalizer (zpowers_le.mpr T.normalizes)

omit [Fintype G] in
theorem idx (T : QLift E x y) : (zpowers x).index = 4 := by
  have h := (zpowers x).index_mul_card
  rw [Nat.card_zpowers,T.order,T.size] at h
  omega

end Gauss.Two.QLift
end

section
namespace Gauss.Two
open Subgroup
open scoped Classical IsMulCommutative

variable {G : Type*} [Group G] {E : Subgroup G} {x y : G}

namespace QLift

theorem twist_fourth (T : QLift E x y) (b : zpowers x) : ((b : G) * y) ^ 4 = y ^ 4 := by
  let d := b.val * MulAut.conj y b.val
  have hd : d ∈ E := by
    have hc : Commute (MulAut.conj y x) x := by
      have h := (T.comm _ T.flip).mul_left (Commute.refl x).inv_left
      rwa [mul_inv_cancel_right] at h
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp b.property
    unfold d
    rw [← hk,map_zpow,← hc.symm.mul_zpow,hc.symm.eq]
    exact E.zpow_mem T.flip k
  have hc : Commute d (y ^ 2) := by
    have hab := IsPGroup.isMulCommutative_of_card_eq_prime_sq
      (show Nat.card E = 2 ^ 2 from T.four)
    have h : Commute d (y ^ 2 / x ^ 2) := congrArg Subtype.val
      (isMulCommutative_iff.mp hab (⟨d,hd⟩ : E) ⟨_,T.shift⟩)
    have ht := h.mul_right ((T.comm _ hd).pow_right 2)
    rwa [div_mul_cancel] at ht
  have h : ((b : G) * y) ^ 2 = d * y ^ 2 := by
    unfold d
    rw [MulAut.conj_apply,sq,sq]
    group
  rw [show (4 : ℕ) = 2*2 from rfl,pow_mul,h,hc.mul_pow,T.sq_one hd,one_mul,pow_mul]

variable [Fintype G]

theorem extend (T : QLift E x y) (u : MulAut (zpowers x)) (b : zpowers x) :
    ∃ e : MulAut G, e y = (b : G) * y ∧ ∀ a : zpowers x, e a = (u a : G) := by
  have hn := T.normal
  have hg : zpowers x ⊔ zpowers ((b : G) * y) = ⊤ :=
    Elem.gen_iff.mpr (by rw [Trans.same_coset]; exact Elem.gen_iff.mp T.gen)
  apply extend_cyclic_equiv u y ((b : G) * y) T.gen hg rfl
  · rw [T.idx]
    intro a ha
    rw [T.twist_fourth, T.equal_fourth]
    rw [T.equal_fourth] at ha
    have hs : a ^ 2 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow,ha,T.sq_one T.pow_mem,Subgroup.coe_one]
    have hv : (u a : G) ^ 2 = 1 := by
      rw [← Subgroup.coe_pow,← map_pow,hs,map_one,Subgroup.coe_one]
    apply (T.involution (u a).property hv).resolve_left
    intro he
    have h : u a = 1 := Subtype.ext he
    rw [← map_one u] at h
    exact T.pow_ne (ha.symm.trans (congrArg Subtype.val (u.injective h)))
  intro a c hc
  have h : c = MulAut.conjNormal y a := Subtype.ext hc
  have hb : (MulAut.conjNormal (b : G) : MulAut (zpowers x)) = 1 := by
    apply MulEquiv.ext
    intro t
    have hbt : (b : G) * t = (t : G) * b := congrArg Subtype.val (mul_comm b t)
    apply Subtype.ext
    rw [MulAut.conjNormal_apply,hbt,mul_inv_cancel_right]
    rfl
  rw [← MulAut.conjNormal_apply,map_mul,hb,one_mul,h,Z.auto_comm]

theorem automorphisms (T : QLift E x y) : 32 ≤ Nat.card (MulAut G) := by
  have h (z : MulAut (zpowers x) × zpowers x) := T.extend z.1 z.2
  choose w hw hu using h
  have hi : Function.Injective w := by
    intro i j h
    apply Prod.ext
    · apply MulEquiv.ext
      intro a
      apply Subtype.ext
      rw [← hu, ← hu, h]
    have he := hw i
    rw [h,hw] at he
    exact Subtype.ext (mul_right_cancel he.symm)
  have ht := Nat.card_le_card_of_injective w hi
  rw [Nat.card_prod,IsCyclic.card_mulAut,Nat.card_zpowers,T.order] at ht
  exact le_trans (by decide +kernel) ht

end QLift

/-- The full preimage of a quaternion group of order eight has many automorphisms. -/
theorem thirtytwo [Fintype G] [E.Normal] (hp : IsPGroup 2 G)
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (hclean : ∀ g : G, g ^ 2 = 1 → g ∈ E)
    (hq : Nonempty ((G ⧸ E) ≃* QuaternionGroup 2)) :
    20 ≤ Nat.card (MulAut G) := by
  obtain ⟨x,y,T⟩ := QLift.choose hp he hr hclean hq
  exact le_trans (by decide) T.automorphisms

end Gauss.Two
end

section
namespace Gauss
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

/-- The complete range below the cutoff for noncyclic finite 2-groups. -/
theorem two_value (hp : IsPGroup 2 G) (h : f G < 7/2) (hn : ¬IsCyclic G) :
    ∃ k : ℕ, 1 ≤ k ∧ f G = 3 - 1 / 2 ^ k := by
  obtain ⟨E,hN,he,hr⟩ := MC.planar hp hn h
  by_cases hc : IsCyclic (G ⧸ E)
  · exact Two.cyclic_value hp h he hr
  exfalso
  apply MC.no_outer hp h he hr hc
  · intro D hD hd hd4
    exact Two.no_second hp h he hr D hd hd4
  rintro H ⟨e⟩
  obtain ⟨v⟩ := MC.pre_equiv H
  let u := subgroupOfEquivOfLe (MC.sub_pre H)
  apply Two.thirtytwo (E := E.subgroupOf (MC.pre E H)) (hp.to_subgroup _)
  · intro a
    apply u.injective
    rw [map_pow,he,map_one]
  · exact (Nat.card_congr u.toEquiv).trans hr
  · exact fun g hg => Two.unique hp h he hr g (congrArg Subtype.val hg)
  exact ⟨v.trans e⟩

end Gauss
end

section
namespace Gauss
open Subgroup MulAction OMA.S_gauss_group_values_below_seven_halves
open scoped Classical Pointwise
variable {G : Type*} [Group G] [Fintype G]

theorem images (h : f G < 7/2) (hne : f G ≠ 3) (U : Subgroup G)
    (hp : IsPGroup 2 U) : IsPGroup 2 U.normalizerMonoidHom.range := by
  let D := U.normalizerMonoidHom.range
  refine IsPGroup.iff_card.mpr ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro q hq hd
  by_contra hodd
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨s,hs⟩ := exists_prime_orderOf_dvd_card' (G := D) q hd
  obtain ⟨L,he,h3⟩ := oddActionQ8 h hp hq hodd s.property ((Subgroup.orderOf_coe s).trans hs)
  exact hne (q8_exceptional he h h3)

omit [Fintype G] in
theorem exp_map {P : Subgroup G} {B : Subgroup P} (he : ∀ a : B, a^2=1) :
    ∀ a : B.map P.subtype, a^2=1 := by
  rintro ⟨_,b,hb,rfl⟩
  exact Subtype.ext (congrArg (fun a : B => (a.val : G)) (he ⟨b,hb⟩))

theorem loud_unique (h : f G < 7/2) (hq : ¬QuietOdd G)
    (P : Sylow 2 G) (hn : ¬IsCyclic P)
    (hf : ∀ A B : Subgroup P,
      B.map P.toSubgroup.subtype ∈ orbit (ConjAct G) (A.map P.toSubgroup.subtype) →
      B ∈ orbit (ConjAct P) A) :
    ∃ E : Subgroup P, E.Normal ∧ (∀ a : E, a^2=1) ∧ Nat.card E=4 ∧
      ∀ F : Subgroup P, (∀ a : F, a^2=1) → Nat.card F=4 → F=E := by
  have hc : OneOrbit P := by
    intro A B he hr he' hr'
    apply hf
    exact klein_conj h hq (exp_map he) ((card_map_of_injective P.toSubgroup.subtype_injective).trans hr)
      (exp_map he') ((card_map_of_injective P.toSubgroup.subtype_injective).trans hr')
  have hx : ∀ H : Subgroup P, Nonempty (H ≃* QuaternionGroup 2) → False := by
    rintro H ⟨e⟩
    let t := H.equivMapOfInjective P.toSubgroup.subtype P.toSubgroup.subtype_injective
    exact not_quaternion h hq (H := H.map P.toSubgroup.subtype) ⟨t.symm.trans e⟩
  obtain ⟨E,hN,he,hr⟩ := loud_normal P.isPGroup' hn hc hx
  refine ⟨E,hN,he,hr,?_⟩
  intro F hF hrF
  exact eq_of_le_of_card_ge (orbit_inside (le_refl E) (hc E F he hr hF hrF)) (by rw [hr,hrF])

end Gauss
end

section
namespace Gauss

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] [Fintype G]

theorem clean_of_sylow (P : Sylow 2 G) (hP : Clean P) : Clean G := by
  intro E he hr x hn hx
  by_contra hnot
  have h8 : Nat.card (E ⊔ zpowers x : Subgroup G) = 2 ^ 3 := by
    rw [Two.card_double hn hnot (by rw [hx];exact E.one_mem),hr]
    rfl
  obtain ⟨S,hS⟩ := (IsPGroup.of_card h8).exists_le_sylow
  obtain ⟨g,hg⟩ := exists_smul_eq G S P
  let e := MulAut.conj g
  have hmap : ∀ a ∈ (S : Subgroup G), e a ∈ (P : Subgroup G) := by
    intro a ha
    rw [← hg,Sylow.smul_def,Sylow.pointwise_smul_def]
    exact (smul_mem_pointwise_smul_iff (a := e)).mpr ha
  let F := E.map e.toMonoidHom
  have hf : F ≤ (P : Subgroup G) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hmap _ (hS (mem_sup_left hy))
  let D := F.subgroupOf (P : Subgroup G)
  have hd : Nat.card D = 4 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hf).toEquiv, card_map_of_injective e.injective, hr]
  have hex (a : D) : a ^ 2 = 1 := by
    obtain ⟨y,hy,hy'⟩ := (show ((a.val : P) : G) ∈ F from a.property)
    apply Subtype.ext
    apply Subtype.ext
    change ((a.val : P) : G) ^ 2 = 1
    rw [← hy', ← map_pow, show y^2=1 from congrArg Subtype.val (he ⟨y,hy⟩), map_one]
  let z : P := ⟨e x, hmap _ (hS (mem_sup_right (mem_zpowers _)))⟩
  have hz : z ∈ normalizer (D : Set P) := by
    apply mem_normalizer_iff.mpr
    intro a
    change (a : G) ∈ F ↔ e x * (a : G) * (e x)⁻¹ ∈ F
    obtain ⟨t,ht⟩ := e.surjective a.val
    rw [← ht,← map_inv,← map_mul,← map_mul]
    exact (mem_map_iff_mem (f := e.toMonoidHom) e.injective).trans
      ((mem_normalizer_iff.mp hn t).trans (mem_map_iff_mem e.injective).symm)
  have hm := hP D hex hd z hz (Subtype.ext (show (e x)^2 = 1 by rw [← map_pow,hx,map_one]))
  exact hnot ((mem_map_iff_mem (f := e.toMonoidHom) e.injective).mp hm)

theorem clean_of_unique (hp : IsPGroup 2 G) {E : Subgroup G} [E.Normal]
    (he : ∀ a : E, a ^ 2 = 1) (hr : Nat.card E = 4)
    (hu : ∀ F : Subgroup G, (∀ a : F, a ^ 2 = 1) → Nat.card F = 4 → F = E) : Clean G := by
  intro F hf hs x _ hx
  rw [hu F hf hs]
  by_contra hn
  have hne : E ≠ ⊥ := fun h => by rw [h, card_bot] at hr; contradiction
  obtain ⟨a,ha,hc,ho⟩ := MC.centralTwo hp hne
  obtain ⟨D,_,hd,hr',he'⟩ := Two.other_four ha
    (fun h => by rw [h,orderOf_one] at ho; contradiction)
    (congrArg Subtype.val (he ⟨a,ha⟩)) hn hx (mem_center_iff.mp hc x).symm
  exact hd (hu D he' hr')

end Gauss
end

section
namespace Gauss.Fusion
open Subgroup MulAction
open scoped Classical Pointwise

variable {G : Type*} [Group G] [Fintype G] {A B : Subgroup G} {P : Sylow 2 G}

theorem inside (hp : IsPGroup 2 A) (P : Sylow 2 G) :
    ∃ g : G, ∀ x ∈ A, MulAut.conj g x ∈ P := by
  obtain ⟨Q,hq⟩ := hp.exists_le_sylow
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G Q P
  exact ⟨g,fun x hx => ⟨x,hq hx,rfl⟩⟩

theorem realize (h : IsPGroup 2 A.normalizerMonoidHom.range)
    (T : Sylow 2 (normalizer (A : Set G))) (n : normalizer (A : Set G)) :
    ∃ t ∈ T, ∀ a ∈ A, MulAut.conj n.val a = MulAut.conj t.val a := by
  let θ := A.normalizerMonoidHom
  let R := T.mapSurjective θ.rangeRestrict_surjective
  have ht : (⊤ : Subgroup θ.range) = R.toSubgroup :=
    R.is_maximal' (h.to_subgroup ⊤) le_top
  have hu : θ.rangeRestrict n ∈ T.toSubgroup.map θ.rangeRestrict :=
    show θ.rangeRestrict n ∈ R.toSubgroup from ht ▸ mem_top _
  obtain ⟨t,ht,he⟩ := hu
  have hh : θ n = θ t := congrArg Subtype.val he.symm
  refine ⟨t,ht,fun a ha => ?_⟩
  let z : A := ⟨a,ha⟩
  exact congrArg (fun b : A => b.val) (DFunLike.congr_fun hh z)

theorem base (h : IsPGroup 2 P.toSubgroup.normalizerMonoidHom.range)
    {g : G} (hg : P.toSubgroup.map (MulAut.conj g).toMonoidHom ≤ P.toSubgroup) :
    ∃ p ∈ P, ∀ a ∈ P, MulAut.conj g a = MulAut.conj p a := by
  have hn : g ∈ normalizer (P : Set G) := by
    rw [← Sylow.coe_coe,mem_normalizer_iff_map_conj_eq]
    exact eq_of_le_of_card_ge hg (by rw [card_map_of_injective (MulAut.conj g).injective])
  obtain ⟨t,ht,he⟩ := realize h (P.subtype P.toSubgroup.le_normalizer) ⟨g,hn⟩
  exact ⟨t.val,ht,he⟩

theorem larger (ha : A < P.toSubgroup) :
    Nat.card A < Nat.card (P.toSubgroup ⊓ normalizer (A : Set G) : Subgroup G) := by
  have : Group.IsNilpotent P.toSubgroup := P.isPGroup'.isNilpotent
  have ht : A.subgroupOf P.toSubgroup < ⊤ :=
    lt_top_iff_ne_top.mpr fun he => ha.not_ge (subgroupOf_eq_top.mp he)
  have hh := Group.normalizerCondition_of_isNilpotent _ ht
  rw [← subgroupOf_normalizer_eq ha.le] at hh
  have he : ¬ P.toSubgroup ⊓ normalizer (A : Set G) ≤ A := by
    intro h
    apply hh.not_ge
    exact fun x hx => h ⟨x.property, hx⟩
  apply lt_of_not_ge
  intro hc
  exact he (eq_of_le_of_card_ge (le_inf ha.le A.le_normalizer) hc).ge

omit [Fintype G] in
theorem undo {g : G} (hg : A.map (MulAut.conj g).toMonoidHom = B) :
    B.map (MulAut.conj g⁻¹).toMonoidHom = A := by
  rw [← hg, Subgroup.map_map]
  change A.map (MulAut.conj g⁻¹ * MulAut.conj g).toMonoidHom = _
  rw [← map_mul,inv_mul_cancel,map_one]
  exact A.map_id

theorem transfer {g : G} (hg : B.map (MulAut.conj g).toMonoidHom = A)
    (T : Sylow 2 (normalizer (A : Set G))) (P : Sylow 2 G) :
    ∃ n : normalizer (A : Set G), ∀ x ∈ P.toSubgroup ⊓ normalizer (B : Set G),
      MulAut.conj n.val (MulAut.conj g x) ∈ T.toSubgroup.map (normalizer (A : Set G)).subtype := by
  let N := normalizer (A : Set G)
  let L := P.toSubgroup ⊓ normalizer (B : Set G)
  let K := L.map (MulAut.conj g).toMonoidHom
  have hK : K ≤ N := by
    have h' := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom)
      (show L ≤ normalizer (B : Set G) from inf_le_right)
    rwa [map_equiv_normalizer_eq,hg] at h'
  have hp : IsPGroup 2 K := P.isPGroup'.to_inf_left.map _
  obtain ⟨n,hn⟩ := inside (hp.comap_subtype (K := N)) T
  refine ⟨n,fun x hx => ?_⟩
  have hu : MulAut.conj g x ∈ K := ⟨x,hx,rfl⟩
  exact ⟨_,hn ⟨_,hK hu⟩ hu,rfl⟩

end Gauss.Fusion
end

section
namespace Gauss
open Subgroup MulAction
open scoped Pointwise Classical

variable {G : Type*} [Group G] [Fintype G] {P : Sylow 2 G} {A B : Subgroup G}

namespace Fusion

def Realized (P : Sylow 2 G) (A : Subgroup G) (g : G) : Prop :=
  ∃ p ∈ P, ∀ a ∈ A, MulAut.conj g a = MulAut.conj p a

omit [Fintype G] in
theorem comp (a b x : G) : MulAut.conj (a*b) x = MulAut.conj a (MulAut.conj b x) := by
  rw [map_mul,MulAut.mul_apply]

/-- Send a conjugate to a common representative whose normalizer in P contains
a whole Sylow subgroup of its ambient normalizer. -/
theorem toCommon (h : IsPGroup 2 A.normalizerMonoidHom.range)
    (T : Sylow 2 (normalizer (A : Set G))) (c : G)
    (hc : ∀ x ∈ T.toSubgroup.map (normalizer (A : Set G)).subtype, MulAut.conj c x ∈ P)
    (hb : B ≤ P.toSubgroup) {g : G} (hg : B.map (MulAut.conj g).toMonoidHom = A)
    (ih : ∀ u : G, (P.toSubgroup ⊓ normalizer (B : Set G) : Subgroup G).map
        (MulAut.conj u).toMonoidHom ≤ P.toSubgroup →
      Realized P (P.toSubgroup ⊓ normalizer (B : Set G)) u) :
    Realized P B (c*g) := by
  obtain ⟨n,hn⟩ := transfer hg T P
  obtain ⟨t,ht,he⟩ := realize h T n
  have htc : MulAut.conj c t.val ∈ P := hc _ ⟨t,ht,rfl⟩
  obtain ⟨p,hp,hm⟩ := ih (c*n.val*g) (by
    rintro _ ⟨x,hx,rfl⟩
    change MulAut.conj (c * n.val * g) x ∈ P
    rw [comp,comp]
    exact hc _ (hn x hx))
  refine ⟨(MulAut.conj c t.val)⁻¹ * p,mul_mem (inv_mem htc) hp,?_⟩
  intro b hb'
  have hgb : MulAut.conj g b ∈ A := hg ▸ (show MulAut.conj g b ∈
    B.map (MulAut.conj g).toMonoidHom from ⟨b,hb',rfl⟩)
  have hh := hm b ⟨hb hb', B.le_normalizer hb'⟩
  rw [comp,comp,he _ hgb] at hh
  rw [comp _ p,← hh,← comp t.val g,← comp c (t.val*g),← comp]
  rw [show (MulAut.conj c t.val)⁻¹ * (c * (t.val*g)) = c*g by rw [MulAut.conj_apply]; group]

/-- Downward induction on subgroup order, expressed by a largest bad domain. -/
theorem all (h : ∀ U : Subgroup G, IsPGroup 2 U → IsPGroup 2 U.normalizerMonoidHom.range)
    (P : Sylow 2 G) (A : Subgroup G) (ha : A ≤ P.toSubgroup) (g : G)
    (hg : A.map (MulAut.conj g).toMonoidHom ≤ P.toSubgroup) :
    Realized P A g := by
  by_contra hbad
  let Bad := Finset.univ.filter (fun L : Subgroup G => L ≤ P.toSubgroup ∧
    ∃ u : G, L.map (MulAut.conj u).toMonoidHom ≤ P.toSubgroup ∧ ¬Realized P L u)
  have hne : Bad.Nonempty := ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,g,hg,hbad⟩⟩
  obtain ⟨U,hU,hmax⟩ := Bad.exists_max_image (fun L => Nat.card L) hne
  obtain ⟨hu,x,hx,hn⟩ := (Finset.mem_filter.mp hU).2
  have hi (B : Subgroup G) (hb : B ≤ P.toSubgroup) (hl : Nat.card U < Nat.card B)
      (u : G) (hv : B.map (MulAut.conj u).toMonoidHom ≤ P.toSubgroup) :
      Realized P B u := by
    by_contra hf
    exact hl.not_ge (hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,u,hv,hf⟩))
  have hu' : U < P.toSubgroup := by
    apply lt_of_le_of_ne hu
    intro he
    subst U
    exact hn (base (h _ P.isPGroup') hx)
  let V := U.map (MulAut.conj x).toMonoidHom
  have hv : V < P.toSubgroup := by
    apply lt_of_le_of_ne hx
    intro he
    apply hu'.ne
    apply eq_of_le_of_card_ge hu
    rw [← he, card_map_of_injective (MulAut.conj x).injective]
  have hact := h U (P.isPGroup'.to_le hu)
  let T : Sylow 2 (normalizer (U : Set G)) := Classical.choice inferInstance
  obtain ⟨c,hc⟩ := inside (T.isPGroup'.map (normalizer (U : Set G)).subtype) P
  obtain ⟨p,hp,he⟩ := toCommon hact T c hc hu (g := 1)
    (by rw [map_one]; exact U.map_id) (hi _ inf_le_left (larger hu'))
  obtain ⟨q,hq,hf⟩ := toCommon hact T c hc hv.le (g := x⁻¹) (undo rfl)
    (hi _ inf_le_left (by
      have hh := larger hv
      exact (show Nat.card U = Nat.card V by
        rw [show V = _ from rfl,card_map_of_injective (MulAut.conj x).injective]).trans_lt hh))
  apply hn
  refine ⟨q⁻¹*p,mul_mem (inv_mem hq) hp,?_⟩
  intro u hmem
  have hh := hf (MulAut.conj x u) ⟨u,hmem,rfl⟩
  rw [← comp,inv_mul_cancel_right] at hh
  rw [comp,← he u hmem,mul_one,hh,← comp,inv_mul_cancel,map_one,MulAut.one_apply]

end Fusion

/-- Under the 2-group normalizer-action condition, distinct conjugacy
classes of subgroups of a Sylow 2-subgroup stay distinct in G. -/
theorem fusion_orbit (h : ∀ U : Subgroup G, IsPGroup 2 U → IsPGroup 2 U.normalizerMonoidHom.range)
    (P : Sylow 2 G) (A B : Subgroup P)
    (hab : B.map P.toSubgroup.subtype ∈ orbit (ConjAct G) (A.map P.toSubgroup.subtype)) :
    B ∈ orbit (ConjAct P) A := by
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp hab
  obtain ⟨x,rfl⟩ := ConjAct.toConjAct.surjective g
  change (A.map P.toSubgroup.subtype).map (MulAut.conj x).toMonoidHom =
    B.map P.toSubgroup.subtype at hg
  obtain ⟨p,hp,he⟩ := Fusion.all h P _ (map_subtype_le A) x (hg.le.trans (map_subtype_le B))
  let z : P := ⟨p,hp⟩
  refine mem_orbit_iff.mpr ⟨ConjAct.toConjAct z,?_⟩
  apply Subgroup.map_injective P.toSubgroup.subtype_injective
  change (A.map (MulAut.conj z).toMonoidHom).map P.toSubgroup.subtype = _
  rw [← hg,Subgroup.map_map,Subgroup.map_map]
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,he a.val ⟨a,ha,rfl⟩⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨a,ha,(he a.val ⟨a,ha,rfl⟩).symm⟩

end Gauss
end

section
namespace Gauss
open Subgroup OMA.S_gauss_group_values_below_seven_halves
open scoped Classical Pointwise

theorem allValues :
    I ∩ Set.Ico 1 (7 / 2) = {1, 2, 3} ∪ {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = 3 - 1 / 2 ^ k} ∧
      IsLeast (derivedSet I) 3 := by
  apply spectrum_of_two
  intro G _ _ h P hn
  by_cases he : f G = 3
  · exact .inl he
  have ha := images h he
  by_cases hq : QuietOdd G
  · right
    have hg := quiet_value hq h ha P
    rw [hg] at h ⊢
    exact two_value P.isPGroup' h hn
  obtain ⟨E,hN,he',hr,hu⟩ := loud_unique h hq P hn (fusion_orbit ha P)
  have hc := clean_of_sylow P (clean_of_unique P.isPGroup' he' hr hu)
  exact False.elim (not_clean h hq (exp_map he')
    ((card_map_of_injective P.toSubgroup.subtype_injective).trans hr) hc)

end Gauss
end

theorem OMA.solution : type_of% @OMA.S_gauss_group_values_below_seven_halves.main :=
  Gauss.allValues
