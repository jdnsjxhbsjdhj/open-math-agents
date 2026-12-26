import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.P_complements_conj
open Subgroup
open scoped Pointwise

/-- The conjugate `n K n⁻¹`. -/
abbrev conjBy {G : Type} [Group G] (n : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj n).toMonoidHom

section basics
variable {G : Type} [Group G]

theorem conjBy_mul (m n : G) (K : Subgroup G) : conjBy m (conjBy n K) = conjBy (m * n) K := by
  unfold conjBy
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

theorem conjBy_one (K : Subgroup G) : conjBy 1 K = K := by
  ext x
  simp [conjBy, Subgroup.mem_map]

theorem conjBy_le {n : G} {K J : Subgroup G} (hn : n ∈ J) (hK : K ≤ J) : conjBy n K ≤ J := by
  rintro _ ⟨x, hx, rfl⟩
  exact J.mul_mem (J.mul_mem hn (hK hx)) (J.inv_mem hn)

theorem conjBy_self {n : G} {K : Subgroup G} (hn : n ∈ K) : conjBy n K = K := by
  refine le_antisymm (conjBy_le hn le_rfl) fun x hx => ?_
  exact ⟨n⁻¹ * x * n, K.mul_mem (K.mul_mem (K.inv_mem hn) hx) hn, by simp [mul_assoc]⟩

theorem conjBy_normal (n : G) (N : Subgroup G) (hN : N.Normal) : conjBy n N = N := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hN.conj_mem x hx n
  · exact ⟨n⁻¹ * x * n, by simpa using hN.conj_mem x hx n⁻¹, by simp [mul_assoc]⟩

theorem conjBy_inj (n : G) : Function.Injective (MulAut.conj n).toMonoidHom :=
  (MulAut.conj n).injective

theorem card_conjBy (n : G) (K : Subgroup G) : Nat.card (conjBy n K) = Nat.card K :=
  Subgroup.card_map_of_injective (conjBy_inj n)

theorem conjBy_top (n : G) : conjBy n (⊤ : Subgroup G) = ⊤ :=
  conjBy_normal n ⊤ inferInstance

theorem sup_conjBy {N K : Subgroup G} (hN : N.Normal) (n : G) (h : N ⊔ K = ⊤) :
    N ⊔ conjBy n K = ⊤ := by
  have h1 : conjBy n (N ⊔ K) = conjBy n N ⊔ conjBy n K := Subgroup.map_sup _ _ _
  rw [h, conjBy_top, conjBy_normal n N hN] at h1
  exact h1.symm

theorem solvable_map {G' : Type} [Group G'] (f : G →* G') (K : Subgroup G)
    (h : Group.IsSolvable K) : Group.IsSolvable (K.map f) := by
  have := h
  exact Group.isSolvable_of_surjective (f.subgroupMap_surjective K)

theorem solvable_le {A B : Subgroup G} (hAB : A ≤ B) (h : Group.IsSolvable B) :
    Group.IsSolvable A := by
  have := h
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hAB)

theorem solvable_subgroupOf (A J : Subgroup G) (h : Group.IsSolvable A) :
    Group.IsSolvable (A.subgroupOf J) := by
  have h1 : Group.IsSolvable ((A.subgroupOf J).map J.subtype) :=
    solvable_le (by rw [Subgroup.subgroupOf_map_subtype]; exact inf_le_left) h
  have := h1
  exact Group.isSolvable_of_isSolvable_injective
    (f := ((A.subgroupOf J).equivMapOfInjective J.subtype J.subtype_injective).toMonoidHom)
    ((A.subgroupOf J).equivMapOfInjective J.subtype J.subtype_injective).injective

theorem card_subgroupOf_dvd (A J : Subgroup G) : Nat.card (A.subgroupOf J) ∣ Nat.card A := by
  rw [← Subgroup.card_map_of_injective (K := A.subgroupOf J) J.subtype_injective,
    Subgroup.subgroupOf_map_subtype]
  exact Subgroup.card_dvd_of_le inf_le_left

/-- Dedekind's rule with the normal part inside `Z`. -/
theorem dedekind_left {A X Z : Subgroup G} (hA : A.Normal) (hAZ : A ≤ Z) (h : A ⊔ X = ⊤) :
    A ⊔ X ⊓ Z = Z := by
  refine le_antisymm (sup_le hAZ inf_le_right) fun z hz => ?_
  have hz' : z ∈ A ⊔ X := h ▸ Subgroup.mem_top z
  obtain ⟨a, ha, x, hx, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hz'
  exact Subgroup.mul_mem_sup ha ⟨hx, (Z.mul_mem_cancel_left (hAZ ha)).mp hz⟩

/-- Dedekind's rule with the other part inside `Z`. -/
theorem dedekind_right {A X Z : Subgroup G} (hA : A.Normal) (hXZ : X ≤ Z) (h : A ⊔ X = ⊤) :
    A ⊓ Z ⊔ X = Z := by
  refine le_antisymm (sup_le inf_le_right hXZ) fun z hz => ?_
  have hz' : z ∈ A ⊔ X := h ▸ Subgroup.mem_top z
  obtain ⟨a, ha, x, hx, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hz'
  exact Subgroup.mul_mem_sup ⟨ha, (Z.mul_mem_cancel_right (hXZ hx)).mp hz⟩ hx

theorem inf_bot {A X : Subgroup G} (h : (Nat.card A).Coprime (Nat.card X)) : A ⊓ X = ⊥ :=
  (Subgroup.disjoint_of_coprime_natCard h).eq_bot

theorem compl_of {N K : Subgroup G} [N.Normal] (h : N ⊔ K = ⊤)
    (hc : (Nat.card N).Coprime (Nat.card K)) : N.IsComplement' K :=
  Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (Subgroup.disjoint_of_coprime_natCard hc)
    (by rw [← Subgroup.normal_mul, h]; rfl)

/-- `N` is not reached by joining a complement with a smaller subgroup of `N`. -/
theorem eq_of_sup_top {N M L : Subgroup G} (hM : M.Normal) (hMN : M ≤ N)
    (hc : (Nat.card N).Coprime (Nat.card L)) (h : M ⊔ L = ⊤) : M = N := by
  have h1 := dedekind_left hM hMN h
  rwa [inf_comm, inf_bot hc, sup_bot_eq] at h1

end basics

/-- The statement proved by induction on the order of the group. -/
def Conj (G : Type) [Group G] : Prop :=
  ∀ N K L : Subgroup G, N.Normal → N ⊔ K = ⊤ → N ⊔ L = ⊤ →
    (Nat.card N).Coprime (Nat.card K) → (Nat.card N).Coprime (Nat.card L) →
    (Group.IsSolvable N ∨ Group.IsSolvable K) → ∃ n ∈ N, conjBy n K = L

/-- The induction hypothesis inside a proper subgroup `J`. -/
theorem conj_sub {G : Type} [Group G] [Finite G]
    (ih : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → Conj H)
    {J A K L : Subgroup G} (hJ : J ≠ ⊤) (hA : J ≤ normalizer (A : Set G))
    (hK : A ⊔ K = J) (hL : A ⊔ L = J)
    (cK : (Nat.card A).Coprime (Nat.card K)) (cL : (Nat.card A).Coprime (Nat.card L))
    (hs : Group.IsSolvable A ∨ Group.IsSolvable K) : ∃ n ∈ A, conjBy n K = L := by
  have hAJ : A ≤ J := hK ▸ le_sup_left
  have hKJ : K ≤ J := hK ▸ le_sup_right
  have hLJ : L ≤ J := hL ▸ le_sup_right
  have hlt : Nat.card J < Nat.card G := by
    refine lt_of_le_of_ne (Subgroup.card_le_card_group J) fun h => hJ ?_
    exact Subgroup.eq_top_of_card_eq J h
  have hd := card_subgroupOf_dvd A J
  obtain ⟨n, hn, h⟩ := ih J hlt (A.subgroupOf J) (K.subgroupOf J) (L.subgroupOf J)
    (Subgroup.normal_subgroupOf_of_le_normalizer hA)
    (by rw [← Subgroup.subgroupOf_sup hAJ hKJ, hK, Subgroup.subgroupOf_self])
    (by rw [← Subgroup.subgroupOf_sup hAJ hLJ, hL, Subgroup.subgroupOf_self])
    ((cK.coprime_dvd_left hd).coprime_dvd_right (card_subgroupOf_dvd K J))
    ((cL.coprime_dvd_left hd).coprime_dvd_right (card_subgroupOf_dvd L J))
    (hs.imp (solvable_subgroupOf A J) (solvable_subgroupOf K J))
  refine ⟨n, hn, ?_⟩
  have h2 := congrArg (Subgroup.map J.subtype) h
  rw [Subgroup.map_subgroupOf_eq_of_le hLJ] at h2
  rw [← h2]
  conv_lhs => rw [← Subgroup.map_subgroupOf_eq_of_le hKJ]
  unfold conjBy
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

/-- The induction hypothesis in the quotient by a nontrivial normal subgroup `R`. -/
theorem conj_quot {G : Type} [Group G] [Finite G]
    (ih : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → Conj H)
    {R N K L : Subgroup G} [R.Normal] (hR : R ≠ ⊥) (hN : N.Normal)
    (hK : N ⊔ K = ⊤) (hL : N ⊔ L = ⊤)
    (cK : (Nat.card N).Coprime (Nat.card K)) (cL : (Nat.card N).Coprime (Nat.card L))
    (hs : Group.IsSolvable N ∨ Group.IsSolvable K) :
    ∃ n ∈ N, conjBy n K ⊔ R = L ⊔ R := by
  let π := QuotientGroup.mk' R
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective R
  have hlt : Nat.card (G ⧸ R) < Nat.card G := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup R]
    exact lt_mul_of_one_lt_right Nat.card_pos (Subgroup.one_lt_card_iff_ne_bot R |>.mpr hR)
  have ht : (⊤ : Subgroup G).map π = ⊤ := Subgroup.map_top_of_surjective π hπ
  have hd := Subgroup.card_map_dvd (H := N) π
  obtain ⟨n', hn', h⟩ := ih (G ⧸ R) hlt (N.map π) (K.map π) (L.map π) (hN.map π hπ)
    (by rw [← Subgroup.map_sup, hK, ht]) (by rw [← Subgroup.map_sup, hL, ht])
    ((cK.coprime_dvd_left hd).coprime_dvd_right (Subgroup.card_map_dvd (H := K) π))
    ((cL.coprime_dvd_left hd).coprime_dvd_right (Subgroup.card_map_dvd (H := L) π))
    (hs.imp (solvable_map π N) (solvable_map π K))
  obtain ⟨n, hn, rfl⟩ := hn'
  refine ⟨n, hn, ?_⟩
  have h1 : (conjBy n K).map π = L.map π := by
    rw [← h]
    unfold conjBy
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
  have h2 := congrArg (Subgroup.comap π) h1
  rwa [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h2

/-- A complement of an abelian normal Hall subgroup is the stabilizer of its own class of
transversals. -/
theorem compl_eq_stabilizer {G : Type} [Group G] [Finite G] (N K : Subgroup G) [N.Normal]
    [IsMulCommutative N] (h : N.IsComplement' K) (hc : (Nat.card N).Coprime N.index) :
    ∃ a : N.QuotientDiff, MulAction.stabilizer G a = K := by
  let T : N.LeftTransversal := ⟨(K : Set G), h.symm⟩
  let a : N.QuotientDiff := Quotient.mk'' T
  refine ⟨a, ?_⟩
  have hle : K ≤ MulAction.stabilizer G a := by
    intro k hk
    rw [MulAction.mem_stabilizer_iff]
    change Quotient.mk'' (MulOpposite.op k⁻¹ • T) = Quotient.mk'' T
    congr 1
    apply Subtype.ext
    change MulOpposite.op k⁻¹ • (K : Set G) = K
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [← MulOpposite.op_inv, inv_inv, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      SetLike.mem_coe]
    exact K.mul_mem_cancel_right hk
  have hs : N.IsComplement' (MulAction.stabilizer G a) :=
    Subgroup.isComplement'_stabilizer_of_coprime hc
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  have h1 := h.card_mul_card
  have h2 := hs.card_mul_card
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos (h2.trans h1.symm)).le

theorem conj_abelian {G : Type} [Group G] [Finite G] (N K L : Subgroup G) [N.Normal]
    [IsMulCommutative N] (hK : N.IsComplement' K) (hL : N.IsComplement' L)
    (hc : (Nat.card N).Coprime N.index) : ∃ n ∈ N, conjBy n K = L := by
  obtain ⟨a, ha⟩ := compl_eq_stabilizer N K hK hc
  obtain ⟨b, hb⟩ := compl_eq_stabilizer N L hL hc
  obtain ⟨n, hn⟩ := Subgroup.exists_smul_eq hc a b
  refine ⟨n, n.2, ?_⟩
  have h := MulAction.stabilizer_smul_eq_stabilizer_map_conj (n : G) a
  have hn' : (n : G) • a = b := hn
  rw [hn', ha, hb] at h
  exact h.symm

theorem conj_all (c : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = c → Conj G := by
  induction c using Nat.strong_induction_on with
  | _ c IH =>
  intro G _ _ hG
  have ih : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → Conj H :=
    fun H _ _ hH => IH _ (hG ▸ hH) H rfl
  intro N K L hN hK hL cK cL hs
  have kK := compl_of hK cK
  have kL := compl_of hL cL
  have hidx : N.index = Nat.card K := kK.symm.index_eq_card
  have hidL : N.index = Nat.card L := kL.symm.index_eq_card
  rcases hs with hs | hs
  · -- `N` is solvable
    by_cases hM : ⁅N, N⁆ = ⊥
    · have : IsMulCommutative N := by
        refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
        have h := Subgroup.commutator_mem_commutator a.2 b.2
        rw [hM, Subgroup.mem_bot] at h
        exact commutatorElement_eq_one_iff_mul_comm.mp h
      exact conj_abelian N K L kK kL (hidx ▸ cK)
    · have hMN : ⁅N, N⁆ ≤ N := Subgroup.commutator_le_left N N
      have hne : ⁅N, N⁆ ≠ N := by
        intro h
        have := hs
        have hnt : Nontrivial N := by
          rw [Subgroup.nontrivial_iff_ne_bot]
          rintro rfl
          exact hM (Subgroup.commutator_bot_left _)
        have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial N
        apply h1.ne
        apply Subgroup.map_injective N.subtype_injective
        rw [Subgroup.map_subtype_commutator, h, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      obtain ⟨n, hn, h⟩ := conj_quot ih hM hN hK hL cK cL (Or.inl hs)
      have hd := Subgroup.card_dvd_of_le hMN
      obtain ⟨m, hm, h'⟩ := conj_sub ih (J := ⁅N, N⁆ ⊔ L) (A := ⁅N, N⁆) (K := conjBy n K) (L := L)
        (fun h => hne (eq_of_sup_top inferInstance hMN cL h))
        (by rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; exact le_top)
        (by rw [sup_comm, h, sup_comm]) rfl
        (by rw [card_conjBy]; exact cK.coprime_dvd_left hd) (cL.coprime_dvd_left hd)
        (Or.inl (solvable_le hMN hs))
      exact ⟨m * n, N.mul_mem (hMN hm) hn, by rw [← conjBy_mul, h']⟩
  · -- `K` is solvable
    by_cases hex : ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ M ≠ N ∧ M ≠ ⊤
    · obtain ⟨M, hMn, hNM, hMN, hMt⟩ := hex
      have e1 : ∀ X : Subgroup G, N ⊔ X = ⊤ → N ⊔ X ⊓ M = M := fun X hX =>
        dedekind_left hN hNM hX
      obtain ⟨n, hn, h⟩ := conj_sub ih (J := M) (A := N) (K := K ⊓ M) (L := L ⊓ M) hMt
        (by rw [Subgroup.normalizer_eq_top_iff.mpr hN]; exact le_top)
        (e1 K hK) (e1 L hL)
        (cK.coprime_dvd_right (Subgroup.card_dvd_of_le inf_le_left))
        (cL.coprime_dvd_right (Subgroup.card_dvd_of_le inf_le_left))
        (Or.inr (solvable_le inf_le_left hs))
      have hR : conjBy n K ⊓ M = L ⊓ M := by
        rw [← h]
        have h1 := Subgroup.map_inf K M (MulAut.conj n).toMonoidHom (conjBy_inj n)
        have h2 : M.map (MulAut.conj n).toMonoidHom = M := conjBy_normal n M hMn
        rw [h2] at h1
        exact h1.symm
      have hR0 : L ⊓ M ≠ ⊥ := by
        intro h0
        have h1 := e1 L hL
        rw [h0, sup_bot_eq] at h1
        exact hMN h1.symm
      have nz : ∀ X : Subgroup G, X ≤ normalizer ((X ⊓ M : Subgroup G) : Set G) := fun X => by
        rw [Subgroup.le_normalizer_iff]
        exact fun x hx k hk => ⟨X.mul_mem (X.mul_mem hx hk.1) (X.inv_mem hx),
          hMn.conj_mem k hk.2 x⟩
      have hKJ : conjBy n K ≤ normalizer ((L ⊓ M : Subgroup G) : Set G) := hR ▸ nz (conjBy n K)
      have hLJ : L ≤ normalizer ((L ⊓ M : Subgroup G) : Set G) := nz L
      have hK' := sup_conjBy hN n hK
      have cK' : (Nat.card N).Coprime (Nat.card (conjBy n K)) := by rwa [card_conjBy]
      have hs' : Group.IsSolvable (conjBy n K) := solvable_map _ K hs
      by_cases hJ : normalizer ((L ⊓ M : Subgroup G) : Set G) = ⊤
      · have hRn : (L ⊓ M).Normal := Subgroup.normalizer_eq_top_iff.mp hJ
        obtain ⟨m, hm, h'⟩ := conj_quot ih hR0 hN hK' hL cK' cL (Or.inr hs')
        refine ⟨m * n, N.mul_mem hm hn, ?_⟩
        have h3 : L ⊓ M ≤ conjBy m (conjBy n K) := by
          have h4 : conjBy m (L ⊓ M) ≤ conjBy m (conjBy n K) :=
            Subgroup.map_mono (hR ▸ inf_le_left)
          rwa [conjBy_normal m _ hRn] at h4
        rw [sup_eq_left.mpr h3, sup_eq_left.mpr inf_le_left, conjBy_mul] at h'
        exact h'
      · have e2 : ∀ X : Subgroup G, N ⊔ X = ⊤ → X ≤ normalizer ((L ⊓ M : Subgroup G) : Set G) →
            N ⊓ normalizer ((L ⊓ M : Subgroup G) : Set G) ⊔ X =
              normalizer ((L ⊓ M : Subgroup G) : Set G) := fun X hX hXJ =>
          dedekind_right hN hXJ hX
        have hd := Subgroup.card_dvd_of_le
          (inf_le_left : N ⊓ normalizer ((L ⊓ M : Subgroup G) : Set G) ≤ N)
        obtain ⟨m, hm, h'⟩ := conj_sub ih hJ
          (A := N ⊓ normalizer ((L ⊓ M : Subgroup G) : Set G))
          (by
            rw [Subgroup.le_normalizer_iff]
            exact fun x hx k hk => ⟨hN.conj_mem k hk.1 x,
              Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hk.2) (Subgroup.inv_mem _ hx)⟩)
          (e2 _ hK' hKJ) (e2 _ hL hLJ) (cK'.coprime_dvd_left hd) (cL.coprime_dvd_left hd)
          (Or.inr hs')
        exact ⟨m * n, N.mul_mem hm.1 hn, by rw [← conjBy_mul, h']⟩
    · by_cases hNt : N = ⊤
      · have h1 : ∀ X : Subgroup G, (Nat.card N).Coprime (Nat.card X) → X = ⊥ := fun X hX => by
          have h2 := inf_bot hX
          rwa [hNt, top_inf_eq] at h2
        exact ⟨1, N.one_mem, by rw [conjBy_one, h1 K cK, h1 L cL]⟩
      · -- `G ⧸ N` is simple and solvable, so the complements are Sylow subgroups
        have hnt : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hNt
        have hsimple : IsSimpleGroup (G ⧸ N) := by
          refine ⟨fun H hH => ?_⟩
          by_contra hcon
          rw [not_or] at hcon
          have hsur := QuotientGroup.mk'_surjective N
          refine hex ⟨H.comap (QuotientGroup.mk' N), hH.comap _, ?_, ?_, ?_⟩
          · intro x hx
            rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
            exact H.one_mem
          · intro h
            apply hcon.1
            rw [← Subgroup.map_comap_eq_self_of_surjective hsur H, h, QuotientGroup.map_mk'_self]
          · intro h
            apply hcon.2
            rw [← Subgroup.map_comap_eq_self_of_surjective hsur H, h,
              Subgroup.map_top_of_surjective _ hsur]
        have hsol : Group.IsSolvable (G ⧸ N) := by
          have h1 : K.map (QuotientGroup.mk' N) = ⊤ := by
            have h2 := congrArg (Subgroup.map (QuotientGroup.mk' N)) hK
            rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq,
              Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at h2
          have h3 := solvable_map (QuotientGroup.mk' N) K hs
          rw [h1] at h3
          have := h3
          exact Group.isSolvable_of_surjective (f := (⊤ : Subgroup (G ⧸ N)).subtype)
            fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
        have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr hsol
        have hp : (Nat.card (G ⧸ N)).Prime := by
          let _ : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with mul_comm := hcomm }
          exact IsSimpleGroup.prime_card
        rw [← Subgroup.index_eq_card] at hp
        have : Fact N.index.Prime := ⟨hp⟩
        have sy : ∀ X : Subgroup G, N.IsComplement' X → N.index = Nat.card X →
            (Nat.card N).Coprime (Nat.card X) → ∃ P : Sylow N.index G, (P : Subgroup G) = X := by
          intro X hX hi hcX
          have h1 : IsPGroup N.index X := IsPGroup.of_card (n := 1) (by rw [pow_one, hi])
          have h2 : ¬ N.index ∣ X.index := by
            rw [hX.index_eq_card]
            rw [← hi] at hcX
            exact (Nat.Prime.coprime_iff_not_dvd hp).mp hcX.symm
          exact ⟨h1.toSylow h2, rfl⟩
        obtain ⟨P, hP⟩ := sy K kK hidx cK
        obtain ⟨Q, hQ⟩ := sy L kL hidL cL
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
        have h1 : conjBy g K = L := by
          rw [← hP, ← hQ, ← hg]
          rfl
        have h2 : g ∈ N ⊔ K := hK ▸ Subgroup.mem_top g
        obtain ⟨n, hn, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp h2
        exact ⟨n, hn, by rw [← h1, ← conjBy_mul, conjBy_self hk]⟩

theorem complements_conj (G : Type) [Group G] [Finite G] (N K L : Subgroup G) [N.Normal]
    (hc : (Nat.card N).Coprime N.index) (hs : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (hK : N.IsComplement' K) (hL : N.IsComplement' L) :
    ∃ n ∈ N, K.map (MulAut.conj n).toMonoidHom = L := by
  have hs' : Group.IsSolvable N ∨ Group.IsSolvable K := by
    refine hs.imp id fun h => ?_
    have := h
    refine Group.isSolvable_of_isSolvable_injective
      (f := (QuotientGroup.mk' N).comp K.subtype) ?_
    rw [injective_iff_map_eq_one]
    intro a ha
    have h1 : (a : G) ∈ N := (QuotientGroup.eq_one_iff (a : G)).mp ha
    exact Subtype.ext (Subgroup.disjoint_def.mp hK.disjoint h1 a.2)
  exact conj_all _ G rfl N K L inferInstance hK.sup_eq_top hL.sup_eq_top
    (hK.symm.index_eq_card ▸ hc) (hL.symm.index_eq_card ▸ hc) hs'

end OMA.P_complements_conj

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro G _ _ N K L _ hc hs hK hL
  exact OMA.P_complements_conj.complements_conj G N K L hc hs hK hL
