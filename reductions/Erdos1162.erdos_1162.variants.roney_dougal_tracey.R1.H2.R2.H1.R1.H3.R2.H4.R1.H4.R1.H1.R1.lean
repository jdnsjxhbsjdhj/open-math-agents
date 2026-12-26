import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1

open Finset
open scoped commutatorElement

private lemma exists_normalClosure_of_quotient {G S : Type*} [Group G] [Group S]
    (E K : Subgroup G) [E.Normal] [K.Normal]
    (π : G →* S) (hπ : Function.Surjective π) (hker : π.ker = K)
    {T₁ : Finset G} (hT₁sub : (T₁ : Set G) ⊆ (E ⊓ K : Subgroup G))
    (hT₁gen : Subgroup.normalClosure (T₁ : Set G) = E ⊓ K)
    {T₂ : Finset S} (hT₂sub : (T₂ : Set S) ⊆ (E.map π : Subgroup S))
    (hT₂gen : Subgroup.normalClosure (T₂ : Set S) = E.map π) :
    ∃ T : Finset G, (T : Set G) ⊆ (E : Set G) ∧
      T.card ≤ T₁.card + T₂.card ∧ Subgroup.normalClosure (T : Set G) = E := by
  classical
  let lift : S → G := fun s =>
    if hs : s ∈ (E.map π : Subgroup S) then hs.choose else 1
  have hlift_mem : ∀ s ∈ (E.map π : Subgroup S), lift s ∈ E := by
    intro s hs; simp only [lift, dif_pos hs]; exact hs.choose_spec.1
  have hlift_map : ∀ s ∈ (E.map π : Subgroup S), π (lift s) = s := by
    intro s hs; simp only [lift, dif_pos hs]; exact hs.choose_spec.2
  refine ⟨T₁ ∪ T₂.image lift, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe,
      Set.mem_image] at hg
    rcases hg with hg₁ | ⟨s, hs, rfl⟩
    · exact (hT₁sub hg₁).1
    · exact hlift_mem s (hT₂sub hs)
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  · let L : Subgroup G := Subgroup.normalClosure ((T₁ ∪ T₂.image lift : Finset G) : Set G)
    change L = E
    have hTsubE : ((T₁ ∪ T₂.image lift : Finset G) : Set G) ⊆ (E : Set G) := by
      intro g hg
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe,
        Set.mem_image] at hg
      rcases hg with hg₁ | ⟨s, hs, rfl⟩
      · exact (hT₁sub hg₁).1
      · exact hlift_mem s (hT₂sub hs)
    have hLE : L ≤ E := Subgroup.normalClosure_le_normal hTsubE
    have hEK_le_L : E ⊓ K ≤ L := by
      rw [← hT₁gen]
      apply Subgroup.normalClosure_le_normal
      intro g hg
      exact Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_union_left _ hg))
    have : (L.map π).Normal := Subgroup.Normal.map inferInstance π hπ
    have hEmap_le : E.map π ≤ L.map π := by
      rw [← hT₂gen]
      apply Subgroup.normalClosure_le_normal
      intro s hs
      refine ⟨lift s, Subgroup.subset_normalClosure ?_, hlift_map s (hT₂sub hs)⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem lift hs))
    apply le_antisymm hLE
    intro g hg
    have hmem : π g ∈ L.map π := hEmap_le ⟨g, hg, rfl⟩
    obtain ⟨l, hl, hlg⟩ := hmem
    have hgl_ker : l⁻¹ * g ∈ K := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hlg, inv_mul_cancel]
    have hgl_E : l⁻¹ * g ∈ E := E.mul_mem (E.inv_mem (hLE hl)) hg
    have hgl_L : l⁻¹ * g ∈ L := hEK_le_L ⟨hgl_E, hgl_ker⟩
    simpa [mul_assoc] using L.mul_mem hl hgl_L

private lemma exists_finset_gen_comm_of_card_le_two_pow :
    ∀ (c : ℕ) (Q : Type*) [Group Q] [Finite Q],
      (∀ x y : Q, x * y = y * x) → Nat.card Q ≤ 2 ^ c →
      ∃ U : Finset Q, U.card ≤ c ∧ Subgroup.closure (U : Set Q) = ⊤ := by
  intro c
  induction c with
  | zero =>
    intro Q _ _ _ hcard
    have hsub : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by simpa using hcard)
    refine ⟨∅, le_rfl, ?_⟩
    ext x; simp [Subsingleton.elim x 1]
  | succ c ih =>
    intro Q _ _ hcomm hcard
    classical
    by_cases h1 : Nat.card Q ≤ 1
    · have hsub : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp h1
      refine ⟨∅, Nat.zero_le _, ?_⟩
      ext x; simp [Subsingleton.elim x 1]
    · have hnt : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hx1⟩ := exists_ne (1 : Q)
      let Z : Subgroup Q := Subgroup.zpowers x
      have : Z.Normal := ⟨fun y hy g => by rw [hcomm g y, mul_assoc, mul_inv_cancel, mul_one]; exact hy⟩
      have hZnt : Nontrivial Z := ⟨⟨⟨x, Subgroup.mem_zpowers x⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
      have hZcard : 2 ≤ Nat.card Z := Finite.one_lt_card_iff_nontrivial.mpr hZnt
      have hQcard : Nat.card (Q ⧸ Z) ≤ 2 ^ c := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        have hmul : Nat.card (Q ⧸ Z) * 2 ≤ 2 ^ c * 2 := by
          calc Nat.card (Q ⧸ Z) * 2 ≤ Nat.card (Q ⧸ Z) * Nat.card Z := Nat.mul_le_mul_left _ hZcard
            _ = Nat.card Q := hlag.symm
            _ ≤ 2 ^ (c + 1) := hcard
            _ = 2 ^ c * 2 := pow_succ 2 c
        exact Nat.le_of_mul_le_mul_right hmul (by decide +kernel)
      have hQcomm : ∀ a b : Q ⧸ Z, a * b = b * a := by
        intro a b
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective Z a
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective Z b
        rw [← map_mul, ← map_mul, hcomm u v]
      obtain ⟨U', hU'card, hU'gen⟩ := ih (Q ⧸ Z) hQcomm hQcard
      let lift : (Q ⧸ Z) → Q := fun q => (QuotientGroup.mk'_surjective Z q).choose
      have hlift : ∀ q : Q ⧸ Z, QuotientGroup.mk' Z (lift q) = q :=
        fun q => (QuotientGroup.mk'_surjective Z q).choose_spec
      let U : Finset Q := insert x (U'.image lift)
      refine ⟨U, ?_, ?_⟩
      · calc U.card ≤ (U'.image lift).card + 1 := Finset.card_insert_le _ _
          _ ≤ U'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ c + 1 := Nat.add_le_add_right hU'card 1
      · let H : Subgroup Q := Subgroup.closure (U : Set Q)
        change H = ⊤
        have hZle : Z ≤ H := by
          rw [show Z = Subgroup.zpowers x from rfl, Subgroup.zpowers_le]
          exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        have hmap : H.map (QuotientGroup.mk' Z) = ⊤ := by
          rw [eq_top_iff, ← hU'gen, Subgroup.closure_le]
          intro q hq
          refine ⟨lift q, Subgroup.subset_closure ?_, hlift q⟩
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hq))
        rw [eq_top_iff]
        intro q _
        have hmem : QuotientGroup.mk' Z q ∈ H.map (QuotientGroup.mk' Z) := by rw [hmap]; trivial
        obtain ⟨h, hh, hhq⟩ := hmem
        have hker : h⁻¹ * q ∈ Z := by
          rw [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker, map_mul, map_inv, hhq, inv_mul_cancel]
        simpa [mul_assoc] using H.mul_mem hh (hZle hker)

private lemma exists_mem_inf_center_ne_one {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup 2 Q) (M : Subgroup Q) [M.Normal] (hM : M ≠ ⊥) :
    ∃ z : Q, z ∈ M ∧ z ∈ Subgroup.center Q ∧ z ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  have hMnt : Nontrivial M := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hM
    ext x
    constructor
    · intro hx; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 1)
    · intro hx; rw [Subgroup.mem_bot.mp hx]; exact M.one_mem
  have hM2 : IsPGroup 2 M := fun x => by
    obtain ⟨r, hr⟩ := hQ x.1
    exact ⟨r, Subtype.ext hr⟩
  have hdvd : 2 ∣ Nat.card M := by
    obtain ⟨k, hk0, hk⟩ := hM2.nontrivial_iff_card.mp hMnt
    exact hk.symm ▸ dvd_pow_self 2 (ne_of_gt hk0)
  let : MulAction Q M :=
    { smul := fun g x => ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩
      one_smul := fun x => Subtype.ext (by change (1 : Q) * x.1 * 1⁻¹ = x.1; simp)
      mul_smul := fun g₁ g₂ x => Subtype.ext (by
        change (g₁ * g₂) * x.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.1 * g₂⁻¹) * g₁⁻¹; group) }
  have h1fix : (1 : M) ∈ MulAction.fixedPoints Q M := by
    intro g; apply Subtype.ext; change g * (1 : Q) * g⁻¹ = 1; simp
  obtain ⟨z, hzfix, hzne⟩ :=
    hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hdvd h1fix
  refine ⟨z.1, z.2, ?_, fun h => hzne (Subtype.ext h.symm)⟩
  rw [Subgroup.mem_center_iff]
  intro g
  have h := congrArg Subtype.val (hzfix g)
  change g * z.1 * g⁻¹ = z.1 at h
  calc g * z.1 = (g * z.1 * g⁻¹) * g := by group
    _ = z.1 * g := by rw [h]

private lemma normalClosure_eq_of_comm_quotient {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (L : Subgroup G) [L.Normal]
    (R : Subgroup L) [R.Normal]
    (hRle : R ≤ Subgroup.closure { w : L | ∃ (g : G) (x : L),
      w = ⟨g * x.1 * g⁻¹ * x.1⁻¹,
        L.mul_mem (Subgroup.Normal.conj_mem inferInstance x.1 x.2 g) (L.inv_mem x.2)⟩ })
    (T₁ : Finset G) (hT₁sub : (T₁ : Set G) ⊆ (L : Set G))
    (hgen : ((Subgroup.normalClosure (T₁ : Set G)).subgroupOf L).map (QuotientGroup.mk' R) = ⊤) :
    Subgroup.normalClosure (T₁ : Set G) = L := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let N₁ : Subgroup G := Subgroup.normalClosure (T₁ : Set G)
  have hN₁le : N₁ ≤ L := Subgroup.normalClosure_le_normal hT₁sub
  by_contra hne
  have hN₁lt : N₁ < L := lt_of_le_of_ne hN₁le hne
  let cand : Finset (Subgroup G) :=
    Finset.univ.filter (fun P : Subgroup G => P.Normal ∧ N₁ ≤ P ∧ P < L)
  have hN₁mem : N₁ ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inferInstance, le_rfl, hN₁lt⟩
  obtain ⟨P, hPmem, hPmax⟩ :=
    Finset.exists_max_image cand (fun P => Fintype.card P) ⟨N₁, hN₁mem⟩
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hPmem
  rcases hPmem with ⟨hPnorm, hN₁P, hPltL⟩
  have : P.Normal := hPnorm
  let qP := QuotientGroup.mk' P
  have hQ2 : IsPGroup 2 (G ⧸ P) := hG.to_quotient P
  let Lbar : Subgroup (G ⧸ P) := L.map qP
  have : Lbar.Normal := Subgroup.Normal.map inferInstance qP (QuotientGroup.mk'_surjective P)
  have hLbar_ne : Lbar ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hxL, hxP⟩ := SetLike.exists_of_lt hPltL
    have hmem : qP x ∈ Lbar := ⟨x, hxL, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hxP ((QuotientGroup.eq_one_iff x).mp hmem)
  obtain ⟨z, hzLbar, hzCenter, hzne⟩ := exists_mem_inf_center_ne_one hQ2 Lbar hLbar_ne
  let ZP : Subgroup G := (Lbar ⊓ Subgroup.center (G ⧸ P)).comap qP
  have hZPnorm : ZP.Normal :=
    Subgroup.Normal.comap (Subgroup.normal_inf_normal Lbar (Subgroup.center (G ⧸ P))) qP
  have hPleZP : P ≤ ZP := by
    intro x hxP
    have h1 : qP x = 1 := (QuotientGroup.eq_one_iff x).mpr hxP
    change qP x ∈ Lbar ∧ qP x ∈ Subgroup.center (G ⧸ P)
    rw [h1]
    exact ⟨Lbar.one_mem, (Subgroup.center _).one_mem⟩
  have hZPleL : ZP ≤ L := by
    intro x hx
    obtain ⟨y, hyL, hyx⟩ := hx.1
    have hker : y⁻¹ * x ∈ P := by
      rw [← QuotientGroup.ker_mk' P, MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
    have hkerL : y⁻¹ * x ∈ L := hPltL.le hker
    simpa [mul_assoc] using L.mul_mem hyL hkerL
  have hPltZP : P < ZP := by
    apply lt_of_le_of_ne hPleZP
    intro heq
    obtain ⟨x, hxL, rfl⟩ := hzLbar
    have hxZP : x ∈ ZP := ⟨⟨x, hxL, rfl⟩, hzCenter⟩
    rw [← heq] at hxZP
    exact hzne ((QuotientGroup.eq_one_iff x).mpr hxZP)
  have hZPeqL : ZP = L := by
    by_contra hZPlt
    have hZPmem : ZP ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hZPnorm, hN₁P.trans hPleZP, lt_of_le_of_ne hZPleL hZPlt⟩
    have hcardLe : Fintype.card ZP ≤ Fintype.card P := hPmax ZP hZPmem
    obtain ⟨x, hxZP, hxP⟩ := SetLike.exists_of_lt hPltZP
    let emb : P ↪ ZP :=
      ⟨fun y => ⟨y.1, hPleZP y.2⟩, fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxZP⟩ : ZP) ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxP (hyx' ▸ hy)
    have hcardLt : Fintype.card P < Fintype.card ZP :=
      Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have hRleP : R ≤ P.subgroupOf L := by
    refine hRle.trans ?_
    rw [Subgroup.closure_le]
    rintro w ⟨g, x, rfl⟩
    change g * x.1 * g⁻¹ * x.1⁻¹ ∈ P
    rw [← QuotientGroup.eq_one_iff]
    change qP (g * x.1 * g⁻¹ * x.1⁻¹) = 1
    have hxZP : x.1 ∈ ZP := by rw [hZPeqL]; exact x.2
    have hcomm := Subgroup.mem_center_iff.mp hxZP.2 (qP g)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]
    group
  obtain ⟨x, hxL, hxP⟩ := SetLike.exists_of_lt hPltL
  have hmem : QuotientGroup.mk' R ⟨x, hxL⟩ ∈ (N₁.subgroupOf L).map (QuotientGroup.mk' R) := by
    rw [hgen]; trivial
  obtain ⟨y, hyN₁, hyx⟩ := hmem
  have hker : y⁻¹ * ⟨x, hxL⟩ ∈ R := by
    rw [← QuotientGroup.ker_mk' R, MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
  have hyP : y.1 ∈ P := hN₁P (Subgroup.mem_subgroupOf.mp hyN₁)
  have hkerP : y.1⁻¹ * x ∈ P := Subgroup.mem_subgroupOf.mp (hRleP hker)
  exact hxP (by simpa [mul_assoc] using P.mul_mem hyP hkerP)

private lemma commutator_eq_bot_iff {G : Type*} [Group G] :
    commutator G = ⊥ ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro h x y
    have hc : ⁅x, y⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h, Subgroup.mem_bot, commutatorElement_def] at hc
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [hc, one_mul]
  · intro h
    rw [eq_bot_iff]
    unfold commutator
    rw [Subgroup.commutator_def, Subgroup.closure_le]
    rintro c ⟨x, _, y, _, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot, commutatorElement_def, h x y]
    group

private lemma card_perm_orbit_two_pow {α : Type*} [Fintype α] [Nonempty α]
    (G : Subgroup (Equiv.Perm α)) (h2 : IsPGroup 2 G) (ht : MulAction.IsPretransitive G α) :
    ∃ k : ℕ, Fintype.card α = 2 ^ k := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  have horb : Nat.card (MulAction.orbit G x) = Fintype.card α := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun y => y.1
        invFun := fun y => ⟨y, MulAction.exists_smul_eq G x y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdvd : Nat.card (MulAction.orbit G x) ∣ Nat.card G := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G x)
    have heq : Nat.card (G ⧸ MulAction.stabilizer G x) = Nat.card (MulAction.orbit G x) :=
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x).symm
    rw [heq] at hmul
    exact ⟨Nat.card (MulAction.stabilizer G x), hmul⟩
  obtain ⟨a, ha⟩ := h2.exists_card_eq
  rw [horb, ha] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

private lemma exists_central_involution_fpf {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α)
    (G : Subgroup (Equiv.Perm α)) (h2 : IsPGroup 2 G) (ht : MulAction.IsPretransitive G α) :
    ∃ w : G, w ∈ Subgroup.center G ∧ w * w = 1 ∧ ∀ x : α, w.1 x ≠ x := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩
  have hntα : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne α
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x₀ y₀
  have hntG : Nontrivial G := ⟨⟨g₀, 1, fun h => hxy (by rw [← hg₀, h]; rfl)⟩⟩
  have := h2.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center G)
  have hz_ne : (z : G) ≠ 1 := fun h => hz1 (Subtype.ext h)
  obtain ⟨r, hr⟩ := h2 (z : G)
  have hord_dvd : orderOf (z : G) ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hr
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he
    exact hz_ne (orderOf_eq_one_iff.mp he)
  let w : G := (z : G) ^ (2 ^ (e - 1))
  have hw_ord : orderOf w = 2 := by
    dsimp only [w]
    rw [orderOf_pow' _ (by positivity), he]
    have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
    rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
  have hw_ne : w ≠ 1 := fun h => by rw [h, orderOf_one] at hw_ord; omega
  have hw_sq : w * w = 1 := by
    have h1 := pow_orderOf_eq_one w
    rw [hw_ord, pow_two] at h1
    exact h1
  have hw_center : w ∈ Subgroup.center G := Subgroup.pow_mem (Subgroup.center G) z.2 _
  refine ⟨w, hw_center, hw_sq, fun x hx => hw_ne ?_⟩
  apply Subtype.ext; apply Equiv.ext; intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  have hcomm : w * g = g * w := (Subgroup.mem_center_iff.mp hw_center g).symm
  change (w * g).1 x = g.1 x
  rw [hcomm]; change g.1 (w.1 x) = g.1 x; rw [hx]

private lemma card_quotient_involution_fpf {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (hsq : σ * σ = 1) (hfpf : ∀ x : α, σ x ≠ x) :
    2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α) = Fintype.card α := by
  classical
  let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers σ
  have horb2 : ∀ x : α, Fintype.card {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} = 2 := by
    intro x
    let e : Bool ≃ {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      { toFun := fun b => if b then ⟨σ x, Quotient.sound' ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩⟩
                          else ⟨x, rfl⟩
        invFun := fun y => decide (y.1 = σ x)
        left_inv := fun b => by cases b <;> simp [Ne.symm (hfpf x)]
        right_inv := fun ⟨y, hy⟩ => by
          obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact' hy
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          have hpow : σ ^ k = 1 ∨ σ ^ k = σ := by
            have h2 : σ ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hsq
            have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
            have hmod : σ ^ k = σ ^ (k % 2) := by
              conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
            rw [hmod]
            have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < 2)
            have hge := Int.emod_nonneg k (by omega : (2 : ℤ) ≠ 0)
            have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
            rcases hcases with h0 | h1
            · left; simp [h0]
            · right; simp [h1]
          rcases hpow with h1 | h1
          · have hyx : y = x := by
              have : (1 : Equiv.Perm α) x = y := by simpa [h1] using hgx
              exact this.symm
            subst hyx; apply Subtype.ext; simp [Ne.symm (hfpf y)]
          · have hyx : y = σ x := by
              have : σ x = y := by simpa [h1] using hgx
              exact this.symm
            subst hyx; apply Subtype.ext; simp }
    simpa using (Fintype.card_congr e).symm
  have hsum : ∑ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = Fintype.card α := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun y => ⟨Quotient.mk'' y, ⟨y, rfl⟩⟩
        left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by subst hy; rfl
        right_inv := fun _ => rfl }
  have hconst : ∀ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = 2 := by
    intro q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact horb2 x
  rw [Finset.sum_congr rfl (fun q _ => hconst q)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact hsum

private abbrev vAct {α : Type*} (g : Equiv.Perm α) (v : α → ZMod 2) : α → ZMod 2 :=
  fun x => v (g⁻¹ x)

private lemma vAct_one {α : Type*} (v : α → ZMod 2) : vAct 1 v = v := rfl

private lemma vAct_mul {α : Type*} (g₁ g₂ : Equiv.Perm α) (v : α → ZMod 2) :
    vAct (g₁ * g₂) v = vAct g₁ (vAct g₂ v) := by
  funext x; rfl

private lemma vAct_add {α : Type*} (g : Equiv.Perm α) (v₁ v₂ : α → ZMod 2) :
    vAct g (v₁ + v₂) = vAct g v₁ + vAct g v₂ := rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private abbrev commSub {α : Type*} (H : Subgroup (Equiv.Perm α))
    (M : AddSubgroup (α → ZMod 2)) (hM : ∀ h : H, ∀ v ∈ M, vAct h.1 v ∈ M) :
    AddSubgroup M :=
  AddSubgroup.closure { w : M | ∃ (h : H) (v : M),
    w = ⟨vAct h.1 v.1 - v.1, M.sub_mem (hM h v.1 v.2) v.2⟩ }

private lemma abelian_transitive_fpf {α : Type*} [Fintype α]
    (H : Subgroup (Equiv.Perm α)) (hcomm : commutator H = ⊥)
    (ht : MulAction.IsPretransitive H α) :
    ∀ (h : H), h ≠ 1 → ∀ x : α, h.1 x ≠ x := by
  have hc : ∀ a b : H, a * b = b * a := commutator_eq_bot_iff.mp hcomm
  intro h hne x hx
  apply hne
  apply Subtype.ext; apply Equiv.ext; intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H x y
  have hhg : h * g = g * h := hc h g
  change (h * g).1 x = g.1 x
  rw [hhg]
  change g.1 (h.1 x) = g.1 x
  rw [hx]

private lemma abelian_transitive_card_eq {α : Type*} [Fintype α] [Nonempty α]
    (H : Subgroup (Equiv.Perm α)) (hcomm : commutator H = ⊥)
    (ht : MulAction.IsPretransitive H α) :
    Nat.card H = Fintype.card α := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hfpf := abelian_transitive_fpf H hcomm ht
  let f : H → α := fun h => h.1 x₀
  have hbij : Function.Bijective f := by
    constructor
    · intro h₁ h₂ heq
      by_contra hne
      have hne1 : h₁⁻¹ * h₂ ≠ 1 := by
        intro h1; apply hne
        calc h₁ = h₁ * (h₁⁻¹ * h₂) := by rw [h1, mul_one]
          _ = h₂ := by group
      apply hfpf (h₁⁻¹ * h₂) hne1 x₀
      dsimp only [f] at heq
      change h₁⁻¹.1 (h₂.1 x₀) = x₀
      rw [← heq]
      change (h₁⁻¹ * h₁).1 x₀ = x₀
      simp
    · intro y
      obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x₀ y
      exact ⟨h, hh⟩
  rw [Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]


private abbrev Generates {G : Type*} [Group G] (cap : ℕ) : Prop :=
  ∃ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ ∧ T.card ≤ cap

/-- Degree 32 and normal generator rank nine. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α], Fintype.card α = 32 →
    ∀ (S : Subgroup (Equiv.Perm α)), IsPGroup 2 S → MulAction.IsPretransitive S α →
      commutator S ≠ ⊥ → ¬ Generates (G := S) 8 → Generates (G := S) 9 →
      ∀ (M : AddSubgroup (α → ZMod 2)) (hM : ∀ s : S, ∀ v ∈ M, vAct s.1 v ∈ M),
        Nat.card (M ⧸ commSub S M hM) ≤ 2 ^ 7

/-- The abelian degree-32 case. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α], Fintype.card α = 32 →
    ∀ (S : Subgroup (Equiv.Perm α)), IsPGroup 2 S → MulAction.IsPretransitive S α →
      commutator S = ⊥ →
      ∀ (M : AddSubgroup (α → ZMod 2)) (hM : ∀ s : S, ∀ v ∈ M, vAct s.1 v ∈ M),
        Nat.card (M ⧸ commSub S M hM) ≤ 2 ^ 11

private abbrev abelianLimit (m : ℕ) : ℕ := if m < 8 then m / 2 else 3 * (m / 8)

def H3 : Prop :=
  ∀ (α : Type) [Fintype α], 2 ≤ Fintype.card α →
    ∀ (S : Subgroup (Equiv.Perm α)), IsPGroup 2 S → MulAction.IsPretransitive S α →
      ∀ (M : AddSubgroup (α → ZMod 2)) (hM : ∀ s : S, ∀ v ∈ M, vAct s.1 v ∈ M),
        (commutator S ≠ ⊥ → 4 ≤ Fintype.card α →
          Nat.card (M ⧸ commSub S M hM) ≤ 2 ^ (Fintype.card α / 4)) ∧
        (commutator S = ⊥ → Nat.card (M ⧸ commSub S M hM) ≤ 2 ^ abelianLimit (Fintype.card α))

/-- Degree 32 and normal generator rank ten. -/
def H4 : Prop :=
  ∀ (α : Type) [Fintype α], Fintype.card α = 32 →
    ∀ (S : Subgroup (Equiv.Perm α)), IsPGroup 2 S → MulAction.IsPretransitive S α →
      commutator S ≠ ⊥ → ¬ Generates (G := S) 9 →
      ∀ (M : AddSubgroup (α → ZMod 2)) (hM : ∀ s : S, ∀ v ∈ M, vAct s.1 v ∈ M),
        Nat.card (M ⧸ commSub S M hM) ≤ 2 ^ 6

private theorem abelian_budget (k : ℕ) (hk : 6 ≤ k) :
    3 * (2 ^ k / 8) + k ≤ 2 ^ k / 2 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  subst k
  have aux : ∀ j : ℕ, 6 + j ≤ 8 * 2 ^ j := by
    intro j
    induction j with
    | zero => decide +kernel
    | succ j ih =>
      rw [pow_succ]
      omega
  rw [pow_add]
  change 3 * (64 * 2 ^ j / 8) + (6 + j) ≤ 64 * 2 ^ j / 2
  have h := aux j
  omega

section

/-- A central involution gives a transitive action on pairs. The kernel is a submodule of the permutation module on those pairs. -/
private theorem pair_budget {α : Type} [Fintype α]
    (G : Subgroup (Equiv.Perm α)) (h2 : IsPGroup 2 G) (ht : MulAction.IsPretransitive G α)
    (hα : 2 ≤ Fintype.card α) {budget : ℕ}
    (half : ∀ (β : Type) [Fintype β], 2 * Fintype.card β = Fintype.card α →
      ∀ (S : Subgroup (Equiv.Perm β)), IsPGroup 2 S → MulAction.IsPretransitive S β →
        ∀ (M : AddSubgroup (β → ZMod 2)) (hM : ∀ s : S, ∀ v ∈ M, vAct s.1 v ∈ M),
          ∃ b c : ℕ, Generates (G := S) c ∧ b + c ≤ budget ∧
            Nat.card (M ⧸ commSub S M hM) ≤ 2 ^ b) :
    Generates (G := G) budget := by
  classical
  let E : Subgroup G := ⊤
  obtain ⟨w, hw_center, hw_sq, hw_fpf⟩ := exists_central_involution_fpf hα G h2 ht
  let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers w.1
  let Orb := MulAction.orbitRel.Quotient Z α
  have hcardOrb : 2 * Fintype.card Orb = Fintype.card α := by
    rw [← Nat.card_eq_fintype_card]
    exact card_quotient_involution_fpf w.1 (congrArg Subtype.val hw_sq) hw_fpf
  have hw_comm : ∀ (g : G) (x : α), g.1 (w.1 x) = w.1 (g.1 x) := by
    intro g x
    have hc : g * w = w * g := Subgroup.mem_center_iff.mp hw_center g
    exact Equiv.ext_iff.mp (congrArg Subtype.val hc) x
  have hw_inv : ∀ x : α, w.1 (w.1 x) = x := fun x => by
    simpa using Equiv.ext_iff.mp (congrArg Subtype.val hw_sq) x
  have hresp : ∀ (g : G) (x y : α), (MulAction.orbitRel Z α).r x y →
      (MulAction.orbitRel Z α).r (g.1 x) (g.1 y) := by
    rintro g x y ⟨⟨z, hz⟩, hzy⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    refine ⟨⟨w.1 ^ j, Subgroup.zpow_mem_zpowers w.1 j⟩, ?_⟩
    have hc : g * w ^ j = w ^ j * g :=
      Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hw_center j) g
    have hpc : g.1 ((w.1 ^ j) y) = (w.1 ^ j) (g.1 y) :=
      Equiv.ext_iff.mp (congrArg Subtype.val hc) y
    change (w.1 ^ j) (g.1 y) = g.1 x
    rw [← hpc]; exact congrArg g.1 hzy
  let actFun (g : G) : Orb → Orb := Quotient.map' g.1 (fun _ _ hr => hresp g _ _ hr)
  let φ : G →* Equiv.Perm Orb :=
    { toFun := fun g =>
        { toFun := actFun g
          invFun := actFun g⁻¹
          left_inv := fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; change Quotient.mk'' (g⁻¹.1 (g.1 x)) = _; simp
          right_inv := fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; change Quotient.mk'' (g.1 (g⁻¹.1 x)) = _; simp }
      map_one' := Equiv.ext fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
      map_mul' := fun g₁ g₂ => Equiv.ext fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl }
  let S_grp : Subgroup (Equiv.Perm Orb) := φ.range
  have hS2 : IsPGroup 2 S_grp := by
    intro s; obtain ⟨g, hg⟩ := s.2; obtain ⟨r, hr⟩ := h2 g
    exact ⟨r, Subtype.ext (by change s.1 ^ (2 ^ r) = 1; rw [← hg, ← map_pow, hr, map_one])⟩
  have hSt : MulAction.IsPretransitive S_grp Orb := ⟨fun q₁ q₂ => by
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₁ x₂
    change g.1 x₁ = x₂ at hg
    exact ⟨⟨φ g, ⟨g, rfl⟩⟩, by change Quotient.mk'' (g.1 x₁) = Quotient.mk'' x₂; rw [hg]⟩⟩
  let π : G →* S_grp := φ.rangeRestrict
  have hπ : Function.Surjective π := φ.rangeRestrict_surjective
  let K : Subgroup G := φ.ker
  have : K.Normal := φ.normal_ker
  have hker : π.ker = K := by ext g; change π g = 1 ↔ φ g = 1; exact Subtype.ext_iff
  let rep : Orb → α := fun q => (Quotient.exists_rep q).choose
  have hrep : ∀ q : Orb, Quotient.mk'' (rep q) = q := fun q => (Quotient.exists_rep q).choose_spec
  have hsame : ∀ (x y : α), (Quotient.mk'' x : Orb) = Quotient.mk'' y → x = y ∨ x = w.1 y := by
    intro x y hq
    obtain ⟨⟨z, hz⟩, hzy⟩ := Quotient.exact' hq
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have h2z : w.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val hw_sq
    have hdiv := Int.mul_ediv_add_emod j 2
    have hmod : w.1 ^ j = w.1 ^ (j % 2) := by
      conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
    have hzy' : (w.1 ^ j) y = x := hzy
    rw [hmod] at hzy'
    have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
    have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
    have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · left; simpa [h0] using hzy'.symm
    · right; simpa [h1] using hzy'.symm
  have hK_swap : ∀ (k : K) (x : α), (k.1.1 (w.1 x) = w.1 x ↔ k.1.1 x = x) := by
    intro k x; rw [hw_comm k.1 x]
    exact ⟨fun h => w.1.injective h, fun h => congrArg w.1 h⟩
  let bit (k : K) (q : Orb) : ZMod 2 := if k.1.1 (rep q) = rep q then 0 else 1
  have hbit_apply : ∀ (k : K) (q : Orb),
      k.1.1 (rep q) = if bit k q = 0 then rep q else w.1 (rep q) := by
    intro k q
    rcases hsame (k.1.1 (rep q)) (rep q) (Equiv.ext_iff.mp k.2 (Quotient.mk'' (rep q))) with h | h
    · simp [bit, h]
    · simp [bit, h, hw_fpf (rep q)]
  have hbit_mul : ∀ (k₁ k₂ : K) (q : Orb), bit (k₁ * k₂) q = bit k₁ q + bit k₂ q := by
    intro k₁ k₂ q
    have h1 := hbit_apply k₁ q
    have h2 := hbit_apply k₂ q
    change (if k₁.1.1 (k₂.1.1 (rep q)) = rep q then (0 : ZMod 2) else 1) = bit k₁ q + bit k₂ q
    by_cases hb1 : bit k₁ q = 0 <;> by_cases hb2 : bit k₂ q = 0
    · simp only [hb1, hb2, ↓reduceIte] at h1 h2
      rw [h2, h1]; simp [hb1, hb2]
    · have hb2' : bit k₂ q = 1 := zmod2_eq_one_of_ne_zero hb2
      simp only [hb1, hb2, ↓reduceIte] at h1 h2
      have : k₁.1.1 (w.1 (rep q)) = w.1 (rep q) := (hK_swap k₁ (rep q)).mpr h1
      rw [h2, this]; simp [hb1, hb2', hw_fpf (rep q)]
    · have hb1' : bit k₁ q = 1 := zmod2_eq_one_of_ne_zero hb1
      simp only [hb1, hb2, ↓reduceIte] at h1 h2
      rw [h2, h1]; simp [hb1', hb2, hw_fpf (rep q)]
    · have hb1' : bit k₁ q = 1 := zmod2_eq_one_of_ne_zero hb1
      have hb2' : bit k₂ q = 1 := zmod2_eq_one_of_ne_zero hb2
      simp only [hb1, hb2, ↓reduceIte] at h1 h2
      have : k₁.1.1 (w.1 (rep q)) = rep q := by rw [hw_comm k₁.1 (rep q), h1, hw_inv]
      rw [h2, this]; simp [hb1', hb2']; decide
  have hbit_inj : Function.Injective bit := by
    intro k₁ k₂ h
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
    let q : Orb := Quotient.mk'' x
    have heq_rep : k₁.1.1 (rep q) = k₂.1.1 (rep q) := by
      rw [hbit_apply, hbit_apply, congrFun h q]
    rcases hsame x (rep q) (hrep q).symm with hx | hx
    · rw [hx]; exact heq_rep
    · rw [hx, hw_comm k₁.1, hw_comm k₂.1, heq_rep]
  have hK_comm : ∀ k₁ k₂ : K, k₁ * k₂ = k₂ * k₁ := by
    intro k₁ k₂; apply hbit_inj; funext q; rw [hbit_mul, hbit_mul, add_comm]
  have hK_inv : ∀ k : K, k⁻¹ = k := fun k => by
    have hsq : k * k = 1 := by
      apply hbit_inj; funext q; rw [hbit_mul, zmod2_add_self]; simp [bit]
    calc k⁻¹ = k⁻¹ * (k * k) := by rw [hsq, mul_one]
      _ = k := by group
  have hbit_conj : ∀ (g : G) (k : K) (q : Orb),
      bit ⟨g * k.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance k.1 k.2 g⟩ q =
      vAct (φ g) (bit k) q := by
    intro g k q
    let q' : Orb := (φ g)⁻¹ q
    have hsame' : (Quotient.mk'' (g⁻¹.1 (rep q)) : Orb) = Quotient.mk'' (rep q') := by
      rw [hrep q']; change Quotient.mk'' (g⁻¹.1 (rep q)) = (φ g)⁻¹ q
      have hinvφ : (φ g)⁻¹ q = (φ g⁻¹) q := by rw [map_inv]
      rw [hinvφ]
      conv_rhs => rw [← hrep q]
      rfl
    let kc : K := ⟨g * k.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance k.1 k.2 g⟩
    have h1 : kc.1.1 (rep q) = rep q ↔ k.1.1 (g⁻¹.1 (rep q)) = g⁻¹.1 (rep q) := by
      change g.1 (k.1.1 (g⁻¹.1 (rep q))) = rep q ↔ _
      constructor
      · intro h; apply g.1.injective; simpa using h
      · intro h; rw [h]; simp
    change (if kc.1.1 (rep q) = rep q then (0 : ZMod 2) else 1) =
      if k.1.1 (rep q') = rep q' then 0 else 1
    rcases hsame _ _ hsame' with he | he
    · rw [h1, he]
    · have h2 : k.1.1 (w.1 (rep q')) = w.1 (rep q') ↔ k.1.1 (rep q') = rep q' := hK_swap k (rep q')
      rw [h1, he, h2]
  
  let L : Subgroup G := E ⊓ K
  have : L.Normal := Subgroup.normal_inf_normal E K
  let toK : L → K := fun x => ⟨x.1, x.2.2⟩
  have hL_comm : ∀ x y : L, x * y = y * x := fun x y =>
    Subtype.ext (congrArg (fun k : K => k.1) (hK_comm (toK x) (toK y)))
  let M : AddSubgroup (Orb → ZMod 2) :=
    { carrier := { v | ∃ x : L, bit (toK x) = v }
      zero_mem' := ⟨1, by funext q; simp [bit, toK]⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, funext (hbit_mul (toK x) (toK y))⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        refine ⟨x⁻¹, ?_⟩
        funext q
        have hinv' : toK x⁻¹ = (toK x)⁻¹ := Subtype.ext rfl
        rw [hinv', hK_inv]
        exact (zmod2_neg_eq_self (bit (toK x) q)).symm }
  have hM : ∀ s : S_grp, ∀ v ∈ M, vAct s.1 v ∈ M := by
    rintro ⟨_, ⟨g, rfl⟩⟩ _ ⟨x, rfl⟩
    refine ⟨⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩, ?_⟩
    funext q; exact hbit_conj g (toK x) q
  
  let R : Subgroup L := Subgroup.closure { c : L | ∃ (g : G) (x : L),
    c = ⟨g * x.1 * g⁻¹ * x.1⁻¹,
      L.mul_mem (Subgroup.Normal.conj_mem inferInstance x.1 x.2 g) (L.inv_mem x.2)⟩ }
  have : R.Normal := ⟨fun c hc x => by rw [hL_comm x c, mul_assoc, mul_inv_cancel, mul_one]; exact hc⟩
  
  let bitL : L → M := fun x => ⟨bit (toK x), ⟨x, rfl⟩⟩
  have hbitL_mul : ∀ x y : L, bitL (x * y) = bitL x + bitL y := fun x y =>
    Subtype.ext (funext (hbit_mul (toK x) (toK y)))
  have hbitL_bij : Function.Bijective bitL :=
    ⟨fun a b h => Subtype.ext (congrArg (fun k : K => k.1) (hbit_inj (congrArg Subtype.val h))),
     fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
  have hbitL_one : bitL 1 = 0 :=
    Subtype.ext (funext fun q => by change bit (toK 1) q = 0; simp [bit, toK])
  have hbitL_inv : ∀ x : L, bitL x⁻¹ = -bitL x := fun x => by
    apply Subtype.ext; funext q
    have h1 : toK x⁻¹ = (toK x)⁻¹ := Subtype.ext rfl
    change bit (toK x⁻¹) q = -(bit (toK x) q)
    rw [h1, hK_inv]
    exact (zmod2_neg_eq_self (bit (toK x) q)).symm
  have hbitL_comm : ∀ (g : G) (y : L),
      bitL ⟨g * y.1 * g⁻¹ * y.1⁻¹,
        L.mul_mem (Subgroup.Normal.conj_mem inferInstance y.1 y.2 g) (L.inv_mem y.2)⟩ =
      ⟨vAct (φ g) (bit (toK y)) - bit (toK y),
        M.sub_mem (hM ⟨φ g, ⟨g, rfl⟩⟩ _ ⟨y, rfl⟩) ⟨y, rfl⟩⟩ := by
    intro g y
    apply Subtype.ext; funext q
    let cy : K := ⟨g * y.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance y.1 y.2.2 g⟩
    have hm_eq : toK ⟨g * y.1 * g⁻¹ * y.1⁻¹,
        L.mul_mem (Subgroup.Normal.conj_mem inferInstance y.1 y.2 g) (L.inv_mem y.2)⟩ =
        cy * (toK y)⁻¹ := Subtype.ext rfl
    change bit (toK _) q = vAct (φ g) (bit (toK y)) q - bit (toK y) q
    rw [hm_eq, hbit_mul, hK_inv, hbit_conj g (toK y) q, zmod2_sub_eq_add]
  have hR_iff : ∀ x : L, x ∈ R ↔ bitL x ∈ commSub S_grp M hM := by
    intro x
    constructor
    · intro hx
      refine Subgroup.closure_induction (p := fun z _ => bitL z ∈ commSub S_grp M hM) ?_ ?_ ?_ ?_ hx
      · rintro c ⟨g, y, rfl⟩
        rw [hbitL_comm g y]
        exact AddSubgroup.subset_closure ⟨⟨φ g, ⟨g, rfl⟩⟩, bitL y, rfl⟩
      · rw [hbitL_one]; exact (commSub S_grp M hM).zero_mem
      · intro a b _ _ ha hb; rw [hbitL_mul]; exact (commSub S_grp M hM).add_mem ha hb
      · intro a _ ha; rw [hbitL_inv]; exact (commSub S_grp M hM).neg_mem ha
    · intro hx
      have hrev : ∀ v ∈ commSub S_grp M hM, ∀ z : L, bitL z = v → z ∈ R := by
        intro v hv
        refine AddSubgroup.closure_induction (p := fun v _ => ∀ z : L, bitL z = v → z ∈ R) ?_ ?_ ?_ ?_ hv
        · rintro w ⟨⟨_, ⟨g, rfl⟩⟩, mv, rfl⟩ z hz
          obtain ⟨y, rfl⟩ := hbitL_bij.2 mv
          have hzeq : z = ⟨g * y.1 * g⁻¹ * y.1⁻¹,
              L.mul_mem (Subgroup.Normal.conj_mem inferInstance y.1 y.2 g) (L.inv_mem y.2)⟩ := by
            apply hbitL_bij.1
            rw [hz, hbitL_comm g y]
          rw [hzeq]
          exact Subgroup.subset_closure ⟨g, y, rfl⟩
        · intro z hz
          have hzeq : z = 1 := hbitL_bij.1 (hz.trans hbitL_one.symm)
          rw [hzeq]; exact R.one_mem
        · intro u v _ _ hu hv z hz
          obtain ⟨x₁, hx₁⟩ := hbitL_bij.2 u
          obtain ⟨x₂, hx₂⟩ := hbitL_bij.2 v
          have hzeq : z = x₁ * x₂ := hbitL_bij.1 (by rw [hz, hbitL_mul, hx₁, hx₂])
          rw [hzeq]; exact R.mul_mem (hu x₁ hx₁) (hv x₂ hx₂)
        · intro u _ hu z hz
          obtain ⟨x₁, hx₁⟩ := hbitL_bij.2 u
          have hzeq : z = x₁⁻¹ := hbitL_bij.1 (by rw [hz, hbitL_inv, hx₁])
          rw [hzeq]; exact R.inv_mem (hu x₁ hx₁)
      exact hrev (bitL x) hx x rfl
  have hLR_card : Nat.card (L ⧸ R) = Nat.card (M ⧸ commSub S_grp M hM) := by
    let fQ : (L ⧸ R) →* Multiplicative (M ⧸ commSub S_grp M hM) :=
      QuotientGroup.lift R
        { toFun := fun x => Multiplicative.ofAdd (QuotientAddGroup.mk' (commSub S_grp M hM) (bitL x))
          map_one' := by
            have h1 : bitL 1 = 0 := Subtype.ext (funext fun q => by change bit (toK 1) q = 0; simp [bit, toK])
            rw [h1, map_zero]; rfl
          map_mul' := fun a b => by rw [hbitL_mul, map_add]; rfl }
        (fun x hx => by
          rw [MonoidHom.mem_ker]
          change Multiplicative.ofAdd (QuotientAddGroup.mk' (commSub S_grp M hM) (bitL x)) = Multiplicative.ofAdd 0
          congr 1; exact (QuotientAddGroup.eq_zero_iff _).mpr ((hR_iff x).mp hx))
    let gQ : (L ⧸ R) → (M ⧸ commSub S_grp M hM) := fun q => Multiplicative.toAdd (fQ q)
    refine Nat.card_congr (Equiv.ofBijective gQ ⟨?_, ?_⟩)
    · intro q₁ q₂ h
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective R q₁
      obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective R q₂
      have h0 : QuotientAddGroup.mk' (commSub S_grp M hM) (bitL x₁) =
          QuotientAddGroup.mk' (commSub S_grp M hM) (bitL x₂) := h
      have hdiff : bitL (x₁⁻¹ * x₂) ∈ commSub S_grp M hM := by
        rw [hbitL_mul]
        have hinv' : bitL x₁⁻¹ = -bitL x₁ := by
          apply Subtype.ext; funext q
          have hi : toK x₁⁻¹ = (toK x₁)⁻¹ := Subtype.ext rfl
          change bit (toK x₁⁻¹) q = -(bit (toK x₁) q)
          rw [hi, hK_inv]; exact (zmod2_neg_eq_self (bit (toK x₁) q)).symm
        rw [hinv', neg_add_eq_sub, ← QuotientAddGroup.eq_zero_iff]
        change QuotientAddGroup.mk' (commSub S_grp M hM) (bitL x₂ - bitL x₁) = 0
        rw [map_sub, h0, sub_self]
      exact QuotientGroup.eq.mpr ((hR_iff _).mpr hdiff)
    · intro y
      obtain ⟨mv, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      obtain ⟨x, rfl⟩ := hbitL_bij.2 mv
      exact ⟨QuotientGroup.mk' R x, rfl⟩


  have combine (b c : ℕ) (hc : Generates (G := S_grp) c) (hbc : b + c ≤ budget)
      (hbound : Nat.card (M ⧸ commSub S_grp M hM) ≤ 2 ^ b) :
      Generates (G := G) (budget) := by
    obtain ⟨T₂, hT₂gen, hT₂card⟩ := hc
    have hQcomm : ∀ x y : L ⧸ R, x * y = y * x := by
      intro x y
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective R x
      obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective R y
      rw [← map_mul, ← map_mul, hL_comm u v]
    obtain ⟨U, hUcard, hUgen⟩ :=
      exists_finset_gen_comm_of_card_le_two_pow b (L ⧸ R) hQcomm (hLR_card ▸ hbound)
    let liftL : (L ⧸ R) → G := fun q => ((QuotientGroup.mk'_surjective R q).choose).1
    let T₁ : Finset G := U.image liftL
    have hT₁sub : (T₁ : Set G) ⊆ (L : Set G) := by
      intro g hg
      simp only [T₁, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hg
      obtain ⟨q, _, rfl⟩ := hg
      exact (QuotientGroup.mk'_surjective R q).choose.2
    have hT₁gen : Subgroup.normalClosure (T₁ : Set G) = L := by
      apply normalClosure_eq_of_comm_quotient h2 L R le_rfl T₁ hT₁sub
      rw [eq_top_iff, ← hUgen, Subgroup.closure_le]
      intro q hq
      refine ⟨(QuotientGroup.mk'_surjective R q).choose, ?_,
        (QuotientGroup.mk'_surjective R q).choose_spec⟩
      exact Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_image_of_mem liftL hq))
    have htopmap : E.map π = ⊤ := Subgroup.map_top_of_surjective _ hπ
    have hT₂sub : (T₂ : Set S_grp) ⊆ (E.map π : Set S_grp) := by simp [htopmap]
    obtain ⟨T, _, hTcard, hTgen⟩ :=
      exists_normalClosure_of_quotient E K π hπ hker hT₁sub hT₁gen hT₂sub
        (hT₂gen.trans htopmap.symm)
    exact ⟨T, hTgen, hTcard.trans ((Nat.add_le_add
      (Finset.card_image_le.trans hUcard) hT₂card).trans hbc)⟩
  obtain ⟨b, c, hc, hbc, hbound⟩ := half Orb hcardOrb S_grp hS2 hSt M hM
  exact combine b c hc hbc hbound

private theorem abelian_generates {α : Type} [Fintype α] [Nonempty α]
    (S : Subgroup (Equiv.Perm α)) (ht : MulAction.IsPretransitive S α)
    (hab : commutator S = ⊥) {k : ℕ} (hcard : Fintype.card α = 2 ^ k) :
    Generates (G := S) k := by
  have hall : ∀ x y : S, x * y = y * x := commutator_eq_bot_iff.mp hab
  obtain ⟨T, hTcard, hTgen⟩ := exists_finset_gen_comm_of_card_le_two_pow k S hall
    (by rw [abelian_transitive_card_eq S hab ht, hcard])
  exact ⟨T, top_unique (hTgen ▸ Subgroup.closure_le_normalClosure), hTcard⟩

private theorem two_point_abelian {α : Type} [Fintype α] (hcard : Fintype.card α = 2)
    (S : Subgroup (Equiv.Perm α)) : commutator S = ⊥ := by
  have hperm : Nat.card (Equiv.Perm α) = 2 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, hcard]
    decide +kernel
  have hdvd : Nat.card S ∣ 2 := hperm ▸ Subgroup.card_subgroup_dvd_card S
  have : IsCyclic S := isCyclic_of_card_dvd_prime (p := 2) hdvd
  let _ : CommGroup S := IsCyclic.commGroup
  exact commutator_eq_bot_iff.mpr (fun x y => mul_comm x y)

private def smallLimit : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | _ => 10

private theorem small_rank (hModule : H3) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ (α : Type) [Fintype α], Fintype.card α = 2 ^ k →
      ∀ (G : Subgroup (Equiv.Perm α)), IsPGroup 2 G → MulAction.IsPretransitive G α →
        Generates (G := G) (smallLimit k) := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk1 hk5 α _ hα G hp ht
    by_cases h0 : k = 0
    · subst k
      have hcard : Fintype.card α = 2 := hα
      have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      exact abelian_generates G ht (two_point_abelian hcard G) hα
    have hk : 1 ≤ k := by omega
    have hk4 : k ≤ 4 := by omega
    have h4 : 4 ≤ Fintype.card α := by
      rw [hα]
      exact Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (show 2 ≤ k + 1 by omega)
    apply pair_budget G hp ht (by omega)
    intro β _ hβ S hpS htS M hM
    have hB : Fintype.card β = 2 ^ k := by
      rw [hα, pow_succ, mul_comm (2 ^ k) 2] at hβ
      omega
    have hB2 : 2 ≤ Fintype.card β := by omega
    by_cases hab : commutator S = ⊥
    · have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
      refine ⟨abelianLimit (Fintype.card β), k, abelian_generates S htS hab hB, ?_,
        (hModule β hB2 S hpS htS M hM).2 hab⟩
      rw [hB]
      interval_cases k <;> decide +kernel
    · have hk2 : 2 ≤ k := by
        by_contra! hh
        have he : k = 1 := by omega
        subst k
        exact hab (two_point_abelian hB S)
      have hB4 : 4 ≤ Fintype.card β := by
        rw [hB]
        exact Nat.pow_le_pow_right (by decide +kernel : 0 < 2) hk2
      refine ⟨Fintype.card β / 4, smallLimit k, ih hk (by omega) β hB S hpS htS, ?_,
        (hModule β hB2 S hpS htS M hM).1 hab hB4⟩
      rw [hB]
      interval_cases k <;> decide +kernel

private theorem inductive_bound (hNine : H1) (hAbelian32 : H2) (hModule : H3) (hTen : H4) :
    ∀ (m : ℕ) (α : Type) [Fintype α], Fintype.card α = m → 32 < m →
      ∀ (G : Subgroup (Equiv.Perm α)), IsPGroup 2 G → MulAction.IsPretransitive G α →
        Generates (G := G) (m / 4) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ hcard hm G h2 ht
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨k, hk⟩ := card_perm_orbit_two_pow G h2 ht
    rw [hcard] at hk
    have hk6 : 6 ≤ k := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (show k ≤ 5 by omega)
      omega
    have hm64 : 64 ≤ m := by
      rw [hk]
      exact Nat.pow_le_pow_right (by decide +kernel : 0 < 2) hk6
    apply pair_budget G h2 ht (by omega)
    intro β _ hB S hp hs M hM
    rw [hcard] at hB
    have hB32 : 32 ≤ Fintype.card β := by omega
    have hmod := hModule β (by omega) S hp hs M hM
    by_cases hab : commutator S = ⊥
    · have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨r, hr⟩ := card_perm_orbit_two_pow S hp hs
      have hgen := abelian_generates S hs hab hr
      by_cases h32 : Fintype.card β = 32
      · have hr5 : r = 5 := Nat.pow_right_injective (by decide +kernel : 2 ≤ 2) (hr.symm.trans h32)
        subst r
        exact ⟨11, 5, hgen, by omega, hAbelian32 β h32 S hp hs hab M hM⟩
      · have hr6 : 6 ≤ r := by
          by_contra! h
          have hh := Nat.pow_le_pow_right (by decide +kernel : 0 < 2) (show r ≤ 5 by omega)
          omega
        refine ⟨abelianLimit (Fintype.card β), r, hgen, ?_, hmod.2 hab⟩
        have hh := abelian_budget r hr6
        rw [← hr] at hh
        simp only [abelianLimit, if_neg (by omega : ¬ Fintype.card β < 8)]
        omega
    · by_cases h32 : Fintype.card β = 32
      · by_cases h8 : Generates (G := S) 8
        · exact ⟨8, 8, h8, by omega, by simpa [h32] using hmod.1 hab (by omega)⟩
        · by_cases h9 : Generates (G := S) 9
          · exact ⟨7, 9, h9, by omega, hNine β h32 S hp hs hab h8 h9 M hM⟩
          · have h10 := small_rank hModule 5 (by decide +kernel) (by decide +kernel) β h32 S hp hs
            exact ⟨6, 10, h10, by omega, hTen β h32 S hp hs hab h9 M hM⟩
      · have hgen := ih (Fintype.card β) (by omega) β rfl (by omega) S hp hs
        exact ⟨_, _, hgen, by omega, hmod.1 hab (by omega)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hn G hp ht
  obtain ⟨T, hgen, hcard⟩ := inductive_bound h1 h2 h3 h4 n (Fin n) (Fintype.card_fin n) hn G hp ht
  exact ⟨T, hgen, by omega⟩

end

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1_H4_R1_H1_R1
