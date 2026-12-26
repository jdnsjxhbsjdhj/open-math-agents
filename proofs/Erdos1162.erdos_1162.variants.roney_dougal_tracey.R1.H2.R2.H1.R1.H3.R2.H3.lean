import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Bounded-degree subdirect product count for p = 3 (Roney-Dougal and Tracey, arXiv:2503.05416,
Proposition 7.6). The first part counts the 3-subgroups of S_m whose orbits have fewer than C
points. The last part embeds a product of 3-groups of degree below C in S_m, where m is the sum
of the degrees; each subgroup of the product then has orbits below C.
-/

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H3

open Finset

/- --- Part A: Normal-closure generation implies generation for finite p-groups -/

private theorem closure_eq_top_of_normalClosure_eq_top {p : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] [Finite H] (hH : IsPGroup p H)
    {S : Set H} (hnc : Subgroup.normalClosure S = ⊤) :
    Subgroup.closure S = ⊤ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  by_contra hne
  let K : Subgroup H := Subgroup.closure S
  let cand : Finset (Subgroup H) :=
    Finset.univ.filter (fun M : Subgroup H => K ≤ M ∧ M ≠ ⊤)
  have hKmem : K ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hne⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cand (fun M => Fintype.card M) ⟨K, hKmem⟩
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hMmem
  rcases hMmem with ⟨hKM, hMtop⟩
  have : Group.IsNilpotent H := hH.isNilpotent
  have hncCond : NormalizerCondition H := Group.normalizerCondition_of_isNilpotent
  have hMltTop : M < ⊤ := lt_top_iff_ne_top.mpr hMtop
  have hMltNorm : M < Subgroup.normalizer (M : Set H) := hncCond M hMltTop
  have hNormTop : Subgroup.normalizer (M : Set H) = ⊤ := by
    by_contra hnt
    have hNormMem : Subgroup.normalizer (M : Set H) ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hKM.trans Subgroup.le_normalizer, hnt⟩
    have hcardLe : Fintype.card (Subgroup.normalizer (M : Set H)) ≤ Fintype.card M :=
      hMmax (Subgroup.normalizer (M : Set H)) hNormMem
    obtain ⟨x, hxNorm, hxM⟩ := SetLike.exists_of_lt hMltNorm
    let emb : M ↪ Subgroup.normalizer (M : Set H) := ⟨fun y => ⟨y.1, Subgroup.le_normalizer y.2⟩,
      fun y₁ y₂ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxNorm⟩ : Subgroup.normalizer (M : Set H)) ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxM (hyx' ▸ hy)
    have hcardLt : Fintype.card M < Fintype.card (Subgroup.normalizer (M : Set H)) :=
      Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp hNormTop
  have hSsubM : S ⊆ (M : Set H) := Subgroup.subset_closure.trans hKM
  have hncLeM : Subgroup.normalClosure S ≤ M := Subgroup.normalClosure_le_normal hSsubM
  rw [hnc] at hncLeM
  exact hMtop (top_le_iff.mp hncLeM)

/- --- Part B: Normal-generation subadditivity across a normal subgroup -/

private theorem exists_normalClosure_of_quotient {G S : Type*} [Group G] [Group S]
    (E K : Subgroup G) [hEN : E.Normal] [K.Normal]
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
    intro s hs
    simp only [lift, dif_pos hs]
    exact hs.choose_spec.1
  have hlift_map : ∀ s ∈ (E.map π : Subgroup S), π (lift s) = s := by
    intro s hs
    simp only [lift, dif_pos hs]
    exact hs.choose_spec.2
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
    have hT₁subL : (T₁ : Set G) ⊆ (L : Set G) := by
      intro g hg
      exact Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_union_left _ hg))
    have hEK_le_L : E ⊓ K ≤ L := by
      rw [← hT₁gen]
      exact Subgroup.normalClosure_le_normal hT₁subL
    have : (L.map π).Normal := Subgroup.Normal.map inferInstance π hπ
    have hT₂subLmap : (T₂ : Set S) ⊆ (L.map π : Subgroup S) := by
      intro s hs
      have hmemE := hT₂sub hs
      have hmemT : lift s ∈ T₁ ∪ T₂.image lift :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem lift hs)
      have hmemL : lift s ∈ L := Subgroup.subset_normalClosure (Finset.mem_coe.mpr hmemT)
      exact ⟨lift s, hmemL, hlift_map s hmemE⟩
    have hEmap_le_Lmap : E.map π ≤ L.map π := by
      rw [← hT₂gen]
      exact Subgroup.normalClosure_le_normal hT₂subLmap
    refine le_antisymm hLE ?_
    intro e he
    have hπe : π e ∈ L.map π := hEmap_le_Lmap ⟨e, he, rfl⟩
    obtain ⟨l, hlL, hlπ⟩ := hπe
    have hlE : l ∈ E := hLE hlL
    have heK : e * l⁻¹ ∈ K := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hlπ, mul_inv_cancel]
    have heE : e * l⁻¹ ∈ E := E.mul_mem he (E.inv_mem hlE)
    have heEK : e * l⁻¹ ∈ L := hEK_le_L ⟨heE, heK⟩
    have heL : (e * l⁻¹) * l ∈ L := L.mul_mem heEK hlL
    simpa [mul_assoc] using heL

/- --- Part E: Counting subgroups of elementary abelian p-groups -/

private theorem weierstrass_prod_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    have ha0s : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have ha1s : ∀ j ∈ s, a j ≤ 1 := fun j hj => ha1 j (Finset.mem_insert_of_mem hj)
    have ihs := ih ha0s ha1s
    have hai0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    have hai1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self i s)
    have hsum0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha0s
    rw [Finset.sum_insert his, Finset.prod_insert his]
    have h1 : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
      mul_le_mul_of_nonneg_left ihs (sub_nonneg.mpr hai1)
    have h2 : 1 - (a i + ∑ j ∈ s, a j) ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by
      nlinarith [mul_nonneg hai0 hsum0]
    exact h2.trans h1

private theorem linearIndependent_finSnoc_field {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m : ℕ} (v : Fin m → V) (x : V)
    (hli : LinearIndependent K v) (hx : x ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (Fin.snoc v x) := by
  refine LinearIndependent.finSnoc' v x hli ?_
  intro c y hy hcy
  by_contra hc
  have hinv : x = (-c⁻¹) • y := by
    have hcx : c • x = -y := eq_neg_of_add_eq_zero_left hcy
    calc x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • (-y) := by rw [hcx]
      _ = (-c⁻¹) • y := by rw [smul_neg, neg_smul]
  exact hx (hinv ▸ Submodule.smul_mem _ _ hy)

private theorem card_linearIndependent_ge {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    {r k : ℕ} (hdim : Module.finrank (ZMod p) V = r) (hkr : k ≤ r) :
    ∏ i ∈ Finset.range k, (p ^ r - p ^ i) ≤
      Nat.card {b : Fin k → V // LinearIndependent (ZMod p) b} := by
  classical
  have hcardV : Fintype.card V = p ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card, hdim]
  induction k with
  | zero =>
    have : Nonempty {b : Fin 0 → V // LinearIndependent (ZMod p) b} :=
      ⟨⟨Fin.elim0, linearIndependent_empty_type⟩⟩
    rw [Nat.card_eq_fintype_card]
    simp
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_lt hkr
    have ihk := ih hk_le
    rw [Nat.card_eq_fintype_card] at ihk
    let Choice (b : {b : Fin k → V // LinearIndependent (ZMod p) b}) :=
      {x : V // x ∉ Submodule.span (ZMod p) (Set.range b.1)}
    let g : (Σ b : {b : Fin k → V // LinearIndependent (ZMod p) b}, Choice b) →
        {b : Fin (k + 1) → V // LinearIndependent (ZMod p) b} :=
      fun ⟨b, x⟩ => ⟨Fin.snoc b.1 x.1, linearIndependent_finSnoc_field b.1 x.1 b.2 x.2⟩
    have hgInj : Function.Injective g := by
      rintro ⟨⟨b₁, hb₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨b₂, hb₂⟩, ⟨x₂, hx₂⟩⟩ h
      have hfn : (g ⟨⟨b₁, hb₁⟩, ⟨x₁, hx₁⟩⟩).1 = (g ⟨⟨b₂, hb₂⟩, ⟨x₂, hx₂⟩⟩).1 :=
        congrArg Subtype.val h
      change @Fin.snoc k (fun _ => V) b₁ x₁ = @Fin.snoc k (fun _ => V) b₂ x₂ at hfn
      have hb : b₁ = b₂ := by
        ext i
        have := congrFun hfn i.castSucc
        simpa [Fin.snoc_castSucc] using this
      have hx : x₁ = x₂ := by
        have h1 := congrFun hfn (Fin.last k)
        simp only [Fin.snoc_last] at h1
        exact h1
      subst hb
      subst hx
      rfl
    have hchoice : ∀ b : {b : Fin k → V // LinearIndependent (ZMod p) b},
        p ^ r - p ^ k ≤ Fintype.card (Choice b) := by
      intro b
      let S := Submodule.span (ZMod p) (Set.range b.1)
      have hfinS : Module.finrank (ZMod p) S = k := by
        rw [finrank_span_eq_card b.2, Fintype.card_fin]
      have hcardS : Fintype.card S = p ^ k := by
        rw [Module.card_eq_pow_finrank (K := ZMod p) (V := S), ZMod.card, hfinS]
      have hCompl : Fintype.card (Choice b) + Fintype.card S = Fintype.card V := by
        have e : Choice b ⊕ S ≃ V :=
          { toFun := fun z => match z with | .inl x => x.1 | .inr y => y.1
            invFun := fun v => if hv : v ∈ S then .inr ⟨v, hv⟩ else .inl ⟨v, hv⟩
            left_inv := fun z => by
              cases z with
              | inl x => simp [S, x.2]
              | inr y => simp [S, y.2]
            right_inv := fun v => by
              by_cases hv : v ∈ S <;> simp [hv] }
        rw [← Fintype.card_sum, Fintype.card_congr e]
      rw [hcardS, hcardV] at hCompl
      omega
    calc ∏ i ∈ Finset.range (k + 1), (p ^ r - p ^ i)
        = (∏ i ∈ Finset.range k, (p ^ r - p ^ i)) * (p ^ r - p ^ k) :=
          Finset.prod_range_succ _ k
      _ ≤ Fintype.card {b : Fin k → V // LinearIndependent (ZMod p) b} * (p ^ r - p ^ k) :=
          Nat.mul_le_mul_right _ ihk
      _ = ∑ _ : {b : Fin k → V // LinearIndependent (ZMod p) b}, (p ^ r - p ^ k) := by
          simp [Finset.sum_const]
      _ ≤ ∑ b : {b : Fin k → V // LinearIndependent (ZMod p) b}, Fintype.card (Choice b) :=
          Finset.sum_le_sum (fun b _ => hchoice b)
      _ = Fintype.card (Σ b : {b : Fin k → V // LinearIndependent (ZMod p) b}, Choice b) :=
          (Fintype.card_sigma).symm
      _ ≤ Fintype.card {b : Fin (k + 1) → V // LinearIndependent (ZMod p) b} :=
          Fintype.card_le_of_injective g hgInj
      _ = Nat.card {b : Fin (k + 1) → V // LinearIndependent (ZMod p) b} :=
          (Nat.card_eq_fintype_card).symm

private theorem card_subgroups_weighted_elem_abelian_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (t k : ℕ) (B : ℝ)
    (hB : ∀ r : Fin (t + 1), ((r.val * (t - r.val) + (t - r.val) * k : ℕ) : ℝ) ≤ B) :
    (Nat.card (Σ H : Subgroup (Multiplicative (Fin t → ZMod p)),
        (Fin k → Multiplicative (Fin t → ZMod p) ⧸ H)) : ℝ) ≤
      2 * (t + 1 : ℝ) * (p : ℝ) ^ B := by
  classical
  let W := Fin t → ZMod p
  let toSubmod : Subgroup (Multiplicative W) → Submodule (ZMod p) W := fun H =>
    { carrier := {w : W | Multiplicative.ofAdd w ∈ H}
      add_mem' := fun ha hb => H.mul_mem ha hb
      zero_mem' := H.one_mem
      smul_mem' := fun a x hx => by
        change Multiplicative.ofAdd (a • x) ∈ H
        have hns : a.val • x = a • x := by
          ext i
          change a.val • x i = a * x i
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [← hns, ofAdd_nsmul]
        exact H.pow_mem hx a.val }
  have htoInj : Function.Injective toSubmod := by
    intro H₁ H₂ h
    ext x
    have hx : Multiplicative.toAdd x ∈ toSubmod H₁ ↔ Multiplicative.toAdd x ∈ toSubmod H₂ := by
      rw [h]
    simpa [toSubmod] using hx
  have hquot_card : ∀ H : Subgroup (Multiplicative W),
      Nat.card (Multiplicative W ⧸ H) = p ^ (t - Module.finrank (ZMod p) (toSubmod H)) := by
    intro H
    let V := toSubmod H
    let eH : H ≃ V :=
      { toFun := fun ⟨x, hx⟩ => ⟨Multiplicative.toAdd x, by simpa [V, toSubmod] using hx⟩
        invFun := fun ⟨v, hv⟩ => ⟨Multiplicative.ofAdd v, hv⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcardH : Nat.card H = p ^ Module.finrank (ZMod p) V := by
      rw [Nat.card_congr eH, Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card]
    have hcardG : Nat.card (Multiplicative W) = p ^ t := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hrle : Module.finrank (ZMod p) V ≤ t := by
      have := Submodule.finrank_le V
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      exact this
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [hcardG, hcardH] at hlag
    have hpow : p ^ (t - Module.finrank (ZMod p) V) * p ^ Module.finrank (ZMod p) V = p ^ t := by
      rw [← pow_add, Nat.sub_add_cancel hrle]
    have hpos : 0 < p ^ Module.finrank (ZMod p) V := pow_pos hp.out.pos _
    exact Nat.eq_of_mul_eq_mul_right hpos (hlag.symm.trans hpow.symm)
  have hfun_card : ∀ H : Subgroup (Multiplicative W),
      Nat.card (Fin k → Multiplicative W ⧸ H) =
        p ^ ((t - Module.finrank (ZMod p) (toSubmod H)) * k) := by
    intro H
    let _ : Fintype (Multiplicative W ⧸ H) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, hquot_card H, ← pow_mul]
  let _ : ∀ H : Subgroup (Multiplicative W), Fintype (Fin k → Multiplicative W ⧸ H) :=
    fun _ => Fintype.ofFinite _
  let _ : Fintype (Subgroup (Multiplicative W)) := Fintype.ofFinite _
  have hsum_le :
      Nat.card (Σ H : Subgroup (Multiplicative W), (Fin k → Multiplicative W ⧸ H)) ≤
      ∑ V : Submodule (ZMod p) W, p ^ ((t - Module.finrank (ZMod p) V) * k) := by
    have h1 : Nat.card (Σ H : Subgroup (Multiplicative W), (Fin k → Multiplicative W ⧸ H)) =
        ∑ H : Subgroup (Multiplicative W), p ^ ((t - Module.finrank (ZMod p) (toSubmod H)) * k) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [← Nat.card_eq_fintype_card, hfun_card H]
    rw [h1]
    have himg : ∑ H : Subgroup (Multiplicative W), p ^ ((t - Module.finrank (ZMod p) (toSubmod H)) * k) =
        ∑ V ∈ (Finset.univ : Finset (Subgroup (Multiplicative W))).image toSubmod,
          p ^ ((t - Module.finrank (ZMod p) V) * k) := by
      rw [Finset.sum_image (fun _ _ _ _ h => htoInj h)]
    rw [himg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsig : ∀ (r₁ r₂ : Fin (t + 1)) (hr : r₁ = r₂) (V : Submodule (ZMod p) W)
      (h₁ : Module.finrank (ZMod p) V = r₁.val) (h₂ : Module.finrank (ZMod p) V = r₂.val),
      (⟨r₁, ⟨V, h₁⟩⟩ :
        Σ r : Fin (t + 1), {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val}) =
      ⟨r₂, ⟨V, h₂⟩⟩ := by
    rintro r₁ _ rfl V h₁ h₂
    rfl
  let equivRank : Submodule (ZMod p) W ≃
      Σ r : Fin (t + 1), {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} :=
    { toFun := fun V => ⟨⟨Module.finrank (ZMod p) V, Nat.lt_succ_of_le (by
          have := Submodule.finrank_le V
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
          exact this)⟩, ⟨V, rfl⟩⟩
      invFun := fun ⟨_, V⟩ => V.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨r, ⟨V, hV⟩⟩ => hsig _ r (Fin.ext hV) V rfl hV }
  have hsumRank : ∑ V : Submodule (ZMod p) W, p ^ ((t - Module.finrank (ZMod p) V) * k) =
      ∑ r : Fin (t + 1),
        Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} *
          p ^ ((t - r.val) * k) := by
    rw [← Equiv.sum_comp equivRank.symm]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ V : {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val},
        p ^ ((t - Module.finrank (ZMod p) (equivRank.symm ⟨r, V⟩)) * k) =
          p ^ ((t - r.val) * k) := by
      intro V; dsimp [equivRank]; rw [V.2]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hperRank : ∀ r : Fin (t + 1),
      (Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} : ℝ) *
        ((p ^ ((t - r.val) * k) : ℕ) : ℝ) ≤
        2 * (p : ℝ) ^ B := by
    intro r
    let RType := {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val}
    let Fiber (V : RType) := {b : Fin r.val → V.1 // LinearIndependent (ZMod p) b}
    let inj : (Σ V : RType, Fiber V) → (Fin r.val → W) :=
      fun ⟨_, b⟩ i => (b.1 i : W)
    have hinj : Function.Injective inj := by
      rintro ⟨⟨V₁, hV₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨V₂, hV₂⟩, ⟨b₂, hb₂⟩⟩ hfn
      dsimp [inj] at hfn
      have hspan : ∀ (V : Submodule (ZMod p) W) (hV : Module.finrank (ZMod p) V = r.val)
          (b : Fin r.val → V) (hb : LinearIndependent (ZMod p) b),
          Submodule.span (ZMod p) (Set.range fun i => (b i : W)) = V := by
        intro V hV b hb
        have htop : Submodule.span (ZMod p) (Set.range b) = ⊤ :=
          LinearIndependent.span_eq_top_of_card_eq_finrank' hb (by rw [Fintype.card_fin, hV])
        have hmap : Submodule.span (ZMod p) (Set.range fun i => (b i : W)) =
            (⊤ : Submodule (ZMod p) V).map V.subtype := by
          rw [← htop, Submodule.map_span]
          congr 1
          ext w
          simp
        simpa using hmap
      have hVeq : V₁ = V₂ := by
        rw [← hspan V₁ hV₁ b₁ hb₁, ← hspan V₂ hV₂ b₂ hb₂, hfn]
      subst hVeq
      have hbeq : b₁ = b₂ := by
        funext i
        exact Subtype.ext (congrFun hfn i)
      subst hbeq
      rfl
    have hleNat : Fintype.card RType * (∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i)) ≤
        p ^ (t * r.val) := by
      have hfib : ∀ V : RType, ∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i) ≤
          Fintype.card (Fiber V) :=
        fun V => by rw [← Nat.card_eq_fintype_card]; exact card_linearIndependent_ge V.2 le_rfl
      calc Fintype.card RType * (∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i))
          = ∑ _ : RType, (∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i)) := by
            simp [Finset.sum_const]
        _ ≤ ∑ V : RType, Fintype.card (Fiber V) := Finset.sum_le_sum (fun V _ => hfib V)
        _ = Fintype.card (Σ V : RType, Fiber V) := (Fintype.card_sigma).symm
        _ ≤ Fintype.card (Fin r.val → W) := Fintype.card_le_of_injective inj hinj
        _ = p ^ (t * r.val) := by
            rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              ZMod.card, ← pow_mul]
    let prodN := ∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i)
    have hprodReal : (1 / 2 : ℝ) * (p : ℝ) ^ (r.val * r.val) ≤ (prodN : ℝ) := by
      let a : ℕ → ℝ := fun j => (p : ℝ)⁻¹ ^ (j + 1)
      have ha0 : ∀ j ∈ Finset.range r.val, 0 ≤ a j := fun _ _ => by positivity
      have ha1 : ∀ j ∈ Finset.range r.val, a j ≤ 1 := by
        intro j _
        have hle1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        exact pow_le_one₀ (by positivity) hle1
      have hwei := weierstrass_prod_ge (Finset.range r.val) a ha0 ha1
      have hgeo : ∑ j ∈ Finset.range r.val, a j ≤ (1 / 2 : ℝ) := by
        have hsum_eq : ∑ j ∈ Finset.range r.val, a j * (p - 1 : ℝ) ≤ (p : ℝ)⁻¹ * p := by
          have htel : ∀ j, a j * ((p : ℝ) - 1) = (p : ℝ)⁻¹ ^ j - (p : ℝ)⁻¹ ^ (j + 1) := by
            intro j
            simp only [a, pow_succ]
            field_simp
          simp_rw [htel, Finset.sum_range_sub' (fun j => (p : ℝ)⁻¹ ^ j) r.val]
          simp only [pow_zero]
          have hinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ r.val := by positivity
          have hpp : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hpR.ne'
          linarith
        have hpm1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range r.val, a j := Finset.sum_nonneg ha0
        have hmul2 : 2 * ∑ j ∈ Finset.range r.val, a j ≤ (∑ j ∈ Finset.range r.val, a j) * ((p : ℝ) - 1) := by
          nlinarith
        rw [← Finset.sum_mul] at hsum_eq
        have hpp : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hpR.ne'
        linarith
      have hprod1m : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range r.val, (1 - a j) := by linarith
      have hcast : ∀ i ∈ Finset.range r.val,
          ((p ^ r.val - p ^ i : ℕ) : ℝ) = (p : ℝ) ^ r.val * (1 - (p : ℝ)⁻¹ ^ (r.val - i)) := by
        intro i hi
        have hir : i ≤ r.val := (Finset.mem_range.mp hi).le
        have hleN : p ^ i ≤ p ^ r.val := Nat.pow_le_pow_right hp.out.pos hir
        rw [Nat.cast_sub hleN, Nat.cast_pow, Nat.cast_pow]
        have hpow_eq : (p : ℝ) ^ i = (p : ℝ) ^ r.val * (p : ℝ)⁻¹ ^ (r.val - i) := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity)]
          rw [← pow_add, Nat.add_sub_cancel' hir]
        rw [hpow_eq]
        ring
      have hrew : (prodN : ℝ) = (p : ℝ) ^ (r.val * r.val) *
          ∏ i ∈ Finset.range r.val, (1 - (p : ℝ)⁻¹ ^ (r.val - i)) := by
        simp only [prodN, Nat.cast_prod]
        rw [Finset.prod_congr rfl hcast, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range, ← pow_mul]
      have href : ∏ i ∈ Finset.range r.val, (1 - (p : ℝ)⁻¹ ^ (r.val - i)) =
          ∏ j ∈ Finset.range r.val, (1 - a j) := by
        rw [← Finset.prod_range_reflect (fun j => 1 - (p : ℝ)⁻¹ ^ (j + 1)) r.val]
        refine Finset.prod_congr rfl ?_
        intro i hi
        have hil : i < r.val := Finset.mem_range.mp hi
        have hsub : r.val - 1 - i + 1 = r.val - i := by omega
        simp only [hsub]
      rw [hrew, href]
      calc (1 / 2 : ℝ) * (p : ℝ) ^ (r.val * r.val)
          = (p : ℝ) ^ (r.val * r.val) * (1 / 2 : ℝ) := by ring
        _ ≤ (p : ℝ) ^ (r.val * r.val) * ∏ j ∈ Finset.range r.val, (1 - a j) :=
          mul_le_mul_of_nonneg_left hprod1m (by positivity)
    have hleReal : (Fintype.card RType : ℝ) * (prodN : ℝ) ≤ (p : ℝ) ^ (t * r.val) := by
      exact_mod_cast hleNat
    have hdiv : (Fintype.card RType : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (r.val * r.val)) ≤
        (p : ℝ) ^ (t * r.val) := by
      calc _ ≤ (Fintype.card RType : ℝ) * (prodN : ℝ) :=
            mul_le_mul_of_nonneg_left hprodReal (Nat.cast_nonneg _)
        _ ≤ _ := hleReal
    have hrle : r.val ≤ t := Nat.lt_succ_iff.mp r.2
    have hexp_diff : t * r.val = r.val * r.val + r.val * (t - r.val) := by
      have : r.val + (t - r.val) = t := Nat.add_sub_cancel' hrle
      nlinarith
    rw [hexp_diff, pow_add] at hdiv
    have hprrPos : (0 : ℝ) < (p : ℝ) ^ (r.val * r.val) := by positivity
    have hstep1 : (Fintype.card RType : ℝ) * (1 / 2 : ℝ) ≤ (p : ℝ) ^ (r.val * (t - r.val)) := by
      nlinarith [mul_le_mul_of_nonneg_right hdiv (inv_pos.mpr hprrPos).le,
        inv_mul_cancel₀ hprrPos.ne']
    have hcardR : (Fintype.card RType : ℝ) ≤ 2 * (p : ℝ) ^ (r.val * (t - r.val)) := by linarith
    calc (Fintype.card RType : ℝ) * ((p ^ ((t - r.val) * k) : ℕ) : ℝ)
        ≤ (2 * (p : ℝ) ^ (r.val * (t - r.val))) * (p : ℝ) ^ ((t - r.val) * k) := by
          rw [Nat.cast_pow]
          exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = 2 * (p : ℝ) ^ (r.val * (t - r.val) + (t - r.val) * k) := by
          rw [mul_assoc, ← pow_add]
      _ = 2 * (p : ℝ) ^ ((r.val * (t - r.val) + (t - r.val) * k : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
      _ ≤ 2 * (p : ℝ) ^ B := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le hp1 (hB r)
  calc (Nat.card (Σ H : Subgroup (Multiplicative (Fin t → ZMod p)),
          (Fin k → Multiplicative (Fin t → ZMod p) ⧸ H)) : ℝ)
      ≤ ((∑ V : Submodule (ZMod p) W, p ^ ((t - Module.finrank (ZMod p) V) * k) : ℕ) : ℝ) := by
        exact_mod_cast hsum_le
    _ = ∑ r : Fin (t + 1),
          (Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} : ℝ) *
            ((p ^ ((t - r.val) * k) : ℕ) : ℝ) := by
        rw [hsumRank]; push_cast; rfl
    _ ≤ ∑ _ : Fin (t + 1), 2 * (p : ℝ) ^ B :=
        Finset.sum_le_sum (fun r _ => hperRank r)
    _ = 2 * (t + 1 : ℝ) * (p : ℝ) ^ B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/- --- Part C Helpers: Prime-order permutation subgroups and shift module generation -/

private theorem padicValNat_factorial_self {p : ℕ} [hp : Fact p.Prime] :
    padicValNat p (Nat.factorial p) = 1 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hmul : Nat.factorial p = p * Nat.factorial (p - 1) := (Nat.mul_factorial_pred hp0).symm
  have hnot : ¬ p ∣ Nat.factorial (p - 1) := by
    rw [hp.out.dvd_factorial]
    omega
  rw [hmul, padicValNat.mul hp0 (Nat.factorial_ne_zero _),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd hnot]

private theorem isPGroup_card_dvd_p_of_card_eq_p {p : ℕ} [hp : Fact p.Prime]
    {F : Type*} [Fintype F] [DecidableEq F] (hF : Fintype.card F = p)
    {K : Subgroup (Equiv.Perm F)} (hK : IsPGroup p K) :
    Nat.card K ∣ p := by
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hK
  have hdvd : Nat.card K ∣ Nat.card (Equiv.Perm F) := Subgroup.card_subgroup_dvd_card K
  rw [hr, Nat.card_eq_fintype_card (α := Equiv.Perm F), Fintype.card_perm, hF] at hdvd
  have hle : r ≤ padicValNat p (Nat.factorial p) :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero p)).mp hdvd
  rw [padicValNat_factorial_self] at hle
  rw [hr]
  simpa using Nat.pow_dvd_pow p hle

private theorem perm_prime_pow_fix {p : ℕ} [hp : Fact p.Prime] {α : Type*}
    (g : Equiv.Perm α) (hgp : g ^ p = 1) (x : α)
    {m : ℕ} (hm0 : 0 < m) (hmp : m < p) (hfix : (g ^ m) x = x) : g x = x := by
  let a : ZMod p := (m : ZMod p)
  have ha0 : a ≠ 0 := by
    intro h0
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    exact Nat.not_dvd_of_pos_of_lt hm0 hmp hdvd
  let d : ℕ := (a⁻¹).val
  have hmul : ((m * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simp only [Nat.cast_mul, Nat.cast_one, a, d, ZMod.natCast_zmod_val, mul_inv_cancel₀ ha0]
  have hmod : m * d % p = 1 % p := (ZMod.natCast_eq_natCast_iff' (m * d) 1 p).mp hmul
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt
  rw [h1mod] at hmod
  have hpow_eq : g ^ (m * d) = g := by
    have hdiv := Nat.div_add_mod (m * d) p
    rw [hmod] at hdiv
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul, pow_one]
  have hfixd : ∀ n : ℕ, ((g ^ m) ^ n) x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hhd := hfixd d
  rw [← pow_mul, hpow_eq] at hhd
  exact hhd

private theorem perm_prime_pow_inj_of_not_fix {p : ℕ} [hp : Fact p.Prime] {α : Type*}
    (g : Equiv.Perm α) (hgp : g ^ p = 1) (x : α) (hnfx : g x ≠ x) :
    Function.Injective (fun z : ZMod p => (g ^ z.val) x) := by
  intro z₁ z₂ hz
  dsimp only at hz
  by_contra hne
  rcases lt_or_gt_of_ne (fun hv => hne ((@ZMod.val_injective p) hv)) with hlt | hgt
  · have hdiff : (g ^ (z₂.val - z₁.val)) x = x := by
      apply (g ^ z₁.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hz]
    exact hnfx (perm_prime_pow_fix g hgp x (Nat.sub_pos_of_lt hlt)
      (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt z₂)) hdiff)
  · have hdiff : (g ^ (z₁.val - z₂.val)) x = x := by
      apply (g ^ z₂.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hz]
    exact hnfx (perm_prime_pow_fix g hgp x (Nat.sub_pos_of_lt hgt)
      (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt z₁)) hdiff)

private theorem perm_p_transitive_cyclic {p : ℕ} [hp : Fact p.Prime]
    {F : Type*} [Fintype F] [DecidableEq F] (hF : Fintype.card F = p)
    {H : Subgroup (Equiv.Perm F)} (hH : IsPGroup p H) (htrans : MulAction.IsPretransitive H F) :
    Nat.card H = p ∧ IsCyclic H ∧
      ∃ c : H, Subgroup.zpowers c = ⊤ ∧ orderOf c = p ∧
        ∀ x : F, Function.Bijective (fun z : ZMod p => (c.1 ^ z.val) x) := by
  have hdvd : Nat.card H ∣ p := isPGroup_card_dvd_p_of_card_eq_p hF hH
  have hneBot : H ≠ ⊥ := by
    intro hbot
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hF ▸ hp.out.pos : 0 < Fintype.card F)
    have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (hF ▸ hp.out.one_lt)
    obtain ⟨y, hy⟩ := exists_ne x₀
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x₀ y
    have hmem : h.1 ∈ (⊥ : Subgroup (Equiv.Perm F)) := hbot ▸ h.2
    have hh1 : h = 1 := Subtype.ext (Subgroup.mem_bot.mp hmem)
    rw [hh1, one_smul] at hh
    exact hy hh.symm
  have hgt1 : 1 < Nat.card H := by
    rw [Finite.one_lt_card_iff_nontrivial]
    obtain ⟨h, hh⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hneBot
    exact ⟨⟨h, 1, hh⟩⟩
  have hcardH : Nat.card H = p := (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
  have hcyc : IsCyclic H := isCyclic_of_prime_card hcardH
  obtain ⟨c, hcOrd⟩ := hcyc.exists_ofOrder_eq_natCard
  rw [hcardH] at hcOrd
  have hzp : Subgroup.zpowers c = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hcOrd, hcardH]
  have hcp : c.1 ^ p = 1 := by
    have : c ^ p = 1 := hcOrd ▸ pow_orderOf_eq_one c
    exact congrArg Subtype.val this
  refine ⟨hcardH, hcyc, c, hzp, hcOrd, ?_⟩
  intro x
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card, hF]⟩
  apply perm_prime_pow_inj_of_not_fix c.1 hcp x
  intro hfix
  have hfixPow : ∀ n : ℕ, (c.1 ^ n) x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hfixInt : ∀ n : ℤ, (c.1 ^ n) x = x := by
    intro n
    cases n with
    | ofNat m => simpa using hfixPow m
    | negSucc m =>
      have : (c.1 ^ (m + 1)) x = x := hfixPow (m + 1)
      apply (c.1 ^ (m + 1)).injective
      rw [← Equiv.Perm.mul_apply, zpow_negSucc, mul_inv_cancel, Equiv.Perm.one_apply, this]
  have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (hF ▸ hp.out.one_lt)
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x y
  have hmem : h ∈ Subgroup.zpowers c := hzp ▸ Subgroup.mem_top h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hval : h.1 = c.1 ^ n := by rw [← hn]; rfl
  change h.1 x = y at hh
  rw [hval, hfixInt n] at hh
  exact hy hh.symm

private theorem module_shift_gen {p : ℕ} [hp : Fact p.Prime]
    {B : Type*} [Fintype B] [DecidableEq B]
    (z : Equiv.Perm B) (hzp : z ^ p = 1) (_hnfp : ∀ b : B, z b ≠ b)
    (W : Submodule (ZMod p) (B → ZMod p))
    (hWinv : ∀ w ∈ W, (fun b => w (z⁻¹ b)) ∈ W) :
    ∃ (T : Finset W), T.card ≤ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers z) B) ∧
      Submodule.span (ZMod p)
        {u : W | ∃ w ∈ T, ∃ r < p, u.1 = (fun b => w.1 ((z⁻¹ ^ r) b))} = ⊤ := by
  classical
  let S_op : (B → ZMod p) →ₗ[ZMod p] (B → ZMod p) :=
    { toFun := fun f b => f (z⁻¹ b)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hS_pow : ∀ (r : ℕ) (f : B → ZMod p) (b : B), (S_op ^ r) f b = f ((z⁻¹ ^ r) b) := by
    intro r
    induction r with
    | zero => intro f b; simp
    | succ r ih =>
      intro f b
      rw [pow_succ', Module.End.mul_apply]
      change ((S_op ^ r) f) (z⁻¹ b) = f ((z⁻¹ ^ (r + 1)) b)
      rw [ih f (z⁻¹ b), pow_succ, Equiv.Perm.mul_apply]
  have hSp : S_op ^ p = 1 := by
    apply LinearMap.ext
    intro f
    ext b
    rw [hS_pow]
    have hinvp : z⁻¹ ^ p = 1 := by rw [inv_pow, hzp, inv_one]
    simp [hinvp]
  let T_op : Module.End (ZMod p) (B → ZMod p) := S_op - 1
  have hTp : T_op ^ p = 0 := by
    have hcomm : Commute S_op (-1 : Module.End (ZMod p) (B → ZMod p)) :=
      Commute.neg_right (Commute.one_right S_op)
    have hadd : T_op ^ p = (S_op + (-1)) ^ p := by
      dsimp [T_op]
      rw [sub_eq_add_neg]
    rw [hadd, hcomm.add_pow p]
    have hpEnd : (p : Module.End (ZMod p) (B → ZMod p)) = 0 := by
      apply LinearMap.ext
      intro f
      rw [Module.End.natCast_apply, LinearMap.zero_apply]
      ext b
      change (p • (f b) : ZMod p) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hkill : ∀ k ∈ Finset.range (p + 1), k ≠ 0 → k ≠ p →
        S_op ^ k * (-1 : Module.End (ZMod p) (B → ZMod p)) ^ (p - k) * ↑(p.choose k) = 0 := by
      intro k hk hk0 hkp
      have hklt : k < p := by
        have := Finset.mem_range.mp hk
        omega
      have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self hk0 hklt
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, Nat.cast_mul, hpEnd, zero_mul, mul_zero]
    rw [Finset.sum_eq_add_of_mem (0 : ℕ) p (by simp) (by simp) hp.out.ne_zero.symm
      (fun k hk hne => hkill k hk hne.1 hne.2)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_self, Nat.choose_self, hSp, one_mul]
    have hnegSq : (-1 : Module.End (ZMod p) (B → ZMod p)) ^ 2 = 1 :=
      LinearMap.ext fun f => by simp [pow_two]
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · obtain ⟨k0, hk0⟩ := (h2 ▸ even_two : Even p)
      have hneg1 : (-1 : Module.End (ZMod p) (B → ZMod p)) ^ p = 1 := by
        conv_lhs => rhs; rw [hk0]
        rw [← two_mul, pow_mul, hnegSq, one_pow]
      rw [hneg1]
      have hp2 : (1 + 1 : Module.End (ZMod p) (B → ZMod p)) = ↑p := by
        have h11 : (1 + 1 : Module.End (ZMod p) (B → ZMod p)) = ↑(2 : ℕ) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        rw [h11]
        exact congrArg Nat.cast h2.symm
      rw [hp2, hpEnd]
    · obtain ⟨k0, hk0⟩ := Nat.odd_iff.mpr hodd
      conv_lhs => lhs; rhs; rw [hk0]
      rw [pow_add, pow_mul, hnegSq, one_pow, one_mul, pow_one, neg_add_cancel]
  -- Rank of ker T_op is at most card (orbit quotient)
  let Cz : Subgroup (Equiv.Perm B) := Subgroup.zpowers z
  let Ω := MulAction.orbitRel.Quotient Cz B
  let toOrbFun : LinearMap.ker T_op →ₗ[ZMod p] (Ω → ZMod p) :=
    { toFun := fun f O => f.1 (Quotient.out O)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htoOrbInj : Function.Injective toOrbFun := by
    intro f₁ f₂ hf
    ext b
    have hker : ∀ (f : LinearMap.ker T_op) (x : B), f.1 (z⁻¹ x) = f.1 x := by
      intro f x
      have hT : T_op f.1 = 0 := LinearMap.mem_ker.mp f.2
      have hS : S_op f.1 = f.1 := sub_eq_zero.mp hT
      exact congrFun hS x
    have hkerPow : ∀ (f : LinearMap.ker T_op) (n : ℕ) (x : B), f.1 ((z⁻¹ ^ n) x) = f.1 x := by
      intro f n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, hker f, ih x]
    have hinv_z : ∀ (f : LinearMap.ker T_op) (x : B), f.1 (z x) = f.1 x := by
      intro f x
      simpa using (hker f (z x)).symm
    have hkerNatPow : ∀ (f : LinearMap.ker T_op) (n : ℕ) (x : B), f.1 ((z ^ n) x) = f.1 x := by
      intro f n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, hinv_z f, ih x]
    have hkerZpow : ∀ (f : LinearMap.ker T_op) (n : ℤ) (x : B), f.1 ((z ^ n) x) = f.1 x := by
      intro f n x
      cases n with
      | ofNat m => simpa using hkerNatPow f m x
      | negSucc m =>
        have hx : (z ^ Int.negSucc m) x = (z⁻¹ ^ (m + 1)) x := by
          rw [zpow_negSucc, inv_pow]
        rw [hx, hkerPow f (m + 1) x]
    let O : Ω := Quotient.mk'' b
    have hrel : (MulAction.orbitRel Cz B).r b (Quotient.out O) :=
      Quotient.exact' (Quotient.out_eq O).symm
    obtain ⟨g, hg⟩ := hrel
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hgb : (z ^ n) (Quotient.out O) = b := by
      have hg1 : g.1 = z ^ n := hn.symm
      have hg' : g.1 (Quotient.out O) = b := hg
      rw [← hg1]
      exact hg'
    have h1 := hkerZpow f₁ n (Quotient.out O)
    have h2 := hkerZpow f₂ n (Quotient.out O)
    rw [hgb] at h1 h2
    have hO : toOrbFun f₁ O = toOrbFun f₂ O := congrFun hf O
    dsimp [toOrbFun] at hO
    rw [h1, h2, hO]
  have hfinKer : Module.finrank (ZMod p) (LinearMap.ker T_op) ≤ Fintype.card Ω := by
    calc Module.finrank (ZMod p) (LinearMap.ker T_op)
        ≤ Module.finrank (ZMod p) (Ω → ZMod p) :=
          LinearMap.finrank_le_finrank_of_injective htoOrbInj
      _ = Fintype.card Ω := Module.finrank_fintype_fun_eq_card (ZMod p)
  -- Restrict S_op and T_op to W
  let S_W : W →ₗ[ZMod p] W :=
    { toFun := fun w => ⟨S_op w.1, hWinv w.1 w.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hSW_pow : ∀ (r : ℕ) (w : W), ((S_W ^ r) w).1 = (S_op ^ r) w.1 := by
    intro r
    induction r with
    | zero => intro w; rfl
    | succ r ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      exact congrArg S_op (ih w)
  have hSWp : S_W ^ p = 1 := by
    ext w b
    have h1 := congrFun (congrArg Subtype.val (rfl : (S_W ^ p) w = (S_W ^ p) w)) b
    rw [hSW_pow p w, hSp]
    rfl
  let T_W : W →ₗ[ZMod p] W := S_W - 1
  have hTW_pow : ∀ (r : ℕ) (w : W), ((T_W ^ r) w).1 = (T_op ^ r) w.1 := by
    intro r
    induction r with
    | zero => intro w; rfl
    | succ r ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change ((S_W - 1) ((T_W ^ r) w)).1 = (S_op - 1) ((T_op ^ r) w.1)
      have h1 := ih w
      change S_op ((T_W ^ r) w).1 - ((T_W ^ r) w).1 = S_op ((T_op ^ r) w.1) - (T_op ^ r) w.1
      rw [h1]
  have hTWp : T_W ^ p = 0 := by
    ext w b
    change ((T_W ^ p) w).1 b = 0
    rw [hTW_pow p w, hTp]
    rfl
  let kerInj : LinearMap.ker T_W →ₗ[ZMod p] LinearMap.ker T_op :=
    { toFun := fun w => ⟨w.1.1, by
        have h1 : T_W w.1 = 0 := LinearMap.mem_ker.mp w.2
        have h2 : (T_W w.1).1 = 0 := congrArg Subtype.val h1
        change T_op w.1.1 = 0
        have h3 := hTW_pow 1 w.1
        simp only [pow_one] at h3
        rw [← h3, h2]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hkerInj : Function.Injective kerInj := fun w₁ w₂ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : LinearMap.ker T_op => x.1) h))
  have hfinKerW : Module.finrank (ZMod p) (LinearMap.ker T_W) ≤ Fintype.card Ω :=
    (LinearMap.finrank_le_finrank_of_injective hkerInj).trans hfinKer
  have hfinQuot : Module.finrank (ZMod p) (W ⧸ LinearMap.range T_W) ≤ Fintype.card Ω := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range T_W)
    have h2 := LinearMap.finrank_range_add_finrank_ker T_W
    omega
  -- Basis of W / range T_W
  let basisQ := Module.finBasis (ZMod p) (W ⧸ LinearMap.range T_W)
  let d := Module.finrank (ZMod p) (W ⧸ LinearMap.range T_W)
  let liftW : Fin d → W := fun i =>
    (Submodule.mkQ_surjective (LinearMap.range T_W) (basisQ i)).choose
  have hliftW : ∀ i : Fin d, (LinearMap.range T_W).mkQ (liftW i) = basisQ i :=
    fun i => (Submodule.mkQ_surjective (LinearMap.range T_W) (basisQ i)).choose_spec
  let Tfin : Finset W := Finset.univ.image liftW
  have hTcard : Tfin.card ≤ Nat.card Ω := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_image_le.trans (by simp [d])).trans hfinQuot
  refine ⟨Tfin, hTcard, ?_⟩
  let genSet : Set W := {u : W | ∃ w ∈ Tfin, ∃ r < p, u.1 = (fun b => w.1 ((z⁻¹ ^ r) b))}
  let U : Submodule (ZMod p) W := Submodule.span (ZMod p) genSet
  change U = ⊤
  have hSW_gen : ∀ w ∈ Tfin, ∀ r < p, ((S_W ^ r) w) ∈ U := by
    intro w hw r hr
    apply Submodule.subset_span
    refine ⟨w, hw, r, hr, ?_⟩
    rw [hSW_pow r w]
    ext b
    rw [hS_pow]
  have hSU : ∀ u ∈ U, S_W u ∈ U := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨w, hw, r, hr, hx_eq⟩
      have hx_sw : x = (S_W ^ r) w := by
        ext b
        rw [hx_eq, hSW_pow r w, hS_pow]
      rw [hx_sw, ← Module.End.mul_apply, ← pow_succ']
      by_cases hr1 : r + 1 < p
      · exact hSW_gen w hw (r + 1) hr1
      · have hrp : r + 1 = p := by omega
        rw [hrp, hSWp, Module.End.one_apply]
        simpa using hSW_gen w hw 0 hp.out.pos
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul a _ _ hx => rw [map_smul]; exact U.smul_mem a hx
  have hTU : ∀ u ∈ U, T_W u ∈ U := by
    intro u hu
    exact U.sub_mem (hSU u hu) hu
  have hTW_pow_U : ∀ (r : ℕ) (u : W), u ∈ U → (T_W ^ r) u ∈ U := by
    intro r
    induction r with
    | zero => intro u hu; simpa using hu
    | succ r ih =>
      intro u hu
      rw [pow_succ', Module.End.mul_apply]
      exact hTU _ (ih u hu)
  have hbase : ∀ w : W, ∃ u ∈ U, ∃ v : W, w = u + T_W v := by
    intro w
    let q := (LinearMap.range T_W).mkQ w
    have hq : q = ∑ i : Fin d, basisQ.repr q i • basisQ i := (basisQ.sum_repr q).symm
    let u₀ : W := ∑ i : Fin d, basisQ.repr q i • liftW i
    have hu₀U : u₀ ∈ U := by
      apply Submodule.sum_mem
      intro i _
      apply U.smul_mem
      simpa using hSW_gen (liftW i) (Finset.mem_image_of_mem liftW (Finset.mem_univ i)) 0 hp.out.pos
    have hsub : w - u₀ ∈ LinearMap.range T_W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (LinearMap.range T_W).mkQ (w - u₀) = 0
      rw [map_sub, sub_eq_zero]
      change q = (LinearMap.range T_W).mkQ (∑ i : Fin d, basisQ.repr q i • liftW i)
      rw [map_sum]
      simp_rw [map_smul, hliftW]
      exact hq
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hsub
    exact ⟨u₀, hu₀U, v, by rw [hv]; abel⟩
  have hind : ∀ r : ℕ, ∀ w : W, ∃ u ∈ U, ∃ v : W, w = u + (T_W ^ r) v := by
    intro r
    induction r with
    | zero => intro w; exact ⟨0, U.zero_mem, w, by simp⟩
    | succ r ih =>
      intro w
      obtain ⟨u₁, hu₁, v₁, hw₁⟩ := ih w
      obtain ⟨u₂, hu₂, v₂, hv₁⟩ := hbase v₁
      refine ⟨u₁ + (T_W ^ r) u₂, U.add_mem hu₁ (hTW_pow_U r u₂ hu₂), v₂, ?_⟩
      rw [hw₁, hv₁, map_add, pow_succ, Module.End.mul_apply]
      abel
  rw [eq_top_iff]
  intro w _
  obtain ⟨u, hu, v, hw⟩ := hind p w
  have hv0 : (T_W ^ p) v = 0 := by rw [hTWp, LinearMap.zero_apply]
  rw [hw, hv0, add_zero]
  exact hu

/- --- Part C: Transitive p-group normal-generation bound -/

private theorem block_system_exists {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 2 ≤ k)
    {α : Type} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = p ^ k)
    (G : Subgroup (Equiv.Perm α)) (hG : IsPGroup p G) (htrans : MulAction.IsPretransitive G α) :
    ∃ (M : Subgroup G),
      M.index = p ^ (k - 1) ∧
      ∃ proj : α → (G ⧸ M),
        (∀ (g : G) (x : α), proj (g • x) = g • proj x) ∧
        (∀ b : G ⧸ M, Nat.card {x : α // proj x = b} = p) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcardPos : 0 < Fintype.card α := hcard ▸ pow_pos hp.out.pos k
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hcardPos
  let G₀ : Subgroup G := MulAction.stabilizer G x₀
  have hG₀idx : G₀.index = p ^ k := by
    rw [Subgroup.index_eq_card]
    have hOrb : MulAction.orbit G x₀ = Set.univ := MulAction.orbit_eq_univ G x₀
    have e := (MulAction.orbitEquivQuotientStabilizer G x₀).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    calc Fintype.card (MulAction.orbit G x₀)
        = Nat.card (MulAction.orbit G x₀) := (Nat.card_eq_fintype_card).symm
      _ = Nat.card (Set.univ : Set α) := by rw [hOrb]
      _ = Fintype.card α := by simp
      _ = p ^ k := hcard
  have hpk1 : 1 < p ^ k := one_lt_pow₀ hp.out.one_lt (by omega)
  have hG₀lt : G₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : G₀.index = 1 := by rw [htop, Subgroup.index_top]
    omega
  have : Group.IsNilpotent G := hG.isNilpotent
  have hG₀norm : G₀ < Subgroup.normalizer (G₀ : Set G) :=
    Group.normalizerCondition_of_isNilpotent G₀ hG₀lt
  let N : Subgroup G := Subgroup.normalizer (G₀ : Set G)
  let G₀N : Subgroup N := G₀.subgroupOf N
  have : G₀N.Normal := by
    constructor
    rintro ⟨m, hmN⟩ hmG ⟨n, hnN⟩
    have hm0 : m ∈ G₀ := hmG
    have hconj : n * m * n⁻¹ ∈ G₀ := by
      change n ∈ Subgroup.normalizer (G₀ : Set G) at hnN
      exact (hnN m).mp hm0
    exact hconj
  let Q := N ⧸ G₀N
  let f : N →* Q := QuotientGroup.mk' G₀N
  have hG₀N_ne_top : G₀N ≠ ⊤ := by
    intro htop
    have hNG₀ : N ≤ G₀ := by
      intro x hxN
      have hxtop : (⟨x, hxN⟩ : N) ∈ (⊤ : Subgroup N) := trivial
      rw [← htop] at hxtop
      exact hxtop
    exact hG₀norm.not_ge hNG₀
  have instQ : Nontrivial Q := QuotientGroup.nontrivial_iff.mpr hG₀N_ne_top
  have hN : IsPGroup p N := hG.to_subgroup N
  have hQ : IsPGroup p Q := hN.of_surjective f (QuotientGroup.mk'_surjective G₀N)
  have hpdvdQ : p ∣ Nat.card Q := by
    rcases hQ.card_eq_or_dvd with h1 | hd
    · exact False.elim ((not_subsingleton_iff_nontrivial.mpr instQ)
        (Nat.card_eq_one_iff_unique.mp h1).1)
    · exact hd
  obtain ⟨q, hqOrd⟩ := exists_prime_orderOf_dvd_card' p hpdvdQ
  let L_Q : Subgroup Q := Subgroup.zpowers q
  let L_N : Subgroup N := L_Q.comap f
  let M : Subgroup G := L_N.map N.subtype
  have hG₀M : G₀ ≤ M := by
    intro g hg
    have hgN : g ∈ N := Subgroup.le_normalizer hg
    refine ⟨⟨g, hgN⟩, ?_, rfl⟩
    change f ⟨g, hgN⟩ ∈ L_Q
    have hker : ⟨g, hgN⟩ ∈ f.ker := by
      rw [QuotientGroup.ker_mk']
      exact hg
    rw [MonoidHom.mem_ker.mp hker]
    exact L_Q.one_mem
  have hMN : M ≤ N := by
    intro g hg
    obtain ⟨⟨x, hxN⟩, _, rfl⟩ := hg
    exact hxN
  have hMsubN : M.subgroupOf N = L_N := Subgroup.comap_map_eq_self_of_injective N.subtype_injective L_N
  have hrelM : G₀.relIndex M = p := by
    have hk' : G₀N.relIndex L_N = f.ker.relIndex L_N :=
      congrArg (fun H : Subgroup N => H.relIndex L_N) (QuotientGroup.ker_mk' G₀N).symm
    calc G₀.relIndex M
        = G₀N.relIndex (M.subgroupOf N) := (Subgroup.relIndex_subgroupOf hMN).symm
      _ = G₀N.relIndex L_N := by rw [hMsubN]
      _ = f.ker.relIndex L_N := hk'
      _ = Nat.card (L_N.map f) := Subgroup.relIndex_ker L_N f
      _ = Nat.card L_Q := by
          rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective G₀N)]
      _ = orderOf q := Nat.card_zpowers q
      _ = p := hqOrd
  have hMidx : M.index = p ^ (k - 1) := by
    have hmul := Subgroup.relIndex_mul_index hG₀M
    rw [hrelM, hG₀idx] at hmul
    have hpow : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow] at hmul
    exact Nat.mul_left_cancel hp.out.pos hmul
  refine ⟨M, hMidx, ?_⟩
  have hex : ∀ x : α, ∃ g : G, g • x₀ = x := fun x => MulAction.exists_smul_eq G x₀ x
  let rep : α → G := fun x => (hex x).choose
  have hrep : ∀ x : α, rep x • x₀ = x := fun x => (hex x).choose_spec
  let proj : α → (G ⧸ M) := fun x => (rep x : G ⧸ M)
  have hsmul : ∀ (g : G) (x : α), proj (g • x) = g • proj x := by
    intro g x
    change (rep (g • x) : G ⧸ M) = ((g * rep x : G) : G ⧸ M)
    rw [QuotientGroup.eq]
    apply hG₀M
    change ((rep (g • x))⁻¹ * (g * rep x)) • x₀ = x₀
    calc ((rep (g • x))⁻¹ * (g * rep x)) • x₀
        = (rep (g • x))⁻¹ • ((g * rep x) • x₀) := mul_smul _ _ _
      _ = (rep (g • x))⁻¹ • (g • (rep x • x₀)) := by rw [mul_smul]
      _ = (rep (g • x))⁻¹ • (g • x) := by rw [hrep x]
      _ = (rep (g • x))⁻¹ • (rep (g • x) • x₀) := by rw [hrep (g • x)]
      _ = x₀ := inv_smul_smul _ _
  refine ⟨proj, hsmul, ?_⟩
  let _ : Fintype (G ⧸ M) := Fintype.ofFinite (G ⧸ M)
  let oneB : G ⧸ M := QuotientGroup.mk (1 : G)
  have hfib_eq : ∀ b : G ⧸ M,
      Fintype.card {x : α // proj x = b} = Fintype.card {x : α // proj x = oneB} := by
    intro b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    have hg1 : g • oneB = (g : G ⧸ M) := by
      change ((g * 1 : G) : G ⧸ M) = (g : G ⧸ M)
      rw [mul_one]
    let e : {x : α // proj x = oneB} ≃ {x : α // proj x = (g : G ⧸ M)} :=
      { toFun := fun ⟨x, hx⟩ => ⟨g • x, by rw [hsmul, hx, hg1]⟩
        invFun := fun ⟨y, hy⟩ => ⟨g⁻¹ • y, by
          rw [hsmul, hy, ← hg1, inv_smul_smul]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul g x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (smul_inv_smul g y) }
    exact (Fintype.card_congr e).symm
  have hpart : (Σ b : G ⧸ M, {x : α // proj x = b}) ≃ α :=
    { toFun := fun ⟨_, x⟩ => x.1
      invFun := fun x => ⟨proj x, ⟨x, rfl⟩⟩
      left_inv := fun ⟨b, ⟨x, hx⟩⟩ => by subst hx; rfl
      right_inv := fun _ => rfl }
  have hsum : Fintype.card (G ⧸ M) * Fintype.card {x : α // proj x = oneB} = p ^ k := by
    calc Fintype.card (G ⧸ M) * Fintype.card {x : α // proj x = oneB}
        = ∑ _ : G ⧸ M, Fintype.card {x : α // proj x = oneB} := by
          simp [Finset.sum_const]
      _ = ∑ b : G ⧸ M, Fintype.card {x : α // proj x = b} :=
          Finset.sum_congr rfl (fun b _ => (hfib_eq b).symm)
      _ = Fintype.card (Σ b : G ⧸ M, {x : α // proj x = b}) := (Fintype.card_sigma).symm
      _ = Fintype.card α := Fintype.card_congr hpart
      _ = p ^ k := hcard
  have hcardB : Fintype.card (G ⧸ M) = p ^ (k - 1) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hMidx]
  have hpk1pos : 0 < p ^ (k - 1) := pow_pos hp.out.pos (k - 1)
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hcardB, hpow] at hsum
  have hfib1 : Fintype.card {x : α // proj x = oneB} = p :=
    Nat.mul_left_cancel hpk1pos hsum
  intro b
  rw [Nat.card_eq_fintype_card]
  exact (hfib_eq b).trans hfib1

private theorem kernel_normal_gen {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 2 ≤ k)
    {α B : Type} [Fintype α] [DecidableEq α] [Fintype B] [DecidableEq B]
    (hcardB : Fintype.card B = p ^ (k - 1))
    (G : Subgroup (Equiv.Perm α)) (hG : IsPGroup p G)
    (proj : α → B) (π : G →* Equiv.Perm B)
    (hproj : ∀ (g : G) (x : α), proj (g • x) = π g (proj x))
    (hStrans : MulAction.IsPretransitive π.range B)
    (hfib : ∀ b : B, Fintype.card {x : α // proj x = b} = p)
    (E : Subgroup G) [E.Normal] :
    ∃ T₁ : Finset G, (T₁ : Set G) ⊆ (E ⊓ π.ker : Subgroup G) ∧
      T₁.card ≤ p ^ (k - 2) ∧ Subgroup.normalClosure (T₁ : Set G) = E ⊓ π.ker := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let K : Subgroup G := π.ker
  by_cases hKbot : K = ⊥
  · refine ⟨∅, by simp, Nat.zero_le _, ?_⟩
    have hinf : E ⊓ K = ⊥ := by rw [hKbot]; exact inf_bot_eq E
    rw [hinf]
    simp
  have hKN : K.Normal := inferInstance
  have hK : IsPGroup p K := hG.to_subgroup K
  let conjK (g : G) : K →* K :=
    { toFun := fun m => ⟨g * m.1 * g⁻¹, hKN.conj_mem m.1 m.2 g⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  let res (b : B) : K →* Equiv.Perm {x : α // proj x = b} :=
    { toFun := fun m =>
        { toFun := fun ⟨x, hx⟩ => ⟨m.1 • x, by
            have hm1 : π m.1 = 1 := m.2
            rw [hproj, hm1, Equiv.Perm.one_apply, hx]⟩
          invFun := fun ⟨x, hx⟩ => ⟨(m⁻¹).1 • x, by
            have hm1 : π (m⁻¹).1 = 1 := (m⁻¹).2
            rw [hproj, hm1, Equiv.Perm.one_apply, hx]⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul m.1 x)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (smul_inv_smul m.1 x) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun x y => by
        ext ⟨z, _⟩
        change ((x * y).1 • z) = (x.1 • (y.1 • z))
        rw [Subgroup.coe_mul, mul_smul] }
  have hres_inj : ∃ b₀ : B, (res b₀).range ≠ ⊥ := by
    obtain ⟨m₀, hm₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hKbot
    have hm₀perm : m₀.1 ≠ 1 := fun h => hm₀1 (Subtype.ext h)
    have hex : ∃ x : α, m₀.1 • x ≠ x := by
      by_contra hfix
      push Not at hfix
      apply hm₀perm
      ext x
      exact hfix x
    obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨proj x₀, ?_⟩
    intro hbot
    have hmem : res (proj x₀) m₀ ∈ (⊥ : Subgroup (Equiv.Perm {x : α // proj x = proj x₀})) := by
      rw [← hbot]
      exact ⟨m₀, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    have hxEq := congrArg (fun σ : Equiv.Perm {x : α // proj x = proj x₀} => (σ ⟨x₀, rfl⟩).1) hmem
    exact hx₀ hxEq
  obtain ⟨b₀, hb₀⟩ := hres_inj
  have hres_card : ∀ b : B, Nat.card (res b).range = p := by
    have hcard0 : Nat.card (res b₀).range = p := by
      have hp0 : IsPGroup p (res b₀).range :=
        IsPGroup.of_surjective hK (res b₀).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
      have hdvd := isPGroup_card_dvd_p_of_card_eq_p (hfib b₀) hp0
      have hgt1 : 1 < Nat.card (res b₀).range := by
        rw [Finite.one_lt_card_iff_nontrivial]
        obtain ⟨u, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb₀
        exact ⟨⟨u, 1, hu1⟩⟩
      exact (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
    intro b
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := MulAction.exists_smul_eq π.range b₀ b
    change π g b₀ = b at hg
    let eFib : {x : α // proj x = b₀} ≃ {x : α // proj x = b} :=
      { toFun := fun ⟨x, hx⟩ => ⟨g • x, by rw [hproj, hx, hg]⟩
        invFun := fun ⟨y, hy⟩ => ⟨g⁻¹ • y, by
          rw [hproj, hy, map_inv, ← hg]
          exact Equiv.symm_apply_apply (π g) b₀⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul g x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (smul_inv_smul g y) }
    let ePerm : Equiv.Perm {x : α // proj x = b₀} ≃* Equiv.Perm {x : α // proj x = b} :=
      { toEquiv := Equiv.permCongr eFib
        map_mul' := fun a b => by ext x; simp [Equiv.permCongr_apply] }
    have hePerm : ∀ (f : Equiv.Perm {x : α // proj x = b₀}) (x : {x : α // proj x = b}),
        (ePerm.toMonoidHom f x).1 = (eFib (f (eFib.symm x))).1 :=
      fun f x => congrArg Subtype.val (Equiv.permCongr_apply eFib f x)
    have hmapRange : ((res b₀).range).map ePerm.toMonoidHom = (res b).range := by
      ext σ
      constructor
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
        refine ⟨conjK g m, ?_⟩
        ext ⟨y, hy⟩
        rw [hePerm]
        dsimp [res, conjK, eFib]
        simp only [mul_smul, mul_assoc]
      · rintro ⟨m, rfl⟩
        refine ⟨res b₀ (conjK g⁻¹ m), ⟨conjK g⁻¹ m, rfl⟩, ?_⟩
        ext ⟨y, hy⟩
        rw [hePerm]
        dsimp [res, conjK, eFib]
        calc g • ((g⁻¹ * m.1 * g) • (g⁻¹ • y))
            = g • (g⁻¹ • (m.1 • (g • (g⁻¹ • y)))) := by simp only [mul_smul, mul_assoc]
          _ = m.1 • y := by simp only [smul_inv_smul]
    rw [← hmapRange, Nat.card_congr ((Subgroup.equivMapOfInjective _ _ ePerm.injective).toEquiv.symm)]
    exact hcard0
  -- Choose central element zbar of order p in S = π.range
  let S : Subgroup (Equiv.Perm B) := π.range
  have hS : IsPGroup p S :=
    IsPGroup.of_surjective hG π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  have hBNontriv : Nontrivial B :=
    Fintype.one_lt_card_iff_nontrivial.mp (hcardB ▸ one_lt_pow₀ hp.out.one_lt (by omega))
  have hSNontriv : Nontrivial S := by
    obtain ⟨b₁⟩ := Fintype.card_pos_iff.mp (hcardB ▸ pow_pos hp.out.pos (k - 1))
    obtain ⟨b₂, hb₂⟩ := exists_ne b₁
    obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S b₁ b₂
    refine ⟨⟨s, 1, fun h1 => ?_⟩⟩
    rw [h1, one_smul] at hs
    exact hb₂ hs.symm
  have hZNontriv : Nontrivial (Subgroup.center S) := IsPGroup.center_nontrivial hS
  have hZ : IsPGroup p (Subgroup.center S) := hS.to_subgroup (Subgroup.center S)
  have hpdvdZ : p ∣ Nat.card (Subgroup.center S) := by
    rcases hZ.card_eq_or_dvd with h1 | hd
    · exact absurd (Nat.card_eq_one_iff_unique.mp h1).1 (not_subsingleton_iff_nontrivial.mpr hZNontriv)
    · exact hd
  obtain ⟨zC, hzCOrd⟩ := exists_prime_orderOf_dvd_card' p hpdvdZ
  let zbar : S := zC.1
  have hzbar_ord : orderOf zbar = p := by
    change orderOf (zC : S) = p
    rw [Subgroup.orderOf_coe zC, hzCOrd]
  have hzbar1_ord : orderOf zbar.1 = p := by
    rw [← Subgroup.orderOf_coe zbar] at hzbar_ord
    exact hzbar_ord
  have hzbar_p : zbar.1 ^ p = 1 := hzbar1_ord ▸ pow_orderOf_eq_one zbar.1
  have hzbar_center : ∀ s : S, s * zbar = zbar * s := fun s =>
    (Subgroup.mem_center_iff.mp zC.2 s)
  have hzbar_nfp : ∀ b : B, zbar.1 b ≠ b := by
    intro b hb
    have hfixAll : ∀ b' : B, zbar.1 b' = b' := by
      intro b'
      obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S b b'
      have hcomm := congrArg Subtype.val (hzbar_center s)
      have happ := congrArg (fun σ : Equiv.Perm B => σ b) hcomm
      change s.1 (zbar.1 b) = zbar.1 (s.1 b) at happ
      change s.1 b = b' at hs
      rw [hb, hs] at happ
      exact happ.symm
    have h1 : zbar.1 = 1 := Equiv.Perm.ext hfixAll
    rw [h1, orderOf_one] at hzbar1_ord
    exact hp.out.ne_one hzbar1_ord.symm
  obtain ⟨z, hzπ⟩ := zbar.2
  have hzpK : z ^ p ∈ K := by
    change π (z ^ p) = 1
    rw [map_pow, hzπ, hzbar_p]
  let zpK : K := ⟨z ^ p, hzpK⟩
  -- Orbits of Cz = zpowers zbar.1 on B
  let Cz : Subgroup (Equiv.Perm B) := Subgroup.zpowers zbar.1
  let Ω := MulAction.orbitRel.Quotient Cz B
  have hCz_card : Nat.card Cz = p := by rw [Nat.card_zpowers, hzbar1_ord]
  have hOrb_card : ∀ b : B, Nat.card (MulAction.orbit Cz b) = p := by
    intro b
    have hmul : Nat.card (MulAction.orbit Cz b) * Nat.card (MulAction.stabilizer Cz b) = Nat.card Cz := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Cz b),
        ← Subgroup.index_eq_card, Subgroup.index_mul_card]
    rw [hCz_card] at hmul
    have hdvd : Nat.card (MulAction.orbit Cz b) ∣ p := ⟨_, hmul.symm⟩
    have hgt1 : 1 < Nat.card (MulAction.orbit Cz b) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      refine ⟨⟨⟨b, MulAction.mem_orbit_self b⟩, ⟨zbar.1 b, ⟨⟨zbar.1, Subgroup.mem_zpowers zbar.1⟩, rfl⟩⟩, ?_⟩⟩
      intro h
      exact hzbar_nfp b (congrArg Subtype.val h).symm
    exact (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
  have hΩ_card : Fintype.card Ω = p ^ (k - 2) := by
    have hpartΩ : (Σ O : Ω, {b : B // (Quotient.mk'' b : Ω) = O}) ≃ B :=
      { toFun := fun ⟨_, b⟩ => b.1
        invFun := fun b => ⟨Quotient.mk'' b, ⟨b, rfl⟩⟩
        left_inv := fun ⟨O, ⟨b, hb⟩⟩ => by subst hb; rfl
        right_inv := fun _ => rfl }
    have hfibΩ : ∀ O : Ω, Fintype.card {b : B // (Quotient.mk'' b : Ω) = O} = p := by
      intro O
      let bO := Quotient.out O
      have hOeq : (Quotient.mk'' bO : Ω) = O := Quotient.out_eq O
      let eOrb : {b : B // (Quotient.mk'' b : Ω) = O} ≃ MulAction.orbit Cz bO :=
        { toFun := fun ⟨b, hb⟩ => ⟨b, by
            rw [← hOeq] at hb
            exact Quotient.exact' hb⟩
          invFun := fun ⟨b, hb⟩ => ⟨b, by
            rw [← hOeq]
            exact Quotient.sound' hb⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eOrb, hOrb_card bO]
    have hsumΩ : Fintype.card Ω * p = p ^ (k - 1) := by
      calc Fintype.card Ω * p
          = ∑ _ : Ω, p := by simp [Finset.sum_const]
        _ = ∑ O : Ω, Fintype.card {b : B // (Quotient.mk'' b : Ω) = O} :=
            Finset.sum_congr rfl (fun O _ => (hfibΩ O).symm)
        _ = Fintype.card (Σ O : Ω, {b : B // (Quotient.mk'' b : Ω) = O}) :=
            (Fintype.card_sigma).symm
        _ = Fintype.card B := Fintype.card_congr hpartΩ
        _ = p ^ (k - 1) := hcardB
    have hpow : p ^ (k - 1) = p ^ (k - 2) * p := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    rw [hpow] at hsumΩ
    exact Nat.mul_right_cancel hp.out.pos hsumΩ
  -- Isomorphism of (res (Quotient.out O)).range with Multiplicative (ZMod p)
  have hiso : ∀ O : Ω, Nonempty ((res (Quotient.out O)).range ≃* Multiplicative (ZMod p)) := by
    intro O
    let R := (res (Quotient.out O)).range
    have hcardR : Nat.card R = p := hres_card (Quotient.out O)
    have hcycR : IsCyclic R := isCyclic_of_prime_card hcardR
    obtain ⟨cO, hcO⟩ := hcycR.exists_ofOrder_eq_natCard
    rw [hcardR] at hcO
    have hcOp : cO ^ p = 1 := hcO ▸ pow_orderOf_eq_one cO
    let powHom : Multiplicative (ZMod p) →* R :=
      { toFun := fun x => cO ^ (Multiplicative.toAdd x).val
        map_one' := by simp
        map_mul' := fun x y => by
          change cO ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
            cO ^ (Multiplicative.toAdd x).val * cO ^ (Multiplicative.toAdd y).val
          rw [ZMod.val_add, ← pow_add]
          have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) p
          conv_rhs => rw [← hdiv, pow_add, pow_mul, hcOp, one_pow, one_mul] }
    have hinj : Function.Injective powHom := by
      intro x y hxy
      change cO ^ (Multiplicative.toAdd x).val = cO ^ (Multiplicative.toAdd y).val at hxy
      have hm : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
        have hlt_contra : ∀ (a b : Multiplicative (ZMod p)),
            cO ^ (Multiplicative.toAdd a).val = cO ^ (Multiplicative.toAdd b).val →
            (Multiplicative.toAdd a).val < (Multiplicative.toAdd b).val → False := by
          intro a b hab hlt
          have hpow1 : cO ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) = 1 := by
            apply mul_left_cancel (a := cO ^ (Multiplicative.toAdd a).val)
            rw [← pow_add, Nat.add_sub_cancel' hlt.le, hab, mul_one]
          have hdvd0 : orderOf cO ∣ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) :=
            orderOf_dvd_iff_pow_eq_one.mpr hpow1
          have hdvd : p ∣ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) := by
            conv_lhs => rw [← hcO]
            exact hdvd0
          have hpos : 0 < (Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val :=
            Nat.sub_pos_of_lt hlt
          have hltp : (Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val < p :=
            lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
          exact Nat.not_dvd_of_pos_of_lt hpos hltp hdvd
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hlt_contra x y hxy hlt
        · exact hlt_contra y x hxy.symm hlt
      have hadd : Multiplicative.toAdd x = Multiplicative.toAdd y := by
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x),
          ← ZMod.natCast_zmod_val (Multiplicative.toAdd y), hm]
      exact hadd
    have hbij : Function.Bijective powHom := by
      refine (Fintype.bijective_iff_injective_and_card powHom).mpr ⟨hinj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardR]
      simp [ZMod.card]
    exact ⟨(MulEquiv.ofBijective powHom hbij).symm⟩
  let iso (O : Ω) : (res (Quotient.out O)).range ≃* Multiplicative (ZMod p) := (hiso O).some
  -- Unique orbit exponent jb : B -> ZMod p
  have hjb_ex : ∀ b : B, ∃ j : ZMod p, (zbar.1 ^ j.val) (Quotient.out (Quotient.mk'' b : Ω)) = b := by
    intro b
    let O : Ω := Quotient.mk'' b
    have hrel : (MulAction.orbitRel Cz B).r b (Quotient.out O) :=
      Quotient.exact' (Quotient.out_eq O).symm
    obtain ⟨g, hg⟩ := hrel
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hgn : g.1 = zbar.1 ^ n := hn.symm
    have hg' : g.1 (Quotient.out O) = b := hg
    rw [hgn] at hg'
    let j : ZMod p := (n : ZMod p)
    refine ⟨j, ?_⟩
    have hjz : zbar.1 ^ (j.val : ℤ) = zbar.1 ^ n := by
      have hm : ((j.val : ℤ) : ZMod p) = (n : ZMod p) := by simp [j]
      have hsub : ((n - (j.val : ℤ) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, hm, sub_self]
      have hmod : (n - (j.val : ℤ)) % (p : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (n - (j.val : ℤ)) p).mp hsub)
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
      have hnq : n = (j.val : ℤ) + (p : ℤ) * q := by linarith
      rw [hnq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hzbar_p, one_zpow, mul_one]
    rw [← zpow_natCast, hjz, hg']
  let jb : B → ZMod p := fun b => (hjb_ex b).choose
  have hjb : ∀ b : B, (zbar.1 ^ (jb b).val) (Quotient.out (Quotient.mk'' b : Ω)) = b :=
    fun b => (hjb_ex b).choose_spec
  -- Define φFun : K -> (B -> ZMod p)
  let φFun : K → (B → ZMod p) := fun m b =>
    Multiplicative.toAdd (iso (Quotient.mk'' b)
      ((res (Quotient.out (Quotient.mk'' b : Ω))).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) m)))
  have hφ_one : φFun 1 = 0 := by
    ext b
    simp [φFun]
  have hφ_mul : ∀ m₁ m₂ : K, φFun (m₁ * m₂) = φFun m₁ + φFun m₂ := by
    intro m₁ m₂
    ext b
    simp [φFun]
  have hφ_pow : ∀ (a : ℕ) (m : K), φFun (m ^ a) = (a : ZMod p) • φFun m := by
    intro a m
    induction a with
    | zero => simp [hφ_one]
    | succ a ih =>
      rw [pow_succ, hφ_mul, ih, Nat.cast_succ, add_smul, one_smul, add_comm]
  have hφ_inj : Function.Injective φFun := by
    intro m₁ m₂ hm
    have hm' : φFun (m₁ * m₂⁻¹) = 0 := by
      have h12 : φFun (m₁ * m₂⁻¹) + φFun m₂ = φFun m₁ := by
        rw [← hφ_mul, inv_mul_cancel_right]
      rw [hm] at h12
      exact add_right_cancel (b := φFun m₂) (by simpa using h12)
    have hm_eq1 : m₁ * m₂⁻¹ = 1 := by
      ext x
      let b := proj x
      let O : Ω := Quotient.mk'' b
      let bO := Quotient.out O
      have hres0 := congrFun hm' b
      change Multiplicative.toAdd (iso O
        ((res bO).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) (m₁ * m₂⁻¹)))) = 0 at hres0
      have hres1 : (res bO).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) (m₁ * m₂⁻¹)) = 1 := by
        apply (iso O).injective
        exact Multiplicative.toAdd.injective (by simpa using hres0)
      have hx_fib : proj ((z⁻¹ ^ (jb b).val) • x) = bO := by
        rw [hproj, map_pow, map_inv, hzπ]
        change (zbar.1⁻¹ ^ (jb b).val) b = bO
        have hjb_eq : (zbar.1 ^ (jb b).val) bO = b := hjb b
        calc (zbar.1⁻¹ ^ (jb b).val) b
            = (zbar.1⁻¹ ^ (jb b).val) ((zbar.1 ^ (jb b).val) bO) := congrArg _ hjb_eq.symm
          _ = ((zbar.1 ^ (jb b).val)⁻¹ * (zbar.1 ^ (jb b).val)) bO := by
              rw [← inv_pow, Equiv.Perm.mul_apply]
          _ = bO := by rw [inv_mul_cancel, Equiv.Perm.one_apply]
      have hfix := congrArg (fun σ : (res bO).range =>
        (σ.1 ⟨(z⁻¹ ^ (jb b).val) • x, hx_fib⟩).1) hres1
      change ((conjK (z⁻¹ ^ (jb b).val) (m₁ * m₂⁻¹)).1 • ((z⁻¹ ^ (jb b).val) • x)) =
        (z⁻¹ ^ (jb b).val) • x at hfix
      change ((z⁻¹ ^ (jb b).val * (m₁ * m₂⁻¹).1 * (z⁻¹ ^ (jb b).val)⁻¹) •
        ((z⁻¹ ^ (jb b).val) • x)) = (z⁻¹ ^ (jb b).val) • x at hfix
      rw [← mul_smul, inv_mul_cancel_right, mul_smul] at hfix
      change (z⁻¹ ^ (jb b).val) • ((m₁ * m₂⁻¹).1 • x) = (z⁻¹ ^ (jb b).val) • x at hfix
      exact (z⁻¹ ^ (jb b).val).1.injective hfix
    exact mul_inv_eq_one.mp hm_eq1
  -- Shift identity: φFun (conjK z m) b = φFun m (zbar.1⁻¹ b)
  have hφ_shift : ∀ (m : K) (b : B), φFun (conjK z m) b = φFun m (zbar.1⁻¹ b) := by
    intro m b
    let b' := zbar.1⁻¹ b
    let O : Ω := Quotient.mk'' b
    let O' : Ω := Quotient.mk'' b'
    have hOO' : O = O' := by
      apply Quotient.sound'
      refine ⟨⟨zbar.1, Subgroup.mem_zpowers zbar.1⟩, ?_⟩
      change zbar.1 (zbar.1⁻¹ b) = b
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hbO : Quotient.out O' = Quotient.out O := by rw [← hOO']
    by_cases hj0 : (jb b).val = 0
    · have hj'_eq : jb b' = ((p - 1 : ℕ) : ZMod p) := by
        have h1 : (zbar.1 ^ (jb b').val) (Quotient.out O) = b' := by
          rw [← hbO]; exact hjb b'
        have hval1 : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]
        have h2 : (zbar.1 ^ (((p - 1 : ℕ) : ZMod p)).val) (Quotient.out O) = b' := by
          rw [hval1]
          have hb_eq : Quotient.out O = b := by
            have := hjb b
            rw [hj0, pow_zero, Equiv.Perm.one_apply] at this
            exact this
          rw [hb_eq]
          apply zbar.1.injective
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp.out.pos, hzbar_p,
            Equiv.Perm.one_apply]
          change b = zbar.1 (zbar.1⁻¹ b)
          exact ((Equiv.Perm.mul_apply zbar.1 zbar.1⁻¹ b).symm.trans (by
            rw [mul_inv_cancel, Equiv.Perm.one_apply])).symm
        exact perm_prime_pow_inj_of_not_fix zbar.1 hzbar_p (Quotient.out O)
          (hzbar_nfp _) (h1.trans h2.symm)
      have hj'val : (jb b').val = p - 1 := by
        rw [hj'_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]
      have hconj_eq : conjK (z⁻¹ ^ (jb b').val) m = zpK⁻¹ * conjK z m * zpK := by
        apply Subtype.ext
        simp only [conjK, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv,
          Subgroup.coe_mk, zpK, hj'val]
        have hz_l : z⁻¹ ^ (p - 1) = (z ^ p)⁻¹ * z := by
          apply mul_right_cancel (b := z⁻¹)
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, inv_pow, mul_assoc, mul_inv_cancel, mul_one]
        rw [hz_l]
        group
      have hrange_eq : (res (Quotient.out O)).rangeRestrict (conjK (z⁻¹ ^ (jb b').val) m) =
          ((res (Quotient.out O)).rangeRestrict zpK)⁻¹ *
            ((res (Quotient.out O)).rangeRestrict (conjK z m)) *
            ((res (Quotient.out O)).rangeRestrict zpK) := by
        rw [hconj_eq, map_mul, map_mul, map_inv]
      have hu : ∀ (u : (res (Quotient.out O)).range),
          iso O (u⁻¹ * (res (Quotient.out O)).rangeRestrict (conjK z m) * u) =
            iso O ((res (Quotient.out O)).rangeRestrict (conjK z m)) := by
        intro u
        rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
      have hiso0 : iso O ((res (Quotient.out O)).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) (conjK z m))) =
          iso O ((res (Quotient.out O)).rangeRestrict (conjK z m)) := by
        have hzero : z⁻¹ ^ (jb b).val = 1 := by rw [hj0, pow_zero]
        have hc1 : conjK (1 : G) (conjK z m) = conjK z m := by ext; simp [conjK]
        rw [hzero, hc1]
      change Multiplicative.toAdd (iso O ((res (Quotient.out O)).rangeRestrict
        (conjK (z⁻¹ ^ (jb b).val) (conjK z m)))) =
          Multiplicative.toAdd (iso O' ((res (Quotient.out O')).rangeRestrict
            (conjK (z⁻¹ ^ (jb b').val) m)))
      have hsubst : ∀ {O₁ O₂ : Ω} (hO : O₁ = O₂) (k₀ : K),
          iso O₁ ((res (Quotient.out O₁)).rangeRestrict k₀) =
            iso O₂ ((res (Quotient.out O₂)).rangeRestrict k₀) := by
        rintro O₁ O₂ rfl k₀
        rfl
      rw [hiso0, hsubst hOO'.symm (conjK (z⁻¹ ^ (jb b').val) m), hrange_eq, hu]
    · have hjpos : 0 < (jb b).val := Nat.pos_of_ne_zero hj0
      let j' : ZMod p := jb b - 1
      have hj'val : j'.val + 1 = (jb b).val := by
        have hlt : (jb b).val < p := ZMod.val_lt _
        have hj'lt : (jb b).val - 1 < p := by omega
        have hj'_nat : j' = (((jb b).val - 1 : ℕ) : ZMod p) := by
          simp [j', Nat.cast_sub hjpos]
        rw [hj'_nat, ZMod.val_natCast, Nat.mod_eq_of_lt hj'lt]
        omega
      have hj'_eq : jb b' = j' := by
        have h1 : (zbar.1 ^ (jb b').val) (Quotient.out O) = b' := by
          rw [← hbO]; exact hjb b'
        have h2 : (zbar.1 ^ j'.val) (Quotient.out O) = b' := by
          apply zbar.1.injective
          rw [← Equiv.Perm.mul_apply, ← pow_succ', hj'val, hjb b]
          change b = zbar.1 (zbar.1⁻¹ b)
          exact ((Equiv.Perm.mul_apply zbar.1 zbar.1⁻¹ b).symm.trans (by
            rw [mul_inv_cancel, Equiv.Perm.one_apply])).symm
        exact perm_prime_pow_inj_of_not_fix zbar.1 hzbar_p (Quotient.out O)
          (hzbar_nfp _) (h1.trans h2.symm)
      have hconj_eq : conjK (z⁻¹ ^ (jb b).val) (conjK z m) = conjK (z⁻¹ ^ (jb b').val) m := by
        rw [hj'_eq, ← hj'val, pow_succ]
        ext
        simp [conjK, mul_assoc]
      change Multiplicative.toAdd (iso O ((res (Quotient.out O)).rangeRestrict
        (conjK (z⁻¹ ^ (jb b).val) (conjK z m)))) =
          Multiplicative.toAdd (iso O' ((res (Quotient.out O')).rangeRestrict
            (conjK (z⁻¹ ^ (jb b').val) m)))
      rw [hconj_eq]
      have hsubst : ∀ {O₁ O₂ : Ω} (hO : O₁ = O₂) (k₀ : K),
          iso O₁ ((res (Quotient.out O₁)).rangeRestrict k₀) =
            iso O₂ ((res (Quotient.out O₂)).rangeRestrict k₀) := by
        rintro O₁ O₂ rfl k₀
        rfl
      rw [hsubst hOO' _]
  -- Submodule W = image of E ⊓ K under φFun
  let W : Submodule (ZMod p) (B → ZMod p) :=
    { carrier := {w : B → ZMod p | ∃ m : K, m.1 ∈ E ∧ φFun m = w}
      zero_mem' := ⟨1, E.one_mem, hφ_one⟩
      add_mem' := by
        rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
        exact ⟨m₁ * m₂, E.mul_mem hm₁ hm₂, hφ_mul m₁ m₂⟩
      smul_mem' := by
        rintro a _ ⟨m, hm, rfl⟩
        refine ⟨m ^ a.val, E.pow_mem hm a.val, ?_⟩
        rw [hφ_pow, ZMod.natCast_zmod_val] }
  have hWinv : ∀ w ∈ W, (fun b => w (zbar.1⁻¹ b)) ∈ W := by
    rintro w ⟨m, hmE, rfl⟩
    refine ⟨conjK z m, Subgroup.Normal.conj_mem inferInstance m.1 hmE z, ?_⟩
    ext b
    exact hφ_shift m b
  obtain ⟨TW, hTWcard, hTWspan⟩ := module_shift_gen zbar.1 hzbar_p hzbar_nfp W hWinv
  have hTWcard' : TW.card ≤ p ^ (k - 2) := by
    calc TW.card ≤ Nat.card Ω := hTWcard
      _ = Fintype.card Ω := Nat.card_eq_fintype_card
      _ = p ^ (k - 2) := hΩ_card
  let liftEK : W → G := fun w => w.2.choose.1
  have hliftEK_K : ∀ w : W, liftEK w ∈ K := fun w => w.2.choose.2
  have hliftEK_E : ∀ w : W, liftEK w ∈ E := fun w => w.2.choose_spec.1
  have hliftEK_φ : ∀ w : W, φFun ⟨liftEK w, hliftEK_K w⟩ = w.1 := fun w => w.2.choose_spec.2
  let T₁ : Finset G := TW.image liftEK
  have hT₁sub : (T₁ : Set G) ⊆ (E ⊓ K : Subgroup G) := by
    intro g hg
    simp only [T₁, Finset.mem_coe, Finset.mem_image] at hg
    obtain ⟨w, _, rfl⟩ := hg
    exact ⟨hliftEK_E w, hliftEK_K w⟩
  have hT₁card : T₁.card ≤ p ^ (k - 2) := Finset.card_image_le.trans hTWcard'
  refine ⟨T₁, hT₁sub, hT₁card, ?_⟩
  let L : Subgroup G := Subgroup.normalClosure (T₁ : Set G)
  have : L.Normal := inferInstance
  refine le_antisymm (Subgroup.normalClosure_le_normal hT₁sub) ?_
  intro e ⟨heE, heK⟩
  let me : K := ⟨e, heK⟩
  let we : W := ⟨φFun me, me, heE, rfl⟩
  have hwe_mem : we ∈ (⊤ : Submodule (ZMod p) W) := trivial
  rw [← hTWspan] at hwe_mem
  have hgen : ∀ (u : W), u ∈ Submodule.span (ZMod p)
      {u : W | ∃ w ∈ TW, ∃ r < p, u.1 = (fun b => w.1 ((zbar.1⁻¹ ^ r) b))} →
      ∀ m : K, φFun m = u.1 → m.1 ∈ L := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u₁ hu₁ =>
      rcases hu₁ with ⟨w, hw, r, _, hu_eq⟩
      intro m hmφ
      let mw : K := ⟨liftEK w, hliftEK_K w⟩
      have hshiftPow : ∀ (s : ℕ) (m₀ : K) (b : B),
          φFun ((conjK z)^[s] m₀) b = φFun m₀ ((zbar.1⁻¹ ^ s) b) := by
        intro s
        induction s with
        | zero => intro m₀ b; simp
        | succ s ih =>
          intro m₀ b
          rw [Function.iterate_succ_apply', hφ_shift, ih m₀ (zbar.1⁻¹ b),
            pow_succ, Equiv.Perm.mul_apply]
      have heq_m : m = (conjK z)^[r] mw := by
        apply hφ_inj
        ext b
        rw [hmφ, hu_eq, hshiftPow r mw b, hliftEK_φ w]
      have hconj_L : ∀ (s : ℕ) (m₀ : K), m₀.1 ∈ L → ((conjK z)^[s] m₀).1 ∈ L := by
        intro s m₀ hm₀
        induction s with
        | zero => simpa using hm₀
        | succ s ih =>
          rw [Function.iterate_succ_apply']
          exact Subgroup.Normal.conj_mem inferInstance _ ih z
      have hmwL : mw.1 ∈ L :=
        Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_image_of_mem liftEK hw))
      rw [heq_m]
      exact hconj_L r mw hmwL
    | zero =>
      intro m hmφ
      have hm1 : m = 1 := hφ_inj (hmφ.trans hφ_one.symm)
      rw [hm1]
      exact L.one_mem
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro m hmφ
      obtain ⟨m₁, _, hm₁⟩ := u₁.2
      obtain ⟨m₂, _, hm₂⟩ := u₂.2
      have hm_eq : m = m₁ * m₂ := hφ_inj (by
        rw [hφ_mul, hm₁, hm₂]
        exact hmφ)
      rw [hm_eq, Subgroup.coe_mul]
      exact L.mul_mem (ih₁ m₁ hm₁) (ih₂ m₂ hm₂)
    | smul a u₁ _ ih₁ =>
      intro m hmφ
      obtain ⟨m₁, _, hm₁⟩ := u₁.2
      have hm_eq : m = m₁ ^ a.val := hφ_inj (by
        rw [hφ_pow, ZMod.natCast_zmod_val, hm₁]
        exact hmφ)
      rw [hm_eq, Subgroup.coe_pow]
      exact L.pow_mem (ih₁ m₁ hm₁) a.val
  exact hgen we hwe_mem me rfl

private theorem transitive_pgroup_normal_gen {p : ℕ} [hp : Fact p.Prime] :
    ∀ k : ℕ, 2 ≤ k → ∀ {α : Type} [Fintype α] [DecidableEq α],
      Fintype.card α = p ^ k →
      ∀ (G : Subgroup (Equiv.Perm α)), IsPGroup p G → MulAction.IsPretransitive G α →
      ∀ (E : Subgroup G) [E.Normal],
        ∃ T : Finset G, (T : Set G) ⊆ (E : Set G) ∧
          T.card ≤ 2 * p ^ (k - 2) ∧ Subgroup.normalClosure (T : Set G) = E := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro α _ _ hcardα G hG htrans E hEN
    classical
    let _ : Fintype G := Fintype.ofFinite G
    obtain ⟨M, hMidx, proj, hproj_smul, hfib⟩ := block_system_exists hk hcardα G hG htrans
    let B := G ⧸ M
    let _ : Fintype B := Fintype.ofFinite B
    let π : G →* Equiv.Perm B := MulAction.toPermHom G B
    have hproj : ∀ (g : G) (x : α), proj (g • x) = π g (proj x) := hproj_smul
    have hcardB : Fintype.card B = p ^ (k - 1) := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hMidx]
    let S : Subgroup (Equiv.Perm B) := π.range
    have hS : IsPGroup p S :=
      IsPGroup.of_surjective hG π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
    have hStrans : MulAction.IsPretransitive S B := by
      constructor
      intro b₁ b₂
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective b₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective b₂
      refine ⟨⟨π (g₂ * g₁⁻¹), ⟨g₂ * g₁⁻¹, rfl⟩⟩, ?_⟩
      change (g₂ * g₁⁻¹) • (g₁ : G ⧸ M) = (g₂ : G ⧸ M)
      change (((g₂ * g₁⁻¹) * g₁ : G) : G ⧸ M) = (g₂ : G ⧸ M)
      simp [mul_assoc]
    obtain ⟨T₁, hT₁sub, hT₁card, hT₁gen⟩ :=
      kernel_normal_gen hk hcardB G hG proj π hproj hStrans
        (fun b => (Nat.card_eq_fintype_card (α := {x : α // proj x = b})).symm.trans (hfib b)) E
    let πS : G →* S := π.rangeRestrict
    have hπS_surj : Function.Surjective πS := MonoidHom.rangeRestrict_surjective π
    have hπS_ker : πS.ker = π.ker := MonoidHom.ker_rangeRestrict π
    let E_S : Subgroup S := E.map πS
    have : E_S.Normal := Subgroup.Normal.map hEN πS hπS_surj
    have hT₂ : ∃ T₂ : Finset S, (T₂ : Set S) ⊆ (E_S : Set S) ∧
        Subgroup.normalClosure (T₂ : Set S) = E_S ∧
        T₁.card + T₂.card ≤ 2 * p ^ (k - 2) := by
      by_cases hk2 : k = 2
      · have hcardBp : Fintype.card B = p := by rw [hcardB, hk2]; simp
        obtain ⟨hcardS, hcycS, c, hzpS, _, _⟩ := perm_p_transitive_cyclic hcardBp hS hStrans
        by_cases hEbot : E_S = ⊥
        · refine ⟨∅, by simp, ?_, ?_⟩
          · rw [hEbot]; simp
          · rw [hEbot] at *; simp [hk2] at *; exact le_trans hT₁card (by omega)
        · have hEtop : E_S = ⊤ := by
            have hdvd : Nat.card E_S ∣ Nat.card S := Subgroup.card_subgroup_dvd_card E_S
            rw [hcardS] at hdvd
            have hgt1 : 1 < Nat.card E_S := by
              rw [Finite.one_lt_card_iff_nontrivial]
              obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hEbot
              exact ⟨⟨x, 1, hx1⟩⟩
            have hcardE : Nat.card E_S = p := (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
            exact Subgroup.eq_top_of_card_eq E_S (hcardE.trans hcardS.symm)
          refine ⟨{c}, by rw [hEtop]; simp, ?_, ?_⟩
          · rw [hEtop]
            have hle1 : (⊤ : Subgroup S) ≤ Subgroup.normalClosure (Subgroup.zpowers c : Set S) := by
              conv_lhs => rw [← hzpS]
              exact Subgroup.le_normalClosure
            exact top_le_iff.mp (hle1.trans (by
              apply Subgroup.normalClosure_le_normal
              exact Subgroup.zpowers_le.mpr
                (Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_singleton_self c)))))
          · simp only [Finset.card_singleton]
            rw [hk2, Nat.sub_self, pow_zero] at hT₁card ⊢
            omega
      · have hk3 : 3 ≤ k := by omega
        have hk1 : 2 ≤ k - 1 := by omega
        obtain ⟨T₂, hT₂sub, hT₂card, hT₂gen⟩ :=
          ih (k - 1) (by omega) hk1 hcardB S hS hStrans E_S
        refine ⟨T₂, hT₂sub, hT₂gen, ?_⟩
        have hpow_le : 2 * p ^ (k - 1 - 2) ≤ p ^ (k - 2) := by
          have hexp : k - 2 = (k - 1 - 2) + 1 := by omega
          conv_rhs => rw [hexp, pow_succ']
          exact Nat.mul_le_mul_right _ hp.out.two_le
        omega
    obtain ⟨T₂, hT₂sub, hT₂gen, hsum⟩ := hT₂
    obtain ⟨T, hTsub, hTcard, hTgen⟩ :=
      exists_normalClosure_of_quotient E π.ker πS hπS_surj hπS_ker hT₁sub hT₁gen hT₂sub hT₂gen
    exact ⟨T, hTsub, hTcard.trans hsum, hTgen⟩

private theorem transitive_pgroup_normal_gen_p3 :
    ∀ k : ℕ, 2 ≤ k → ∀ {α : Type} [Fintype α] [DecidableEq α],
      Fintype.card α = 3 ^ k →
      ∀ (G : Subgroup (Equiv.Perm α)), IsPGroup 3 G → MulAction.IsPretransitive G α →
      ∀ (E : Subgroup G) [E.Normal],
        ∃ T : Finset G, (T : Set G) ⊆ (E : Set G) ∧
          2 * T.card ≤ 3 ^ (k - 1) + 1 ∧ Subgroup.normalClosure (T : Set G) = E := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro α _ _ hcardα G hG htrans E hEN
    classical
    let _ : Fintype G := Fintype.ofFinite G
    obtain ⟨M, hMidx, proj, hproj_smul, hfib⟩ := block_system_exists (p := 3) hk hcardα G hG htrans
    let B := G ⧸ M
    let _ : Fintype B := Fintype.ofFinite B
    let π : G →* Equiv.Perm B := MulAction.toPermHom G B
    have hproj : ∀ (g : G) (x : α), proj (g • x) = π g (proj x) := hproj_smul
    have hcardB : Fintype.card B = 3 ^ (k - 1) := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hMidx]
    let S : Subgroup (Equiv.Perm B) := π.range
    have hS : IsPGroup 3 S :=
      IsPGroup.of_surjective hG π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
    have hStrans : MulAction.IsPretransitive S B := by
      constructor
      intro b₁ b₂
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective b₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective b₂
      refine ⟨⟨π (g₂ * g₁⁻¹), ⟨g₂ * g₁⁻¹, rfl⟩⟩, ?_⟩
      change (g₂ * g₁⁻¹) • (g₁ : G ⧸ M) = (g₂ : G ⧸ M)
      change (((g₂ * g₁⁻¹) * g₁ : G) : G ⧸ M) = (g₂ : G ⧸ M)
      simp [mul_assoc]
    obtain ⟨T₁, hT₁sub, hT₁card, hT₁gen⟩ :=
      kernel_normal_gen (p := 3) hk hcardB G hG proj π hproj hStrans
        (fun b => (Nat.card_eq_fintype_card (α := {x : α // proj x = b})).symm.trans (hfib b)) E
    let πS : G →* S := π.rangeRestrict
    have hπS_surj : Function.Surjective πS := MonoidHom.rangeRestrict_surjective π
    have hπS_ker : πS.ker = π.ker := MonoidHom.ker_rangeRestrict π
    let E_S : Subgroup S := E.map πS
    have : E_S.Normal := Subgroup.Normal.map hEN πS hπS_surj
    have hT₂ : ∃ T₂ : Finset S, (T₂ : Set S) ⊆ (E_S : Set S) ∧
        Subgroup.normalClosure (T₂ : Set S) = E_S ∧
        2 * (T₁.card + T₂.card) ≤ 3 ^ (k - 1) + 1 := by
      by_cases hk2 : k = 2
      · have hcardBp : Fintype.card B = 3 := by rw [hcardB, hk2]; simp
        obtain ⟨hcardS, hcycS, c, hzpS, _, _⟩ := perm_p_transitive_cyclic (p := 3) hcardBp hS hStrans
        by_cases hEbot : E_S = ⊥
        · refine ⟨∅, by simp, ?_, ?_⟩
          · rw [hEbot]; simp
          · subst hk2; simp at hT₁card ⊢; omega
        · have hEtop : E_S = ⊤ := by
            have hdvd : Nat.card E_S ∣ Nat.card S := Subgroup.card_subgroup_dvd_card E_S
            rw [hcardS] at hdvd
            have hgt1 : 1 < Nat.card E_S := by
              rw [Finite.one_lt_card_iff_nontrivial]
              obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hEbot
              exact ⟨⟨x, 1, hx1⟩⟩
            have hcardE : Nat.card E_S = 3 :=
              (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd |>.resolve_left hgt1.ne'
            exact Subgroup.eq_top_of_card_eq E_S (hcardE.trans hcardS.symm)
          refine ⟨{c}, by rw [hEtop]; simp, ?_, ?_⟩
          · rw [hEtop]
            have hle1 : (⊤ : Subgroup S) ≤ Subgroup.normalClosure (Subgroup.zpowers c : Set S) := by
              conv_lhs => rw [← hzpS]
              exact Subgroup.le_normalClosure
            exact top_le_iff.mp (hle1.trans (by
              apply Subgroup.normalClosure_le_normal
              exact Subgroup.zpowers_le.mpr
                (Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_singleton_self c)))))
          · simp only [Finset.card_singleton]
            subst hk2; simp at hT₁card ⊢; omega
      · have hk3 : 3 ≤ k := by omega
        have hk1 : 2 ≤ k - 1 := by omega
        obtain ⟨T₂, hT₂sub, hT₂card, hT₂gen⟩ :=
          ih (k - 1) (by omega) hk1 hcardB S hS hStrans E_S
        refine ⟨T₂, hT₂sub, hT₂gen, ?_⟩
        have hsub : k - 1 - 1 = k - 2 := by omega
        rw [hsub] at hT₂card
        have hexp : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ']
        omega
    obtain ⟨T₂, hT₂sub, hT₂gen, hsum⟩ := hT₂
    obtain ⟨T, hTsub, hTcard, hTgen⟩ :=
      exists_normalClosure_of_quotient E π.ker πS hπS_surj hπS_ker hT₁sub hT₁gen hT₂sub hT₂gen
    exact ⟨T, hTsub, by omega, hTgen⟩

/- --- Part D: Generator bound for intransitive p-groups with all orbits >= p^2 -/

private theorem pgroup_gen_of_large_orbits {p : ℕ} [hp : Fact p.Prime]
    {β : Type} [Fintype β] [DecidableEq β]
    (H : Subgroup (Equiv.Perm β)) (hH : IsPGroup p H)
    (hlarge : ∀ x : β, p ^ 2 ≤ Nat.card (MulAction.orbit H x)) :
    ∃ T : Finset H, T.card ≤ 2 * (Fintype.card β / p ^ 2) ∧
      Subgroup.closure (T : Set H) = ⊤ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let Ω := MulAction.orbitRel.Quotient H β
  let t := Fintype.card Ω
  let eΩ : Ω ≃ Fin t := Fintype.equivFin Ω
  let O (i : Fin t) : Finset β :=
    Finset.univ.filter (fun x : β => eΩ (Quotient.mk'' x : Ω) = i)
  have hO_stab : ∀ (i : Fin t) (h : H) (x : β), x ∈ O i → h • x ∈ O i := by
    intro i h x hx
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change eΩ ⟦h • x⟧ = i
    rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
    exact hx
  have hO_inv_stab : ∀ (i : Fin t) (h : H) (x : β), x ∈ O i → h⁻¹ • x ∈ O i :=
    fun i h x hx => hO_stab i h⁻¹ x hx
  have hO_info : ∀ i : Fin t, ∃ k : ℕ, 2 ≤ k ∧ Fintype.card {x : β // x ∈ O i} = p ^ k ∧
      p ^ 2 ∣ (O i).card := by
    intro i
    let orb := eΩ.symm i
    let x₀ := Quotient.out orb
    have hx₀ : (Quotient.mk'' x₀ : Ω) = orb := Quotient.out_eq orb
    have eFib : {x : β // x ∈ O i} ≃ MulAction.orbit H x₀ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hq : (Quotient.mk'' x : Ω) = orb := eΩ.injective (by simpa [orb] using hx)
          rw [← hx₀] at hq
          exact Quotient.exact' hq⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
          have hq : (Quotient.mk'' x : Ω) = Quotient.mk'' x₀ := Quotient.sound' hx
          rw [hq, hx₀, Equiv.apply_symm_apply]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_orb := hH.card_orbit x₀
    obtain ⟨k, hk⟩ := hcard_orb
    have hcard_eq : Fintype.card {x : β // x ∈ O i} = p ^ k := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eFib, hk]
    have hge : p ^ 2 ≤ p ^ k := hk ▸ hlarge x₀
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : p ^ k < p ^ 2 := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    refine ⟨k, hk2, hcard_eq, ?_⟩
    rw [← Fintype.card_coe (O i), hcard_eq]
    conv_rhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    exact dvd_mul_left _ _
  let N (j : ℕ) : Subgroup H :=
    { carrier := {h : H | ∀ i : Fin t, j ≤ i.val → ∀ x ∈ O i, h.1 x = x}
      one_mem' := fun _ _ _ _ => rfl
      mul_mem' := by
        intro a b ha hb i hi x hx
        rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hb i hi x hx, ha i hi x hx]
      inv_mem' := by
        intro a ha i hi x hx
        apply a.1.injective
        rw [← Equiv.Perm.mul_apply, Subgroup.coe_inv, mul_inv_cancel, Equiv.Perm.one_apply,
          ha i hi x hx] }
  have hNNorm : ∀ j : ℕ, (N j).Normal := by
    intro j
    constructor
    intro a ha g i hi x hx
    have hxg : g⁻¹ • x ∈ O i := hO_inv_stab i g x hx
    have ha1 := ha i hi (g⁻¹ • x) hxg
    change (g * a * g⁻¹).1 x = x
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change a.1 ((g⁻¹).1 x) = (g⁻¹).1 x at ha1
    rw [ha1]
    change g.1 (g.1⁻¹ x) = x
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hN0 : N 0 = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    ext x
    let i := eΩ (Quotient.mk'' x : Ω)
    have hx : x ∈ O i := by simp [O, i]
    exact hh i (Nat.zero_le _) x hx
  have hNt : N t = ⊤ := by
    rw [eq_top_iff]
    intro h _ i hi _ _
    exact absurd hi (not_le_of_gt i.isLt)
  have hind : ∀ j : ℕ, j ≤ t → ∃ T : Finset H, (T : Set H) ⊆ (N j : Set H) ∧
      T.card ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < j), 2 * ((O i).card / p ^ 2) ∧
      Subgroup.normalClosure (T : Set H) = N j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨∅, by simp, Nat.zero_le _, ?_⟩
      rw [hN0]; simp
    | succ j ih =>
      intro hj1
      obtain ⟨Tj, hTj_sub, hTj_card, hTj_gen⟩ := ih (Nat.le_of_succ_le hj1)
      let i₀ : Fin t := ⟨j, hj1⟩
      let Fib := {x : β // x ∈ O i₀}
      let π : H →* Equiv.Perm Fib :=
        { toFun := fun h =>
            { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, hO_stab i₀ h x hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨h⁻¹.1 x, hO_inv_stab i₀ h x hx⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (by
                change h.1⁻¹ (h.1 x) = x
                rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
              right_inv := fun ⟨x, _⟩ => Subtype.ext (by
                change h.1 (h.1⁻¹ x) = x
                rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]) }
          map_one' := by ext ⟨x, _⟩; rfl
          map_mul' := fun a b => by ext ⟨x, _⟩; rfl }
      have hker : N (j + 1) ⊓ π.ker = N j := by
        ext h
        simp only [Subgroup.mem_inf, MonoidHom.mem_ker, N, Subgroup.mem_mk]
        constructor
        · rintro ⟨hj1', hker'⟩ i hi x hx
          rcases eq_or_lt_of_le hi with heq | hlt
          · have hi0 : i = i₀ := Fin.ext heq.symm
            subst hi0
            have := congrArg (fun σ : Equiv.Perm Fib => (σ ⟨x, hx⟩).1) hker'
            exact this
          · exact hj1' i hlt x hx
        · intro hj'
          refine ⟨fun i hi x hx => hj' i (by omega) x hx, ?_⟩
          ext ⟨x, hx⟩
          exact hj' i₀ (le_refl j) x hx
      let S := π.range
      have hS : IsPGroup p S :=
        IsPGroup.of_surjective hH π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
      have hStrans : MulAction.IsPretransitive S Fib := by
        constructor
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hq : (Quotient.mk'' y : Ω) = Quotient.mk'' x := eΩ.injective (hy.trans hx.symm)
        obtain ⟨h, hh⟩ := Quotient.exact' hq
        refine ⟨⟨π h, ⟨h, rfl⟩⟩, Subtype.ext hh⟩
      obtain ⟨k0, hk0_ge, hcardFib, hdvd0⟩ := hO_info i₀
      let πS : H →* S := π.rangeRestrict
      have hπS_surj : Function.Surjective πS := MonoidHom.rangeRestrict_surjective π
      have hπS_ker : πS.ker = π.ker := MonoidHom.ker_rangeRestrict π
      have : (N (j + 1)).Normal := hNNorm (j + 1)
      have : (π.ker).Normal := inferInstance
      let E_S : Subgroup S := (N (j + 1)).map πS
      have : E_S.Normal := Subgroup.Normal.map (hNNorm (j + 1)) πS hπS_surj
      obtain ⟨T₂, hT₂sub, hT₂card, hT₂gen⟩ :=
        transitive_pgroup_normal_gen k0 hk0_ge hcardFib S hS hStrans E_S
      rw [← hker] at hTj_sub hTj_gen
      obtain ⟨T, hTsub, hTcard, hTgen⟩ :=
        exists_normalClosure_of_quotient (N (j + 1)) π.ker πS hπS_surj hπS_ker hTj_sub hTj_gen
          hT₂sub hT₂gen
      refine ⟨T, hTsub, ?_, hTgen⟩
      have hT₂div : T₂.card ≤ 2 * ((O i₀).card / p ^ 2) := by
        have hkpow : 2 * p ^ (k0 - 2) = 2 * ((O i₀).card / p ^ 2) := by
          congr 1
          rw [← Fintype.card_coe (O i₀), hcardFib]
          have : p ^ k0 = p ^ 2 * p ^ (k0 - 2) := by
            conv_lhs => rw [show k0 = 2 + (k0 - 2) by omega, pow_add]
          rw [this, Nat.mul_div_right _ (pow_pos hp.out.pos 2)]
        exact hkpow ▸ hT₂card
      have hfilt : Finset.univ.filter (fun i : Fin t => i.val < j + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin t => i.val < j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]
        omega
      have hi₀not : i₀ ∉ Finset.univ.filter (fun i : Fin t => i.val < j) := by
        simp [i₀]
      rw [hfilt, Finset.sum_insert hi₀not]
      omega
  obtain ⟨T, _, hTcard, hTgen⟩ := hind t le_rfl
  rw [hNt] at hTgen
  have hcl : Subgroup.closure (T : Set H) = ⊤ :=
    closure_eq_top_of_normalClosure_eq_top hH hTgen
  refine ⟨T, ?_, hcl⟩
  have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < t), 2 * ((O i).card / p ^ 2) ≤
      2 * (Fintype.card β / p ^ 2) := by
    have hfiltAll : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
      ext i; simp
    rw [hfiltAll, ← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    have hdvdSum : p ^ 2 * ∑ i : Fin t, ((O i).card / p ^ 2) = Fintype.card β := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin t, p ^ 2 * ((O i).card / p ^ 2) = (O i).card := by
        intro i
        obtain ⟨_, _, _, hd⟩ := hO_info i
        exact Nat.mul_div_cancel' hd
      simp_rw [hterm]
      have hpartβ : (Σ i : Fin t, {x : β // x ∈ O i}) ≃ β :=
        { toFun := fun ⟨_, x⟩ => x.1
          invFun := fun x => ⟨eΩ (Quotient.mk'' x : Ω), ⟨x, by simp [O]⟩⟩
          left_inv := fun ⟨i, ⟨x, hx⟩⟩ => by
            simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            subst hx
            rfl
          right_inv := fun _ => rfl }
      calc ∑ i : Fin t, (O i).card
          = ∑ i : Fin t, Fintype.card {x : β // x ∈ O i} := by simp [Fintype.card_coe]
        _ = Fintype.card (Σ i : Fin t, {x : β // x ∈ O i}) := (Fintype.card_sigma).symm
        _ = Fintype.card β := Fintype.card_congr hpartβ
    exact (calc ∑ i : Fin t, ((O i).card / p ^ 2)
        = (p ^ 2 * ∑ i : Fin t, ((O i).card / p ^ 2)) / p ^ 2 :=
          (Nat.mul_div_right _ (pow_pos hp.out.pos 2)).symm
      _ = Fintype.card β / p ^ 2 := by rw [hdvdSum]).le
  exact hTcard.trans hsum_eq

/- --- Part F: Bounding total p-subgroups of S_m via block decomposition and parameterization -/

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { toEquiv := Equiv.permCongr e
    map_mul' := fun a b => by ext x; simp [Equiv.permCongr_apply] }

private theorem map_mulAut_conj_eq_permCongr {α : Type*} (σ : Equiv.Perm α)
    (H : Subgroup (Equiv.Perm α)) :
    H.map (MulAut.conj σ).toMonoidHom = H.map (permCongrMulEquiv σ).toMonoidHom := by
  have hfn : (MulAut.conj σ).toMonoidHom = (permCongrMulEquiv σ).toMonoidHom := by
    ext g x
    change (σ * g * σ⁻¹) x = (Equiv.permCongr σ g) x
    rw [Equiv.permCongr_apply]
    rfl
  rw [hfn]

private def shiftPerm {p k r : ℕ} (v : Fin k → ZMod p) :
    Equiv.Perm ((Fin k × ZMod p) ⊕ Fin r) :=
  { toFun := Sum.map (fun x => (x.1, x.2 + v x.1)) id
    invFun := Sum.map (fun x => (x.1, x.2 - v x.1)) id
    left_inv := fun s => by
      cases s with
      | inl x => simp
      | inr y => rfl
    right_inv := fun s => by
      cases s with
      | inl x => simp
      | inr y => rfl }

private def shiftHom (p k r : ℕ) :
    Multiplicative (Fin k → ZMod p) →* Equiv.Perm ((Fin k × ZMod p) ⊕ Fin r) :=
  { toFun := fun x => shiftPerm (Multiplicative.toAdd x)
    map_one' := by
      ext s
      cases s with
      | inl a => simp [shiftPerm]
      | inr b => rfl
    map_mul' := fun x y => by
      ext s
      cases s with
      | inl a =>
        change Sum.inl (a.1, a.2 + (Multiplicative.toAdd x a.1 + Multiplicative.toAdd y a.1)) =
          Sum.inl (a.1, (a.2 + Multiplicative.toAdd y a.1) + Multiplicative.toAdd x a.1)
        rw [add_comm (Multiplicative.toAdd x a.1), add_assoc]
      | inr b => rfl }

private theorem shiftHom_injective {p k r : ℕ} : Function.Injective (shiftHom p k r) := by
  intro x y h
  have hadd : Multiplicative.toAdd x = Multiplicative.toAdd y := by
    ext i
    have h0 := congrFun (congrArg DFunLike.coe h) (Sum.inl (i, (0 : ZMod p)))
    change Sum.inl (i, (0 : ZMod p) + Multiplicative.toAdd x i) =
      Sum.inl (i, (0 : ZMod p) + Multiplicative.toAdd y i) at h0
    have h1 := (Prod.mk.inj (Sum.inl.inj h0)).2
    simpa only [zero_add] using h1
  exact Multiplicative.toAdd.injective hadd

private noncomputable def canonEquiv (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    (Fin (Fintype.card α / p) × ZMod p) ⊕ Fin (Fintype.card α % p) ≃ α :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin,
      Nat.mul_comm, Nat.div_add_mod])

private noncomputable def embedD₀ (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    Multiplicative (Fin (Fintype.card α / p) → ZMod p) →* Equiv.Perm α :=
  (permCongrMulEquiv (canonEquiv p α)).toMonoidHom.comp (shiftHom p _ _)

private theorem embedD₀_injective (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] : Function.Injective (embedD₀ p α) :=
  (permCongrMulEquiv (canonEquiv p α)).injective.comp shiftHom_injective

private noncomputable def D₀ (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] : Subgroup (Equiv.Perm α) :=
  (embedD₀ p α).range

private noncomputable def D₀_equiv (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    D₀ p α ≃* Multiplicative (Fin (Fintype.card α / p) → ZMod p) :=
  (MonoidHom.ofInjective (embedD₀_injective p α)).symm

private theorem D₀_card (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    Nat.card (D₀ p α) = p ^ (Fintype.card α / p) := by
  rw [Nat.card_congr (D₀_equiv p α).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem D₀_card_subgroups_weighted_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) (B : ℝ)
    (hB : ∀ r : Fin (Fintype.card α / p + 1),
      ((r.val * (Fintype.card α / p - r.val) + (Fintype.card α / p - r.val) * k : ℕ) : ℝ) ≤ B) :
    (Nat.card (Σ U : Subgroup (D₀ p α), (Fin k → (D₀ p α) ⧸ U)) : ℝ) ≤
      2 * ((Fintype.card α / p : ℕ) + 1 : ℝ) * (p : ℝ) ^ B := by
  classical
  let eMul := D₀_equiv p α
  let eSub : Subgroup (D₀ p α) ≃ Subgroup (Multiplicative (Fin (Fintype.card α / p) → ZMod p)) :=
    { toFun := Subgroup.map eMul.toMonoidHom
      invFun := Subgroup.map eMul.symm.toMonoidHom
      left_inv := fun H => by
        rw [Subgroup.map_map]
        have hcomp : eMul.symm.toMonoidHom.comp eMul.toMonoidHom = MonoidHom.id _ := by
          ext x; simp
        rw [hcomp, Subgroup.map_id]
      right_inv := fun H => by
        rw [Subgroup.map_map]
        have hcomp : eMul.toMonoidHom.comp eMul.symm.toMonoidHom = MonoidHom.id _ := by
          ext x; simp
        rw [hcomp, Subgroup.map_id] }
  have hquot_eq : ∀ U : Subgroup (D₀ p α),
      Nat.card ((D₀ p α) ⧸ U) = Nat.card (Multiplicative (Fin (Fintype.card α / p) → ZMod p) ⧸ eSub U) := by
    intro U
    have hcardG : Nat.card (D₀ p α) = Nat.card (Multiplicative (Fin (Fintype.card α / p) → ZMod p)) :=
      Nat.card_congr eMul.toEquiv
    let eU : U ≃ eSub U :=
      { toFun := fun ⟨x, hx⟩ => ⟨eMul x, ⟨x, hx, rfl⟩⟩
        invFun := fun ⟨y, hy⟩ => ⟨eMul.symm y, by
          obtain ⟨x, hx, rfl⟩ := hy
          simpa using hx⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (eMul.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (eMul.apply_symm_apply y) }
    have hcardU : Nat.card U = Nat.card (eSub U) := Nat.card_congr eU
    have hlag1 := Subgroup.card_eq_card_quotient_mul_card_subgroup U
    have hlag2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (eSub U)
    rw [hcardG, hcardU] at hlag1
    have hpos : 0 < Nat.card (eSub U) := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hpos (hlag1.symm.trans hlag2)
  let _ : Fintype (Subgroup (D₀ p α)) := Fintype.ofFinite _
  let _ : Fintype (Subgroup (Multiplicative (Fin (Fintype.card α / p) → ZMod p))) := Fintype.ofFinite _
  let _ : ∀ U : Subgroup (D₀ p α), Fintype (Fin k → (D₀ p α) ⧸ U) := fun _ => Fintype.ofFinite _
  let _ : ∀ H : Subgroup (Multiplicative (Fin (Fintype.card α / p) → ZMod p)),
      Fintype (Fin k → Multiplicative (Fin (Fintype.card α / p) → ZMod p) ⧸ H) :=
    fun _ => Fintype.ofFinite _
  have hcard_eq :
      Nat.card (Σ U : Subgroup (D₀ p α), (Fin k → (D₀ p α) ⧸ U)) =
      Nat.card (Σ H : Subgroup (Multiplicative (Fin (Fintype.card α / p) → ZMod p)),
        (Fin k → Multiplicative (Fin (Fintype.card α / p) → ZMod p) ⧸ H)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sigma]
    rw [← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun U _ => ?_
    let _ : Fintype ((D₀ p α) ⧸ U) := Fintype.ofFinite _
    let _ : Fintype (Multiplicative (Fin (Fintype.card α / p) → ZMod p) ⧸ eSub U) := Fintype.ofFinite _
    have hfeq : Fintype.card ((D₀ p α) ⧸ U) =
        Fintype.card (Multiplicative (Fin (Fintype.card α / p) → ZMod p) ⧸ eSub U) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hquot_eq U]
    exact Fintype.card_congr (Equiv.arrowCongr (Equiv.refl (Fin k)) (Fintype.equivOfCardEq hfeq))
  rw [hcard_eq]
  exact card_subgroups_weighted_elem_abelian_le hp3 (Fintype.card α / p) k B hB

private theorem small_orbit_conj {p : ℕ} [hp : Fact p.Prime]
    {α : Type} [Fintype α] [DecidableEq α]
    (H₁ : Subgroup (Equiv.Perm α)) (hH₁ : IsPGroup p H₁)
    (hsmall : ∀ x : α, Nat.card (MulAction.orbit H₁ x) < p ^ 2) :
    ∃ σ₁ : Equiv.Perm α, H₁.map (MulAut.conj σ₁).toMonoidHom ≤ D₀ p α := by
  classical
  let n := Fintype.card α
  let _ : Fintype H₁ := Fintype.ofFinite H₁
  let Ω := MulAction.orbitRel.Quotient H₁ α
  let Ω_p : Finset Ω :=
    Finset.univ.filter (fun O : Ω => Nat.card (MulAction.orbit H₁ (Quotient.out O)) = p)
  let k := Ω_p.card
  let Fib (O : Ω) := {x : α // (Quotient.mk'' x : Ω) = O}
  have hpart : (Σ O : Ω, Fib O) ≃ α :=
    { toFun := fun ⟨_, x⟩ => x.1
      invFun := fun x => ⟨Quotient.mk'' x, ⟨x, rfl⟩⟩
      left_inv := fun ⟨O, ⟨x, hx⟩⟩ => by subst hx; rfl
      right_inv := fun _ => rfl }
  have hfib_card : ∀ O : Ω, Fintype.card (Fib O) = Nat.card (MulAction.orbit H₁ (Quotient.out O)) := by
    intro O
    let x₀ := Quotient.out O
    have hOeq : (Quotient.mk'' x₀ : Ω) = O := Quotient.out_eq O
    let eOrb : Fib O ≃ MulAction.orbit H₁ x₀ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, by rw [← hOeq] at hx; exact Quotient.exact' hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by rw [← hOeq]; exact Quotient.sound' hx⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eOrb]
  have hfib_cases : ∀ O : Ω,
      Fintype.card (Fib O) = 1 ∨ Fintype.card (Fib O) = p := by
    intro O
    obtain ⟨r, hr⟩ := hH₁.card_orbit (Quotient.out O)
    have hlt : p ^ r < p ^ 2 := hr ▸ hsmall (Quotient.out O)
    have hrlt : r < 2 := by
      by_contra hge
      have hpow : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
      omega
    rw [hfib_card, hr]
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl <;> simp
  have hfixed_outside : ∀ (x : α), (Quotient.mk'' x : Ω) ∉ Ω_p → ∀ h : H₁, h.1 x = x := by
    intro x hx h
    let O : Ω := Quotient.mk'' x
    have hcard1 : Fintype.card (Fib O) = 1 := by
      rcases hfib_cases O with h1 | hp_eq
      · exact h1
      · exfalso
        apply hx
        simp only [Ω_p, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hfib_card O, hp_eq]
    have hsub : Subsingleton (Fib O) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hx_in : (⟨x, rfl⟩ : Fib O) = ⟨h.1 x, by
        change (⟦h • x⟧ : Ω) = ⟦x⟧
        exact MulAction.orbitRel.Quotient.quotient_smul_eq⟩ :=
      Subsingleton.elim _ _
    exact (congrArg Subtype.val hx_in).symm
  have hk_le_mul : k * p ≤ n := by
    calc k * p
        = ∑ _ ∈ Ω_p, p := by simp [k, Finset.sum_const]
      _ = ∑ O ∈ Ω_p, Fintype.card (Fib O) := by
          refine Finset.sum_congr rfl ?_
          intro O hO
          simp only [Ω_p, Finset.mem_filter, Finset.mem_univ, true_and] at hO
          rw [hfib_card O, hO]
      _ ≤ ∑ O : Ω, Fintype.card (Fib O) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = Fintype.card (Σ O : Ω, Fib O) := (Fintype.card_sigma).symm
      _ = n := Fintype.card_congr hpart
  have hk_div : k ≤ n / p := (Nat.le_div_iff_mul_le hp.out.pos).mpr hk_le_mul
  let eΩp : Fin k ≃ {O : Ω // O ∈ Ω_p} := (Fintype.equivFinOfCardEq (Fintype.card_coe Ω_p)).symm
  let res (i : Fin k) : H₁ →* Equiv.Perm (Fib (eΩp i).1) :=
    { toFun := fun h =>
        { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, by
            change (⟦h • x⟧ : Ω) = (eΩp i).1
            rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
            exact hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨(h⁻¹).1 x, by
            change (⟦h⁻¹ • x⟧ : Ω) = (eΩp i).1
            rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
            exact hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul h.1 x)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (smul_inv_smul h.1 x) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun a b => by
        ext ⟨x, _⟩
        change (a * b).1 x = a.1 (b.1 x)
        rfl }
  have hcyc_orb : ∀ i : Fin k,
      ∃ (ψ : ZMod p ≃ Fib (eΩp i).1) (a : H₁ → ZMod p),
        ∀ (h : H₁) (z : ZMod p), res i h (ψ z) = ψ (z + a h) := by
    intro i
    let O := (eΩp i).1
    have hO_card : Fintype.card (Fib O) = p := by
      have hi := (eΩp i).2
      simp only [Ω_p, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hfib_card O, hi]
    let Si := (res i).range
    have hSi : IsPGroup p Si :=
      IsPGroup.of_surjective hH₁ (res i).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
    have hStrans : MulAction.IsPretransitive Si (Fib O) := by
      constructor
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hq : (Quotient.mk'' y : Ω) = Quotient.mk'' x := hy.trans hx.symm
      obtain ⟨h, hh⟩ := Quotient.exact' hq
      refine ⟨⟨res i h, ⟨h, rfl⟩⟩, Subtype.ext hh⟩
    obtain ⟨_, _, c, hzp, hcOrd, hbij⟩ := perm_p_transitive_cyclic hO_card hSi hStrans
    have hcp : c.1 ^ p = 1 := congrArg Subtype.val (hcOrd ▸ pow_orderOf_eq_one c)
    let x₀ : Fib O := ⟨Quotient.out O, Quotient.out_eq O⟩
    let ψ : ZMod p ≃ Fib O := Equiv.ofBijective (fun z => (c.1 ^ z.val) x₀) (hbij x₀)
    have hact_pow : ∀ (a z : ZMod p), (c.1 ^ a.val) (ψ z) = ψ (z + a) := by
      intro a z
      dsimp [ψ]
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hdiv := Nat.div_add_mod (a.val + z.val) p
      have hmod : (a.val + z.val) % p = (z + a).val := by
        rw [add_comm a.val z.val, ← ZMod.val_add]
      rw [hmod] at hdiv
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hcp, one_pow, one_mul]
    have ha_ex : ∀ h : H₁, ∃ a : ZMod p, (res i).rangeRestrict h = c ^ a.val := by
      intro h
      have hmem : (res i).rangeRestrict h ∈ Subgroup.zpowers c := hzp ▸ Subgroup.mem_top _
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      let a : ZMod p := (m : ZMod p)
      refine ⟨a, ?_⟩
      have hcp_full : c ^ p = 1 := hcOrd ▸ pow_orderOf_eq_one c
      have hmz : c ^ (a.val : ℤ) = c ^ m := by
        have hcast : ((a.val : ℤ) : ZMod p) = (m : ZMod p) := by simp [a]
        have hsub : ((m - (a.val : ℤ) : ℤ) : ZMod p) = 0 := by rw [Int.cast_sub, hcast, sub_self]
        have hmod : (m - (a.val : ℤ)) % (p : ℤ) = 0 :=
          Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (m - (a.val : ℤ)) p).mp hsub)
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
        have hmq : m = (a.val : ℤ) + (p : ℤ) * q := by linarith
        rw [hmq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hcp_full, one_zpow, mul_one]
      rw [← zpow_natCast, hmz, hm]
    let aFun : H₁ → ZMod p := fun h => (ha_ex h).choose
    refine ⟨ψ, aFun, ?_⟩
    intro h z
    have hc_eq : res i h = c.1 ^ (aFun h).val := by
      have := congrArg Subtype.val (ha_ex h).choose_spec
      exact this
    rw [hc_eq]
    exact hact_pow (aFun h) z
  let ψ : ∀ i : Fin k, ZMod p ≃ Fib (eΩp i).1 := fun i => (hcyc_orb i).choose
  let aFun : ∀ i : Fin k, H₁ → ZMod p := fun i => (hcyc_orb i).choose_spec.choose
  have ha_act : ∀ (i : Fin k) (h : H₁) (z : ZMod p), res i h (ψ i z) = ψ i (z + aFun i h) :=
    fun i => (hcyc_orb i).choose_spec.choose_spec
  let Jlt := {j : Fin (n / p) // j.val < k}
  let Jge := {j : Fin (n / p) // ¬ j.val < k}
  let eJ : Jlt ≃ Fin k :=
    { toFun := fun ⟨j, hj⟩ => ⟨j.val, hj⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk_div⟩, i.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eOrbSet : (Σ i : Fin k, Fib (eΩp i).1) ≃ {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} :=
    { toFun := fun ⟨i, x⟩ => ⟨x.1, by rw [x.2]; exact (eΩp i).2⟩
      invFun := fun ⟨x, hx⟩ =>
        let i := eΩp.symm ⟨Quotient.mk'' x, hx⟩
        ⟨i, ⟨x, by
          have hi : (eΩp i).1 = Quotient.mk'' x := congrArg Subtype.val (eΩp.apply_symm_apply _)
          exact hi.symm⟩⟩
      left_inv := fun ⟨i, ⟨x, hx⟩⟩ => by
        have hxO : (⟨Quotient.mk'' x, hx ▸ (eΩp i).2⟩ : {O : Ω // O ∈ Ω_p}) = eΩp i :=
          Subtype.ext hx
        have hi : eΩp.symm ⟨Quotient.mk'' x, hx ▸ (eΩp i).2⟩ = i := by
          rw [hxO, eΩp.symm_apply_apply]
        have hpair : ∀ (i₁ i₂ : Fin k) (h : i₁ = i₂) (y₁ : Fib (eΩp i₁).1) (y₂ : Fib (eΩp i₂).1),
            y₁.1 = y₂.1 → (⟨i₁, y₁⟩ : Σ i : Fin k, Fib (eΩp i).1) = ⟨i₂, y₂⟩ := by
          rintro i₁ _ rfl ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hy
          subst hy
          rfl
        exact hpair _ i hi _ ⟨x, hx⟩ rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let ePS : (Fin k × ZMod p) ≃ (Σ _ : Fin k, ZMod p) :=
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun s => (s.1, s.2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eP' : (Jlt × ZMod p) ≃ {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} :=
    (Equiv.prodCongr eJ (Equiv.refl (ZMod p))).trans
      ((ePS.trans (Equiv.sigmaCongrRight ψ)).trans eOrbSet)
  have hcard_Jlt : Fintype.card Jlt = k := (Fintype.card_congr eJ).trans (Fintype.card_fin k)
  have hcard_Rest : Fintype.card ((Jge × ZMod p) ⊕ Fin (n % p)) =
      Fintype.card {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p} := by
    have h1 : Fintype.card (Jlt × ZMod p) = k * p := by
      rw [Fintype.card_prod, hcard_Jlt, ZMod.card]
    have h2 : Fintype.card {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} = k * p := by
      rw [← Fintype.card_congr eP', h1]
    have htot1 : Fintype.card ((Jlt × ZMod p) ⊕ ((Jge × ZMod p) ⊕ Fin (n % p))) = n := by
      have eSumJ : (Jlt ⊕ Jge) ≃ Fin (n / p) :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun j => if hj : j.val < k then .inl ⟨j, hj⟩ else .inr ⟨j, hj⟩
          left_inv := fun s => by
            cases s with
            | inl x => simp [x.2]
            | inr y => simp [y.2]
          right_inv := fun j => by by_cases hj : j.val < k <;> simp [hj] }
      have eFull : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)) ≃
          ((Jlt × ZMod p) ⊕ ((Jge × ZMod p) ⊕ Fin (n % p))) :=
        ((Equiv.sumCongr (Equiv.prodCongr eSumJ.symm (Equiv.refl (ZMod p))) (Equiv.refl _)).trans
          (Equiv.sumCongr (Equiv.sumProdDistrib Jlt Jge (ZMod p)) (Equiv.refl _))).trans
          (Equiv.sumAssoc _ _ _)
      rw [← Fintype.card_congr eFull, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        ZMod.card, Fintype.card_fin, Nat.mul_comm, Nat.div_add_mod]
    have htot2 : Fintype.card {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} +
        Fintype.card {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p} = n := by
      rw [Fintype.card_subtype_compl, add_tsub_cancel_of_le]
      exact (Fintype.card_subtype_le _).trans le_rfl
    rw [Fintype.card_sum, h1] at htot1
    rw [h2] at htot2
    omega
  let eRest : ((Jge × ZMod p) ⊕ Fin (n % p)) ≃ {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p} :=
    Fintype.equivOfCardEq hcard_Rest
  let eSumJ : (Jlt ⊕ Jge) ≃ Fin (n / p) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun j => if hj : j.val < k then .inl ⟨j, hj⟩ else .inr ⟨j, hj⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y => simp [y.2]
      right_inv := fun j => by by_cases hj : j.val < k <;> simp [hj] }
  let eFull : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)) ≃
      ((Jlt × ZMod p) ⊕ ((Jge × ZMod p) ⊕ Fin (n % p))) :=
    ((Equiv.sumCongr (Equiv.prodCongr eSumJ.symm (Equiv.refl (ZMod p))) (Equiv.refl _)).trans
      (Equiv.sumCongr (Equiv.sumProdDistrib Jlt Jge (ZMod p)) (Equiv.refl _))).trans
      (Equiv.sumAssoc _ _ _)
  let eSplitA : ({x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} ⊕
      {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p}) ≃ α :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if hx : (Quotient.mk'' x : Ω) ∈ Ω_p then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y => simp [y.2]
      right_inv := fun x => by by_cases hx : (Quotient.mk'' x : Ω) ∈ Ω_p <;> simp [hx] }
  let eH : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)) ≃ α :=
    (eFull.trans (Equiv.sumCongr eP' eRest)).trans eSplitA
  let σ₁ : Equiv.Perm α := eH.symm.trans (canonEquiv p α)
  refine ⟨σ₁, ?_⟩
  rw [map_mulAut_conj_eq_permCongr]
  rintro _ ⟨h, hh, rfl⟩
  let v : Fin (n / p) → ZMod p := fun j =>
    if hj : j.val < k then aFun ⟨j.val, hj⟩ ⟨h, hh⟩ else 0
  refine ⟨Multiplicative.ofAdd v, ?_⟩
  have hconj_eq : ∀ y : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)),
      h (eH y) = eH (shiftPerm v y) := by
    intro y
    cases y with
    | inl jz =>
      rcases jz with ⟨j, z⟩
      by_cases hj : j.val < k
      · have heFull : eFull (.inl (j, z)) = .inl (⟨j, hj⟩, z) := by
          simp [eFull, eSumJ, hj]
        have heFull_shift : eFull (.inl (j, z + v j)) = .inl (⟨j, hj⟩, z + v j) := by
          simp [eFull, eSumJ, hj]
        have heH1 : eH (.inl (j, z)) = (ψ (eJ ⟨j, hj⟩) z).1 := by
          change eSplitA (Equiv.sumCongr eP' eRest (eFull (.inl (j, z)))) = _
          rw [heFull]
          rfl
        have heH2 : eH (.inl (j, z + v j)) = (ψ (eJ ⟨j, hj⟩) (z + v j)).1 := by
          change eSplitA (Equiv.sumCongr eP' eRest (eFull (.inl (j, z + v j)))) = _
          rw [heFull_shift]
          rfl
        change h (eH (.inl (j, z))) = eH (.inl (j, z + v j))
        rw [heH1, heH2]
        have hv : v j = aFun (eJ ⟨j, hj⟩) ⟨h, hh⟩ := by simp [v, eJ, hj]
        rw [hv]
        exact congrArg Subtype.val (ha_act (eJ ⟨j, hj⟩) ⟨h, hh⟩ z)
      · have heFull : eFull (.inl (j, z)) = .inr (.inl (⟨j, hj⟩, z)) := by
          simp [eFull, eSumJ, hj]
        have hv : v j = 0 := by simp [v, hj]
        change h (eH (.inl (j, z))) = eH (.inl (j, z + v j))
        rw [hv, add_zero]
        have hout : (Quotient.mk'' (eH (.inl (j, z))) : Ω) ∉ Ω_p := by
          change (Quotient.mk'' (eSplitA (Equiv.sumCongr eP' eRest (eFull (.inl (j, z))))) : Ω) ∉ Ω_p
          rw [heFull]
          exact (eRest (.inl (⟨j, hj⟩, z))).2
        exact hfixed_outside _ hout ⟨h, hh⟩
    | inr r =>
      have heFull : eFull (.inr r) = .inr (.inr r) := by simp [eFull]
      change h (eH (.inr r)) = eH (.inr r)
      have hout : (Quotient.mk'' (eH (.inr r)) : Ω) ∉ Ω_p := by
        change (Quotient.mk'' (eSplitA (Equiv.sumCongr eP' eRest (eFull (.inr r)))) : Ω) ∉ Ω_p
        rw [heFull]
        exact (eRest (.inr r)).2
      exact hfixed_outside _ hout ⟨h, hh⟩
  ext x
  let y := (canonEquiv p α).symm x
  have hx : x = canonEquiv p α y := ((canonEquiv p α).apply_symm_apply x).symm
  rw [hx]
  have hL : ((embedD₀ p α) (Multiplicative.ofAdd v)) ((canonEquiv p α) y) =
      (canonEquiv p α) (shiftPerm v y) := by
    change (Equiv.permCongr (canonEquiv p α) (shiftPerm v)) ((canonEquiv p α) y) = _
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hR : ((permCongrMulEquiv σ₁).toMonoidHom h) ((canonEquiv p α) y) =
      (canonEquiv p α) (eH.symm (h (eH y))) := by
    change (Equiv.permCongr σ₁ h) ((canonEquiv p α) y) = _
    rw [Equiv.permCongr_apply]
    simp only [σ₁, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  rw [hL, hR, hconj_eq y, eH.symm_apply_apply]

private def eSplit (m : ℕ) (A : Finset (Fin m)) :
    {x : Fin m // x ∈ A} ⊕ {x : Fin m // x ∉ A} ≃ Fin m :=
  { toFun := Sum.elim Subtype.val Subtype.val
    invFun := fun x => if hx : x ∈ A then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
    left_inv := fun s => by
      cases s with
      | inl x => simp [x.2]
      | inr y => simp [y.2]
    right_inv := fun x => by by_cases hx : x ∈ A <;> simp [hx] }

private def prodPermHom (α β : Type*) : Equiv.Perm α × Equiv.Perm β →* Equiv.Perm (α ⊕ β) :=
  { toFun := fun p => Equiv.sumCongr p.1 p.2
    map_one' := by ext s; cases s <;> rfl
    map_mul' := fun _ _ => by ext s; cases s <;> rfl }

private theorem prodPermHom_injective (α β : Type*) : Function.Injective (prodPermHom α β) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : a₁ = a₂ := by
    ext x
    have := congrFun (congrArg DFunLike.coe h) (.inl x)
    exact Sum.inl.inj this
  have hb : b₁ = b₂ := by
    ext y
    have := congrFun (congrArg DFunLike.coe h) (.inr y)
    exact Sum.inr.inj this
  exact Prod.ext ha hb

private def blockEmbed (m : ℕ) (A : Finset (Fin m)) :
    Equiv.Perm {x : Fin m // x ∈ A} × Equiv.Perm {x : Fin m // x ∉ A} →* Equiv.Perm (Fin m) :=
  (permCongrMulEquiv (eSplit m A)).toMonoidHom.comp (prodPermHom _ _)

private theorem blockEmbed_injective (m : ℕ) (A : Finset (Fin m)) :
    Function.Injective (blockEmbed m A) :=
  (permCongrMulEquiv (eSplit m A)).injective.comp (prodPermHom_injective _ _)

private theorem conj_blockEmbed (m : ℕ) (A : Finset (Fin m))
    (σ₁ : Equiv.Perm {x : Fin m // x ∈ A}) (σ₂ : Equiv.Perm {x : Fin m // x ∉ A})
    (h₁ : Equiv.Perm {x : Fin m // x ∈ A}) (h₂ : Equiv.Perm {x : Fin m // x ∉ A}) :
    MulAut.conj (blockEmbed m A (σ₁, σ₂)) (blockEmbed m A (h₁, h₂)) =
      blockEmbed m A (MulAut.conj σ₁ h₁, MulAut.conj σ₂ h₂) := by
  have hmul : (blockEmbed m A (σ₁, σ₂)) * (blockEmbed m A (h₁, h₂)) *
      (blockEmbed m A (σ₁, σ₂))⁻¹ =
      blockEmbed m A ((σ₁, σ₂) * (h₁, h₂) * (σ₁, σ₂)⁻¹) := by
    rw [map_mul, map_mul, map_inv]
  exact hmul


private def IsSubdirect {t : ℕ} {G : Fin t → Type} [∀ i, Group (G i)]
    (H : Subgroup (∀ i : Fin t, G i)) : Prop :=
  ∀ i : Fin t, Function.Surjective ((Pi.evalMonoidHom G i).comp H.subtype)

private def reIndexMulEquiv {t : ℕ} (G : Fin t → Type) [∀ i, Group (G i)]
    (π : Equiv.Perm (Fin t)) :
    (∀ i : Fin t, G i) ≃* (∀ i : Fin t, G (π i)) :=
  { toFun := fun f i => f (π i)
    invFun := fun g j => cast (congrArg G (π.apply_symm_apply j)) (g (π.symm j))
    left_inv := fun f => funext fun j => by
      dsimp only
      rw [cast_eq_iff_heq]
      exact congr_arg_heq f (π.apply_symm_apply j)
    right_inv := fun g => funext fun i => by
      dsimp only
      rw [cast_eq_iff_heq]
      exact congr_arg_heq g (π.symm_apply_apply i)
    map_mul' := fun _ _ => rfl }

private theorem equiv_cast_apply_heq {α : Type*} {F : α → Type*} {a b : α} (h : a = b)
    (f : ∀ x, F x) : Equiv.cast (congrArg F h) (f a) = f b := by
  subst h; rfl

private theorem equiv_cast_symm_apply_heq {α : Type*} {F : α → Type*} {a b : α} (h : a = b)
    (f : ∀ x, F x) : (Equiv.cast (congrArg F h)).symm (f b) = f a := by
  subst h; rfl

private theorem padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  obtain ⟨c, rfl⟩ := h
  have ha : a ≠ 0 := fun ha0 => hb (by simp [ha0])
  have hc : c ≠ 0 := fun hc0 => hb (by simp [hc0])
  rw [padicValNat.mul ha hc]
  omega

private def K_lt_nat {t : ℕ} {G : Fin t → Type} [∀ i, Group (G i)]
    (H : Subgroup (∀ i : Fin t, G i)) (k : ℕ) : Subgroup (∀ i : Fin t, G i) :=
  { carrier := {h | h ∈ H ∧ ∀ j : Fin t, k ≤ j.val → h j = 1}
    one_mem' := ⟨H.one_mem, fun _ _ => rfl⟩
    mul_mem' := fun ⟨ha, ha1⟩ ⟨hb, hb1⟩ =>
      ⟨H.mul_mem ha hb, fun j hj => by simp [ha1 j hj, hb1 j hj]⟩
    inv_mem' := fun ⟨ha, ha1⟩ =>
      ⟨H.inv_mem ha, fun j hj => by simp [ha1 j hj]⟩ }

private def K_le {t : ℕ} {G : Fin t → Type} [∀ i, Group (G i)]
    (H : Subgroup (∀ i : Fin t, G i)) (j : Fin t) : Subgroup (∀ i : Fin t, G i) :=
  K_lt_nat H (j.val + 1)

private def row {t : ℕ} {G : Fin t → Type} [∀ i, Group (G i)]
    (H : Subgroup (∀ i : Fin t, G i)) (i : Fin t) : Fin t → Subgroup (G i) :=
  fun j => (K_le H (max i j)).map (Pi.evalMonoidHom G i)

private theorem row_monotone {t : ℕ} {G : Fin t → Type} [∀ i, Group (G i)]
    (H : Subgroup (∀ i : Fin t, G i)) (i : Fin t) : Monotone (row H i) := by
  intro j₁ j₂ hle
  apply Subgroup.map_mono
  intro h ⟨hh, h1⟩
  refine ⟨hh, fun k hk => h1 k ?_⟩
  have hm : max i j₁ ≤ max i j₂ := max_le_max_left i hle
  exact le_trans (Nat.succ_le_succ hm) hk

private theorem row_normal_of_subdirect {t : ℕ} {G : Fin t → Type} [∀ i, Group (G i)]
    {H : Subgroup (∀ i : Fin t, G i)} (hsub : IsSubdirect H) (i j : Fin t) :
    (row H i j).Normal := by
  constructor
  intro x hx g
  obtain ⟨h, ⟨hhH, hh1⟩, rfl⟩ := hx
  obtain ⟨a, ha⟩ := hsub i g
  refine ⟨a.1 * h * a.1⁻¹, ⟨H.mul_mem (H.mul_mem a.2 hhH) (H.inv_mem a.2), fun k hk => ?_⟩, ?_⟩
  · change a.1 k * h k * (a.1 k)⁻¹ = 1
    rw [hh1 k hk, mul_one, mul_inv_cancel]
  · change a.1 i * h i * (a.1 i)⁻¹ = g * h i * g⁻¹
    have hai : a.1 i = g := ha
    rw [hai]

private theorem exists_good_perm (p : ℕ) :
    ∀ (t : ℕ) (G : Fin t → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
      (n : Fin t → ℕ) (H : Subgroup (∀ i : Fin t, G i)),
      ∃ π : Equiv.Perm (Fin t), ∀ i j : Fin t, j ≤ i →
        (padicValNat p (Nat.card (row (H.map (reIndexMulEquiv G π).toMonoidHom) j i)) : ℝ) /
          (n (π j) : ℝ) ≤
        (padicValNat p (Nat.card (row (H.map (reIndexMulEquiv G π).toMonoidHom) i i)) : ℝ) /
          (n (π i) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro G _ _ n H
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro G _ _ n H
    classical
    let M (j : Fin (t + 1)) : Subgroup (G j) := H.map (Pi.evalMonoidHom G j)
    let score (j : Fin (t + 1)) : ℝ := (padicValNat p (Nat.card (M j)) : ℝ) / (n j : ℝ)
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ score
      ⟨Fin.last t, Finset.mem_univ _⟩
    let σ : Equiv.Perm (Fin (t + 1)) := Equiv.swap j₀ (Fin.last t)
    let H₁ : Subgroup (∀ i : Fin (t + 1), G (σ i)) := H.map (reIndexMulEquiv G σ).toMonoidHom
    let proj : (∀ i : Fin (t + 1), G (σ i)) →* (∀ i : Fin t, G (σ i.castSucc)) :=
      { toFun := fun f i => f i.castSucc
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let H_prev : Subgroup (∀ i : Fin t, G (σ i.castSucc)) := (K_lt_nat H₁ t).map proj
    obtain ⟨τ, hτ⟩ := ih (fun i => G (σ i.castSucc)) (fun i => n (σ i.castSucc)) H_prev
    let τ_ext : Equiv.Perm (Fin (t + 1)) :=
      { toFun := fun i => if hi : i.val < t then (τ ⟨i.val, hi⟩).castSucc else Fin.last t
        invFun := fun i => if hi : i.val < t then (τ.symm ⟨i.val, hi⟩).castSucc else Fin.last t
        left_inv := fun i => by
          by_cases hi : i.val < t
          · simp [hi]
          · have : i = Fin.last t := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
            subst this
            simp
        right_inv := fun i => by
          by_cases hi : i.val < t
          · simp [hi]
          · have : i = Fin.last t := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
            subst this
            simp }
    let π : Equiv.Perm (Fin (t + 1)) := τ_ext.trans σ
    refine ⟨π, ?_⟩
    let H' : Subgroup (∀ i : Fin (t + 1), G (π i)) := H.map (reIndexMulEquiv G π).toMonoidHom
    intro i j hji
    by_cases hi_last : i = Fin.last t
    · subst hi_last
      have hrow_eq : ∀ r : Fin (t + 1), row H' r (Fin.last t) = M (π r) := by
        intro r
        ext x
        simp only [row, max_eq_right (Fin.le_last r), K_le, K_lt_nat, H', M,
          Subgroup.mem_map, Pi.evalMonoidHom_apply]
        constructor
        · rintro ⟨_, ⟨⟨f, hf, rfl⟩, _⟩, rfl⟩
          exact ⟨f, hf, rfl⟩
        · rintro ⟨f, hf, rfl⟩
          refine ⟨reIndexMulEquiv G π f, ⟨⟨f, hf, rfl⟩, fun k hk => ?_⟩, rfl⟩
          have : k.val < t + 1 := k.isLt
          simp only [Fin.val_last] at hk
          omega
      rw [hrow_eq j, hrow_eq (Fin.last t)]
      have hπ_last : π (Fin.last t) = j₀ := by
        change σ (τ_ext (Fin.last t)) = j₀
        have : τ_ext (Fin.last t) = Fin.last t := by simp [τ_ext]
        rw [this]
        simp [σ]
      rw [hπ_last]
      exact hj₀_max (π j) (Finset.mem_univ _)
    · have hi_lt : i.val < t := by have := i.isLt; have : i.val ≠ t := fun h => hi_last (Fin.ext h); omega
      have hj_lt : j.val < t := lt_of_le_of_lt hji hi_lt
      let i' : Fin t := ⟨i.val, hi_lt⟩
      let j' : Fin t := ⟨j.val, hj_lt⟩
      have hji' : j' ≤ i' := hji
      let H_prev' := H_prev.map (reIndexMulEquiv (fun r : Fin t => G (σ r.castSucc)) τ).toMonoidHom
      have hπ_cast : ∀ (r : Fin t), π r.castSucc = σ (τ r).castSucc := by
        intro r
        change σ (τ_ext r.castSucc) = σ (τ r).castSucc
        simp [τ_ext, r.isLt]
      have hrow_prev : ∀ (r s : Fin t), r ≤ s →
          Nat.card (row H' r.castSucc s.castSucc) = Nat.card (row H_prev' r s) := by
        intro r s hrs
        have heq_type : π r.castSucc = σ (τ r).castSucc := hπ_cast r
        let eG : G (π r.castSucc) ≃ G (σ (τ r).castSucc) :=
          Equiv.cast (congrArg G heq_type)
        let eSub : row H' r.castSucc s.castSucc ≃ row H_prev' r s :=
          { toFun := fun ⟨x, hx⟩ => ⟨eG x, by
              simp only [row, max_eq_right (show r.castSucc ≤ s.castSucc from hrs),
                max_eq_right hrs, K_le, K_lt_nat, H', H_prev', H_prev, H₁, Subgroup.mem_map,
                Pi.evalMonoidHom_apply] at hx ⊢
              obtain ⟨_, ⟨⟨f, hf, rfl⟩, hf1⟩, rfl⟩ := hx
              refine ⟨reIndexMulEquiv (fun a : Fin t => G (σ a.castSucc)) τ
                (proj (reIndexMulEquiv G σ f)), ⟨⟨proj (reIndexMulEquiv G σ f),
                ⟨reIndexMulEquiv G σ f, ⟨⟨f, hf, rfl⟩, fun k hk => ?_⟩, rfl⟩, rfl⟩, fun k hk => ?_⟩, ?_⟩
              · have hk_last : k = Fin.last t :=
                  Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
                subst hk_last
                have h1 := hf1 (Fin.last t) (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
                have hπl : π (Fin.last t) = σ (Fin.last t) := by
                  change σ (τ_ext (Fin.last t)) = σ (Fin.last t)
                  simp [τ_ext]
                change f (σ (Fin.last t)) = 1
                rw [← hπl]
                exact h1
              · have h1 := hf1 k.castSucc (by simpa using hk)
                have hπk : π k.castSucc = σ (τ k).castSucc := hπ_cast k
                change f (σ (τ k).castSucc) = 1
                rw [← hπk]
                exact h1
              · change f (σ (τ r).castSucc) = Equiv.cast (congrArg G heq_type) (f (π r.castSucc))
                exact (equiv_cast_apply_heq heq_type f).symm⟩
            invFun := fun ⟨y, hy⟩ => ⟨eG.symm y, by
              simp only [row, max_eq_right (show r.castSucc ≤ s.castSucc from hrs),
                max_eq_right hrs, K_le, K_lt_nat, H', H_prev', H_prev, H₁, Subgroup.mem_map,
                Pi.evalMonoidHom_apply] at hy ⊢
              obtain ⟨_, ⟨⟨_, ⟨_, ⟨⟨f, hf, rfl⟩, hf_last⟩, rfl⟩, rfl⟩, hf_k⟩, rfl⟩ := hy
              refine ⟨reIndexMulEquiv G π f, ⟨⟨f, hf, rfl⟩, fun k hk => ?_⟩, ?_⟩
              · by_cases hkl : k.val < t
                · let k' : Fin t := ⟨k.val, hkl⟩
                  have hk_eq : k = k'.castSucc := Fin.ext rfl
                  rw [hk_eq]
                  have h1 := hf_k k' (by simpa [k'] using hk)
                  have hπk : π k'.castSucc = σ (τ k').castSucc := hπ_cast k'
                  change f (π k'.castSucc) = 1
                  rw [hπk]
                  exact h1
                · have hk_eq : k = Fin.last t :=
                    Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
                  rw [hk_eq]
                  have h1 := hf_last (Fin.last t) (by simp)
                  have hπl : π (Fin.last t) = σ (Fin.last t) := by
                    change σ (τ_ext (Fin.last t)) = σ (Fin.last t)
                    simp [τ_ext]
                  change f (π (Fin.last t)) = 1
                  rw [hπl]
                  exact h1
              · change f (π r.castSucc) = (Equiv.cast (congrArg G heq_type)).symm (f (σ (τ r).castSucc))
                exact (equiv_cast_symm_apply_heq heq_type f).symm⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (eG.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (eG.apply_symm_apply y) }
        exact Nat.card_congr eSub
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      rw [hi_eq, hj_eq, hrow_prev j' i' hji', hrow_prev i' i' le_rfl, hπ_cast j', hπ_cast i']
      exact hτ i' j' hji'

private theorem padicValNat_lt_of_lt {p : ℕ} [hp : Fact p.Prime] {A : Type} [Group A] [Fintype A]
    (hA : IsPGroup p A) {M N : Subgroup A} (hMN : M < N) :
    padicValNat p (Nat.card M) + 1 ≤ padicValNat p (Nat.card N) := by
  have hMp : IsPGroup p M := hA.to_subgroup M
  have hNp : IsPGroup p N := hA.to_subgroup N
  obtain ⟨a, ha⟩ := hMp.exists_card_eq
  obtain ⟨b, hb⟩ := hNp.exists_card_eq
  have hlt : Nat.card M < Nat.card N := by
    let _ : Fintype M := Fintype.ofFinite M
    let _ : Fintype N := Fintype.ofFinite N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    obtain ⟨x, hxN, hxM⟩ := SetLike.exists_of_lt hMN
    let emb : M ↪ N := ⟨fun y => ⟨y.1, hMN.le y.2⟩,
      fun y₁ y₂ h => Subtype.ext (congrArg (Subtype.val : N → A) h)⟩
    have hxNot : (⟨x, hxN⟩ : N) ∉ Set.range emb := by
      rintro ⟨y, hy⟩
      have h1 : y.1 = x := congrArg Subtype.val hy
      exact hxM (h1 ▸ y.2)
    exact Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
  rw [ha, hb] at hlt ⊢
  rw [padicValNat.prime_pow, padicValNat.prime_pow]
  have hab : a < b := by
    by_contra hge
    have : p ^ b ≤ p ^ a := Nat.pow_le_pow_right hp.out.pos (by omega)
    omega
  omega

private theorem card_monotone_subgroups_le {p : ℕ} [hp : Fact p.Prime]
    {A : Type} [Group A] [Fintype A] (hA : IsPGroup p A)
    (t B_sub B_k : ℕ) (ht : 0 < t)
    (hB_sub : Nat.card (Subgroup A) ≤ B_sub)
    (hB_k : padicValNat p (Nat.card A) ≤ B_k) :
    Nat.card {f : Fin t → Subgroup A // Monotone f} ≤ B_sub * (t * B_sub + 1) ^ B_k := by
  classical
  let _ : Fintype (Subgroup A) := Fintype.ofFinite _
  let jumps (f : {f : Fin t → Subgroup A // Monotone f}) : Finset (Fin t) :=
    Finset.univ.filter (fun j : Fin t => ∃ hj : 0 < j.val, f.1 ⟨j.val - 1, by omega⟩ ≠ f.1 j)
  have hjumps_le : ∀ f : {f : Fin t → Subgroup A // Monotone f}, (jumps f).card ≤ B_k := by
    intro f
    have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkt : k ≤ t),
        ((jumps f).filter (fun j : Fin t => j.val < k)).card ≤
          padicValNat p (Nat.card (f.1 ⟨k - 1, by omega⟩)) := by
      intro k
      induction k with
      | zero => intro hk1; omega
      | succ k ih =>
        intro hk1 hkt
        by_cases hk0 : k = 0
        · subst hk0
          have hempty : (jumps f).filter (fun j : Fin t => j.val < 1) = ∅ := by
            ext j
            simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨⟨hj, _⟩, hj1⟩
            omega
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
        · have hk_ge1 : 1 ≤ k := by omega
          have ihk := ih hk_ge1 (by omega)
          let j₀ : Fin t := ⟨k, hkt⟩
          have hsub_le : f.1 ⟨k - 1, by omega⟩ ≤ f.1 j₀ := f.2 (by change k - 1 ≤ k; omega)
          by_cases hj₀ : j₀ ∈ jumps f
          · have hlt : f.1 ⟨k - 1, by omega⟩ < f.1 j₀ := by
              simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
              obtain ⟨_, hne⟩ := hj₀
              exact lt_of_le_of_ne hsub_le hne
            have hv := padicValNat_lt_of_lt hA hlt
            have hset : (jumps f).filter (fun j : Fin t => j.val < k + 1) =
                insert j₀ ((jumps f).filter (fun j : Fin t => j.val < k)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, j₀]
              constructor
              · rintro ⟨hj, hjk⟩
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt'
                · exact Or.inl rfl
                · exact Or.inr ⟨hj, hlt'⟩
              · rintro (rfl | ⟨hj, hjk⟩)
                · exact ⟨hj₀, Nat.lt_succ_self _⟩
                · exact ⟨hj, by omega⟩
            rw [hset]
            have hcard_ins : (insert j₀ ((jumps f).filter (fun j : Fin t => j.val < k))).card ≤
                ((jumps f).filter (fun j : Fin t => j.val < k)).card + 1 :=
              Finset.card_insert_le _ _
            simpa [j₀] using hcard_ins.trans (Nat.add_le_add_right ihk 1 |>.trans hv)
          · have hset : (jumps f).filter (fun j : Fin t => j.val < k + 1) =
                (jumps f).filter (fun j : Fin t => j.val < k) := by
              ext j
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hj, hjk⟩
                refine ⟨hj, ?_⟩
                by_contra hge
                have heq : j = j₀ := Fin.ext (by change j.val = k; omega)
                exact hj₀ (heq ▸ hj)
              · rintro ⟨hj, hjk⟩
                exact ⟨hj, by omega⟩
            rw [hset]
            have hval_le : padicValNat p (Nat.card (f.1 ⟨k - 1, by omega⟩)) ≤
                padicValNat p (Nat.card (f.1 j₀)) := by
              have hdvd : Nat.card (f.1 ⟨k - 1, by omega⟩) ∣ Nat.card (f.1 j₀) := by
                have := Subgroup.card_subgroup_dvd_card ((f.1 ⟨k - 1, by omega⟩).subgroupOf (f.1 j₀))
                rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub_le).toEquiv] at this
              exact padicValNat_le_of_dvd Nat.card_pos.ne' hdvd
            exact ihk.trans hval_le
    have hall : (jumps f).filter (fun j : Fin t => j.val < t) = jumps f := by
      ext j; simp
    have h1 := hind t ht le_rfl
    rw [hall] at h1
    have h2 : padicValNat p (Nat.card (f.1 ⟨t - 1, by omega⟩)) ≤ padicValNat p (Nat.card A) :=
      padicValNat_le_of_dvd Nat.card_pos.ne' (Subgroup.card_subgroup_dvd_card _)
    exact h1.trans (h2.trans hB_k)
  let enc : {f : Fin t → Subgroup A // Monotone f} →
      Subgroup A × (Fin B_k → Option (Fin t × Subgroup A)) := fun f =>
    let eJ : Fin (jumps f).card ≃ {j : Fin t // j ∈ jumps f} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (jumps f))).symm
    (f.1 ⟨0, ht⟩, fun r =>
      if hr : r.val < (jumps f).card then
        some ((eJ ⟨r.val, hr⟩).1, f.1 (eJ ⟨r.val, hr⟩).1)
      else none)
  have henc_inj : Function.Injective enc := by
    intro f₁ f₂ h
    have h0 : f₁.1 ⟨0, ht⟩ = f₂.1 ⟨0, ht⟩ := congrArg Prod.fst h
    have hj_fn : (enc f₁).2 = (enc f₂).2 := congrArg Prod.snd h
    have hpair_iff : ∀ (j : Fin t) (S : Subgroup A),
        (j ∈ jumps f₁ ∧ f₁.1 j = S) ↔ (j ∈ jumps f₂ ∧ f₂.1 j = S) := by
      have haux : ∀ (f : {f : Fin t → Subgroup A // Monotone f}) (j : Fin t) (S : Subgroup A),
          (j ∈ jumps f ∧ f.1 j = S) ↔ ∃ r : Fin B_k, (enc f).2 r = some (j, S) := by
        intro f j S
        let eJ : Fin (jumps f).card ≃ {a : Fin t // a ∈ jumps f} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (jumps f))).symm
        constructor
        · rintro ⟨hj, hS⟩
          let r0 := eJ.symm ⟨j, hj⟩
          have hr0 : r0.val < B_k := lt_of_lt_of_le r0.isLt (hjumps_le f)
          refine ⟨⟨r0.val, hr0⟩, ?_⟩
          simp only [enc, dif_pos r0.isLt]
          have heq : (eJ r0).1 = j := congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)
          rw [heq, hS]
        · rintro ⟨r, hr⟩
          simp only [enc] at hr
          split_ifs at hr with hlt
          · simp only [Option.some.injEq, Prod.mk.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            exact ⟨(eJ ⟨r.val, hlt⟩).2, rfl⟩
      intro j S
      rw [haux f₁ j S, haux f₂ j S, hj_fn]
    apply Subtype.ext
    funext ⟨k, hk⟩
    induction k with
    | zero => exact h0
    | succ k ih =>
      let j : Fin t := ⟨k + 1, hk⟩
      by_cases hj1 : j ∈ jumps f₁
      · have hj2 := (hpair_iff j (f₁.1 j)).mp ⟨hj1, rfl⟩
        exact hj2.2.symm
      · have hj2 : j ∉ jumps f₂ := fun h2 => hj1 ((hpair_iff j (f₂.1 j)).mpr ⟨h2, rfl⟩).1
        have heq1 : f₁.1 ⟨k, by omega⟩ = f₁.1 j := by
          by_contra hne
          exact hj1 (by simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨Nat.succ_pos k, hne⟩)
        have heq2 : f₂.1 ⟨k, by omega⟩ = f₂.1 j := by
          by_contra hne
          exact hj2 (by simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨Nat.succ_pos k, hne⟩)
        rw [← heq1, ← heq2]
        exact ih (by omega)
  let _ : Fintype {f : Fin t → Subgroup A // Monotone f} := Fintype.ofFinite _
  calc Nat.card {f : Fin t → Subgroup A // Monotone f}
      = Fintype.card {f : Fin t → Subgroup A // Monotone f} := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Subgroup A × (Fin B_k → Option (Fin t × Subgroup A))) :=
        Fintype.card_le_of_injective enc henc_inj
    _ = Fintype.card (Subgroup A) * (t * Fintype.card (Subgroup A) + 1) ^ B_k := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
    _ ≤ B_sub * (t * B_sub + 1) ^ B_k := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.mul_le_mul hB_sub
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left t hB_sub) 1) B_k)

private noncomputable def u3 (x : ℝ) : ℝ := |9 / 2 * x - 2| - 1

private theorem u3_sq_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 / 3) :
    u3 x ^ 2 ≤ 1 := by
  unfold u3
  by_cases h : 9 / 2 * x - 2 ≤ 0
  · rw [abs_of_nonpos h]
    nlinarith
  · have hpos : 0 < 9 / 2 * x - 2 := lt_of_not_ge h
    rw [abs_of_pos hpos]
    nlinarith

private theorem kernel_p3_le {x y dy ny : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 / 3)
    (hny0 : 0 ≤ ny)
    (hdy1 : dy ≤ 2 / 9 * ny) (hdy2 : y * ny + dy ≤ 2 / 3 * ny) :
    (y - x) * dy ≤ 4 / 81 * (1 - u3 x * u3 y) * ny := by
  unfold u3
  by_cases hy4 : y ≤ 4 / 9
  · have hx4 : 9 / 2 * x - 2 ≤ 0 := by linarith
    have hy4' : 9 / 2 * y - 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hx4, abs_of_nonpos hy4']
    have h1 : (y - x) * dy ≤ (y - x) * (2 / 9 * ny) :=
      mul_le_mul_of_nonneg_left hdy1 (by linarith)
    have h2 : (y - x) * (2 / 9 * ny) ≤
        4 / 81 * (1 - (-(9 / 2 * x - 2) - 1) * (-(9 / 2 * y - 2) - 1)) * ny := by
      have hdiff : 4 / 81 * (1 - (-(9 / 2 * x - 2) - 1) * (-(9 / 2 * y - 2) - 1)) * ny -
          (y - x) * (2 / 9 * ny) = x * (4 / 9 - y) * ny := by ring
      have hnn : 0 ≤ x * (4 / 9 - y) * ny := mul_nonneg (mul_nonneg hx0 (by linarith)) hny0
      linarith
    exact h1.trans h2
  · have hy4gt : 4 / 9 < y := lt_of_not_ge hy4
    have hy4' : 0 ≤ 9 / 2 * y - 2 := by linarith
    rw [abs_of_nonneg hy4']
    have h1 : (y - x) * dy ≤ (y - x) * ((2 / 3 - y) * ny) := by
      have hdy' : dy ≤ (2 / 3 - y) * ny := by linarith
      exact mul_le_mul_of_nonneg_left hdy' (by linarith)
    by_cases hx4 : x ≤ 4 / 9
    · have hx4' : 9 / 2 * x - 2 ≤ 0 := by linarith
      rw [abs_of_nonpos hx4']
      have h2 : (y - x) * ((2 / 3 - y) * ny) ≤
          4 / 81 * (1 - (-(9 / 2 * x - 2) - 1) * (9 / 2 * y - 2 - 1)) * ny := by
        have hdiff : 4 / 81 * (1 - (-(9 / 2 * x - 2) - 1) * (9 / 2 * y - 2 - 1)) * ny -
            (y - x) * ((2 / 3 - y) * ny) = (y - 4 / 9) ^ 2 * ny := by ring
        have hnn : 0 ≤ (y - 4 / 9) ^ 2 * ny := mul_nonneg (sq_nonneg _) hny0
        linarith
      exact h1.trans h2
    · have hx4gt : 4 / 9 < x := lt_of_not_ge hx4
      have hx4' : 0 ≤ 9 / 2 * x - 2 := by linarith
      rw [abs_of_nonneg hx4']
      have h2 : (y - x) * ((2 / 3 - y) * ny) ≤
          4 / 81 * (1 - (9 / 2 * x - 2 - 1) * (9 / 2 * y - 2 - 1)) * ny := by
        have hdiff : 4 / 81 * (1 - (9 / 2 * x - 2 - 1) * (9 / 2 * y - 2 - 1)) * ny -
            (y - x) * ((2 / 3 - y) * ny) = ((y - x) ^ 2 + (x - 4 / 9) * (8 / 9 - x)) * ny := by ring
        have hnn : 0 ≤ ((y - x) ^ 2 + (x - 4 / 9) * (8 / 9 - x)) * ny :=
          mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))) hny0
        linarith
      exact h1.trans h2

private theorem sq_sum_eq_diag_add_two_lt {t : ℕ} (f : Fin t → ℝ) :
    (∑ i : Fin t, f i) ^ 2 =
      (∑ i : Fin t, f i ^ 2) +
        2 * ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), f i * f j := by
  have hsplit : ∀ i : Fin t,
      ∑ j : Fin t, f i * f j =
        f i ^ 2 +
        (∑ j ∈ Finset.univ.filter (· < i), f i * f j) +
        (∑ j ∈ Finset.univ.filter (i < ·), f i * f j) := by
    intro i
    have h1 : ∑ j : Fin t, f i * f j =
        (∑ j ∈ Finset.univ.filter (· ≤ i), f i * f j) +
        (∑ j ∈ Finset.univ.filter (i < ·), f i * f j) := by
      have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin t)) (· ≤ i) (fun j => f i * f j)).symm
      rw [this]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j; simp [not_le]
    have h2 : ∑ j ∈ Finset.univ.filter (· ≤ i), f i * f j =
        f i ^ 2 + ∑ j ∈ Finset.univ.filter (· < i), f i * f j := by
      have hset : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hset, Finset.sum_insert (by simp), sq]
    linarith
  have hswap :
      ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (i < ·), f i * f j =
      ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), f i * f j := by
    trans ∑ i : Fin t, ∑ j : Fin t, if i < j then f i * f j else 0
    · apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> ring
  calc (∑ i : Fin t, f i) ^ 2
      = (∑ i : Fin t, f i) * (∑ j : Fin t, f j) := sq _
    _ = ∑ i : Fin t, ∑ j : Fin t, f i * f j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
    _ = ∑ i : Fin t, (f i ^ 2 + (∑ j ∈ Finset.univ.filter (· < i), f i * f j) +
          (∑ j ∈ Finset.univ.filter (i < ·), f i * f j)) :=
        Finset.sum_congr rfl (fun i _ => hsplit i)
    _ = (∑ i : Fin t, f i ^ 2) +
        (∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), f i * f j) +
        (∑ i : Fin t, ∑ j ∈ Finset.univ.filter (i < ·), f i * f j) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ i : Fin t, f i ^ 2) +
        2 * ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), f i * f j := by
        rw [hswap]; ring

private theorem thm310_algebra_p3 {t : ℕ} (n c d : Fin t → ℝ)
    (v : Fin t → Fin t → ℝ)
    (hn : ∀ i, 0 ≤ n i)
    (hc_nn : ∀ i, 0 ≤ c i)
    (hc_ub : ∀ i, c i ≤ 2 / 3)
    (hc_mono : Monotone c)
    (hd_nn : ∀ i, 0 ≤ d i)
    (hd_le1 : ∀ i, d i ≤ 2 / 9 * n i)
    (hd_le2 : ∀ i, c i * n i + d i ≤ 2 / 3 * n i)
    (hv_le : ∀ i j, j < i → v j i ≤ c i * n j)
    (hv_diag : ∀ j, v j j = c j * n j) :
    ∑ i : Fin t, d i * ∑ j ∈ Finset.univ.filter (· < i), (v j i - v j j) ≤
      2 / 81 * (∑ i : Fin t, n i) ^ 2 := by
  have hstep1 :
      ∑ i : Fin t, d i * ∑ j ∈ Finset.univ.filter (· < i), (v j i - v j j) ≤
      ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i),
        4 / 81 * (1 - u3 (c j) * u3 (c i)) * n i * n j := by
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hji : j < i := (Finset.mem_filter.mp hj).2
    have h1 : d i * (v j i - v j j) ≤ (c i - c j) * d i * n j := by
      have hsub : v j i - v j j ≤ (c i - c j) * n j := by
        have hvi := hv_le i j hji
        have hvj := hv_diag j
        linarith
      have := mul_le_mul_of_nonneg_left hsub (hd_nn i)
      linarith
    have h2 : (c i - c j) * d i ≤ 4 / 81 * (1 - u3 (c j) * u3 (c i)) * n i :=
      kernel_p3_le (hc_nn j) (hc_mono hji.le) (hc_ub i) (hn i) (hd_le1 i) (hd_le2 i)
    have h3 : (c i - c j) * d i * n j ≤ 4 / 81 * (1 - u3 (c j) * u3 (c i)) * n i * n j :=
      mul_le_mul_of_nonneg_right h2 (hn j)
    exact h1.trans h3
  have hsq1 := sq_sum_eq_diag_add_two_lt n
  have hsq2 := sq_sum_eq_diag_add_two_lt (fun i => u3 (c i) * n i)
  have hdiag : ∑ i : Fin t, (u3 (c i) * n i) ^ 2 ≤ ∑ i : Fin t, n i ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow]
    have hu : u3 (c i) ^ 2 ≤ 1 := u3_sq_le_one (hc_nn i) (hc_ub i)
    nlinarith [sq_nonneg (n i)]
  have hlt_eq :
      ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i),
        4 / 81 * (1 - u3 (c j) * u3 (c i)) * n i * n j =
      4 / 81 * ((∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), n i * n j) -
        (∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), (u3 (c i) * n i) * (u3 (c j) * n j))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hsq_nn : 0 ≤ (∑ i : Fin t, u3 (c i) * n i) ^ 2 := sq_nonneg _
  rw [hlt_eq] at hstep1
  linarith

private theorem isPGroup_pi {p : ℕ} [hp : Fact p.Prime] {t : ℕ}
    {G : Fin t → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    (hG : ∀ i, IsPGroup p (G i)) :
    IsPGroup p (∀ i : Fin t, G i) := by
  have hcard : ∀ i, ∃ k : ℕ, Fintype.card (G i) = p ^ k := fun i => by
    obtain ⟨k, hk⟩ := (hG i).exists_card_eq
    exact ⟨k, by rwa [← Nat.card_eq_fintype_card]⟩
  choose k hk using hcard
  refine IsPGroup.of_card (n := ∑ i : Fin t, k i) ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [hk]
  exact Finset.prod_pow_eq_pow_sum Finset.univ k p

private theorem card_eq_pow_padicValNat {p : ℕ} [hp : Fact p.Prime]
    {A : Type*} [Group A] [Finite A] (hA : IsPGroup p A) :
    Nat.card A = p ^ padicValNat p (Nat.card A) := by
  obtain ⟨k, hk⟩ := hA.exists_card_eq
  rw [hk, padicValNat.prime_pow]

private theorem thm310_subdirU_card_bound_p3 {t : ℕ}
    (G : Fin t → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (hG : ∀ i, IsPGroup 3 (G i))
    (n : Fin t → ℕ) (hn9 : ∀ i, 9 ≤ n i)
    (hcard : ∀ i, 2 * padicValNat 3 (Nat.card (G i)) + 1 ≤ n i)
    (hgen : ∀ (i : Fin t) (N : Subgroup (G i)), N.Normal →
      ∃ X : Finset (G i), (X : Set (G i)) ⊆ (N : Set (G i)) ∧
        6 * X.card ≤ n i + 3 ∧ Subgroup.normalClosure (X : Set (G i)) = N)
    (U : ∀ i : Fin t, Fin t → Subgroup (G i))
    (hU_mono : ∀ j, Monotone (U j))
    (hU_norm : ∀ i, (U i i).Normal)
    (hU_ratio : ∀ i j : Fin t, j ≤ i →
      (padicValNat 3 (Nat.card (U j i)) : ℝ) / (n j : ℝ) ≤
      (padicValNat 3 (Nat.card (U i i)) : ℝ) / (n i : ℝ)) :
    (Nat.card {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H ∧ ∀ i j, row H i j = U i j} : ℝ) ≤
      (3 : ℝ) ^ (2 / 81 * (∑ i : Fin t, (n i : ℝ)) ^ 2) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let SubdirU := {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H ∧ ∀ i j, row H i j = U i j}
  have hX_ex : ∀ i : Fin t, ∃ X : Finset (G i), (X : Set (G i)) ⊆ (U i i : Set (G i)) ∧
      6 * X.card ≤ n i + 3 ∧ Subgroup.normalClosure (X : Set (G i)) = U i i :=
    fun i => hgen i (U i i) (hU_norm i)
  let X (i : Fin t) : Finset (G i) := (hX_ex i).choose
  have hX_sub : ∀ i, (X i : Set (G i)) ⊆ (U i i : Set (G i)) := fun i => (hX_ex i).choose_spec.1
  have hX_card : ∀ i, 6 * (X i).card ≤ n i + 3 := fun i => (hX_ex i).choose_spec.2.1
  have hX_gen : ∀ i, Subgroup.normalClosure (X i : Set (G i)) = U i i :=
    fun i => (hX_ex i).choose_spec.2.2
  let d_i (i : Fin t) : ℕ := (X i).card
  let x_i (i : Fin t) : Fin (d_i i) → G i :=
    fun r => ((Fintype.equivFinOfCardEq (Fintype.card_coe (X i))).symm r).1
  have hx_mem : ∀ i r, x_i i r ∈ X i :=
    fun i r => ((Fintype.equivFinOfCardEq (Fintype.card_coe (X i))).symm r).2
  have hx_surj : ∀ i u, u ∈ X i → ∃ r : Fin (d_i i), x_i i r = u := by
    intro i u hu
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe (X i))
    refine ⟨e ⟨u, hu⟩, ?_⟩
    simp only [x_i, e, Equiv.symm_apply_apply]
  let TupleAt (i : Fin t) := ∀ j : {j : Fin t // j < i}, U j.1 i
  let AllTuples := ∀ i : Fin t, Fin (d_i i) → TupleAt i
  let mkElem (i : Fin t) (x : G i) (v : TupleAt i) : ∀ j : Fin t, G j := fun j =>
    if hlt : j < i then (v ⟨j, hlt⟩).1 else if heq : j = i then heq ▸ x else 1
  have hmk_lt : ∀ i x v (j : Fin t) (h : j < i), mkElem i x v j = (v ⟨j, h⟩).1 := by
    intro i x v j h; simp [mkElem, h]
  have hmk_eq : ∀ i x v, mkElem i x v i = x := by
    intro i x v; simp [mkElem]
  have hmk_gt : ∀ i x v (j : Fin t) (h : i < j), mkElem i x v j = 1 := by
    intro i x v j h
    have h1 : ¬ j < i := not_lt.mpr h.le
    have h2 : j ≠ i := ne_of_gt h
    simp [mkElem, h1, h2]
  let Fiber (H : SubdirU) :=
    {y : AllTuples // ∀ (i : Fin t) (r : Fin (d_i i)), mkElem i (x_i i r) (y i r) ∈ H.1}
  have hgen_H : ∀ (H : SubdirU) (y : Fiber H),
      Subgroup.closure {g : ∀ j : Fin t, G j | ∃ i r, g = mkElem i (x_i i r) (y.1 i r)} = H.1 := by
    intro H y
    let S : Set (∀ j : Fin t, G j) := {g | ∃ i r, g = mkElem i (x_i i r) (y.1 i r)}
    have hSle : Subgroup.closure S ≤ H.1 := by
      rw [Subgroup.closure_le]
      rintro g ⟨i, r, rfl⟩
      exact y.2 i r
    refine le_antisymm hSle ?_
    let B : Subgroup H.1 := (Subgroup.closure S).subgroupOf H.1
    let N : Subgroup H.1 := Subgroup.normalClosure (B : Set H.1)
    have hN_ind : ∀ k : ℕ, k ≤ t → ∀ h : H.1, (∀ j : Fin t, k ≤ j.val → h.1 j = 1) → h ∈ N := by
      intro k
      induction k with
      | zero =>
        intro _ h hh
        have h1 : h = 1 := by
          apply Subtype.ext
          funext j
          exact hh j (Nat.zero_le _)
        rw [h1]
        exact N.one_mem
      | succ k ih =>
        intro hkt h hh
        let i : Fin t := ⟨k, hkt⟩
        let Ki := K_le H.1 i
        let L : Subgroup (G i) := (N.map H.1.subtype ⊓ Ki).map (Pi.evalMonoidHom G i)
        have hL_norm : L.Normal := by
          constructor
          intro u hu g
          obtain ⟨w, ⟨⟨n₀, hn₀, rfl⟩, hwK⟩, rfl⟩ := hu
          obtain ⟨a, ha⟩ := H.2.1 i g
          have han : a * n₀ * a⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance n₀ hn₀ a
          have hn₀1 : ∀ j : Fin t, i.val + 1 ≤ j.val → n₀.1 j = 1 := hwK.2
          have hawK : (a * n₀ * a⁻¹).1 ∈ Ki := by
            refine ⟨(a * n₀ * a⁻¹).2, fun j hj => ?_⟩
            change a.1 j * n₀.1 j * (a.1 j)⁻¹ = 1
            rw [hn₀1 j hj, mul_one, mul_inv_cancel]
          refine ⟨(a * n₀ * a⁻¹).1, ⟨⟨a * n₀ * a⁻¹, han, rfl⟩, hawK⟩, ?_⟩
          change a.1 i * n₀.1 i * (a.1 i)⁻¹ = g * n₀.1 i * g⁻¹
          have hai : a.1 i = g := ha
          rw [hai]
        have hX_sub_L : (X i : Set (G i)) ⊆ (L : Set (G i)) := by
          intro u hu
          obtain ⟨r, rfl⟩ := hx_surj i u hu
          let g := mkElem i (x_i i r) (y.1 i r)
          have hgH : g ∈ H.1 := y.2 i r
          have hgB : (⟨g, hgH⟩ : H.1) ∈ B := Subgroup.subset_closure ⟨i, r, rfl⟩
          have hgN : (⟨g, hgH⟩ : H.1) ∈ N := Subgroup.subset_normalClosure hgB
          have hgK : g ∈ Ki := ⟨hgH, fun j hj => hmk_gt i _ _ j hj⟩
          exact ⟨g, ⟨⟨⟨g, hgH⟩, hgN, rfl⟩, hgK⟩, hmk_eq i _ _⟩
        have hU_le_L : U i i ≤ L := by
          rw [← hX_gen i]
          exact Subgroup.normalClosure_le_normal hX_sub_L
        have hhK : h.1 ∈ Ki := ⟨h.2, fun j hj => hh j hj⟩
        have hhi_mem : h.1 i ∈ U i i := by
          rw [← H.2.2 i i]
          exact ⟨h.1, by simpa [row, Ki] using hhK, rfl⟩
        obtain ⟨w, ⟨⟨n₀, hn₀, rfl⟩, hwK⟩, hwi⟩ := hU_le_L hhi_mem
        let h' : H.1 := n₀⁻¹ * h
        have hn₀1 : ∀ j : Fin t, i.val + 1 ≤ j.val → n₀.1 j = 1 := hwK.2
        have hh'_mem : h' ∈ N := by
          apply ih (Nat.le_of_succ_le hkt) h'
          intro j hj
          change (n₀.1 j)⁻¹ * h.1 j = 1
          rcases eq_or_lt_of_le hj with hjk | hjk
          · have hji : j = i := Fin.ext hjk.symm
            subst hji
            have : n₀.1 i = h.1 i := hwi
            rw [this, inv_mul_cancel]
          · rw [hn₀1 j hjk, hh j hjk, inv_one, mul_one]
        have heq : h = n₀ * h' := by simp [h']
        rw [heq]
        exact N.mul_mem hn₀ hh'_mem
    have hN_top : N = ⊤ := by
      rw [eq_top_iff]
      intro h _
      exact hN_ind t le_rfl h (fun j hj => absurd hj (not_le_of_gt j.isLt))
    have hHp : IsPGroup 3 H.1 := (isPGroup_pi hG).to_subgroup H.1
    have hB_top : B = ⊤ := by
      have := closure_eq_top_of_normalClosure_eq_top hHp hN_top
      simpa using this
    intro g hg
    have : (⟨g, hg⟩ : H.1) ∈ B := hB_top ▸ Subgroup.mem_top _
    exact this
  -- Fiber cardinality
  have hK_card : ∀ (H : SubdirU) (k : ℕ), k ≤ t →
      Nat.card (K_lt_nat H.1 k) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin t => j.val < k), Nat.card (U j j) := by
    intro H k
    induction k with
    | zero =>
      intro _
      have hbot : K_lt_nat H.1 0 = ⊥ := by
        rw [eq_bot_iff]
        intro h ⟨_, h1⟩
        rw [Subgroup.mem_bot]
        funext j
        exact h1 j (Nat.zero_le _)
      have hemp : Finset.univ.filter (fun j : Fin t => j.val < 0) = ∅ := by ext j; simp
      rw [hbot, hemp, Finset.prod_empty, Subgroup.card_bot]
    | succ k ih =>
      intro hkt
      let i : Fin t := ⟨k, hkt⟩
      let φ : K_lt_nat H.1 (k + 1) →* U i i :=
        { toFun := fun h => ⟨h.1 i, by
            rw [← H.2.2 i i]
            exact ⟨h.1, by simpa [row, K_le, i] using h.2, rfl⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨x, hx⟩
        rw [← H.2.2 i i] at hx
        obtain ⟨h, hh, rfl⟩ := hx
        exact ⟨⟨h, by simp only [row, max_self] at hh; exact hh⟩, rfl⟩
      have hker_eq : Nat.card φ.ker = Nat.card (K_lt_nat H.1 k) := by
        let e : φ.ker ≃ K_lt_nat H.1 k :=
          { toFun := fun ⟨⟨h, hh⟩, hker⟩ => ⟨h, ⟨hh.1, fun j hj => by
              rcases eq_or_lt_of_le hj with hjk | hjk
              · have hji : j = i := Fin.ext hjk.symm
                subst hji
                exact congrArg Subtype.val hker
              · exact hh.2 j hjk⟩⟩
            invFun := fun ⟨h, hh⟩ => ⟨⟨h, ⟨hh.1, fun j hj => hh.2 j (by omega)⟩⟩,
              Subtype.ext (hh.2 i le_rfl)⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        exact Nat.card_congr e
      have hmul : Nat.card (K_lt_nat H.1 (k + 1)) = Nat.card (U i i) * Nat.card (K_lt_nat H.1 k) := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
          hker_eq] at h1
        exact h1
      have hfilt : Finset.univ.filter (fun j : Fin t => j.val < k + 1) =
          insert i (Finset.univ.filter (fun j : Fin t => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin t => j.val < k) := by simp [i]
      rw [hmul, ih (Nat.le_of_succ_le hkt), hfilt, Finset.prod_insert hnot]
  have hfiber_card : ∀ H : SubdirU,
      Nat.card (Fiber H) =
        ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j)) ^ d_i i := by
    intro H
    let Slice (i : Fin t) (r : Fin (d_i i)) := {v : TupleAt i // mkElem i (x_i i r) v ∈ H.1}
    have hslice_card : ∀ i r, Nat.card (Slice i r) =
        ∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j) := by
      intro i r
      have hxU : x_i i r ∈ U i i := hX_sub i (hx_mem i r)
      rw [← H.2.2 i i] at hxU
      obtain ⟨h₀, hh₀, hh₀i⟩ := hxU
      have hh₀K : h₀ ∈ K_le H.1 i := by simpa [row] using hh₀
      let vFun (u : K_lt_nat H.1 i.val) : TupleAt i :=
        fun j => ⟨(u.1 * h₀) j.1, by
          rw [← H.2.2 j.1 i]
          have hmax : max j.1 i = i := max_eq_right j.2.le
          have huK : u.1 ∈ K_le H.1 i := ⟨u.2.1, fun k hk => u.2.2 k (by omega)⟩
          exact ⟨u.1 * h₀, by simpa [row, hmax] using (K_le H.1 i).mul_mem huK hh₀K, rfl⟩⟩
      have hvFun_eq : ∀ u : K_lt_nat H.1 i.val, mkElem i (x_i i r) (vFun u) = u.1 * h₀ := by
        intro u
        funext j
        by_cases hlt : j < i
        · exact hmk_lt i _ _ j hlt
        · by_cases heq' : j = i
          · rw [heq', hmk_eq]
            change x_i i r = u.1 i * h₀ i
            rw [u.2.2 i le_rfl, one_mul]
            exact hh₀i.symm
          · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq')
            rw [hmk_gt i _ _ j hgt]
            change 1 = u.1 j * h₀ j
            rw [u.2.2 j (le_of_lt hgt), hh₀K.2 j hgt, one_mul]
      let e : K_lt_nat H.1 i.val ≃ Slice i r :=
        { toFun := fun u => ⟨vFun u, (hvFun_eq u).symm ▸ H.1.mul_mem u.2.1 hh₀K.1⟩
          invFun := fun ⟨v, hv⟩ =>
            ⟨mkElem i (x_i i r) v * h₀⁻¹, ⟨H.1.mul_mem hv (H.1.inv_mem hh₀K.1), fun j hj => by
              change mkElem i (x_i i r) v j * (h₀ j)⁻¹ = 1
              rcases eq_or_lt_of_le hj with hji | hji
              · have heq' : j = i := Fin.ext hji.symm
                rw [heq', hmk_eq]
                have : h₀ i = x_i i r := hh₀i
                rw [this, mul_inv_cancel]
              · rw [hmk_gt i _ _ j hji, hh₀K.2 j hji, inv_one, mul_one]⟩⟩
          left_inv := fun u => Subtype.ext (by
            dsimp only
            rw [hvFun_eq u, mul_inv_cancel_right])
          right_inv := fun ⟨v, hv⟩ => Subtype.ext (by
            funext ⟨j, hlt⟩
            apply Subtype.ext
            dsimp only [vFun]
            change (mkElem i (x_i i r) v * h₀⁻¹ * h₀) j = (v ⟨j, hlt⟩).1
            rw [mul_assoc, inv_mul_cancel, mul_one, hmk_lt i _ _ j hlt]) }
      rw [← Nat.card_congr e, hK_card H i.val i.isLt.le]
      rfl
    let eFib : Fiber H ≃ ∀ i : Fin t, ∀ r : Fin (d_i i), Slice i r :=
      { toFun := fun ⟨y, hy⟩ i r => ⟨y i r, hy i r⟩
        invFun := fun f => ⟨fun i r => (f i r).1, fun i r => (f i r).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    let _ : ∀ i r, Fintype (Slice i r) := fun i r => Fintype.ofFinite _
    let _ : Fintype (Fiber H) := Fintype.ofFinite _
    rw [Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_pi]
    simp_rw [← Nat.card_eq_fintype_card, hslice_card i]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Double counting
  let proj : (Σ H : SubdirU, Fiber H) → AllTuples := fun ⟨_, y⟩ => y.1
  have hproj_inj : Function.Injective proj := by
    rintro ⟨H₁, y₁⟩ ⟨H₂, y₂⟩ h
    dsimp [proj] at h
    have hH : H₁ = H₂ := by
      apply Subtype.ext
      rw [← hgen_H H₁ y₁, ← hgen_H H₂ y₂, h]
    subst hH
    have hy : y₁ = y₂ := Subtype.ext h
    subst hy
    rfl
  let _ : Fintype SubdirU := Fintype.ofFinite _
  let _ : ∀ H : SubdirU, Fintype (Fiber H) := fun H => Fintype.ofFinite _
  let _ : ∀ i : Fin t, Fintype (TupleAt i) := fun _ => Fintype.ofFinite _
  have hall_card : Nat.card AllTuples =
      ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j i)) ^ d_i i := by
    rw [Nat.card_eq_fintype_card]
    dsimp only [AllTuples]
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [← Nat.card_eq_fintype_card, Nat.card_pi]
    exact (Finset.prod_subtype (p := fun j : Fin t => j < i)
      (Finset.univ.filter (· < i)) (fun j => by simp)
      (fun j => Nat.card (U j i))).symm
  have hleNat : Nat.card SubdirU *
      (∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j)) ^ d_i i) ≤
      ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j i)) ^ d_i i := by
    calc Nat.card SubdirU *
          (∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j)) ^ d_i i)
        = ∑ _ : SubdirU,
            (∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j)) ^ d_i i) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ = ∑ H : SubdirU, Nat.card (Fiber H) := Finset.sum_congr rfl (fun H _ => (hfiber_card H).symm)
      _ = Fintype.card (Σ H : SubdirU, Fiber H) := by
          simp_rw [Nat.card_eq_fintype_card]; exact (Fintype.card_sigma).symm
      _ ≤ Fintype.card AllTuples := Fintype.card_le_of_injective proj hproj_inj
      _ = Nat.card AllTuples := Nat.card_eq_fintype_card.symm
      _ = _ := hall_card
  let v (j i : Fin t) : ℕ := padicValNat 3 (Nat.card (U j i))
  have hU_pow : ∀ (j i : Fin t), Nat.card (U j i) = 3 ^ v j i :=
    fun j i => card_eq_pow_padicValNat ((hG j).to_subgroup (U j i))
  have hLHS_pow :
      ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j)) ^ d_i i =
      3 ^ (∑ i : Fin t, d_i i * ∑ j ∈ Finset.univ.filter (· < i), v j j) := by
    have h1 : ∀ i : Fin t,
        (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j)) ^ d_i i =
        3 ^ (d_i i * ∑ j ∈ Finset.univ.filter (· < i), v j j) := by
      intro i
      have : ∀ j ∈ Finset.univ.filter (· < i), Nat.card (U j j) = 3 ^ v j j := fun j _ => hU_pow j j
      rw [Finset.prod_congr rfl this, Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm]
    simp_rw [h1]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  have hRHS_pow :
      ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j i)) ^ d_i i =
      3 ^ (∑ i : Fin t, d_i i * ∑ j ∈ Finset.univ.filter (· < i), v j i) := by
    have h1 : ∀ i : Fin t,
        (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j i)) ^ d_i i =
        3 ^ (d_i i * ∑ j ∈ Finset.univ.filter (· < i), v j i) := by
      intro i
      have : ∀ j ∈ Finset.univ.filter (· < i), Nat.card (U j i) = 3 ^ v j i := fun j _ => hU_pow j i
      rw [Finset.prod_congr rfl this, Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm]
    simp_rw [h1]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hLHS_pow, hRHS_pow] at hleNat
  set E₁ : ℕ := ∑ i : Fin t, d_i i * ∑ j ∈ Finset.univ.filter (· < i), v j j
  set E₂ : ℕ := ∑ i : Fin t, d_i i * ∑ j ∈ Finset.univ.filter (· < i), v j i
  have hleReal : (Nat.card SubdirU : ℝ) * (3 : ℝ) ^ (E₁ : ℝ) ≤ (3 : ℝ) ^ (E₂ : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hleNat
  have hcard_rpow : (Nat.card SubdirU : ℝ) ≤ (3 : ℝ) ^ ((E₂ : ℝ) - (E₁ : ℝ)) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3),
      le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _)]
    exact hleReal
  have hdiff : (E₂ : ℝ) - (E₁ : ℝ) =
      ∑ i : Fin t, (d_i i : ℝ) * ∑ j ∈ Finset.univ.filter (· < i), ((v j i : ℝ) - (v j j : ℝ)) := by
    simp only [E₁, E₂, Nat.cast_sum, Nat.cast_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  let c_i (i : Fin t) : ℝ := (v i i : ℝ) / (n i : ℝ)
  have hvi_le : ∀ i : Fin t, 2 * v i i + 1 ≤ n i := by
    intro i
    have hdvd : Nat.card (U i i) ∣ Nat.card (G i) := Subgroup.card_subgroup_dvd_card (U i i)
    have hvle : v i i ≤ padicValNat 3 (Nat.card (G i)) :=
      padicValNat_le_of_dvd Nat.card_pos.ne' hdvd
    have hci := hcard i
    omega
  have hci_ub : ∀ i : Fin t, c_i i ≤ 2 / 3 := by
    intro i
    have hni : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by have := hn9 i; omega)
    rw [div_le_iff₀ hni]
    have hnat : 3 * v i i ≤ 2 * n i := by have := hvi_le i; omega
    have hR : 3 * (v i i : ℝ) ≤ 2 * (n i : ℝ) := by exact_mod_cast hnat
    linarith
  have hci_mono : Monotone c_i := by
    intro j i hji
    have hnj : (0 : ℝ) < n j := by exact_mod_cast (show 0 < n j by have := hn9 j; omega)
    have hdvd : Nat.card (U j j) ∣ Nat.card (U j i) := Subgroup.card_dvd_of_le (hU_mono j hji)
    have hvle : v j j ≤ v j i := padicValNat_le_of_dvd Nat.card_pos.ne' hdvd
    have h1 : (v j j : ℝ) / (n j : ℝ) ≤ (v j i : ℝ) / (n j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hvle) hnj.le
    exact h1.trans (hU_ratio i j hji)
  have hd_le1 : ∀ i : Fin t, (d_i i : ℝ) ≤ 2 / 9 * (n i : ℝ) := by
    intro i
    have h1 := hX_card i
    have h9 := hn9 i
    have hnat : 9 * d_i i ≤ 2 * n i := by dsimp [d_i]; omega
    have hR : 9 * (d_i i : ℝ) ≤ 2 * (n i : ℝ) := by exact_mod_cast hnat
    linarith
  have hd_le2 : ∀ i : Fin t, c_i i * (n i : ℝ) + (d_i i : ℝ) ≤ 2 / 3 * (n i : ℝ) := by
    intro i
    have hni : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by have := hn9 i; omega)
    have hcn : c_i i * (n i : ℝ) = (v i i : ℝ) := div_mul_cancel₀ _ hni.ne'
    rw [hcn]
    have h1 := hvi_le i
    have h2 := hX_card i
    have hnat : 3 * (v i i + d_i i) ≤ 2 * n i := by dsimp [d_i]; omega
    have hR : 3 * ((v i i : ℝ) + (d_i i : ℝ)) ≤ 2 * (n i : ℝ) := by exact_mod_cast hnat
    linarith
  have halg := thm310_algebra_p3 (fun i => (n i : ℝ)) c_i (fun i => (d_i i : ℝ))
    (fun j i => (v j i : ℝ))
    (fun i => Nat.cast_nonneg _)
    (fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hci_ub
    hci_mono
    (fun i => Nat.cast_nonneg _)
    hd_le1
    hd_le2
    (fun i j hji => by
      have hnj : (0 : ℝ) < n j := by exact_mod_cast (show 0 < n j by have := hn9 j; omega)
      exact (div_le_iff₀ hnj).mp (hU_ratio i j hji.le))
    (fun j => by
      have hnj : (0 : ℝ) < n j := by exact_mod_cast (show 0 < n j by have := hn9 j; omega)
      dsimp [c_i]
      rw [div_mul_cancel₀ _ hnj.ne'])
  exact hcard_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdiff ▸ halg))

theorem thm32_subdir_card_bound_p3 {t : ℕ}
    (G : Fin t → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (hG : ∀ i, IsPGroup 3 (G i))
    (n : Fin t → ℕ) (hn9 : ∀ i, 9 ≤ n i)
    (hcard : ∀ i, 2 * padicValNat 3 (Nat.card (G i)) + 1 ≤ n i)
    (hgen : ∀ (i : Fin t) (N : Subgroup (G i)), N.Normal →
      ∃ X : Finset (G i), (X : Set (G i)) ⊆ (N : Set (G i)) ∧
        6 * X.card ≤ n i + 3 ∧ Subgroup.normalClosure (X : Set (G i)) = N)
    (B_sub B_k : ℕ)
    (hB_sub : ∀ i, Nat.card (Subgroup (G i)) ≤ B_sub)
    (hB_k : ∀ i, padicValNat 3 (Nat.card (G i)) ≤ B_k) :
    (Nat.card {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H} : ℝ) ≤
      (Nat.factorial t : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ B_k) ^ t *
        (3 : ℝ) ^ (2 / 81 * (∑ i : Fin t, (n i : ℝ)) ^ 2) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases ht : t = 0
  · subst ht
    have hsub : Subsingleton (∀ i : Fin 0, G i) := ⟨fun f g => funext fun i => Fin.elim0 i⟩
    have hsubS : Subsingleton (Subgroup (∀ i : Fin 0, G i)) := ⟨fun H₁ H₂ => by
      ext x; rw [Subsingleton.elim x 1]; simp⟩
    have hsubT : Subsingleton {H : Subgroup (∀ i : Fin 0, G i) // IsSubdirect H} :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have hle1 : Nat.card {H : Subgroup (∀ i : Fin 0, G i) // IsSubdirect H} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hsubT
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Finset.univ_eq_empty,
      Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.rpow_zero]
    exact_mod_cast hle1
  · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
    let GoodTab (π : Equiv.Perm (Fin t)) :=
      {U : ∀ i : Fin t, {f : Fin t → Subgroup (G (π i)) // Monotone f} //
        (∀ i, ((U i).1 i).Normal) ∧
        ∀ i j : Fin t, j ≤ i →
          (padicValNat 3 (Nat.card ((U j).1 i)) : ℝ) / (n (π j) : ℝ) ≤
          (padicValNat 3 (Nat.card ((U i).1 i)) : ℝ) / (n (π i) : ℝ)}
    let Fiber (π : Equiv.Perm (Fin t)) (U : GoodTab π) :=
      {H' : Subgroup (∀ i : Fin t, G (π i)) //
        IsSubdirect H' ∧ ∀ i j, row H' i j = (U.1 i).1 j}
    have hIsSub_map : ∀ (π : Equiv.Perm (Fin t)) (H : Subgroup (∀ i : Fin t, G i)),
        IsSubdirect H → IsSubdirect (H.map (reIndexMulEquiv G π).toMonoidHom) := by
      intro π H hH i g
      obtain ⟨⟨h, hh⟩, hhg⟩ := hH (π i) g
      refine ⟨⟨reIndexMulEquiv G π h, ⟨h, hh, rfl⟩⟩, hhg⟩
    let enc : {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H} →
        Σ (π : Equiv.Perm (Fin t)) (U : GoodTab π), Fiber π U := fun H =>
      let π := (exists_good_perm 3 t G n H.1).choose
      let hπ := (exists_good_perm 3 t G n H.1).choose_spec
      let H' := H.1.map (reIndexMulEquiv G π).toMonoidHom
      let hH' := hIsSub_map π H.1 H.2
      let U : GoodTab π :=
        ⟨fun i => ⟨row H' i, row_monotone H' i⟩,
         fun i => row_normal_of_subdirect hH' i i, hπ⟩
      ⟨π, U, ⟨H', hH', fun _ _ => rfl⟩⟩
    have henc_inj : Function.Injective enc := by
      intro H₁ H₂ h
      have hπeq : (enc H₁).1 = (enc H₂).1 := congrArg Sigma.fst h
      have hbody : ∀ (π₁ π₂ : Equiv.Perm (Fin t)) (hπ : π₁ = π₂)
          (U₁ : GoodTab π₁) (U₂ : GoodTab π₂) (F₁ : Fiber π₁ U₁) (F₂ : Fiber π₂ U₂),
          (⟨π₁, U₁, F₁⟩ : Σ (π : Equiv.Perm (Fin t)) (U : GoodTab π), Fiber π U) =
            ⟨π₂, U₂, F₂⟩ →
          F₁.1.map (reIndexMulEquiv G π₁).symm.toMonoidHom =
            F₂.1.map (reIndexMulEquiv G π₂).symm.toMonoidHom := by
        rintro π₁ _ rfl U₁ U₂ F₁ F₂ hsig
        cases hsig
        rfl
      have hmap := hbody _ _ hπeq _ _ _ _ h
      have hinv_eq : ∀ (H : {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H}),
          (enc H).2.2.1.map (reIndexMulEquiv G (enc H).1).symm.toMonoidHom = H.1 := by
        intro H
        dsimp only [enc]
        set πH := (exists_good_perm 3 t G n H.1).choose
        rw [Subgroup.map_map]
        have hcomp : (reIndexMulEquiv G πH).symm.toMonoidHom.comp
            (reIndexMulEquiv G πH).toMonoidHom = MonoidHom.id _ := by
          apply MonoidHom.ext; intro x; simp
        rw [hcomp, Subgroup.map_id]
      rw [hinv_eq H₁, hinv_eq H₂] at hmap
      exact Subtype.ext hmap
    let _ : Fintype {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H} := Fintype.ofFinite _
    let _ : ∀ π, Fintype (GoodTab π) := fun _ => Fintype.ofFinite _
    let _ : ∀ π U, Fintype (Fiber π U) := fun _ _ => Fintype.ofFinite _
    have hcard_le : Nat.card {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H} ≤
        ∑ π : Equiv.Perm (Fin t), ∑ U : GoodTab π, Nat.card (Fiber π U) := by
      calc Nat.card {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H}
          = Fintype.card {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H} :=
            Nat.card_eq_fintype_card
        _ ≤ Fintype.card (Σ (π : Equiv.Perm (Fin t)) (U : GoodTab π), Fiber π U) :=
            Fintype.card_le_of_injective enc henc_inj
        _ = ∑ π : Equiv.Perm (Fin t), ∑ U : GoodTab π, Fintype.card (Fiber π U) := by
            rw [Fintype.card_sigma]
            refine Finset.sum_congr rfl fun π _ => Fintype.card_sigma
        _ = ∑ π : Equiv.Perm (Fin t), ∑ U : GoodTab π, Nat.card (Fiber π U) := by
            refine Finset.sum_congr rfl fun π _ =>
              Finset.sum_congr rfl fun U _ => Nat.card_eq_fintype_card.symm
    have htab_card : ∀ π : Equiv.Perm (Fin t),
        (Fintype.card (GoodTab π) : ℝ) ≤ ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ B_k) ^ t := by
      intro π
      have h1 : Nat.card (GoodTab π) ≤
          Nat.card (∀ i : Fin t, {f : Fin t → Subgroup (G (π i)) // Monotone f}) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have h2 : Nat.card (∀ i : Fin t, {f : Fin t → Subgroup (G (π i)) // Monotone f}) ≤
          (B_sub * (t * B_sub + 1) ^ B_k) ^ t := by
        rw [Nat.card_pi]
        calc ∏ i : Fin t, Nat.card {f : Fin t → Subgroup (G (π i)) // Monotone f}
            ≤ ∏ _ : Fin t, (B_sub * (t * B_sub + 1) ^ B_k) := by
              apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
              intro i _
              exact card_monotone_subgroups_le (hG (π i)) t B_sub B_k ht_pos
                (hB_sub (π i)) (hB_k (π i))
          _ = (B_sub * (t * B_sub + 1) ^ B_k) ^ t := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast h1.trans h2
    have hfib_bound : ∀ (π : Equiv.Perm (Fin t)) (U : GoodTab π),
        (Nat.card (Fiber π U) : ℝ) ≤ (3 : ℝ) ^ (2 / 81 * (∑ i : Fin t, (n i : ℝ)) ^ 2) := by
      intro π U
      have hsum_eq : ∑ i : Fin t, (n (π i) : ℝ) = ∑ i : Fin t, (n i : ℝ) :=
        Equiv.sum_comp π (fun i => (n i : ℝ))
      rw [← hsum_eq]
      exact thm310_subdirU_card_bound_p3 (fun i => G (π i)) (fun i => hG (π i))
        (fun i => n (π i)) (fun i => hn9 (π i))
        (fun i => hcard (π i)) (fun i => hgen (π i))
        (fun i => (U.1 i).1) (fun j => (U.1 j).2) U.2.1 U.2.2
    have hcast : (Nat.card {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H} : ℝ) ≤
        ∑ π : Equiv.Perm (Fin t), ∑ U : GoodTab π, (Nat.card (Fiber π U) : ℝ) := by
      exact_mod_cast hcard_le
    calc (Nat.card {H : Subgroup (∀ i : Fin t, G i) // IsSubdirect H} : ℝ)
        ≤ ∑ π : Equiv.Perm (Fin t), ∑ U : GoodTab π, (Nat.card (Fiber π U) : ℝ) := hcast
      _ ≤ ∑ π : Equiv.Perm (Fin t), ∑ _ : GoodTab π,
            (3 : ℝ) ^ (2 / 81 * (∑ i : Fin t, (n i : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun U _ => hfib_bound π U
      _ = ∑ π : Equiv.Perm (Fin t),
            (Fintype.card (GoodTab π) : ℝ) *
              (3 : ℝ) ^ (2 / 81 * (∑ i : Fin t, (n i : ℝ)) ^ 2) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ _ : Equiv.Perm (Fin t),
            ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ B_k) ^ t *
              (3 : ℝ) ^ (2 / 81 * (∑ i : Fin t, (n i : ℝ)) ^ 2) := by
          apply Finset.sum_le_sum
          intro π _
          exact mul_le_mul_of_nonneg_right (htab_card π) (by positivity)
      _ = (Nat.factorial t : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ B_k) ^ t *
            (3 : ℝ) ^ (2 / 81 * (∑ i : Fin t, (n i : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring


-- Part 3 & Part 4 for H2.R1.H2.lean (Lemma 7.5 + Proposition 7.7)
-- Assumes H1 reused parts (closure_eq_top..., transitive_pgroup_normal_gen, pgroup_gen_of_large_orbits,
-- permCongrMulEquiv, D₀, D₀_card, D₀_card_subgroups_le, small_orbit_conj, blockEmbed, conj_blockEmbed)
-- and Theorem 3.2 (IsSubdirect, thm32_subdir_card_bound, padicValNat_le_of_dvd).

private def sigmaPermHom {t : ℕ} (s : Fin t → ℕ) :
    (∀ i : Fin t, Equiv.Perm (Fin (s i))) →* Equiv.Perm (Σ i : Fin t, Fin (s i)) :=
  { toFun := fun f => Equiv.sigmaCongrRight f
    map_one' := Equiv.ext fun ⟨_, _⟩ => rfl
    map_mul' := fun _ _ => Equiv.ext fun ⟨_, _⟩ => rfl }

private theorem sigmaPermHom_injective {t : ℕ} (s : Fin t → ℕ) :
    Function.Injective (sigmaPermHom s) := by
  intro f₁ f₂ h
  funext i
  apply Equiv.ext
  intro x
  have hx := congrFun (congrArg DFunLike.coe h) ⟨i, x⟩
  exact eq_of_heq (Sigma.mk.inj hx).2

private def ValidShape (p C m₂ : ℕ) : Type :=
  {ts : Σ t : Fin (m₂ + 1), (Fin t.val → Fin C) //
    (∑ i : Fin ts.1.val, (ts.2 i).val) = m₂ ∧
    ∀ i : Fin ts.1.val, ∃ k : ℕ, 2 ≤ k ∧ (ts.2 i).val = p ^ k}

private noncomputable def eBlk {p C m₂ : ℕ} (shape : ValidShape p C m₂) :
    (Σ i : Fin shape.1.1.val, Fin (shape.1.2 i).val) ≃ Fin m₂ :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using shape.2.1)

private noncomputable def piPermHom {p C m₂ : ℕ} (shape : ValidShape p C m₂) :
    (∀ i : Fin shape.1.1.val, Equiv.Perm (Fin (shape.1.2 i).val)) →* Equiv.Perm (Fin m₂) :=
  (permCongrMulEquiv (eBlk shape)).toMonoidHom.comp (sigmaPermHom (fun i => (shape.1.2 i).val))

private theorem piPermHom_injective {p C m₂ : ℕ} (shape : ValidShape p C m₂) :
    Function.Injective (piPermHom shape) :=
  (permCongrMulEquiv (eBlk shape)).injective.comp (sigmaPermHom_injective _)

private def TransPGroup {p C m₂ : ℕ} (shape : ValidShape p C m₂) (i : Fin shape.1.1.val) : Type :=
  {G : Subgroup (Equiv.Perm (Fin (shape.1.2 i).val)) //
    IsPGroup p G ∧ MulAction.IsPretransitive G (Fin (shape.1.2 i).val)}

private noncomputable def subPiHom {p C m₂ : ℕ} (shape : ValidShape p C m₂)
    (G : ∀ i : Fin shape.1.1.val, TransPGroup shape i) :
    (∀ i : Fin shape.1.1.val, (G i).1) →* Equiv.Perm (Fin m₂) :=
  (piPermHom shape).comp
    { toFun := fun f i => (f i).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

private theorem subPiHom_injective {p C m₂ : ℕ} (shape : ValidShape p C m₂)
    (G : ∀ i : Fin shape.1.1.val, TransPGroup shape i) :
    Function.Injective (subPiHom shape G) := by
  refine (piPermHom_injective shape).comp ?_
  intro f₁ f₂ h
  funext i
  exact Subtype.ext (congrFun h i)

private def MidParam {p C m₂ : ℕ} (shape : ValidShape p C m₂) : Type :=
  Equiv.Perm (Fin m₂) ×
    Σ (G : ∀ i : Fin shape.1.1.val, TransPGroup shape i),
      {H : Subgroup (∀ i : Fin shape.1.1.val, (G i).1) // IsSubdirect H}

private noncomputable def midDecode {p C m₂ : ℕ} (shape : ValidShape p C m₂) :
    MidParam shape → Subgroup (Equiv.Perm (Fin m₂)) :=
  fun ⟨σ, ⟨G, H⟩⟩ => (H.1.map (subPiHom shape G)).map (MulAut.conj σ⁻¹).toMonoidHom

private theorem midDecode_surjective {p : ℕ} [hp : Fact p.Prime] (C m₂ : ℕ)
    (Q : Subgroup (Equiv.Perm (Fin m₂))) (hQ : IsPGroup p Q)
    (horb : ∀ x : Fin m₂, p ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
      Nat.card (MulAction.orbit Q x) < C) :
    ∃ (shape : ValidShape p C m₂) (param : MidParam shape), midDecode shape param = Q := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let Ω := MulAction.orbitRel.Quotient Q (Fin m₂)
  let t := Fintype.card Ω
  let eΩ : Fin t ≃ Ω := (Fintype.equivFin Ω).symm
  let Fib (i : Fin t) := {x : Fin m₂ // (Quotient.mk'' x : Ω) = eΩ i}
  let hpart : (Σ i : Fin t, Fib i) ≃ Fin m₂ :=
    { toFun := fun ⟨_, x⟩ => x.1
      invFun := fun x => ⟨eΩ.symm (Quotient.mk'' x), ⟨x, by simp⟩⟩
      left_inv := fun ⟨i, ⟨x, hx⟩⟩ => by
        have hi : eΩ.symm (Quotient.mk'' x) = i := by rw [hx, eΩ.symm_apply_apply]
        have hpair : ∀ (i₁ i₂ : Fin t) (h : i₁ = i₂) (y₁ : Fib i₁) (y₂ : Fib i₂),
            y₁.1 = y₂.1 → (⟨i₁, y₁⟩ : Σ i : Fin t, Fib i) = ⟨i₂, y₂⟩ := by
          rintro i₁ _ rfl ⟨y₁, _⟩ ⟨y₂, _⟩ hy; subst hy; rfl
        exact hpair _ i hi _ ⟨x, hx⟩ rfl
      right_inv := fun _ => rfl }
  have hfib_info : ∀ i : Fin t, ∃ k : ℕ, 2 ≤ k ∧ Fintype.card (Fib i) = p ^ k ∧
      Fintype.card (Fib i) < C := by
    intro i
    let x₀ := Quotient.out (eΩ i)
    have hx₀ : (Quotient.mk'' x₀ : Ω) = eΩ i := Quotient.out_eq (eΩ i)
    let eOrb : Fib i ≃ MulAction.orbit Q x₀ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, by rw [← hx₀] at hx; exact Quotient.exact' hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by rw [← hx₀]; exact Quotient.sound' hx⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_eq : Fintype.card (Fib i) = Nat.card (MulAction.orbit Q x₀) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eOrb]
    obtain ⟨k, hk⟩ := hQ.card_orbit x₀
    have hge : p ^ 2 ≤ p ^ k := hk ▸ (horb x₀).1
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : p ^ k < p ^ 2 := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    exact ⟨k, hk2, hcard_eq.trans hk, hcard_eq ▸ (horb x₀).2⟩
  have hsum_fib : (∑ i : Fin t, Fintype.card (Fib i)) = m₂ := by
    rw [← Fintype.card_sigma, Fintype.card_congr hpart, Fintype.card_fin]
  have ht_le : t ≤ m₂ := by
    calc t = ∑ _ : Fin t, 1 := by simp [Finset.sum_const]
      _ ≤ ∑ i : Fin t, Fintype.card (Fib i) := by
          apply Finset.sum_le_sum; intro i _
          obtain ⟨k, _, hpk, _⟩ := hfib_info i
          rw [hpk]
          exact Nat.one_le_pow k p hp.out.pos
      _ = m₂ := hsum_fib
  let s : Fin t → Fin C := fun i => ⟨Fintype.card (Fib i), (hfib_info i).choose_spec.2.2⟩
  let shape : ValidShape p C m₂ :=
    ⟨⟨⟨t, Nat.lt_succ_of_le ht_le⟩, s⟩, hsum_fib, fun i =>
      ⟨(hfib_info i).choose, (hfib_info i).choose_spec.1, (hfib_info i).choose_spec.2.1⟩⟩
  let eFib (i : Fin t) : Fin (s i).val ≃ Fib i :=
    (Fintype.equivFinOfCardEq (show Fintype.card (Fib i) = (s i).val from rfl)).symm
  let eQ : (Σ i : Fin t, Fin (s i).val) ≃ Fin m₂ :=
    (Equiv.sigmaCongrRight eFib).trans hpart
  let σ : Equiv.Perm (Fin m₂) := eQ.symm.trans (eBlk shape)
  let res (i : Fin t) : Q →* Equiv.Perm (Fin (s i).val) :=
    { toFun := fun q =>
        (permCongrMulEquiv (eFib i).symm)
          { toFun := fun x => ⟨q.1 x.1, by
              change (⟦q • x.1⟧ : Ω) = eΩ i
              rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
              exact x.2⟩
            invFun := fun x => ⟨(q⁻¹).1 x.1, by
              change (⟦q⁻¹ • x.1⟧ : Ω) = eΩ i
              rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
              exact x.2⟩
            left_inv := fun x => Subtype.ext (inv_smul_smul q.1 x.1)
            right_inv := fun x => Subtype.ext (smul_inv_smul q.1 x.1) }
      map_one' := Equiv.ext fun z => by
        simp [permCongrMulEquiv, Equiv.permCongr_apply]
      map_mul' := fun a b => Equiv.ext fun z => by
        simp [permCongrMulEquiv, Equiv.permCongr_apply] }
  have hconj_eq : ∀ q : Q, MulAut.conj σ q.1 = piPermHom shape (fun i => res i q) := by
    intro q
    apply Equiv.ext
    intro x
    let u := (eBlk shape).symm x
    have hx : x = eBlk shape u := ((eBlk shape).apply_symm_apply x).symm
    rw [hx]
    have hL : (MulAut.conj σ q.1) (eBlk shape u) = eBlk shape (eQ.symm (q.1 (eQ u))) := by
      change σ (q.1 (σ⁻¹ (eBlk shape u))) = _
      have hinv : σ⁻¹ (eBlk shape u) = eQ u := by
        change eQ ((eBlk shape).symm (eBlk shape u)) = eQ u
        rw [Equiv.symm_apply_apply]
      rw [hinv]
      rfl
    have hR : (piPermHom shape (fun i => res i q)) (eBlk shape u) =
        eBlk shape (Equiv.sigmaCongrRight (fun i => res i q) u) := by
      change (Equiv.permCongr (eBlk shape) (Equiv.sigmaCongrRight (fun i => res i q)))
        (eBlk shape u) = _
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [hL, hR]
    apply congrArg (eBlk shape)
    rcases u with ⟨i, z⟩
    apply eQ.injective
    rw [eQ.apply_symm_apply]
    simp only [eQ, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, hpart, Equiv.coe_fn_mk,
      res, MonoidHom.coe_mk, OneHom.coe_mk, permCongrMulEquiv, MulEquiv.coe_mk,
      Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  let Q' : Subgroup (Equiv.Perm (Fin m₂)) := Q.map (MulAut.conj σ).toMonoidHom
  have hQ'_le : Q' ≤ (piPermHom shape).range := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨fun i => res i ⟨q, hq⟩, (hconj_eq ⟨q, hq⟩).symm⟩
  let R : Subgroup (∀ i : Fin t, Equiv.Perm (Fin (s i).val)) := Q'.comap (piPermHom shape)
  let Gfun (i : Fin t) : TransPGroup shape i :=
    ⟨R.map (Pi.evalMonoidHom _ i), by
      have hR_p : IsPGroup p R := by
        have hQ'_p : IsPGroup p Q' := hQ.map _
        exact hQ'_p.of_injective
          (((piPermHom shape).comp R.subtype).codRestrict Q' fun x => x.2)
          (fun a b h => Subtype.ext (piPermHom_injective shape (congrArg Subtype.val h)))
      refine ⟨hR_p.map (Pi.evalMonoidHom _ i), ?_⟩
      constructor
      intro z₁ z₂
      have hq : (Quotient.mk'' (eFib i z₂).1 : Ω) = Quotient.mk'' (eFib i z₁).1 :=
        (eFib i z₂).2.trans (eFib i z₁).2.symm
      obtain ⟨q, hqz⟩ := Quotient.exact' hq
      have hmemR : (fun j => res j q) ∈ R := by
        change piPermHom shape (fun j => res j q) ∈ Q'
        rw [← hconj_eq q]
        exact ⟨q.1, q.2, rfl⟩
      refine ⟨⟨res i q, ⟨fun j => res j q, hmemR, rfl⟩⟩, ?_⟩
      change res i q z₁ = z₂
      simp only [res, MonoidHom.coe_mk, OneHom.coe_mk, permCongrMulEquiv, MulEquiv.coe_mk,
        Equiv.permCongr_apply, Equiv.symm_symm]
      apply (eFib i).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hqz⟩
  let incl : (∀ i : Fin t, (Gfun i).1) →* (∀ i : Fin t, Equiv.Perm (Fin (s i).val)) :=
    { toFun := fun f i => (f i).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let H : Subgroup (∀ i : Fin t, (Gfun i).1) := R.comap incl
  have hH_sub : IsSubdirect H := by
    intro i ⟨g, hg⟩
    obtain ⟨f, hfR, rfl⟩ := hg
    refine ⟨⟨fun j => ⟨f j, ⟨f, hfR, rfl⟩⟩, hfR⟩, rfl⟩
  have hH_map : H.map (subPiHom shape Gfun) = Q' := by
    have hR_le : R ≤ incl.range := by
      intro f hfR
      exact ⟨fun j => ⟨f j, ⟨f, hfR, rfl⟩⟩, rfl⟩
    change H.map ((piPermHom shape).comp incl) = Q'
    rw [← Subgroup.map_map, Subgroup.map_comap_eq_self hR_le, Subgroup.map_comap_eq_self hQ'_le]
  refine ⟨shape, ⟨σ, ⟨Gfun, ⟨H, hH_sub⟩⟩⟩, ?_⟩
  change (H.map (subPiHom shape Gfun)).map (MulAut.conj σ⁻¹).toMonoidHom = Q
  rw [hH_map, Subgroup.map_map]
  have hcomp : (MulAut.conj σ⁻¹).toMonoidHom.comp (MulAut.conj σ).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext; intro x; simp; group
  rw [hcomp, Subgroup.map_id]

private theorem nat_pow_le_rpow_mul_logb {m₂ : ℕ} (hm₂ : 2 ≤ m₂) (A : ℕ) (hA : 1 ≤ A) :
    ((A : ℝ) ^ m₂) ≤ (2 : ℝ) ^ (Real.logb 2 (A : ℝ) * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hlogA : 0 ≤ Real.logb 2 (A : ℝ) := Real.logb_nonneg (by norm_num) hA1
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m₂ : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm₂)
  have hA_eq : (A : ℝ) = (2 : ℝ) ^ Real.logb 2 (A : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hApos).symm
  calc (A : ℝ) ^ m₂ = ((2 : ℝ) ^ Real.logb 2 (A : ℝ)) ^ (m₂ : ℝ) := by
        rw [Real.rpow_natCast, ← hA_eq]
    _ = (2 : ℝ) ^ (Real.logb 2 (A : ℝ) * (m₂ : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (A : ℝ) * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hnn : 0 ≤ Real.logb 2 (A : ℝ) * (m₂ : ℝ) := mul_nonneg hlogA (Nat.cast_nonneg _)
        nlinarith

private theorem digits_sum_pos_p3 (n : ℕ) (hn : 0 < n) : 1 ≤ (Nat.digits 3 n).sum := by
  by_contra h0
  have hzero : (Nat.digits 3 n).sum = 0 := by omega
  have hall : ∀ d ∈ Nat.digits 3 n, d = 0 := by
    intro d hd
    have := List.le_sum_of_mem hd
    omega
  have hof : Nat.ofDigits 3 (Nat.digits 3 n) = 0 := by
    have : ∀ l : List ℕ, (∀ d ∈ l, d = 0) → Nat.ofDigits 3 l = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro h
        simp [Nat.ofDigits, h a (by simp), ih (fun d hd => h d (by simp [hd]))]
    exact this _ hall
  rw [Nat.ofDigits_digits] at hof
  omega

private theorem mid_orbit_card_bound_p3 (C : ℕ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ m₂ : ℕ,
      (Nat.card {Q : Subgroup (Equiv.Perm (Fin m₂)) //
          IsPGroup 3 Q ∧ ∀ x : Fin m₂, 3 ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
            Nat.card (MulAction.orbit Q x) < C} : ℝ) ≤
        (2 : ℝ) ^ (κ * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) *
          (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let B_sub : ℕ := (∑ r ∈ Finset.range C, Nat.card (Subgroup (Equiv.Perm (Fin r)))) + 1
  have hB_pos : 1 ≤ B_sub := Nat.le_add_left 1 _
  have hB_ge : ∀ r : ℕ, r < C → Nat.card (Subgroup (Equiv.Perm (Fin r))) ≤ B_sub := by
    intro r hr
    have hmem : r ∈ Finset.range C := Finset.mem_range.mpr hr
    have hle : Nat.card (Subgroup (Equiv.Perm (Fin r))) ≤
        ∑ k ∈ Finset.range C, Nat.card (Subgroup (Equiv.Perm (Fin k))) :=
      Finset.single_le_sum (f := fun k => Nat.card (Subgroup (Equiv.Perm (Fin k))))
        (fun _ _ => Nat.zero_le _) hmem
    exact hle.trans (Nat.le_add_right _ 1)
  let K : ℕ := (C + 1) * B_sub * B_sub * (B_sub + 1) ^ C
  have hK1 : 1 ≤ K := by
    have h1 : 0 < C + 1 := Nat.succ_pos C
    have h2 : 0 < (B_sub + 1) ^ C := pow_pos (Nat.succ_pos B_sub) C
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 hB_pos) hB_pos) h2
  let κ : ℝ := 3 + (C : ℝ) + Real.logb 2 (K : ℝ)
  have hκ0 : 0 ≤ κ := by
    have hlogK : 0 ≤ Real.logb 2 (K : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hK1)
    dsimp [κ]
    positivity
  refine ⟨κ, hκ0, ?_⟩
  intro m₂
  by_cases hm₂ : 2 ≤ m₂
  · let Mid := {Q : Subgroup (Equiv.Perm (Fin m₂)) //
        IsPGroup 3 Q ∧ ∀ x : Fin m₂, 3 ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
          Nat.card (MulAction.orbit Q x) < C}
    let enc : Mid → Σ shape : ValidShape 3 C m₂, MidParam shape := fun Q =>
      ⟨(midDecode_surjective (p := 3) C m₂ Q.1 Q.2.1 Q.2.2).choose,
       (midDecode_surjective (p := 3) C m₂ Q.1 Q.2.1 Q.2.2).choose_spec.choose⟩
    have henc_inj : Function.Injective enc := by
      intro Q₁ Q₂ h
      have hdec : midDecode (enc Q₁).1 (enc Q₁).2 = midDecode (enc Q₂).1 (enc Q₂).2 := by
        have : ∀ (s₁ s₂ : ValidShape 3 C m₂) (hs : s₁ = s₂)
            (p₁ : MidParam s₁) (p₂ : MidParam s₂),
            (⟨s₁, p₁⟩ : Σ s : ValidShape 3 C m₂, MidParam s) = ⟨s₂, p₂⟩ →
            midDecode s₁ p₁ = midDecode s₂ p₂ := by
          rintro s₁ _ rfl p₁ p₂ hsig; cases hsig; rfl
        exact this _ _ (congrArg Sigma.fst h) _ _ h
      rw [(midDecode_surjective (p := 3) C m₂ Q₁.1 Q₁.2.1 Q₁.2.2).choose_spec.choose_spec,
          (midDecode_surjective (p := 3) C m₂ Q₂.1 Q₂.2.1 Q₂.2.2).choose_spec.choose_spec] at hdec
      exact Subtype.ext hdec
    let _ : Finite (ValidShape 3 C m₂) := by dsimp [ValidShape]; infer_instance
    let _ : ∀ s : ValidShape 3 C m₂, Finite (MidParam s) := fun s => by
      dsimp [MidParam, TransPGroup]; infer_instance
    let _ : Fintype Mid := Fintype.ofFinite _
    let _ : Fintype (ValidShape 3 C m₂) := Fintype.ofFinite _
    let _ : ∀ s : ValidShape 3 C m₂, Fintype (MidParam s) := fun _ => Fintype.ofFinite _
    have hcard_sum : Nat.card Mid ≤ ∑ shape : ValidShape 3 C m₂, Nat.card (MidParam shape) := by
      calc Nat.card Mid = Fintype.card Mid := Nat.card_eq_fintype_card
        _ ≤ Fintype.card (Σ shape : ValidShape 3 C m₂, MidParam shape) :=
            Fintype.card_le_of_injective enc henc_inj
        _ = ∑ shape : ValidShape 3 C m₂, Fintype.card (MidParam shape) := Fintype.card_sigma
        _ = ∑ shape : ValidShape 3 C m₂, Nat.card (MidParam shape) :=
            Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm
    have hshape_bound : ∀ shape : ValidShape 3 C m₂,
        (Nat.card (MidParam shape) : ℝ) ≤
          (Nat.factorial m₂ : ℝ) ^ 2 *
            ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ m₂ *
            (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
      intro shape
      let t := shape.1.1.val
      let s := shape.1.2
      have ht_le : t ≤ m₂ := Nat.lt_succ_iff.mp shape.1.1.isLt
      let _ : ∀ i : Fin t, Finite (TransPGroup shape i) := fun _ => by
        dsimp [TransPGroup]; infer_instance
      let _ : ∀ i : Fin t, Fintype (TransPGroup shape i) := fun _ => Fintype.ofFinite _
      let _ : ∀ G : ∀ i : Fin t, TransPGroup shape i,
          Fintype {H : Subgroup (∀ i : Fin t, (G i).1) // IsSubdirect H} :=
        fun _ => Fintype.ofFinite _
      have hG_bound : ∀ G : ∀ i : Fin t, TransPGroup shape i,
          (Nat.card {H : Subgroup (∀ i : Fin t, (G i).1) // IsSubdirect H} : ℝ) ≤
            (Nat.factorial t : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C) ^ t *
              (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
        intro G
        have hn9 : ∀ i : Fin t, 9 ≤ (s i).val := by
          intro i
          obtain ⟨k, hk2, hpk⟩ := shape.2.2 i
          change 3 ^ 2 ≤ (s i).val
          rw [hpk]
          exact Nat.pow_le_pow_right (by decide : 0 < 3) hk2
        have hcard_G : ∀ i : Fin t, 2 * padicValNat 3 (Nat.card (G i).1) + 1 ≤ (s i).val := by
          intro i
          have hdvd : Nat.card (G i).1 ∣ Nat.factorial (s i).val := by
            have h1 := Subgroup.card_subgroup_dvd_card (G i).1
            have h2 : Nat.card (Equiv.Perm (Fin (s i).val)) = Nat.factorial (s i).val := by
              rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
            exact h2 ▸ h1
          have hv1 : padicValNat 3 (Nat.card (G i).1) ≤ padicValNat 3 (Nat.factorial (s i).val) :=
            padicValNat_le_of_dvd (Nat.factorial_ne_zero _) hdvd
          have h9 : 9 ≤ (s i).val := hn9 i
          have hdig : 1 ≤ (Nat.digits 3 (s i).val).sum :=
            digits_sum_pos_p3 (s i).val (by omega)
          have hv2 : 2 * padicValNat 3 (Nat.factorial (s i).val) + 1 ≤ (s i).val := by
            have h := sub_one_mul_padicValNat_factorial (p := 3) (s i).val
            change 2 * padicValNat 3 (Nat.factorial (s i).val) =
              (s i).val - (Nat.digits 3 (s i).val).sum at h
            omega
          omega
        have hgen_G : ∀ (i : Fin t) (N : Subgroup (G i).1), N.Normal →
            ∃ X : Finset (G i).1, (X : Set (G i).1) ⊆ (N : Set (G i).1) ∧
              6 * X.card ≤ (s i).val + 3 ∧ Subgroup.normalClosure (X : Set (G i).1) = N := by
          intro i N hNN
          obtain ⟨k, hk2, hpk⟩ := shape.2.2 i
          have hcardF : Fintype.card (Fin (s i).val) = 3 ^ k := by rw [Fintype.card_fin, hpk]
          obtain ⟨X, hXsub, hXcard, hXgen⟩ :=
            transitive_pgroup_normal_gen_p3 k hk2 hcardF (G i).1 (G i).2.1 (G i).2.2 N
          refine ⟨X, hXsub, ?_, hXgen⟩
          have h3pow : 3 * 3 ^ (k - 1) = (s i).val := by
            rw [hpk]
            have : k = (k - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ']
          omega
        have hB_sub_G : ∀ i : Fin t, Nat.card (Subgroup (G i).1) ≤ B_sub := by
          intro i
          have hinj : Function.Injective (Subgroup.map (G i).1.subtype) :=
            Subgroup.map_injective (G i).1.subtype_injective
          let _ : Fintype (Subgroup (G i).1) := Fintype.ofFinite _
          let _ : Fintype (Subgroup (Equiv.Perm (Fin (s i).val))) := Fintype.ofFinite _
          have h1 : Nat.card (Subgroup (G i).1) ≤
              Nat.card (Subgroup (Equiv.Perm (Fin (s i).val))) := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_le_of_injective _ hinj
          exact h1.trans (hB_ge (s i).val (s i).isLt)
        have hB_k_G : ∀ i : Fin t, padicValNat 3 (Nat.card (G i).1) ≤ C := by
          intro i
          have h1 := hcard_G i
          have h2 := (s i).isLt
          omega
        have hthm := thm32_subdir_card_bound_p3 (fun i => (G i).1) (fun i => (G i).2.1)
          (fun i => (s i).val) hn9 hcard_G hgen_G B_sub C hB_sub_G hB_k_G
        have hsum_s : (∑ i : Fin t, ((s i).val : ℝ)) = (m₂ : ℝ) := by
          exact_mod_cast shape.2.1
        rw [hsum_s] at hthm
        exact hthm
      have hcard_Gfun : (Fintype.card (∀ i : Fin t, TransPGroup shape i) : ℝ) ≤ (B_sub : ℝ) ^ t := by
        have hnat : Fintype.card (∀ i : Fin t, TransPGroup shape i) ≤ B_sub ^ t := by
          rw [Fintype.card_pi]
          calc ∏ i : Fin t, Fintype.card (TransPGroup shape i)
              ≤ ∏ _ : Fin t, B_sub := by
                apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
                intro i _
                have h1 : Fintype.card (TransPGroup shape i) ≤
                    Nat.card (Subgroup (Equiv.Perm (Fin (s i).val))) := by
                  rw [Nat.card_eq_fintype_card]
                  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
                exact h1.trans (hB_ge (s i).val (s i).isLt)
            _ = B_sub ^ t := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hnat
      have hMid_eq : (Nat.card (MidParam shape) : ℝ) =
          (Nat.factorial m₂ : ℝ) *
            ∑ G : ∀ i : Fin t, TransPGroup shape i,
              (Nat.card {H : Subgroup (∀ i : Fin t, (G i).1) // IsSubdirect H} : ℝ) := by
        have hnat : Nat.card (MidParam shape) =
            Nat.factorial m₂ *
              ∑ G : ∀ i : Fin t, TransPGroup shape i,
                Nat.card {H : Subgroup (∀ i : Fin t, (G i).1) // IsSubdirect H} := by
          dsimp only [MidParam]
          rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m₂)),
            Fintype.card_perm, Fintype.card_fin, Nat.card_sigma]
        rw [hnat]
        push_cast
        rfl
      have htfac : (Nat.factorial t : ℝ) ≤ (Nat.factorial m₂ : ℝ) := by
        exact_mod_cast Nat.factorial_le ht_le
      have ht_base : (B_sub : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C) ≤
          (B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C := by
        have htR : (t : ℝ) ≤ m₂ := by exact_mod_cast ht_le
        have hm1R : (1 : ℝ) ≤ m₂ := by exact_mod_cast (show 1 ≤ m₂ by omega)
        have hinner : (t : ℝ) * (B_sub : ℝ) + 1 ≤ (B_sub + 1 : ℝ) * (m₂ : ℝ) := by
          have hBnn : (0 : ℝ) ≤ B_sub := Nat.cast_nonneg _
          nlinarith
        have hpow : ((t : ℝ) * (B_sub : ℝ) + 1) ^ C ≤ ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C :=
          pow_le_pow_left₀ (by positivity) hinner C
        calc (B_sub : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C)
            = (B_sub : ℝ) ^ 2 * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C := by ring
          _ ≤ (B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C :=
              mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      have hbase1 : (1 : ℝ) ≤ (B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C := by
        have hB1 : (1 : ℝ) ≤ B_sub := by exact_mod_cast hB_pos
        have hm1 : (1 : ℝ) ≤ m₂ := by exact_mod_cast (show 1 ≤ m₂ by omega)
        have h1 : (1 : ℝ) ≤ (B_sub : ℝ) ^ 2 := one_le_pow₀ hB1
        have h2 : (1 : ℝ) ≤ ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C := one_le_pow₀ (by nlinarith)
        nlinarith
      calc (Nat.card (MidParam shape) : ℝ)
          = (Nat.factorial m₂ : ℝ) *
              ∑ G : ∀ i : Fin t, TransPGroup shape i,
                (Nat.card {H : Subgroup (∀ i : Fin t, (G i).1) // IsSubdirect H} : ℝ) := hMid_eq
        _ ≤ (Nat.factorial m₂ : ℝ) *
              ∑ _ : ∀ i : Fin t, TransPGroup shape i,
                ((Nat.factorial t : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C) ^ t *
                  (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact Finset.sum_le_sum fun G _ => hG_bound G
        _ = (Nat.factorial m₂ : ℝ) * (Fintype.card (∀ i : Fin t, TransPGroup shape i) : ℝ) *
              (Nat.factorial t : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C) ^ t *
              (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (Nat.factorial m₂ : ℝ) * (B_sub : ℝ) ^ t * (Nat.factorial m₂ : ℝ) *
              ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C) ^ t *
              (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul _ htfac (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left hcard_Gfun (Nat.cast_nonneg _)
        _ = (Nat.factorial m₂ : ℝ) ^ 2 *
              ((B_sub : ℝ) * ((B_sub : ℝ) * ((t : ℝ) * (B_sub : ℝ) + 1) ^ C)) ^ t *
              (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
            rw [mul_pow]; ring
        _ ≤ (Nat.factorial m₂ : ℝ) ^ 2 *
              ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ t *
              (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact pow_le_pow_left₀ (by positivity) ht_base t
        _ ≤ (Nat.factorial m₂ : ℝ) ^ 2 *
              ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ m₂ *
              (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact pow_le_pow_right₀ hbase1 ht_le
    have hshape_card : (Fintype.card (ValidShape 3 C m₂) : ℝ) ≤
        ((m₂ + 1 : ℕ) : ℝ) * ((C + 1 : ℕ) : ℝ) ^ m₂ := by
      have h1 : Fintype.card (ValidShape 3 C m₂) ≤
          Fintype.card (Σ t : Fin (m₂ + 1), (Fin t.val → Fin C)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      have h2 : Fintype.card (Σ t : Fin (m₂ + 1), (Fin t.val → Fin C)) ≤
          (m₂ + 1) * (C + 1) ^ m₂ := by
        rw [Fintype.card_sigma]
        calc ∑ t : Fin (m₂ + 1), Fintype.card (Fin t.val → Fin C)
            = ∑ t : Fin (m₂ + 1), C ^ t.val := by
              refine Finset.sum_congr rfl fun t _ => by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          _ ≤ ∑ _ : Fin (m₂ + 1), (C + 1) ^ m₂ := by
              apply Finset.sum_le_sum; intro t _
              exact (Nat.pow_le_pow_left (Nat.le_succ C) t.val).trans
                (Nat.pow_le_pow_right (Nat.succ_pos C) (Nat.lt_succ_iff.mp t.isLt))
          _ = (m₂ + 1) * (C + 1) ^ m₂ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast h1.trans h2
    have hsum_mid : (Nat.card Mid : ℝ) ≤
        (((m₂ + 1 : ℕ) : ℝ) * ((C + 1 : ℕ) : ℝ) ^ m₂) *
          ((Nat.factorial m₂ : ℝ) ^ 2 *
            ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ m₂ *
            (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2)) := by
      have hcast : (Nat.card Mid : ℝ) ≤ ∑ shape : ValidShape 3 C m₂, (Nat.card (MidParam shape) : ℝ) := by
        exact_mod_cast hcard_sum
      calc (Nat.card Mid : ℝ)
          ≤ ∑ shape : ValidShape 3 C m₂, (Nat.card (MidParam shape) : ℝ) := hcast
        _ ≤ ∑ _ : ValidShape 3 C m₂,
              ((Nat.factorial m₂ : ℝ) ^ 2 *
                ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ m₂ *
                (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun shape _ => hshape_bound shape
        _ = (Fintype.card (ValidShape 3 C m₂) : ℝ) * _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hshape_card (by positivity)
    have hpref : (((m₂ + 1 : ℕ) : ℝ) * ((C + 1 : ℕ) : ℝ) ^ m₂) *
        ((Nat.factorial m₂ : ℝ) ^ 2 *
          ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ m₂) ≤
        (2 : ℝ) ^ (κ * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) := by
      have hm_pos : (0 : ℝ) < m₂ := by exact_mod_cast (show 0 < m₂ by omega)
      have hfac : (Nat.factorial m₂ : ℝ) ≤ (m₂ : ℝ) ^ m₂ := by exact_mod_cast Nat.factorial_le_pow m₂
      have hm1_le : ((m₂ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) ^ m₂ := by
        have hnat : m₂ + 1 ≤ m₂ ^ 2 := by nlinarith
        have hnat2 : m₂ ^ 2 ≤ m₂ ^ m₂ := Nat.pow_le_pow_right (by omega) hm₂
        exact_mod_cast hnat.trans hnat2
      have hK_eq : ((C + 1 : ℕ) : ℝ) ^ m₂ * ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) ^ C)) ^ m₂ =
          (K : ℝ) ^ m₂ := by
        dsimp [K]; push_cast; rw [← mul_pow]; congr 1; ring
      have hrew : (((m₂ + 1 : ℕ) : ℝ) * ((C + 1 : ℕ) : ℝ) ^ m₂) *
          ((Nat.factorial m₂ : ℝ) ^ 2 *
            ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ m₂) =
          ((m₂ + 1 : ℕ) : ℝ) * (Nat.factorial m₂ : ℝ) ^ 2 * ((m₂ : ℝ) ^ C) ^ m₂ * (K : ℝ) ^ m₂ := by
        rw [mul_pow, mul_pow, mul_pow, ← hK_eq]; ring
      rw [hrew]
      have hmpow : ((m₂ + 1 : ℕ) : ℝ) * (Nat.factorial m₂ : ℝ) ^ 2 * ((m₂ : ℝ) ^ C) ^ m₂ ≤
          (m₂ : ℝ) ^ ((3 + (C : ℝ)) * (m₂ : ℝ)) := by
        have h1 : ((m₂ + 1 : ℕ) : ℝ) * (Nat.factorial m₂ : ℝ) ^ 2 * ((m₂ : ℝ) ^ C) ^ m₂ ≤
            (m₂ : ℝ) ^ m₂ * ((m₂ : ℝ) ^ m₂) ^ 2 * ((m₂ : ℝ) ^ C) ^ m₂ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hm1_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 2) (sq_nonneg _) (by positivity)
        refine h1.trans (le_of_eq ?_)
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      have hmpow2 : (m₂ : ℝ) ^ ((3 + (C : ℝ)) * (m₂ : ℝ)) =
          (2 : ℝ) ^ ((3 + (C : ℝ)) * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) := by
        have hmlog : (m₂ : ℝ) = (2 : ℝ) ^ Real.logb 2 (m₂ : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hm_pos).symm
        conv_lhs => arg 1; rw [hmlog]
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; ring
      calc ((m₂ + 1 : ℕ) : ℝ) * (Nat.factorial m₂ : ℝ) ^ 2 * ((m₂ : ℝ) ^ C) ^ m₂ * (K : ℝ) ^ m₂
          ≤ (2 : ℝ) ^ ((3 + (C : ℝ)) * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) *
              (2 : ℝ) ^ (Real.logb 2 (K : ℝ) * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) :=
            mul_le_mul (hmpow2 ▸ hmpow) (nat_pow_le_rpow_mul_logb hm₂ K hK1)
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (κ * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1; dsimp [κ]; ring
    calc (Nat.card Mid : ℝ)
        ≤ ((((m₂ + 1 : ℕ) : ℝ) * ((C + 1 : ℕ) : ℝ) ^ m₂) *
            ((Nat.factorial m₂ : ℝ) ^ 2 *
              ((B_sub : ℝ) ^ 2 * ((B_sub + 1 : ℝ) * (m₂ : ℝ)) ^ C) ^ m₂)) *
            (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) := by
          simpa [mul_assoc] using hsum_mid
      _ ≤ (2 : ℝ) ^ (κ * (m₂ : ℝ) * Real.logb 2 (m₂ : ℝ)) *
            (3 : ℝ) ^ (2 / 81 * (m₂ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
  · have hsubFin : Subsingleton (Fin m₂) := ⟨fun x y => Fin.ext (by omega)⟩
    have hsubPerm : Subsingleton (Equiv.Perm (Fin m₂)) :=
      ⟨fun f g => Equiv.ext fun x => Subsingleton.elim _ _⟩
    have hsubSub : Subsingleton (Subgroup (Equiv.Perm (Fin m₂))) := ⟨fun x y => by
      ext g; rw [Subsingleton.elim g 1]; simp⟩
    have hsub : Subsingleton {Q : Subgroup (Equiv.Perm (Fin m₂)) //
        IsPGroup 3 Q ∧ ∀ x : Fin m₂, 3 ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
          Nat.card (MulAction.orbit Q x) < C} :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    have hle1 : (Nat.card {Q : Subgroup (Equiv.Perm (Fin m₂)) //
        IsPGroup 3 Q ∧ ∀ x : Fin m₂, 3 ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
          Nat.card (MulAction.orbit Q x) < C} : ℝ) ≤ 1 := by
      exact_mod_cast Finite.card_le_one_iff_subsingleton.mpr hsub
    have hlog0 : Real.logb 2 (m₂ : ℝ) = 0 := by
      have : m₂ = 0 ∨ m₂ = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rw [hlog0, mul_zero, Real.rpow_zero, one_mul]
    exact hle1.trans (Real.one_le_rpow (by norm_num) (by positivity))

/- --- Part 4: Combining small orbits (< p^2) and medium orbits (p^2 <= size < C) for p in {5, 7} -/

private theorem orbit_card_permCongr_77 {α β : Type*} (e : α ≃ β)
    (H : Subgroup (Equiv.Perm α)) (x : α) :
    Nat.card (MulAction.orbit (H.map (permCongrMulEquiv e).toMonoidHom) (e x)) =
      Nat.card (MulAction.orbit H x) := by
  let f : MulAction.orbit H x ≃ MulAction.orbit (H.map (permCongrMulEquiv e).toMonoidHom) (e x) :=
    { toFun := fun ⟨y, hy⟩ => ⟨e y, by
        obtain ⟨h, hh⟩ := hy
        refine ⟨⟨permCongrMulEquiv e h.1, ⟨h.1, h.2, rfl⟩⟩, ?_⟩
        change (Equiv.permCongr e h.1) (e x) = e y
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        exact congrArg e hh⟩
      invFun := fun ⟨z, hz⟩ => ⟨e.symm z, by
        obtain ⟨⟨_, h, hhH, rfl⟩, hz_eq⟩ := hz
        refine ⟨⟨h, hhH⟩, ?_⟩
        have h1 : (Equiv.permCongr e h) (e x) = z := hz_eq
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at h1
        exact (e.eq_symm_apply).mpr h1⟩
      left_inv := fun ⟨y, _⟩ => Subtype.ext (e.symm_apply_apply y)
      right_inv := fun ⟨z, _⟩ => Subtype.ext (e.apply_symm_apply z) }
  exact (Nat.card_congr f).symm

private theorem card_mid_orbit_congr {α β : Type*} (e : α ≃ β) (p C : ℕ) :
    Nat.card {Q : Subgroup (Equiv.Perm α) //
        IsPGroup p Q ∧ ∀ x : α, p ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
          Nat.card (MulAction.orbit Q x) < C} =
      Nat.card {Q : Subgroup (Equiv.Perm β) //
        IsPGroup p Q ∧ ∀ y : β, p ^ 2 ≤ Nat.card (MulAction.orbit Q y) ∧
          Nat.card (MulAction.orbit Q y) < C} := by
  let φ := permCongrMulEquiv e
  let ψ := permCongrMulEquiv e.symm
  have hcomp1 : ψ.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext; intro g; ext x
    simp [φ, ψ, permCongrMulEquiv, Equiv.permCongr_apply]
  have hcomp2 : φ.toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext; intro g; ext x
    simp [φ, ψ, permCongrMulEquiv, Equiv.permCongr_apply]
  let eqv :
      {Q : Subgroup (Equiv.Perm α) //
          IsPGroup p Q ∧ ∀ x : α, p ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
            Nat.card (MulAction.orbit Q x) < C} ≃
      {Q : Subgroup (Equiv.Perm β) //
          IsPGroup p Q ∧ ∀ y : β, p ^ 2 ≤ Nat.card (MulAction.orbit Q y) ∧
            Nat.card (MulAction.orbit Q y) < C} :=
    { toFun := fun ⟨Q, hQp, hQorb⟩ =>
        ⟨Q.map φ.toMonoidHom, hQp.map φ.toMonoidHom, fun y => by
          have hy := orbit_card_permCongr_77 e Q (e.symm y)
          rw [e.apply_symm_apply] at hy
          rw [hy]
          exact hQorb (e.symm y)⟩
      invFun := fun ⟨Q, hQp, hQorb⟩ =>
        ⟨Q.map ψ.toMonoidHom, hQp.map ψ.toMonoidHom, fun x => by
          have hx := orbit_card_permCongr_77 e.symm Q (e x)
          rw [e.symm_apply_apply] at hx
          rw [hx]
          exact hQorb (e x)⟩
      left_inv := fun ⟨Q, _, _⟩ => Subtype.ext (by
        dsimp only
        rw [Subgroup.map_map, hcomp1, Subgroup.map_id])
      right_inv := fun ⟨Q, _, _⟩ => Subtype.ext (by
        dsimp only
        rw [Subgroup.map_map, hcomp2, Subgroup.map_id]) }
  exact Nat.card_congr eqv

private def MidSet (p C m : ℕ) (A : Finset (Fin m)) : Type :=
  {Q : Subgroup (Equiv.Perm {x : Fin m // x ∉ A}) //
    IsPGroup p Q ∧ ∀ x : {x : Fin m // x ∉ A},
      p ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧ Nat.card (MulAction.orbit Q x) < C}

private theorem exists_qGen {p : ℕ} [hp : Fact p.Prime] {C m : ℕ} {A : Finset (Fin m)}
    (Q : MidSet p C m A) :
    ∃ f : Fin (2 * ((m - A.card) / p ^ 2)) → Q.1, Subgroup.closure (Set.range f) = ⊤ := by
  classical
  obtain ⟨T, hTcard0, hTcl⟩ := pgroup_gen_of_large_orbits Q.1 Q.2.1 (fun x => (Q.2.2 x).1)
  have hcardAc : Fintype.card {x : Fin m // x ∉ A} = m - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hTcard : T.card ≤ 2 * ((m - A.card) / p ^ 2) := hcardAc ▸ hTcard0
  let eT : Fin T.card ≃ {u : Q.1 // u ∈ T} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f : Fin (2 * ((m - A.card) / p ^ 2)) → Q.1 :=
    fun i => if hi : i.val < T.card then (eT ⟨i.val, hi⟩).1 else 1
  refine ⟨f, ?_⟩
  rw [eq_top_iff, ← hTcl, Subgroup.closure_le]
  intro u hu
  let k := eT.symm ⟨u, hu⟩
  have hk : k.val < 2 * ((m - A.card) / p ^ 2) := lt_of_lt_of_le k.isLt hTcard
  apply Subgroup.subset_closure
  refine ⟨⟨k.val, hk⟩, ?_⟩
  simp only [f, dif_pos k.isLt]
  exact congrArg Subtype.val (eT.apply_symm_apply ⟨u, hu⟩)

private noncomputable def qGen {p : ℕ} [hp : Fact p.Prime] {C m : ℕ} {A : Finset (Fin m)}
    (Q : MidSet p C m A) : Fin (2 * ((m - A.card) / p ^ 2)) → Q.1 :=
  (exists_qGen Q).choose

private theorem qGen_closure {p : ℕ} [hp : Fact p.Prime] {C m : ℕ} {A : Finset (Fin m)}
    (Q : MidSet p C m A) : Subgroup.closure (Set.range (qGen Q)) = ⊤ :=
  (exists_qGen Q).choose_spec

private noncomputable def embD1 (p : ℕ) [Fact p.Prime] (m : ℕ) (A : Finset (Fin m)) :
    D₀ p {x : Fin m // x ∈ A} →* Equiv.Perm (Fin m) :=
  (blockEmbed m A).comp
    ((MonoidHom.inl (Equiv.Perm {x : Fin m // x ∈ A})
      (Equiv.Perm {x : Fin m // x ∉ A})).comp (D₀ p {x : Fin m // x ∈ A}).subtype)

private noncomputable def embDQ77 (p : ℕ) [Fact p.Prime] {C m : ℕ} {A : Finset (Fin m)}
    (Q : MidSet p C m A) :
    D₀ p {x : Fin m // x ∈ A} × Q.1 →* Equiv.Perm (Fin m) :=
  (blockEmbed m A).comp (MonoidHom.prodMap (D₀ p {x : Fin m // x ∈ A}).subtype Q.1.subtype)

private theorem embDQ77_injective (p : ℕ) [Fact p.Prime] {C m : ℕ} {A : Finset (Fin m)}
    (Q : MidSet p C m A) : Function.Injective (embDQ77 p Q) :=
  (blockEmbed_injective m A).comp fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private noncomputable def Param76 (p : ℕ) [Fact p.Prime] (C m : ℕ) (A : Finset (Fin m)) : Type :=
  Equiv.Perm {x : Fin m // x ∈ A} ×
  MidSet p C m A ×
  Σ U : Subgroup (D₀ p {x : Fin m // x ∈ A}),
    (Fin (2 * ((m - A.card) / p ^ 2)) → (D₀ p {x : Fin m // x ∈ A}) ⧸ U)

private noncomputable def decode76 (p : ℕ) [Fact p.Prime] (C m : ℕ) (A : Finset (Fin m)) :
    Param76 p C m A → Subgroup (Equiv.Perm (Fin m)) :=
  fun ⟨σ₁, Q, ⟨U, q⟩⟩ =>
    (Subgroup.closure
        ((↑(U.map (embD1 p m A)) : Set _) ∪
          Set.range (fun i => embDQ77 p Q (Quotient.out (q i), qGen Q i)))).map
      (MulAut.conj (blockEmbed m A (σ₁, 1))⁻¹).toMonoidHom

private theorem quotient_out_rel_76 {G : Type*} [Group G] (U : Subgroup G) (d : G) :
    d⁻¹ * Quotient.out (QuotientGroup.mk d : G ⧸ U) ∈ U := by
  have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk d : G ⧸ U)) : G ⧸ U) =
      (QuotientGroup.mk d : G ⧸ U) := Quotient.out_eq _
  have h2 : (Quotient.out (QuotientGroup.mk d : G ⧸ U))⁻¹ * d ∈ U :=
    QuotientGroup.eq.mp h1
  have h3 := U.inv_mem h2
  simpa [mul_inv_rev] using h3

private theorem decode76_surjective (p : ℕ) [hp : Fact p.Prime] (C m : ℕ)
    (P : Subgroup (Equiv.Perm (Fin m))) (hP : IsPGroup p P)
    (hC : ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C) :
    ∃ (A : Finset (Fin m)) (param : Param76 p C m A), decode76 p C m A param = P := by
  classical
  let A : Finset (Fin m) :=
    Finset.univ.filter (fun x : Fin m => Nat.card (MulAction.orbit P x) < p ^ 2)
  have hA_stab : ∀ (h : P) (x : Fin m), x ∈ A → h.1 x ∈ A := by
    intro h x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    let eOrb : MulAction.orbit P (h.1 x) ≃ MulAction.orbit P x :=
      { toFun := fun ⟨y, hy⟩ => ⟨y, by
          obtain ⟨g, hg⟩ := hy
          refine ⟨g * h, ?_⟩
          change (g * h) • x = y; rw [mul_smul]; exact hg⟩
        invFun := fun ⟨y, hy⟩ => ⟨y, by
          obtain ⟨g, hg⟩ := hy
          refine ⟨g * h⁻¹, ?_⟩
          change (g * h⁻¹) • h • x = y; rw [← mul_smul, inv_mul_cancel_right]; exact hg⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr eOrb]
    exact hx
  have hAc_stab : ∀ (h : P) (x : Fin m), x ∉ A → h.1 x ∉ A := by
    intro h x hx hmem
    have := hA_stab h⁻¹ (h.1 x) hmem
    have hinv : (h⁻¹).1 (h.1 x) = x := by
      change (h.1⁻¹ * h.1) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hinv] at this
    exact hx this
  let π₁ : P →* Equiv.Perm {x : Fin m // x ∈ A} :=
    { toFun := fun h =>
        { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, hA_stab h x hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨(h⁻¹).1 x, hA_stab h⁻¹ x hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1⁻¹ * h.1) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1 * h.1⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun _ _ => by ext ⟨x, _⟩; rfl }
  let π₂ : P →* Equiv.Perm {x : Fin m // x ∉ A} :=
    { toFun := fun h =>
        { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, hAc_stab h x hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨(h⁻¹).1 x, hAc_stab h⁻¹ x hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1⁻¹ * h.1) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1 * h.1⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun _ _ => by ext ⟨x, _⟩; rfl }
  have hblock : ∀ h : P, h.1 = blockEmbed m A (π₁ h, π₂ h) := by
    intro h
    ext x
    by_cases hx : x ∈ A
    · have hs : (eSplit m A).symm x = .inl ⟨x, hx⟩ := by simp [eSplit, hx]
      dsimp [blockEmbed, permCongrMulEquiv, prodPermHom]; rw [hs]; rfl
    · have hs : (eSplit m A).symm x = .inr ⟨x, hx⟩ := by simp [eSplit, hx]
      dsimp [blockEmbed, permCongrMulEquiv, prodPermHom]; rw [hs]; rfl
  let H₁ := π₁.range
  let H₂ := π₂.range
  have hH₁ : IsPGroup p H₁ :=
    IsPGroup.of_surjective hP π₁.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  have hH₂ : IsPGroup p H₂ :=
    IsPGroup.of_surjective hP π₂.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  have hsmall : ∀ x : {x : Fin m // x ∈ A}, Nat.card (MulAction.orbit H₁ x) < p ^ 2 := by
    rintro ⟨x, hx⟩
    have hxlt : Nat.card (MulAction.orbit P x) < p ^ 2 := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx
    let toP : MulAction.orbit H₁ (⟨x, hx⟩ : {x : Fin m // x ∈ A}) → MulAction.orbit P x :=
      fun ⟨⟨y, _⟩, hy⟩ => ⟨y, by
        obtain ⟨⟨_, h, rfl⟩, hy_eq⟩ := hy
        exact ⟨h, congrArg Subtype.val hy_eq⟩⟩
    have htoP_inj : Function.Injective toP := by
      rintro ⟨⟨y₁, _⟩, _⟩ ⟨⟨y₂, _⟩, _⟩ h
      have h' : y₁ = y₂ := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
    have hcard_le1 : Nat.card (MulAction.orbit H₁ (⟨x, hx⟩ : {x : Fin m // x ∈ A})) ≤
        Nat.card (MulAction.orbit P x) := by
      let _ : Fintype (MulAction.orbit H₁ (⟨x, hx⟩ : {x : Fin m // x ∈ A})) := Fintype.ofFinite _
      let _ : Fintype (MulAction.orbit P x) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective toP htoP_inj
    exact lt_of_le_of_lt hcard_le1 hxlt
  have hmid : ∀ x : {x : Fin m // x ∉ A},
      p ^ 2 ≤ Nat.card (MulAction.orbit H₂ x) ∧ Nat.card (MulAction.orbit H₂ x) < C := by
    rintro ⟨x, hx⟩
    have hxge : p ^ 2 ≤ Nat.card (MulAction.orbit P x) := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega
    let eOrb : MulAction.orbit P x ≃ MulAction.orbit H₂ (⟨x, hx⟩ : {x : Fin m // x ∉ A}) :=
      { toFun := fun ⟨y, hy⟩ =>
          ⟨⟨y, (MulAction.mem_orbit_iff.mp hy).elim (fun h hh => hh ▸ hAc_stab h x hx)⟩, by
            obtain ⟨h, hh⟩ := hy
            exact ⟨⟨π₂ h, ⟨h, rfl⟩⟩, Subtype.ext hh⟩⟩
        invFun := fun ⟨⟨y, _⟩, hy⟩ => ⟨y, by
          obtain ⟨⟨_, h, rfl⟩, hy_eq⟩ := hy
          exact ⟨h, congrArg Subtype.val hy_eq⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [← Nat.card_congr eOrb]
    exact ⟨hxge, hC x⟩
  let Q : MidSet p C m A := ⟨H₂, hH₂, hmid⟩
  obtain ⟨σ₁, hσ₁⟩ := small_orbit_conj H₁ hH₁ hsmall
  have hpre_ex : ∀ i : Fin (2 * ((m - A.card) / p ^ 2)), ∃ h : P, π₂ h = (qGen Q i).1 := by
    intro i
    obtain ⟨h, hh⟩ := (qGen Q i).2
    exact ⟨h, hh⟩
  let hPre (i : Fin (2 * ((m - A.card) / p ^ 2))) : P := (hpre_ex i).choose
  have hhPre : ∀ i, π₂ (hPre i) = (qGen Q i).1 := fun i => (hpre_ex i).choose_spec
  let d : Fin (2 * ((m - A.card) / p ^ 2)) → D₀ p {x : Fin m // x ∈ A} := fun i =>
    ⟨MulAut.conj σ₁ (π₁ (hPre i)), hσ₁ ⟨π₁ (hPre i), ⟨hPre i, rfl⟩, rfl⟩⟩
  let σ : Equiv.Perm (Fin m) := blockEmbed m A (σ₁, 1)
  let P' : Subgroup (Equiv.Perm (Fin m)) := P.map (MulAut.conj σ).toMonoidHom
  let witness : P → D₀ p {x : Fin m // x ∈ A} × Q.1 := fun h =>
    (⟨MulAut.conj σ₁ (π₁ h), hσ₁ ⟨π₁ h, ⟨h, rfl⟩, rfl⟩⟩, ⟨π₂ h, ⟨h, rfl⟩⟩)
  have hwit : ∀ h : P, embDQ77 p Q (witness h) = MulAut.conj σ h.1 := by
    intro h
    change blockEmbed m A (MulAut.conj σ₁ (π₁ h), π₂ h) = MulAut.conj σ h.1
    have hconj1 : MulAut.conj (1 : Equiv.Perm {x : Fin m // x ∉ A}) (π₂ h) = π₂ h := by simp
    rw [← hconj1, ← conj_blockEmbed m A σ₁ 1 (π₁ h) (π₂ h), ← hblock h]
  have hP'_le : P' ≤ (embDQ77 p Q).range := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨witness ⟨h, hh⟩, hwit ⟨h, hh⟩⟩
  let P_DQ := P'.comap (embDQ77 p Q)
  let inlDQ := MonoidHom.inl (D₀ p {x : Fin m // x ∈ A}) Q.1
  let U : Subgroup (D₀ p {x : Fin m // x ∈ A}) := P_DQ.comap inlDQ
  let qCos : Fin (2 * ((m - A.card) / p ^ 2)) → (D₀ p {x : Fin m // x ∈ A}) ⧸ U :=
    fun i => QuotientGroup.mk (d i)
  let d' : Fin (2 * ((m - A.card) / p ^ 2)) → D₀ p {x : Fin m // x ∈ A} :=
    fun i => Quotient.out (qCos i)
  let g : Fin (2 * ((m - A.card) / p ^ 2)) → D₀ p {x : Fin m // x ∈ A} × Q.1 :=
    fun i => (d' i, qGen Q i)
  have hd_mem : ∀ i, (d i, qGen Q i) ∈ P_DQ := by
    intro i
    change embDQ77 p Q (d i, qGen Q i) ∈ P'
    have heq : embDQ77 p Q (d i, qGen Q i) = MulAut.conj σ (hPre i).1 := by
      change blockEmbed m A (MulAut.conj σ₁ (π₁ (hPre i)), (qGen Q i).1) = MulAut.conj σ (hPre i).1
      rw [← hhPre i]
      have hconj1 : MulAut.conj (1 : Equiv.Perm {x : Fin m // x ∉ A}) (π₂ (hPre i)) = π₂ (hPre i) := by simp
      rw [← hconj1, ← conj_blockEmbed m A σ₁ 1 (π₁ (hPre i)) (π₂ (hPre i)), ← hblock (hPre i)]
    rw [heq]
    exact ⟨(hPre i).1, (hPre i).2, rfl⟩
  have hg_mem : ∀ i, g i ∈ P_DQ := by
    intro i
    have hrel : (d i)⁻¹ * d' i ∈ U := quotient_out_rel_76 U (d i)
    have hinl : ((d i)⁻¹ * d' i, (1 : Q.1)) ∈ P_DQ := hrel
    have hmul : (d i, qGen Q i) * ((d i)⁻¹ * d' i, (1 : Q.1)) = g i := by
      ext1
      · change d i * ((d i)⁻¹ * d' i) = d' i; group
      · change qGen Q i * 1 = qGen Q i; simp
    rw [← hmul]
    exact P_DQ.mul_mem (hd_mem i) hinl
  have hcl_eq : Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g) = P_DQ := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      intro x hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨i, rfl⟩
      · exact hu
      · exact hg_mem i
    · rintro ⟨u, q⟩ hmem
      have hq_cl : q ∈ Subgroup.closure (Set.range (qGen Q)) := qGen_closure Q ▸ Subgroup.mem_top q
      have hsurj_snd : ∀ v ∈ Subgroup.closure (Set.range (qGen Q)),
          ∃ c ∈ Subgroup.closure (Set.range g), c.2 = v := by
        intro v hv
        induction hv using Subgroup.closure_induction with
        | mem u₁ hu₁ =>
          obtain ⟨i, rfl⟩ := hu₁
          exact ⟨g i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
        | one => exact ⟨1, Subgroup.one_mem _, rfl⟩
        | mul a b _ _ ha hb =>
          obtain ⟨c₁, hc₁, hca⟩ := ha
          obtain ⟨c₂, hc₂, hcb⟩ := hb
          exact ⟨c₁ * c₂, Subgroup.mul_mem _ hc₁ hc₂, by simp [hca, hcb]⟩
        | inv a _ ha =>
          obtain ⟨c₁, hc₁, hca⟩ := ha
          exact ⟨c₁⁻¹, Subgroup.inv_mem _ hc₁, by simp [hca]⟩
      obtain ⟨c, hc_cl, hcq⟩ := hsurj_snd q hq_cl
      have hc_P : c ∈ P_DQ := by
        have hsub : Subgroup.closure (Set.range g) ≤ P_DQ := by
          rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact hg_mem i
        exact hsub hc_cl
      have hdiff : (u, q) * c⁻¹ ∈ U.map inlDQ := by
        refine ⟨u * c.1⁻¹, ?_, ?_⟩
        · change inlDQ (u * c.1⁻¹) ∈ P_DQ
          have heq_inl : inlDQ (u * c.1⁻¹) = (u, q) * c⁻¹ := by
            ext1
            · rfl
            · change 1 = q * c.2⁻¹; rw [hcq, mul_inv_cancel]
          rw [heq_inl]
          exact P_DQ.mul_mem hmem (P_DQ.inv_mem hc_P)
        · ext1
          · rfl
          · change 1 = q * c.2⁻¹; rw [hcq, mul_inv_cancel]
      have hc_cl2 : c ∈ Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g) :=
        Subgroup.closure_mono Set.subset_union_right hc_cl
      have hd_cl : (u, q) * c⁻¹ ∈ Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g) :=
        Subgroup.subset_closure (Or.inl hdiff)
      have hprod := Subgroup.mul_mem _ hd_cl hc_cl2
      simpa [mul_assoc] using hprod
  have hU_map_eq : U.map (embD1 p m A) = (U.map inlDQ).map (embDQ77 p Q) := by
    ext x
    simp only [Subgroup.mem_map, embD1, embDQ77, inlDQ, MonoidHom.comp_apply, MonoidHom.inl_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u, 1), ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hcl_perm :
      Subgroup.closure
          ((↑(U.map (embD1 p m A)) : Set _) ∪
            Set.range (fun i => embDQ77 p Q (Quotient.out (qCos i), qGen Q i))) = P' := by
    have hmap : (Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g)).map (embDQ77 p Q) = P' := by
      rw [hcl_eq, Subgroup.map_comap_eq_self hP'_le]
    rw [← hmap, MonoidHom.map_closure]
    congr 1
    rw [Set.image_union, ← Set.range_comp]
    congr 1
    rw [hU_map_eq]
    rfl
  refine ⟨A, ⟨σ₁, Q, ⟨U, qCos⟩⟩, ?_⟩
  change (Subgroup.closure _).map (MulAut.conj σ⁻¹).toMonoidHom = P
  rw [hcl_perm, Subgroup.map_map]
  have hcomp : (MulAut.conj σ⁻¹).toMonoidHom.comp (MulAut.conj σ).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext; intro x; simp; group
  rw [hcomp, Subgroup.map_id]

private theorem mul_logb_mono_77 {m₁ m : ℕ} (h : m₁ ≤ m) :
    (m₁ : ℝ) * Real.logb 2 (m₁ : ℝ) ≤ (m : ℝ) * Real.logb 2 (m : ℝ) := by
  by_cases hm₁ : m₁ ≤ 1
  · have hlog0 : Real.logb 2 (m₁ : ℝ) = 0 := by
      have : m₁ = 0 ∨ m₁ = 1 := by omega
      rcases this with rfl | rfl <;> simp
    rw [hlog0, mul_zero]
    have hlogm : 0 ≤ Real.logb 2 (m : ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
    positivity
  · have hm₁pos : (0 : ℝ) < m₁ := by exact_mod_cast (show 0 < m₁ by omega)
    have hleR : (m₁ : ℝ) ≤ m := by exact_mod_cast h
    have hlogle : Real.logb 2 (m₁ : ℝ) ≤ Real.logb 2 (m : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hm₁pos hleR
    have hlognn : 0 ≤ Real.logb 2 (m₁ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ m₁ by omega))
    exact mul_le_mul hleR hlogle hlognn (Nat.cast_nonneg m)

private theorem prop76_exp_bound (m₁ m₂ t k r : ℕ)
    (hr : r ≤ t) (ht : 3 * t ≤ m₁) (hk : 9 * k ≤ 2 * m₂) :
    ((r * (t - r) + (t - r) * k : ℕ) : ℝ) ≤
      ((m₁ + m₂ : ℕ) : ℝ) ^ 2 / 36 - 2 / 81 * (m₂ : ℝ) ^ 2 := by
  set x : ℝ := ((t - r : ℕ) : ℝ)
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have htr : (r : ℝ) + x = (t : ℝ) := by
    dsimp only [x]
    exact_mod_cast Nat.add_sub_cancel' hr
  have htR : 3 * (t : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast ht
  have hkR : 9 * (k : ℝ) ≤ 2 * (m₂ : ℝ) := by exact_mod_cast hk
  have hm2 : 0 ≤ (m₂ : ℝ) := Nat.cast_nonneg _
  have h3x : 3 * x ≤ (m₁ : ℝ) := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have hcast : ((r * (t - r) + (t - r) * k : ℕ) : ℝ) = (r : ℝ) * x + x * (k : ℝ) := by
    push_cast; ring
  have hstep : (r : ℝ) * x + x * (k : ℝ) ≤ x * ((m₁ : ℝ) / 3 + 2 * (m₂ : ℝ) / 9 - x) := by
    have hrx : (r : ℝ) ≤ (m₁ : ℝ) / 3 - x := by linarith
    have hkx : (k : ℝ) ≤ 2 * (m₂ : ℝ) / 9 := by linarith
    nlinarith
  have hsum_cast : ((m₁ + m₂ : ℕ) : ℝ) = (m₁ : ℝ) + (m₂ : ℝ) := by push_cast; ring
  rw [hcast, hsum_cast]
  have hid : ((m₁ : ℝ) + (m₂ : ℝ)) ^ 2 / 36 - 2 / 81 * (m₂ : ℝ) ^ 2 -
      x * ((m₁ : ℝ) / 3 + 2 * (m₂ : ℝ) / 9 - x) =
      ((18 * x - 3 * (m₁ : ℝ) - (m₂ : ℝ)) ^ 2 + 12 * ((m₁ : ℝ) - 3 * x) * (m₂ : ℝ)) / 324 := by
    ring
  have hnn : 0 ≤ ((18 * x - 3 * (m₁ : ℝ) - (m₂ : ℝ)) ^ 2 + 12 * ((m₁ : ℝ) - 3 * x) * (m₂ : ℝ)) / 324 := by
    apply div_nonneg _ (by norm_num)
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hm2)
  linarith

private theorem prop76_h3_bound :
    ∀ C : ℕ, ∃ τ : ℝ, 0 ≤ τ ∧ ∀ m : ℕ, 2 ≤ m →
      (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
          IsPGroup 3 P ∧ ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C} : ℝ) ≤
        (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / (4 * (3 : ℝ) ^ 2) +
          τ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  classical
  intro C
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨κ, hκ0, hMid⟩ := mid_orbit_card_bound_p3 C
  refine ⟨κ + 4, by linarith, ?_⟩
  intro m hm2
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let Target := {P : Subgroup (Equiv.Perm (Fin m)) //
      IsPGroup 3 P ∧ ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C}
  let enc : Target → Σ A : Finset (Fin m), Param76 3 C m A := fun P =>
    ⟨(decode76_surjective 3 C m P.1 P.2.1 P.2.2).choose,
     (decode76_surjective 3 C m P.1 P.2.1 P.2.2).choose_spec.choose⟩
  have henc_inj : Function.Injective enc := by
    intro P₁ P₂ h
    have hdec : decode76 3 C m (enc P₁).1 (enc P₁).2 = decode76 3 C m (enc P₂).1 (enc P₂).2 := by
      have : ∀ (A₁ A₂ : Finset (Fin m)) (hA : A₁ = A₂)
          (x₁ : Param76 3 C m A₁) (x₂ : Param76 3 C m A₂),
          (⟨A₁, x₁⟩ : Σ A : Finset (Fin m), Param76 3 C m A) = ⟨A₂, x₂⟩ →
          decode76 3 C m A₁ x₁ = decode76 3 C m A₂ x₂ := by
        rintro A₁ _ rfl x₁ x₂ hsig; cases hsig; rfl
      exact this _ _ (congrArg Sigma.fst h) _ _ h
    rw [(decode76_surjective 3 C m P₁.1 P₁.2.1 P₁.2.2).choose_spec.choose_spec,
        (decode76_surjective 3 C m P₂.1 P₂.2.1 P₂.2.2).choose_spec.choose_spec] at hdec
    exact Subtype.ext hdec
  let _ : ∀ A : Finset (Fin m), Finite (Param76 3 C m A) := fun _ => by
    dsimp [Param76, MidSet]; infer_instance
  let _ : Fintype Target := Fintype.ofFinite _
  let _ : ∀ A : Finset (Fin m), Fintype (Param76 3 C m A) := fun _ => Fintype.ofFinite _
  have hcard_le : Nat.card Target ≤ ∑ A : Finset (Fin m), Nat.card (Param76 3 C m A) := by
    calc Nat.card Target = Fintype.card Target := Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Σ A : Finset (Fin m), Param76 3 C m A) :=
          Fintype.card_le_of_injective enc henc_inj
      _ = ∑ A : Finset (Fin m), Fintype.card (Param76 3 C m A) := Fintype.card_sigma
      _ = ∑ A : Finset (Fin m), Nat.card (Param76 3 C m A) :=
          Finset.sum_congr rfl fun _ _ => Nat.card_eq_fintype_card.symm
  have hA_bound : ∀ A : Finset (Fin m),
      (Nat.card (Param76 3 C m A) : ℝ) ≤
        (Nat.factorial A.card : ℝ) * (2 * ((m : ℝ) + 1)) *
          (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) := by
    intro A
    have hAm : A.card ≤ m := (Finset.card_le_univ A).trans (by simp)
    have hcardA : Fintype.card {x : Fin m // x ∈ A} = A.card := Fintype.card_coe A
    have hcardAc : Fintype.card {x : Fin m // x ∉ A} = m - A.card := by
      rw [Fintype.card_subtype_compl, hcardA, Fintype.card_fin]
    have h1 : (Nat.card (Equiv.Perm {x : Fin m // x ∈ A}) : ℝ) = (Nat.factorial A.card : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcardA]
    have h2 : (Nat.card (MidSet 3 C m A) : ℝ) ≤
        (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          (3 : ℝ) ^ (2 / 81 * ((m - A.card : ℕ) : ℝ) ^ 2) := by
      have hcongr : Nat.card (MidSet 3 C m A) =
          Nat.card {Q : Subgroup (Equiv.Perm (Fin (m - A.card))) //
            IsPGroup 3 Q ∧ ∀ x : Fin (m - A.card), 3 ^ 2 ≤ Nat.card (MulAction.orbit Q x) ∧
              Nat.card (MulAction.orbit Q x) < C} :=
        card_mid_orbit_congr (Fintype.equivFinOfCardEq hcardAc) 3 C
      rw [hcongr]
      refine (hMid (m - A.card)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hml := mul_logb_mono_77 (Nat.sub_le m A.card)
      have := mul_le_mul_of_nonneg_left hml hκ0
      linarith
    set Bexp : ℝ := (m : ℝ) ^ 2 / 36 - 2 / 81 * ((m - A.card : ℕ) : ℝ) ^ 2
    have h3 : (Nat.card (Σ U : Subgroup (D₀ 3 {x : Fin m // x ∈ A}),
          (Fin (2 * ((m - A.card) / 3 ^ 2)) → (D₀ 3 {x : Fin m // x ∈ A}) ⧸ U)) : ℝ) ≤
        2 * ((m : ℝ) + 1) * (3 : ℝ) ^ Bexp := by
      have hB : ∀ r : Fin (Fintype.card {x : Fin m // x ∈ A} / 3 + 1),
          ((r.val * (Fintype.card {x : Fin m // x ∈ A} / 3 - r.val) +
            (Fintype.card {x : Fin m // x ∈ A} / 3 - r.val) * (2 * ((m - A.card) / 3 ^ 2)) : ℕ) : ℝ) ≤
            Bexp := by
        intro r
        have hrle : r.val ≤ Fintype.card {x : Fin m // x ∈ A} / 3 := Nat.lt_succ_iff.mp r.isLt
        have ht : 3 * (Fintype.card {x : Fin m // x ∈ A} / 3) ≤ A.card := by
          rw [hcardA]; exact Nat.mul_div_le A.card 3
        have hk : 9 * (2 * ((m - A.card) / 3 ^ 2)) ≤ 2 * (m - A.card) := by
          have := Nat.mul_div_le (m - A.card) 9
          omega
        have hsumM : A.card + (m - A.card) = m := Nat.add_sub_cancel' hAm
        have hstep := prop76_exp_bound A.card (m - A.card)
          (Fintype.card {x : Fin m // x ∈ A} / 3) (2 * ((m - A.card) / 3 ^ 2)) r.val hrle ht hk
        rwa [hsumM] at hstep
      have hD := D₀_card_subgroups_weighted_le (p := 3) (by decide) {x : Fin m // x ∈ A}
        (2 * ((m - A.card) / 3 ^ 2)) Bexp hB
      rw [hcardA] at hD
      have hdiv_le : ((A.card / 3 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.div_le_self A.card 3).trans hAm
      refine hD.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hprod : (Nat.card (Param76 3 C m A) : ℝ) =
        (Nat.card (Equiv.Perm {x : Fin m // x ∈ A}) : ℝ) *
        (Nat.card (MidSet 3 C m A) : ℝ) *
        (Nat.card (Σ U : Subgroup (D₀ 3 {x : Fin m // x ∈ A}),
          (Fin (2 * ((m - A.card) / 3 ^ 2)) → (D₀ 3 {x : Fin m // x ∈ A}) ⧸ U)) : ℝ) := by
      have hNat : Nat.card (Param76 3 C m A) =
          Nat.card (Equiv.Perm {x : Fin m // x ∈ A}) *
          Nat.card (MidSet 3 C m A) *
          Nat.card (Σ U : Subgroup (D₀ 3 {x : Fin m // x ∈ A}),
            (Fin (2 * ((m - A.card) / 3 ^ 2)) → (D₀ 3 {x : Fin m // x ∈ A}) ⧸ U)) := by
        simp only [Param76, Nat.card_prod, mul_assoc]
      rw [hNat]; push_cast; ring
    rw [hprod, h1]
    calc (Nat.factorial A.card : ℝ) *
          (Nat.card (MidSet 3 C m A) : ℝ) *
          (Nat.card (Σ U : Subgroup (D₀ 3 {x : Fin m // x ∈ A}),
            (Fin (2 * ((m - A.card) / 3 ^ 2)) → (D₀ 3 {x : Fin m // x ∈ A}) ⧸ U)) : ℝ)
        ≤ (Nat.factorial A.card : ℝ) *
          ((2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
            (3 : ℝ) ^ (2 / 81 * ((m - A.card : ℕ) : ℝ) ^ 2)) *
          (2 * ((m : ℝ) + 1) * (3 : ℝ) ^ Bexp) := by
            apply mul_le_mul _ h3 (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = (Nat.factorial A.card : ℝ) * (2 * ((m : ℝ) + 1)) *
          (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          ((3 : ℝ) ^ (2 / 81 * ((m - A.card : ℕ) : ℝ) ^ 2) * (3 : ℝ) ^ Bexp) := by ring
      _ = (Nat.factorial A.card : ℝ) * (2 * ((m : ℝ) + 1)) *
          (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 2
            dsimp only [Bexp]
            ring
  have huniv : (Finset.univ : Finset (Finset (Fin m))) =
      (Finset.range (m + 1)).biUnion (fun m₁ => Finset.univ.powersetCard m₁) := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le ((Finset.card_le_univ A).trans (by simp)), rfl⟩
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
      (fun m₁ => (Finset.univ : Finset (Fin m)).powersetCard m₁) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hi hj
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hi hj
    exact hij (hi.symm.trans hj)
  set B : ℝ := (2 * ((m : ℝ) + 1)) *
      (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
      (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36)
  have hsum_real : (Nat.card Target : ℝ) ≤
      (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * B := by
    calc (Nat.card Target : ℝ)
        ≤ ∑ A : Finset (Fin m), (Nat.card (Param76 3 C m A) : ℝ) := by exact_mod_cast hcard_le
      _ = ∑ m₁ ∈ Finset.range (m + 1),
            ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
              (Nat.card (Param76 3 C m A) : ℝ) := by
          conv_lhs => rw [huniv, Finset.sum_biUnion hdisj]
      _ ≤ ∑ m₁ ∈ Finset.range (m + 1),
            ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
              ((Nat.factorial A.card : ℝ) * B) :=
          Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun A _ => by
            simpa [B, mul_assoc] using hA_bound A
      _ ≤ ∑ m₁ ∈ Finset.range (m + 1), (Nat.factorial m : ℝ) * B := by
          apply Finset.sum_le_sum
          intro m₁ hm₁
          have hm₁_le : m₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
          have hterm : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
              (Nat.factorial A.card : ℝ) * B = (Nat.factorial m₁ : ℝ) * B := by
            intro A hA
            simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
            rw [hA]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hnat : Nat.choose m m₁ * Nat.factorial m₁ ≤ Nat.factorial m := by
            have h1 := Nat.choose_mul_factorial_mul_factorial hm₁_le
            have h2 : 1 ≤ Nat.factorial (m - m₁) := Nat.factorial_pos _
            nlinarith
          exact_mod_cast hnat
      _ = (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpoly_fac : (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * (2 * ((m : ℝ) + 1)) ≤
      (2 : ℝ) ^ (4 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
    have hnat1 : 2 * (m + 1) ^ 2 ≤ m ^ (3 * m) := by
      have h1 : m + 1 ≤ 2 * m := by omega
      have h2 : 2 * (m + 1) ^ 2 ≤ 8 * m ^ 2 := by nlinarith
      have h3 : 8 ≤ m ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ m ^ 3 := Nat.pow_le_pow_left hm2 3
      have h4 : 8 * m ^ 2 ≤ m ^ 5 := by
        calc 8 * m ^ 2 ≤ m ^ 3 * m ^ 2 := Nat.mul_le_mul_right _ h3
          _ = m ^ 5 := by ring
      have h5 : m ^ 5 ≤ m ^ (3 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      exact h2.trans (h4.trans h5)
    have hnat2 : 2 * (m + 1) ^ 2 * Nat.factorial m ≤ m ^ (4 * m) := by
      calc 2 * (m + 1) ^ 2 * Nat.factorial m
          ≤ m ^ (3 * m) * m ^ m := Nat.mul_le_mul hnat1 (Nat.factorial_le_pow m)
        _ = m ^ (3 * m + m) := (pow_add m (3 * m) m).symm
        _ = m ^ (4 * m) := by ring_nf
    have hR : (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * (2 * ((m : ℝ) + 1)) ≤
        (m : ℝ) ^ (4 * m) := by
      have hcast : ((2 * (m + 1) ^ 2 * Nat.factorial m : ℕ) : ℝ) ≤ (m : ℝ) ^ (4 * m) := by
        exact_mod_cast hnat2
      have heq : (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * (2 * ((m : ℝ) + 1)) =
          ((2 * (m + 1) ^ 2 * Nat.factorial m : ℕ) : ℝ) := by
        push_cast; ring
      linarith
    have hm_pow : (m : ℝ) ^ (4 * m) = (2 : ℝ) ^ (4 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
      rw [← Real.rpow_natCast (m : ℝ) (4 * m)]
      have hmlog : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hmPos).symm
      conv_lhs => arg 1; rw [hmlog]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    exact hR.trans (le_of_eq hm_pow)
  have h3_pow : (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) =
      (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / (4 * (3 : ℝ) ^ 2)) := by
    have h3log : (3 : ℝ) = (2 : ℝ) ^ Real.logb 2 (3 : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    conv_lhs => arg 1; rw [h3log]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; ring
  calc (Nat.card Target : ℝ)
      ≤ (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * B := hsum_real
    _ = ((((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * (2 * ((m : ℝ) + 1))) *
          (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          (3 : ℝ) ^ ((m : ℝ) ^ 2 / 36) := by dsimp [B]; ring
    _ ≤ (2 : ℝ) ^ (4 * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / (4 * (3 : ℝ) ^ 2)) := by
        rw [h3_pow]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right hpoly_fac (by positivity)
    _ = (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / (4 * (3 : ℝ) ^ 2) +
          (κ + 4) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring

private theorem bridge_isPGroup_pi {p t : ℕ} (hp : p.Prime) (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) (hG : ∀ i, IsPGroup p (G i)) :
    IsPGroup p (∀ i : Fin t, ↥(G i)) := by
  have : Fact p.Prime := ⟨hp⟩
  choose k hk using fun i => (IsPGroup.iff_card.mp (hG i))
  apply IsPGroup.of_card (n := ∑ i, k i)
  rw [Nat.card_pi, Finset.prod_congr rfl (fun i _ => hk i), Finset.prod_pow_eq_pow_sum]

/-- The product of the factors, acting on the disjoint union of their points. -/
private noncomputable def bridgeHom {t : ℕ} (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) :
    (∀ i : Fin t, ↥(G i)) →* Equiv.Perm (Fin (∑ i, n i)) :=
  { toFun := fun f => finSigmaFinEquiv.permCongr (Equiv.sigmaCongrRight fun i => (f i).1)
    map_one' := by ext x; simp [Equiv.permCongr_apply]
    map_mul' := fun f g => by
      apply Equiv.ext
      intro x
      simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
      rfl }

private theorem bridgeHom_apply {t : ℕ} (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) (f : ∀ i : Fin t, ↥(G i))
    (i : Fin t) (a : Fin (n i)) :
    bridgeHom n G f (finSigmaFinEquiv ⟨i, a⟩) = finSigmaFinEquiv ⟨i, (f i).1 a⟩ := by
  change finSigmaFinEquiv.permCongr (Equiv.sigmaCongrRight fun i => (f i).1) _ = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem bridgeHom_injective {t : ℕ} (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) :
    Function.Injective (bridgeHom n G) := by
  intro f g h
  funext i
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have h1 := congrArg (fun q : Equiv.Perm (Fin (∑ i, n i)) => q (finSigmaFinEquiv ⟨i, a⟩)) h
  simp only [bridgeHom_apply] at h1
  exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h1)).2

/-- A count of the p-subgroups with bounded orbits bounds the count of subgroups of a
product of p-groups of bounded degree. -/
private theorem subdirect_of_bounded_orbit {p : ℕ} (hp : p.Prime) (C : ℕ)
    (h : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ m : ℕ, 2 ≤ m →
      (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
          IsPGroup p P ∧ ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C} : ℝ) ≤
        (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) +
          τ * (m : ℝ) * Real.logb 2 (m : ℝ))) :
    ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ (t : ℕ) (n : Fin t → ℕ)
      (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))),
      (∀ i, p ≤ n i ∧ n i < C) →
      (∀ i, IsPGroup p (G i)) →
      (∀ i, MulAction.IsPretransitive (G i) (Fin (n i))) →
      let m := ∑ i : Fin t, n i
      (Nat.card {H : Subgroup (∀ i : Fin t, ↥(G i)) //
          ∀ i : Fin t, H.map (Pi.evalMonoidHom (fun j => ↥(G j)) i) = ⊤} : ℝ) ≤
        (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) +
          τ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  classical
  obtain ⟨τ, hτ, hcount⟩ := h
  refine ⟨τ, hτ, ?_⟩
  intro t n G hn hG _ m
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hm : m = 0 := by simp [m]
    have hsub : Subsingleton (Subgroup (∀ i : Fin 0, ↥(G i))) :=
      ⟨fun A B => by
        ext x
        rw [Subsingleton.elim x 1]
        exact ⟨fun _ => B.one_mem, fun _ => A.one_mem⟩⟩
    have hle : Nat.card {H : Subgroup (∀ i : Fin 0, ↥(G i)) //
        ∀ i : Fin 0, H.map (Pi.evalMonoidHom (fun j => ↥(G j)) i) = ⊤} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    rw [hm]
    simp [hle]
  · have hm : 2 ≤ m := by
      have h1 : n ⟨0, ht⟩ ≤ m :=
        Finset.single_le_sum (f := n) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
      exact (hp.two_le.trans (hn ⟨0, ht⟩).1).trans h1
    refine le_trans ?_ (hcount m hm)
    have hpi := bridge_isPGroup_pi hp n G hG
    have horb : ∀ (H : Subgroup (∀ i : Fin t, ↥(G i))) (x : Fin m),
        Nat.card (MulAction.orbit (H.map (bridgeHom n G)) x) < C := by
      intro H x
      obtain ⟨⟨i, a⟩, rfl⟩ := (finSigmaFinEquiv (n := n)).surjective x
      refine lt_of_le_of_lt ?_ (hn i).2
      have hsub : MulAction.orbit (H.map (bridgeHom n G)) (finSigmaFinEquiv ⟨i, a⟩) ⊆
          Set.range (fun b : Fin (n i) => (finSigmaFinEquiv ⟨i, b⟩ : Fin (∑ i, n i))) := by
        rintro _ ⟨⟨_, f, _, rfl⟩, rfl⟩
        exact ⟨(f i).1 a, (bridgeHom_apply n G f i a).symm⟩
      calc _ ≤ Nat.card (Set.range
              (fun b : Fin (n i) => (finSigmaFinEquiv ⟨i, b⟩ : Fin (∑ i, n i)))) :=
            Nat.card_mono (Set.toFinite _) hsub
        _ ≤ Nat.card (Fin (n i)) := Finite.card_range_le _
        _ = n i := Nat.card_fin _
    let e : {H : Subgroup (∀ i : Fin t, ↥(G i)) //
        ∀ i : Fin t, H.map (Pi.evalMonoidHom (fun j => ↥(G j)) i) = ⊤} →
        {P : Subgroup (Equiv.Perm (Fin m)) //
          IsPGroup p P ∧ ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C} :=
      fun H => ⟨H.1.map (bridgeHom n G), (hpi.to_subgroup H.1).map _, horb H.1⟩
    have he : Function.Injective e := by
      intro A B hAB
      exact Subtype.ext
        (Subgroup.map_injective (bridgeHom_injective n G) (congrArg Subtype.val hAB))
    exact_mod_cast Nat.card_le_card_of_injective e he

private theorem target : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2.H3 := by
  intro C
  refine subdirect_of_bounded_orbit Nat.prime_three C ?_
  have h := prop76_h3_bound C
  simpa only [Nat.cast_ofNat] using h

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H3

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2.H3 :=
  OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H3.target
