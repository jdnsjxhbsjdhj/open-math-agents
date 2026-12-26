import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Elementary self-contained proof of the n^2 / 16 upper bound for 3-subgroups of S_m:
  |Sub_3(S_m)| <= 2^(m^2 / 16 + 6 * m * log2 m)
Proves `OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1.H1`.
-/

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H1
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

private theorem card_subgroups_elem_abelian_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (t : ℕ) :
    (Nat.card (Subgroup (Multiplicative (Fin t → ZMod p))) : ℝ) ≤
      2 * (t + 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
  classical
  let W := Fin t → ZMod p
  -- Bijection between Subgroup (Multiplicative W) and Submodule (ZMod p) W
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
  have hcardSub : Nat.card (Subgroup (Multiplicative W)) ≤ Fintype.card (Submodule (ZMod p) W) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective toSubmod htoInj
  -- Partition Submodule (ZMod p) W by finrank r <= t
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
  have hcardRank : Fintype.card (Submodule (ZMod p) W) =
      ∑ r : Fin (t + 1),
        Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} := by
    rw [Fintype.card_congr equivRank, Fintype.card_sigma]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hperRank : ∀ r : Fin (t + 1),
      (Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} : ℝ) ≤
        2 * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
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
    -- Lower bound the product in ℝ using Weierstrass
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
          -- telescoping sum: a j * (p - 1) = p^(-j) - p^(-(j+1))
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
      -- Relate ∏ i < r, (p^r - p^i) to p^(r^2) * ∏ j < r, (1 - a j)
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
    have hpow_rpow : (p : ℝ) ^ (r.val * (t - r.val)) =
        (p : ℝ) ^ ((r.val * (t - r.val) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    have hquad : ((r.val * (t - r.val) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 / 4 := by
      have hrR : (r.val : ℝ) ≤ t := by exact_mod_cast hrle
      have hsub : ((t - r.val : ℕ) : ℝ) = (t : ℝ) - r.val := Nat.cast_sub hrle
      rw [Nat.cast_mul, hsub]
      nlinarith [sq_nonneg ((t : ℝ) - 2 * r.val)]
    have hp1 : (1 : ℝ) ≤ p := by linarith
    calc (Fintype.card RType : ℝ)
        ≤ 2 * (p : ℝ) ^ (r.val * (t - r.val)) := by linarith
      _ = 2 * (p : ℝ) ^ ((r.val * (t - r.val) : ℕ) : ℝ) := by rw [hpow_rpow]
      _ ≤ 2 * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le hp1 hquad
  calc (Nat.card (Subgroup (Multiplicative (Fin t → ZMod p))) : ℝ)
      ≤ (Fintype.card (Submodule (ZMod p) W) : ℝ) := by exact_mod_cast hcardSub
    _ = ∑ r : Fin (t + 1),
          (Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} : ℝ) := by
        exact_mod_cast hcardRank
    _ ≤ ∑ _ : Fin (t + 1), 2 * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) :=
        Finset.sum_le_sum (fun r _ => hperRank r)
    _ = 2 * (t + 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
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

private theorem D₀_card_subgroups_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (α : Type) [Fintype α] [DecidableEq α] :
    (Nat.card (Subgroup (D₀ p α)) : ℝ) ≤
      2 * ((Fintype.card α / p : ℕ) + 1 : ℝ) *
        (p : ℝ) ^ (((Fintype.card α / p : ℕ) : ℝ) ^ 2 / 4) := by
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
  rw [Nat.card_congr eSub]
  exact card_subgroups_elem_abelian_le hp3 (Fintype.card α / p)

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

/- --- Part P3-1: Per-rank submodule bound over ZMod 3 --- -/

private theorem card_submodules_of_finrank_le {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] [DecidableEq V] (r : ℕ) (hr : r ≤ Module.finrank (ZMod 3) V) :
    (Fintype.card {U : Submodule (ZMod 3) V // Module.finrank (ZMod 3) U = r} : ℝ) ≤
      2 * (3 : ℝ) ^ (r * (Module.finrank (ZMod 3) V - r)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let t := Module.finrank (ZMod 3) V
  let RType := {U : Submodule (ZMod 3) V // Module.finrank (ZMod 3) U = r}
  let Fiber (U : RType) := {b : Fin r → U.1 // LinearIndependent (ZMod 3) b}
  let inj : (Σ U : RType, Fiber U) → (Fin r → V) := fun ⟨_, b⟩ i => (b.1 i : V)
  have hinj : Function.Injective inj := by
    rintro ⟨⟨V₁, hV₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨V₂, hV₂⟩, ⟨b₂, hb₂⟩⟩ hfn
    dsimp [inj] at hfn
    have hspan : ∀ (U : Submodule (ZMod 3) V) (hU : Module.finrank (ZMod 3) U = r)
        (b : Fin r → U) (hb : LinearIndependent (ZMod 3) b),
        Submodule.span (ZMod 3) (Set.range fun i => (b i : V)) = U := by
      intro U hU b hb
      have htop : Submodule.span (ZMod 3) (Set.range b) = ⊤ :=
        LinearIndependent.span_eq_top_of_card_eq_finrank' hb (by rw [Fintype.card_fin, hU])
      have hmap : Submodule.span (ZMod 3) (Set.range fun i => (b i : V)) =
          (⊤ : Submodule (ZMod 3) U).map U.subtype := by
        rw [← htop, Submodule.map_span]
        congr 1; ext w; simp
      simpa using hmap
    have hVeq : V₁ = V₂ := by
      rw [← hspan V₁ hV₁ b₁ hb₁, ← hspan V₂ hV₂ b₂ hb₂, hfn]
    subst hVeq
    have hbeq : b₁ = b₂ := by
      funext i; exact Subtype.ext (congrFun hfn i)
    subst hbeq
    rfl
  have hcardV : Fintype.card V = 3 ^ t := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := V), ZMod.card]
  have hleNat : Fintype.card RType * (∏ i ∈ Finset.range r, (3 ^ r - 3 ^ i)) ≤ 3 ^ (t * r) := by
    have hfib : ∀ U : RType, ∏ i ∈ Finset.range r, (3 ^ r - 3 ^ i) ≤ Fintype.card (Fiber U) :=
      fun U => by rw [← Nat.card_eq_fintype_card]; exact card_linearIndependent_ge U.2 le_rfl
    calc Fintype.card RType * (∏ i ∈ Finset.range r, (3 ^ r - 3 ^ i))
        = ∑ _ : RType, (∏ i ∈ Finset.range r, (3 ^ r - 3 ^ i)) := by simp [Finset.sum_const]
      _ ≤ ∑ U : RType, Fintype.card (Fiber U) := Finset.sum_le_sum (fun U _ => hfib U)
      _ = Fintype.card (Σ U : RType, Fiber U) := (Fintype.card_sigma).symm
      _ ≤ Fintype.card (Fin r → V) := Fintype.card_le_of_injective inj hinj
      _ = 3 ^ (t * r) := by rw [Fintype.card_fun, Fintype.card_fin, hcardV, ← pow_mul]
  let prodN := ∏ i ∈ Finset.range r, (3 ^ r - 3 ^ i)
  have hprodReal : (1 / 2 : ℝ) * (3 : ℝ) ^ (r * r) ≤ (prodN : ℝ) := by
    let a : ℕ → ℝ := fun j => (3 : ℝ)⁻¹ ^ (j + 1)
    have ha0 : ∀ j ∈ Finset.range r, 0 ≤ a j := fun _ _ => by positivity
    have ha1 : ∀ j ∈ Finset.range r, a j ≤ 1 := fun j _ =>
      pow_le_one₀ (by positivity) (by norm_num)
    have hwei := weierstrass_prod_ge (Finset.range r) a ha0 ha1
    have hgeo : ∑ j ∈ Finset.range r, a j ≤ (1 / 2 : ℝ) := by
      have htel : ∀ j, a j * (2 : ℝ) = (3 : ℝ)⁻¹ ^ j - (3 : ℝ)⁻¹ ^ (j + 1) := by
        intro j; simp only [a, pow_succ]; ring
      have hsum_eq : (∑ j ∈ Finset.range r, a j) * 2 = 1 - (3 : ℝ)⁻¹ ^ r := by
        rw [Finset.sum_mul]
        simp_rw [htel, Finset.sum_range_sub' (fun j => (3 : ℝ)⁻¹ ^ j) r, pow_zero]
      have hnn : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ r := by positivity
      linarith
    have hprod1m : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range r, (1 - a j) := by linarith
    have hcast : ∀ i ∈ Finset.range r,
        ((3 ^ r - 3 ^ i : ℕ) : ℝ) = (3 : ℝ) ^ r * (1 - (3 : ℝ)⁻¹ ^ (r - i)) := by
      intro i hi
      have hir : i ≤ r := (Finset.mem_range.mp hi).le
      have hleN : 3 ^ i ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hir
      rw [Nat.cast_sub hleN]
      push_cast
      have hpow_eq : (3 : ℝ) ^ i = (3 : ℝ) ^ r * (3 : ℝ)⁻¹ ^ (r - i) := by
        rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
          Nat.add_sub_cancel' hir]
      rw [hpow_eq]; ring
    have hrew : (prodN : ℝ) = (3 : ℝ) ^ (r * r) *
        ∏ i ∈ Finset.range r, (1 - (3 : ℝ)⁻¹ ^ (r - i)) := by
      simp only [prodN, Nat.cast_prod]
      rw [Finset.prod_congr rfl hcast, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul]
    have href : ∏ i ∈ Finset.range r, (1 - (3 : ℝ)⁻¹ ^ (r - i)) =
        ∏ j ∈ Finset.range r, (1 - a j) := by
      rw [← Finset.prod_range_reflect (fun j => 1 - (3 : ℝ)⁻¹ ^ (j + 1)) r]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hil : i < r := Finset.mem_range.mp hi
      have hsub : r - 1 - i + 1 = r - i := by omega
      simp only [hsub]
    rw [hrew, href]
    calc (1 / 2 : ℝ) * (3 : ℝ) ^ (r * r) = (3 : ℝ) ^ (r * r) * (1 / 2 : ℝ) := by ring
      _ ≤ (3 : ℝ) ^ (r * r) * ∏ j ∈ Finset.range r, (1 - a j) :=
        mul_le_mul_of_nonneg_left hprod1m (by positivity)
  have hleReal : (Fintype.card RType : ℝ) * (prodN : ℝ) ≤ (3 : ℝ) ^ (t * r) := by
    exact_mod_cast hleNat
  have hdiv : (Fintype.card RType : ℝ) * ((1 / 2 : ℝ) * (3 : ℝ) ^ (r * r)) ≤ (3 : ℝ) ^ (t * r) :=
    (mul_le_mul_of_nonneg_left hprodReal (Nat.cast_nonneg _)).trans hleReal
  have hexp_diff : t * r = r * r + r * (t - r) := by
    have : r + (t - r) = t := Nat.add_sub_cancel' hr
    nlinarith
  rw [hexp_diff, pow_add] at hdiv
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (r * r) := by positivity
  have hstep : (Fintype.card RType : ℝ) * (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (r * (t - r)) := by
    nlinarith [mul_le_mul_of_nonneg_right hdiv (inv_pos.mpr h3pos).le, inv_mul_cancel₀ h3pos.ne']
  linarith

private lemma prod_three_pow_sub_ge (r : ℕ) :
    (1 / 2 : ℝ) * (3 : ℝ) ^ (r * r) ≤ ((∏ i ∈ Finset.range r, (3 ^ r - 3 ^ i) : ℕ) : ℝ) := by
  let a : ℕ → ℝ := fun j => (3 : ℝ)⁻¹ ^ (j + 1)
  have ha0 : ∀ j ∈ Finset.range r, 0 ≤ a j := fun _ _ => by positivity
  have ha1 : ∀ j ∈ Finset.range r, a j ≤ 1 := fun j _ =>
    pow_le_one₀ (by positivity) (by norm_num)
  have hwei := weierstrass_prod_ge (Finset.range r) a ha0 ha1
  have hgeo : ∑ j ∈ Finset.range r, a j ≤ (1 / 2 : ℝ) := by
    have htel : ∀ j, a j * (2 : ℝ) = (3 : ℝ)⁻¹ ^ j - (3 : ℝ)⁻¹ ^ (j + 1) := by
      intro j; simp only [a, pow_succ]; ring
    have hsum_eq : (∑ j ∈ Finset.range r, a j) * 2 = 1 - (3 : ℝ)⁻¹ ^ r := by
      rw [Finset.sum_mul]
      simp_rw [htel, Finset.sum_range_sub' (fun j => (3 : ℝ)⁻¹ ^ j) r, pow_zero]
    have hnn : (0 : ℝ) ≤ (3 : ℝ)⁻¹ ^ r := by positivity
    linarith
  have hprod1m : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range r, (1 - a j) := by linarith
  have hcast : ∀ i ∈ Finset.range r,
      ((3 ^ r - 3 ^ i : ℕ) : ℝ) = (3 : ℝ) ^ r * (1 - (3 : ℝ)⁻¹ ^ (r - i)) := by
    intro i hi
    have hir : i ≤ r := (Finset.mem_range.mp hi).le
    have hleN : 3 ^ i ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hir
    rw [Nat.cast_sub hleN]
    push_cast
    have hpow_eq : (3 : ℝ) ^ i = (3 : ℝ) ^ r * (3 : ℝ)⁻¹ ^ (r - i) := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
        Nat.add_sub_cancel' hir]
    rw [hpow_eq]; ring
  have hrew : ((∏ i ∈ Finset.range r, (3 ^ r - 3 ^ i) : ℕ) : ℝ) = (3 : ℝ) ^ (r * r) *
      ∏ i ∈ Finset.range r, (1 - (3 : ℝ)⁻¹ ^ (r - i)) := by
    rw [Nat.cast_prod, Finset.prod_congr rfl hcast, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← pow_mul]
  have href : ∏ i ∈ Finset.range r, (1 - (3 : ℝ)⁻¹ ^ (r - i)) =
      ∏ j ∈ Finset.range r, (1 - a j) := by
    rw [← Finset.prod_range_reflect (fun j => 1 - (3 : ℝ)⁻¹ ^ (j + 1)) r]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hil : i < r := Finset.mem_range.mp hi
    have hsub : r - 1 - i + 1 = r - i := by omega
    simp only [hsub]
  rw [hrew, href]
  calc (1 / 2 : ℝ) * (3 : ℝ) ^ (r * r) = (3 : ℝ) ^ (r * r) * (1 / 2 : ℝ) := by ring
    _ ≤ (3 : ℝ) ^ (r * r) * ∏ j ∈ Finset.range r, (1 - a j) :=
      mul_le_mul_of_nonneg_left hprod1m (by positivity)

/- --- Part P3-2: Inductive Sylow 3-subgroup W(m) --- -/

private structure WreathEl (α : Type) (G : Subgroup (Equiv.Perm α)) where
  vec : α → ZMod 3
  perm : G

private lemma wreathEl_ext {α : Type} {G : Subgroup (Equiv.Perm α)}
    {a b : WreathEl α G} (hv : a.vec = b.vec) (hp : a.perm = b.perm) : a = b := by
  cases a; cases b; cases hv; cases hp; rfl

private instance (α : Type) (G : Subgroup (Equiv.Perm α)) : Group (WreathEl α G) where
  one := ⟨0, 1⟩
  mul a b := ⟨fun j => a.vec j + b.vec (a.perm.1⁻¹ j), a.perm * b.perm⟩
  inv a := ⟨fun j => -(a.vec (a.perm.1 j)), a.perm⁻¹⟩
  mul_assoc a b c := by
    apply wreathEl_ext
    · funext j
      change (a.vec j + b.vec (a.perm.1⁻¹ j)) + c.vec ((a.perm * b.perm).1⁻¹ j) =
        a.vec j + (b.vec (a.perm.1⁻¹ j) + c.vec (b.perm.1⁻¹ (a.perm.1⁻¹ j)))
      rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply, add_assoc]
    · exact mul_assoc a.perm b.perm c.perm
  one_mul a := by
    apply wreathEl_ext
    · funext j; change (0 : α → ZMod 3) j + a.vec ((1 : G).1⁻¹ j) = a.vec j; simp
    · exact one_mul a.perm
  mul_one a := by
    apply wreathEl_ext
    · funext j; change a.vec j + (0 : α → ZMod 3) (a.perm.1⁻¹ j) = a.vec j; simp
    · exact mul_one a.perm
  inv_mul_cancel a := by
    apply wreathEl_ext
    · funext j; change -(a.vec (a.perm.1 j)) + a.vec ((a.perm⁻¹).1⁻¹ j) = (0 : α → ZMod 3) j; simp
    · exact inv_mul_cancel a.perm

private noncomputable instance (α : Type) [Fintype α] (G : Subgroup (Equiv.Perm α)) :
    Fintype (WreathEl α G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  exact Fintype.ofEquiv ((α → ZMod 3) × G)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun a => (a.vec, a.perm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def wreathPi {α : Type} (G : Subgroup (Equiv.Perm α)) : WreathEl α G →* G where
  toFun a := a.perm
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma card_wreathEl (α : Type) [Fintype α] (G : Subgroup (Equiv.Perm α)) :
    Nat.card (WreathEl α G) = 3 ^ Fintype.card α * Nat.card G := by
  classical
  let e : WreathEl α G ≃ (α → ZMod 3) × G :=
    { toFun := fun a => (a.vec, a.perm)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

private def wreathFun (m : ℕ) (v : Fin (m / 3) → ZMod 3) (τ : Equiv.Perm (Fin (m / 3)))
    (x : Fin m) : Fin m :=
  if hx : x.val < 3 * (m / 3) then
    let i : Fin (m / 3) := ⟨x.val / 3, by omega⟩
    let i' : Fin (m / 3) := τ i
    let r' : ZMod 3 := ((x.val % 3 : ℕ) : ZMod 3) + v i'
    ⟨3 * i'.val + r'.val, by have hi := i'.isLt; have hr := r'.val_lt; omega⟩
  else x

private lemma wreathFun_comp (m : ℕ) (v₁ v₂ : Fin (m / 3) → ZMod 3)
    (τ₁ τ₂ : Equiv.Perm (Fin (m / 3))) (x : Fin m) :
    wreathFun m v₁ τ₁ (wreathFun m v₂ τ₂ x) =
      wreathFun m (fun j => v₁ j + v₂ (τ₁⁻¹ j)) (τ₁ * τ₂) x := by
  unfold wreathFun
  by_cases hx : x.val < 3 * (m / 3)
  · rw [dif_pos hx, dif_pos hx]
    dsimp only
    set i : Fin (m / 3) := ⟨x.val / 3, by omega⟩
    set i₁ : Fin (m / 3) := τ₂ i
    set r₁ : ZMod 3 := ((x.val % 3 : ℕ) : ZMod 3) + v₂ i₁
    have hlt₁ : 3 * i₁.val + r₁.val < 3 * (m / 3) := by
      have := i₁.isLt; have := r₁.val_lt; omega
    rw [dif_pos hlt₁]
    apply Fin.ext
    dsimp only
    have hdiv : (⟨(3 * i₁.val + r₁.val) / 3, by have := i₁.isLt; have := r₁.val_lt; omega⟩ :
        Fin (m / 3)) = i₁ := Fin.ext (by dsimp only; have := r₁.val_lt; omega)
    have hmod : (3 * i₁.val + r₁.val) % 3 = r₁.val := by have := r₁.val_lt; omega
    have hinv : τ₁⁻¹ ((τ₁ * τ₂) i) = i₁ := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [hdiv, hmod, ZMod.natCast_zmod_val, hinv, Equiv.Perm.mul_apply]
    congr 2
    dsimp only [r₁]
    ring
  · rw [dif_neg hx, dif_neg hx, dif_neg hx]

private lemma wreathFun_id (m : ℕ) (x : Fin m) : wreathFun m 0 1 x = x := by
  unfold wreathFun
  by_cases hx : x.val < 3 * (m / 3)
  · rw [dif_pos hx]
    apply Fin.ext
    dsimp only
    simp only [Equiv.Perm.one_apply, Pi.zero_apply, add_zero]
    have hmod : (((x.val % 3 : ℕ) : ZMod 3)).val = x.val % 3 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_refl 3)]
    rw [hmod]
    exact Nat.div_add_mod x.val 3
  · rw [dif_neg hx]

private def wreathHom (m : ℕ) (G : Subgroup (Equiv.Perm (Fin (m / 3)))) :
    WreathEl (Fin (m / 3)) G →* Equiv.Perm (Fin m) where
  toFun a :=
    { toFun := wreathFun m a.vec a.perm.1
      invFun := wreathFun m (fun j => -(a.vec (a.perm.1 j))) a.perm.1⁻¹
      left_inv := fun x => by
        rw [wreathFun_comp]
        have hv : (fun j => -(a.vec (a.perm.1 j)) + a.vec ((a.perm.1⁻¹)⁻¹ j)) = 0 := by
          ext j; simp
        rw [hv, inv_mul_cancel, wreathFun_id]
      right_inv := fun x => by
        rw [wreathFun_comp]
        have hv : (fun j => a.vec j + -(a.vec (a.perm.1 (a.perm.1⁻¹ j)))) = 0 := by
          ext j; simp
        rw [hv, mul_inv_cancel, wreathFun_id] }
  map_one' := by ext x; exact congrArg Fin.val (wreathFun_id m x)
  map_mul' a b := by
    ext x
    exact congrArg Fin.val (wreathFun_comp m a.vec b.vec a.perm.1 b.perm.1 x).symm

private lemma wreathHom_injective (m : ℕ) (G : Subgroup (Equiv.Perm (Fin (m / 3)))) :
    Function.Injective (wreathHom m G) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have hpoint : ∀ i : Fin (m / 3),
      wreathFun m a.vec a.perm.1 ⟨3 * i.val, by have := i.isLt; omega⟩ =
      ⟨3 * i.val, by have := i.isLt; omega⟩ := by
    intro i
    have := congrArg (fun σ : Equiv.Perm (Fin m) => σ ⟨3 * i.val, by have := i.isLt; omega⟩) ha
    simpa [wreathHom] using this
  have hperm : a.perm = 1 := by
    apply Subtype.ext
    ext i
    have hi := congrArg Fin.val (hpoint i)
    unfold wreathFun at hi
    have hlt : 3 * i.val < 3 * (m / 3) := by have := i.isLt; omega
    rw [dif_pos hlt] at hi
    dsimp only at hi
    have hdiv : (⟨(3 * i.val) / 3, by have := i.isLt; omega⟩ : Fin (m / 3)) = i :=
      Fin.ext (Nat.mul_div_right i.val (by decide))
    rw [hdiv] at hi
    have hr := ((((3 * i.val % 3 : ℕ) : ZMod 3) + a.vec (a.perm.1 i))).val_lt
    change (a.perm.1 i).val = i.val
    omega
  have hvec : a.vec = 0 := by
    ext i
    have hi := congrArg Fin.val (hpoint i)
    unfold wreathFun at hi
    have hlt : 3 * i.val < 3 * (m / 3) := by have := i.isLt; omega
    rw [dif_pos hlt] at hi
    dsimp only at hi
    have hdiv : (⟨(3 * i.val) / 3, by have := i.isLt; omega⟩ : Fin (m / 3)) = i :=
      Fin.ext (Nat.mul_div_right i.val (by decide))
    rw [hdiv, hperm] at hi
    have hmod : (3 * i.val) % 3 = 0 := Nat.mul_mod_right 3 i.val
    simp only [hmod, Nat.cast_zero, zero_add, Subgroup.coe_one, Equiv.Perm.one_apply] at hi
    have hv0 : (a.vec i).val = 0 := by omega
    exact (ZMod.val_eq_zero (a.vec i)).mp hv0
  exact wreathEl_ext hvec hperm

private def W : (m : ℕ) → Subgroup (Equiv.Perm (Fin m))
  | m =>
    if h : 3 ≤ m then
      have : m / 3 < m := Nat.div_lt_self (by omega) (by decide)
      (wreathHom m (W (m / 3))).range
    else ⊥

private lemma padicValNat_three_factorial_step (m : ℕ) (hm : 3 ≤ m) :
    padicValNat 3 (Nat.factorial m) = m / 3 + padicValNat 3 (Nat.factorial (m / 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 := sub_one_mul_padicValNat_factorial (p := 3) m
  have h2 := sub_one_mul_padicValNat_factorial (p := 3) (m / 3)
  have hdig : Nat.digits 3 m = m % 3 :: Nat.digits 3 (m / 3) :=
    Nat.digits_def' (by decide) (by omega)
  rw [hdig, List.sum_cons] at h1
  have hle2 : (Nat.digits 3 (m / 3)).sum ≤ m / 3 := Nat.digit_sum_le 3 (m / 3)
  omega

private lemma card_W (m : ℕ) : Nat.card (W m) = 3 ^ padicValNat 3 (Nat.factorial m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    unfold W
    by_cases hm : 3 ≤ m
    · rw [dif_pos hm]
      have hlt : m / 3 < m := Nat.div_lt_self (by omega) (by decide)
      have hinj := wreathHom_injective m (W (m / 3))
      have hcard : Nat.card (wreathHom m (W (m / 3))).range =
          Nat.card (WreathEl (Fin (m / 3)) (W (m / 3))) :=
        Nat.card_congr (Equiv.ofBijective (wreathHom m (W (m / 3))).rangeRestrict
          ⟨fun a b h => hinj (congrArg Subtype.val h),
           (wreathHom m (W (m / 3))).rangeRestrict_surjective⟩).symm
      rw [hcard, card_wreathEl, Fintype.card_fin, ih (m / 3) hlt, ← pow_add,
        padicValNat_three_factorial_step m hm]
    · rw [dif_neg hm]
      have hnot : ¬ (3 ∣ Nat.factorial m) := by interval_cases m <;> decide
      rw [padicValNat.eq_zero_of_not_dvd hnot, pow_zero]
      exact Subgroup.card_bot

private lemma W_isPGroup (m : ℕ) : IsPGroup 3 (W m) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact IsPGroup.of_card (card_W m)

private lemma W_sylow (m : ℕ) :
    ∃ P : Sylow 3 (Equiv.Perm (Fin m)), (P : Subgroup (Equiv.Perm (Fin m))) = W m := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcard : Nat.card (W m) = 3 ^ (Nat.card (Equiv.Perm (Fin m))).factorization 3 := by
    rw [card_W, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      Nat.factorization_def _ (by decide)]
  exact ⟨Sylow.ofCard (W m) hcard, rfl⟩

private lemma card_subgroups_W_eq_wreath (m : ℕ) (hm : 3 ≤ m) :
    Nat.card (Subgroup (W m)) = Nat.card (Subgroup (WreathEl (Fin (m / 3)) (W (m / 3)))) := by
  have hW : W m = (wreathHom m (W (m / 3))).range := by
    conv_lhs => unfold W
    rw [dif_pos hm]
  let e : WreathEl (Fin (m / 3)) (W (m / 3)) ≃* W m :=
    (MulEquiv.ofBijective (wreathHom m (W (m / 3))).rangeRestrict
      ⟨fun a b h => wreathHom_injective m (W (m / 3)) (congrArg Subtype.val h),
       (wreathHom m (W (m / 3))).rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hW.symm)
  let eSub : Subgroup (W m) ≃ Subgroup (WreathEl (Fin (m / 3)) (W (m / 3))) :=
    { toFun := Subgroup.map e.symm.toMonoidHom
      invFun := Subgroup.map e.toMonoidHom
      left_inv := fun H => by
        rw [Subgroup.map_map]
        have hcomp : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ := by ext x; simp
        rw [hcomp, Subgroup.map_id]
      right_inv := fun H => by
        rw [Subgroup.map_map]
        have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id _ := by ext x; simp
        rw [hcomp, Subgroup.map_id] }
  exact Nat.card_congr eSub

/- --- Part P3-3: Universal coset-fiber bound, Nakayama, and K-submodule counting --- -/

private lemma card_subgroups_fiber_le {E Q : Type*} [Group E] [Finite E] [Group Q]
    (π : E →* Q) (U : Subgroup E) (K : Subgroup Q) (d : ℕ) (g : Fin d → K)
    (hgen : Subgroup.closure (Set.range (fun i => (g i : Q))) = K) :
    Nat.card {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K} ≤
      (Nat.card (π.ker ⧸ U.subgroupOf π.ker)) ^ d := by
  classical
  by_cases hne : Nonempty {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K}
  · obtain ⟨H₀, _, hH₀K⟩ := hne
    have hs_ex : ∀ i : Fin d, ∃ e : E, π e = (g i : Q) := by
      intro i
      obtain ⟨e, _, he⟩ := (hH₀K.symm ▸ (g i).2 : (g i : Q) ∈ H₀.map π)
      exact ⟨e, he⟩
    choose s hs using hs_ex
    let liftH (H : {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K}) (i : Fin d) : E :=
      ((H.2.2.symm ▸ (g i).2 : (g i : Q) ∈ H.1.map π)).choose
    have hlift_mem (H : {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K}) (i : Fin d) :
        liftH H i ∈ H.1 :=
      ((H.2.2.symm ▸ (g i).2 : (g i : Q) ∈ H.1.map π)).choose_spec.1
    have hlift_map (H : {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K}) (i : Fin d) :
        π (liftH H i) = (g i : Q) :=
      ((H.2.2.symm ▸ (g i).2 : (g i : Q) ∈ H.1.map π)).choose_spec.2
    have hker (H : {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K}) (i : Fin d) :
        (s i)⁻¹ * liftH H i ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs i, hlift_map H i, inv_mul_cancel]
    let enc : {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K} →
        (Fin d → (π.ker ⧸ U.subgroupOf π.ker)) :=
      fun H i => QuotientGroup.mk ⟨(s i)⁻¹ * liftH H i, hker H i⟩
    have henc_inj : Function.Injective enc := by
      intro H₁ H₂ heq
      have hstep : ∀ (A B : {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K}),
          enc A = enc B → A.1 ≤ B.1 := by
        intro A B hAB
        have hlifts_in_B : ∀ i : Fin d, liftH A i ∈ B.1 := by
          intro i
          have hrel := QuotientGroup.eq.mp (congrFun hAB i)
          have hmemU : (liftH A i)⁻¹ * liftH B i ∈ U := by
            have h1 : (⟨(s i)⁻¹ * liftH A i, hker A i⟩ : π.ker)⁻¹ *
                ⟨(s i)⁻¹ * liftH B i, hker B i⟩ ∈ U.subgroupOf π.ker := hrel
            change (((s i)⁻¹ * liftH A i)⁻¹ * ((s i)⁻¹ * liftH B i)) ∈ U at h1
            have hsimp : ((s i)⁻¹ * liftH A i)⁻¹ * ((s i)⁻¹ * liftH B i) =
                (liftH A i)⁻¹ * liftH B i := by group
            rwa [hsimp] at h1
          have hmemB : (liftH A i)⁻¹ * liftH B i ∈ B.1 := (B.2.1 ▸ hmemU).1
          have hmul := B.1.mul_mem (hlift_mem B i) (B.1.inv_mem hmemB)
          have hsimp : liftH B i * ((liftH A i)⁻¹ * liftH B i)⁻¹ = liftH A i := by group
          rwa [hsimp] at hmul
        let L := Subgroup.closure (Set.range (liftH A))
        have hLA : L ≤ A.1 := (Subgroup.closure_le A.1).mpr (by rintro _ ⟨i, rfl⟩; exact hlift_mem A i)
        have hLB : L ≤ B.1 := (Subgroup.closure_le B.1).mpr (by rintro _ ⟨i, rfl⟩; exact hlifts_in_B i)
        have hLmap : L.map π = K := by
          rw [← hgen, MonoidHom.map_closure]
          congr 1; ext q
          simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
          constructor <;> (rintro ⟨i, rfl⟩; exact ⟨i, by rw [hlift_map A i]⟩)
        intro x hxA
        have hπx : π x ∈ L.map π := by rw [hLmap, ← A.2.2]; exact ⟨x, hxA, rfl⟩
        obtain ⟨y, hyL, hyπ⟩ := hπx
        have hdiff_ker : y⁻¹ * x ∈ π.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hyπ, inv_mul_cancel]
        have hdiff_A : y⁻¹ * x ∈ A.1 := A.1.mul_mem (A.1.inv_mem (hLA hyL)) hxA
        have hdiff_U : y⁻¹ * x ∈ U := A.2.1 ▸ ⟨hdiff_A, hdiff_ker⟩
        have hdiff_B : y⁻¹ * x ∈ B.1 := (B.2.1 ▸ hdiff_U).1
        simpa [mul_assoc] using B.1.mul_mem (hLB hyL) hdiff_B
      exact Subtype.ext (le_antisymm (hstep H₁ H₂ heq) (hstep H₂ H₁ heq.symm))
    have hfin : Finite (π.ker ⧸ U.subgroupOf π.ker) :=
      Finite.of_surjective _ QuotientGroup.mk_surjective
    let _ : Fintype (π.ker ⧸ U.subgroupOf π.ker) := Fintype.ofFinite _
    calc Nat.card {H : Subgroup E // H ⊓ π.ker = U ∧ H.map π = K}
        ≤ Nat.card (Fin d → (π.ker ⧸ U.subgroupOf π.ker)) :=
          Nat.card_le_card_of_injective enc henc_inj
      _ = (Nat.card (π.ker ⧸ U.subgroupOf π.ker)) ^ d := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
            ← Nat.card_eq_fintype_card]
  · rw [not_nonempty_iff] at hne
    simp

private lemma nakayama_pgroup {K : Type*} [Group K] [Finite K] (hK : IsPGroup 3 K)
    {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    [DistribMulAction K V] [SMulCommClass K (ZMod 3) V]
    (U W : Submodule (ZMod 3) V)
    (hWU : W ≤ U)
    (hUinv : ∀ (k : K) (u : V), u ∈ U → k • u ∈ U)
    (hWinv : ∀ (k : K) (w : V), w ∈ W → k • w ∈ W)
    (hspan : ∀ u ∈ U, ∃ w ∈ W, u - w ∈
      Submodule.span (ZMod 3) {x : V | ∃ (k : K) (v : V), v ∈ U ∧ x = k • v - v}) :
    W = U := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_contra hne
  have hlt : W < U := lt_of_le_of_ne hWU hne
  let M := U ⧸ W.comap U.subtype
  have hMnt : Nontrivial M := by
    obtain ⟨u, huU, huW⟩ := SetLike.exists_of_lt hlt
    refine ⟨Submodule.Quotient.mk ⟨u, huU⟩, 0, ?_⟩
    intro h0
    exact huW ((Submodule.Quotient.mk_eq_zero (W.comap U.subtype)).mp h0)
  let actU : K → U →ₗ[ZMod 3] U := fun k =>
    { toFun := fun u => ⟨k • u.1, hUinv k u.1 u.2⟩
      map_add' := fun x y => Subtype.ext (smul_add k x.1 y.1)
      map_smul' := fun c x => Subtype.ext (smul_comm k c x.1) }
  let actM : K → M →ₗ[ZMod 3] M := fun k =>
    Submodule.mapQ (W.comap U.subtype) (W.comap U.subtype) (actU k) (fun x hx => hWinv k x.1 hx)
  let _ : MulAction K (Module.Dual (ZMod 3) M) :=
    { smul := fun k φ => φ.comp (actM k⁻¹)
      one_smul := fun φ => by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with
        | H u =>
          change φ (Submodule.Quotient.mk ⟨(1 : K)⁻¹ • u.1, _⟩) = φ (Submodule.Quotient.mk u)
          simp
      mul_smul := fun k₁ k₂ φ => by
        apply LinearMap.ext; intro x
        induction x using Submodule.Quotient.induction_on with
        | H u =>
          change φ (Submodule.Quotient.mk ⟨(k₁ * k₂)⁻¹ • u.1, _⟩) =
            φ (Submodule.Quotient.mk ⟨k₂⁻¹ • (k₁⁻¹ • u.1), _⟩)
          simp [mul_inv_rev, mul_smul] }
  have hMfin : Finite M := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  let _ : Fintype M := Fintype.ofFinite M
  have hDualfin : Finite (Module.Dual (ZMod 3) M) :=
    Finite.of_injective (fun φ : Module.Dual (ZMod 3) M => (φ : M → ZMod 3))
      (fun _ _ h => LinearMap.ext (congrFun h))
  let _ : Fintype (Module.Dual (ZMod 3) M) := Fintype.ofFinite _
  have hdim_pos : 0 < Module.finrank (ZMod 3) M := Module.finrank_pos
  have hcard_dual : Nat.card (Module.Dual (ZMod 3) M) = 3 ^ Module.finrank (ZMod 3) M := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
      Subspace.dual_finrank_eq]
  have hdvd : 3 ∣ Nat.card (Module.Dual (ZMod 3) M) := by
    rw [hcard_dual]
    exact dvd_pow_self 3 hdim_pos.ne'
  have h0fix : (0 : Module.Dual (ZMod 3) M) ∈ MulAction.fixedPoints K (Module.Dual (ZMod 3) M) := by
    intro k; apply LinearMap.ext; intro x; rfl
  obtain ⟨φ, hφfix, hφne0⟩ :=
    hK.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Module.Dual (ZMod 3) M) hdvd h0fix
  have hφ_ne : φ ≠ 0 := hφne0.symm
  have hφ_inv : ∀ (k : K) (u : U), φ (Submodule.Quotient.mk ⟨k • u.1, hUinv k u.1 u.2⟩) =
      φ (Submodule.Quotient.mk u) := by
    intro k u
    have hfix := congrArg (fun f : Module.Dual (ZMod 3) M => f (Submodule.Quotient.mk u)) (hφfix k⁻¹)
    change φ (Submodule.Quotient.mk ⟨(k⁻¹)⁻¹ • u.1, _⟩) = φ (Submodule.Quotient.mk u) at hfix
    simpa [inv_inv] using hfix
  have hφ_zero : φ = 0 := by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with
    | H u =>
      obtain ⟨w, hwW, hdiff⟩ := hspan u.1 u.2
      have hmk_eq : Submodule.Quotient.mk (p := W.comap U.subtype) u =
          Submodule.Quotient.mk (p := W.comap U.subtype) (⟨u.1 - w, U.sub_mem u.2 (hWU hwW)⟩ : U) := by
        rw [Submodule.Quotient.eq]
        change u.1 - (u.1 - w) ∈ W
        simpa using hwW
      rw [hmk_eq]
      have hcomm_sub : Submodule.span (ZMod 3)
          {x : V | ∃ (k : K) (v : V), v ∈ U ∧ x = k • v - v} ≤ U := by
        rw [Submodule.span_le]
        rintro x ⟨k, v, hvU, rfl⟩
        exact U.sub_mem (hUinv k v hvU) hvU
      have hkill : ∀ y (hy : y ∈ Submodule.span (ZMod 3)
          {x : V | ∃ (k : K) (v : V), v ∈ U ∧ x = k • v - v}),
          φ (Submodule.Quotient.mk ⟨y, hcomm_sub hy⟩) = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨k, v, hvU, rfl⟩
          have hsub : (⟨k • v - v, hcomm_sub (Submodule.subset_span ⟨k, v, hvU, rfl⟩)⟩ : U) =
              ⟨k • v, hUinv k v hvU⟩ - ⟨v, hvU⟩ := rfl
          rw [hsub, Submodule.Quotient.mk_sub, map_sub, hφ_inv k ⟨v, hvU⟩, sub_self]
        | zero => change φ (Submodule.Quotient.mk 0) = 0; simp
        | add a b ha hb iha ihb =>
          have hadd : (⟨a + b, hcomm_sub (Submodule.add_mem _ ha hb)⟩ : U) =
              ⟨a, hcomm_sub ha⟩ + ⟨b, hcomm_sub hb⟩ := rfl
          rw [hadd, Submodule.Quotient.mk_add, map_add, iha, ihb, add_zero]
        | smul c a ha iha =>
          have hsm : (⟨c • a, hcomm_sub (Submodule.smul_mem _ c ha)⟩ : U) =
              c • ⟨a, hcomm_sub ha⟩ := rfl
          rw [hsm, Submodule.Quotient.mk_smul, map_smul, iha, smul_zero]
      exact hkill (u.1 - w) hdiff
  exact hφ_ne hφ_zero

private def permActVec {B : Type*} (k : Equiv.Perm B) (u : B → ZMod 3) : B → ZMod 3 :=
  fun b => u (k⁻¹ b)

private def commSub {B : Type*} (K : Subgroup (Equiv.Perm B))
    (U : Submodule (ZMod 3) (B → ZMod 3)) : Submodule (ZMod 3) (B → ZMod 3) :=
  Submodule.span (ZMod 3)
    {x : B → ZMod 3 | ∃ (k : K) (v : B → ZMod 3), v ∈ U ∧ x = permActVec k.1 v - v}

private lemma exists_K_gen_and_coinv_le {B : Type} [Fintype B] [DecidableEq B]
    (K : Subgroup (Equiv.Perm B)) (hK : IsPGroup 3 K)
    (hnfp : ∀ b : B, 3 ≤ Nat.card (MulAction.orbit K b))
    (U : Submodule (ZMod 3) (B → ZMod 3))
    (hUinv : ∀ (k : K) (u : B → ZMod 3), u ∈ U → permActVec k.1 u ∈ U) :
    ∃ T : Finset U, T.card ≤ Fintype.card B / 3 ∧
      ∀ u ∈ U, ∃ w ∈ Submodule.span (ZMod 3) (Subtype.val '' (T : Set U)),
        u - w ∈ commSub K U := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype K := Fintype.ofFinite K
  let Ω := MulAction.orbitRel.Quotient K B
  let t := Fintype.card Ω
  let eΩ : Ω ≃ Fin t := Fintype.equivFin Ω
  let O (i : Fin t) : Finset B :=
    Finset.univ.filter (fun x : B => eΩ (Quotient.mk'' x : Ω) = i)
  have hO_stab : ∀ (i : Fin t) (k : K) (x : B), x ∈ O i → k.1 x ∈ O i := by
    intro i k x hx
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change eΩ ⟦k • x⟧ = i
    rw [MulAction.orbitRel.Quotient.quotient_smul_eq]; exact hx
  have hO_inv_stab : ∀ (i : Fin t) (k : K) (x : B), x ∈ O i → k.1⁻¹ x ∈ O i :=
    fun i k x hx => hO_stab i k⁻¹ x hx
  have hO_dvd : ∀ i : Fin t, 3 ∣ (O i).card ∧ 3 ≤ (O i).card := by
    intro i
    let orb := eΩ.symm i
    let x₀ := Quotient.out orb
    have hx₀ : (Quotient.mk'' x₀ : Ω) = orb := Quotient.out_eq orb
    have eFib : {x : B // x ∈ O i} ≃ MulAction.orbit K x₀ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hq : (Quotient.mk'' x : Ω) = orb := eΩ.injective (by simpa [orb] using hx)
          rw [← hx₀] at hq; exact Quotient.exact' hq⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
          have hq : (Quotient.mk'' x : Ω) = Quotient.mk'' x₀ := Quotient.sound' hx
          rw [hq, hx₀, Equiv.apply_symm_apply]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    obtain ⟨k, hk⟩ := hK.card_orbit x₀
    have hcard : (O i).card = 3 ^ k := by
      rw [← Fintype.card_coe (O i), ← Nat.card_eq_fintype_card, Nat.card_congr eFib, hk]
    have hge : 3 ≤ 3 ^ k := hk ▸ hnfp x₀
    have hk1 : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; norm_num at hge
    exact ⟨hcard ▸ dvd_pow_self 3 (by omega), hcard ▸ hge⟩
  let resPerm (i : Fin t) : K →* Equiv.Perm {x : B // x ∈ O i} :=
    { toFun := fun k =>
        { toFun := fun x => ⟨k.1 x.1, hO_stab i k x.1 x.2⟩
          invFun := fun x => ⟨k.1⁻¹ x.1, hO_inv_stab i k x.1 x.2⟩
          left_inv := fun x => Subtype.ext (k.1.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (k.1.apply_symm_apply x.1) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  have hz_ex : ∀ i : Fin t, ∃ (kz : K),
      (resPerm i kz) ^ 3 = 1 ∧ (∀ x : {b : B // b ∈ O i}, resPerm i kz x ≠ x) := by
    intro i
    let Ki : Subgroup (Equiv.Perm {x : B // x ∈ O i}) := (resPerm i).range
    have hKi_p : IsPGroup 3 Ki :=
      hK.of_surjective (resPerm i).rangeRestrict (resPerm i).rangeRestrict_surjective
    have hKi_trans : ∀ x y : {b : B // b ∈ O i}, ∃ g : Ki, g.1 x = y := by
      intro x y
      have hx : eΩ (Quotient.mk'' x.1 : Ω) = i := (Finset.mem_filter.mp x.2).2
      have hy : eΩ (Quotient.mk'' y.1 : Ω) = i := (Finset.mem_filter.mp y.2).2
      have hq : (Quotient.mk'' x.1 : Ω) = Quotient.mk'' y.1 := eΩ.injective (hx.trans hy.symm)
      obtain ⟨k, hk⟩ := Quotient.exact' hq
      refine ⟨⟨resPerm i k⁻¹, ⟨k⁻¹, rfl⟩⟩, Subtype.ext ?_⟩
      change k.1⁻¹ x.1 = y.1
      have hk' : k.1 y.1 = x.1 := hk
      rw [← hk', Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hKi_nt : Nontrivial Ki := by
      have hcard3 : 3 ≤ Fintype.card {b : B // b ∈ O i} := by
        rw [Fintype.card_coe]; exact (hO_dvd i).2
      have hntB : Nontrivial {b : B // b ∈ O i} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, y, hxy⟩ := exists_pair_ne {b : B // b ∈ O i}
      obtain ⟨g, hg⟩ := hKi_trans x y
      exact ⟨g, 1, fun h1 => hxy (by rw [← hg, h1]; rfl)⟩
    have : Nontrivial Ki := hKi_nt
    have hZnt : Nontrivial (Subgroup.center Ki) := hKi_p.center_nontrivial
    have hZp : IsPGroup 3 (Subgroup.center Ki) := hKi_p.to_subgroup _
    have hZcard : 3 ∣ Nat.card (Subgroup.center Ki) := by
      obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hZp
      have h1lt : 1 < 3 ^ r := hr ▸ Finite.one_lt_card_iff_nontrivial.mpr hZnt
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0; norm_num at h1lt
      rw [hr]; exact dvd_pow_self 3 (by omega)
    obtain ⟨z₀, hz₀_ord⟩ := exists_prime_orderOf_dvd_card' 3 hZcard
    obtain ⟨kz, hkz⟩ := z₀.1.2
    refine ⟨kz, ?_, ?_⟩
    · have hpow3 : z₀ ^ 3 = 1 := hz₀_ord ▸ pow_orderOf_eq_one z₀
      have h1 : (z₀.1.1 : Equiv.Perm {b : B // b ∈ O i}) ^ 3 = 1 := by
        have := congrArg (fun c : Subgroup.center Ki => (c.1.1 : Equiv.Perm _)) hpow3
        simpa using this
      rw [hkz]; exact h1
    · intro x hfix
      have hne1 : z₀.1 ≠ 1 := by
        intro h1
        have : z₀ = 1 := Subtype.ext h1
        rw [this, orderOf_one] at hz₀_ord; omega
      apply hne1
      apply Subtype.ext
      apply Equiv.ext; intro y
      obtain ⟨g, rfl⟩ := hKi_trans x y
      have hcomm : g * z₀.1 = z₀.1 * g := Subgroup.mem_center_iff.mp z₀.2 g
      have hval := congrArg (fun p : Ki => (p.1 : Equiv.Perm _) x) hcomm
      have hzx : z₀.1.1 x = x := by rw [← hkz]; exact hfix
      change z₀.1.1 (g.1 x) = g.1 x
      have h1 : (g * z₀.1).1 x = g.1 (z₀.1.1 x) := rfl
      have h2 : (z₀.1 * g).1 x = z₀.1.1 (g.1 x) := rfl
      rw [← h2, ← hval, h1, hzx]
  choose kz hkz_pow hkz_nfp using hz_ex
  let Ufilt (j : ℕ) : Submodule (ZMod 3) (B → ZMod 3) :=
    { carrier := {u | u ∈ U ∧ ∀ i : Fin t, i.val < j → ∀ b ∈ O i, u b = 0}
      add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1, fun i hi x hx => by
        simp [ha.2 i hi x hx, hb.2 i hi x hx]⟩
      zero_mem' := ⟨U.zero_mem, fun _ _ _ _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨U.smul_mem c ha.1, fun i hi x hx => by
        simp [ha.2 i hi x hx]⟩ }
  have hUfilt_inv : ∀ j (k : K) u, u ∈ Ufilt j → permActVec k.1 u ∈ Ufilt j := by
    intro j k u hu
    refine ⟨hUinv k u hu.1, fun i hi x hx => ?_⟩
    exact hu.2 i hi (k.1⁻¹ x) (hO_inv_stab i k x hx)
  let Wj (j : Fin t) : Submodule (ZMod 3) ({b : B // b ∈ O j} → ZMod 3) :=
    { carrier := {w | ∃ u ∈ Ufilt j.val, ∀ b : {b : B // b ∈ O j}, w b = u b.1}
      add_mem' := by
        rintro w₁ w₂ ⟨u₁, hu₁, hw₁⟩ ⟨u₂, hu₂, hw₂⟩
        exact ⟨u₁ + u₂, (Ufilt j.val).add_mem hu₁ hu₂, fun b => by simp [hw₁ b, hw₂ b]⟩
      zero_mem' := ⟨0, (Ufilt j.val).zero_mem, fun _ => rfl⟩
      smul_mem' := by
        rintro c w ⟨u, hu, hw⟩
        exact ⟨c • u, (Ufilt j.val).smul_mem c hu, fun b => by simp [hw b]⟩ }
  have hWj_inv : ∀ j : Fin t, ∀ w ∈ Wj j,
      (fun b => w ((resPerm j (kz j))⁻¹ b)) ∈ Wj j := by
    intro j w hw
    obtain ⟨u, hu, hw'⟩ := hw
    exact ⟨permActVec (kz j).1 u, hUfilt_inv j.val (kz j) u hu,
      fun b => hw' ((resPerm j (kz j))⁻¹ b)⟩
  have hTj_ex : ∀ j : Fin t, ∃ Tj : Finset (Wj j),
      Tj.card ≤ (O j).card / 3 ∧
      Submodule.span (ZMod 3)
        {u : Wj j | ∃ w ∈ Tj, ∃ r < 3, u.1 = (fun b => w.1 (((resPerm j (kz j))⁻¹ ^ r) b))} = ⊤ := by
    intro j
    obtain ⟨Tj, hTj_card, hTj_span⟩ := module_shift_gen (resPerm j (kz j)) (hkz_pow j) (hkz_nfp j)
      (Wj j) (hWj_inv j)
    refine ⟨Tj, ?_, hTj_span⟩
    have horb3 : ∀ x : {b : B // b ∈ O j},
        Nat.card (MulAction.orbit (Subgroup.zpowers (resPerm j (kz j))) x) = 3 := by
      intro x
      let z := resPerm j (kz j)
      have hz3 : z ^ 3 = 1 := hkz_pow j
      have hcard_z : Nat.card (Subgroup.zpowers z) = 3 := by
        rw [Nat.card_zpowers]
        have hdvd : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one hz3
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
        · exfalso; exact hkz_nfp j x (by change z x = x; rw [orderOf_eq_one_iff.mp h1]; rfl)
        · exact h3
      have hzp : IsPGroup 3 (Subgroup.zpowers z) := IsPGroup.of_card (n := 1) (by rw [hcard_z, pow_one])
      obtain ⟨e, he⟩ := hzp.card_orbit x
      have hle3 : Nat.card (MulAction.orbit (Subgroup.zpowers z) x) ≤ 3 := by
        rw [← hcard_z]
        have hsurj : Function.Surjective
            (fun g : Subgroup.zpowers z => (⟨g • x, MulAction.mem_orbit x g⟩ :
              MulAction.orbit (Subgroup.zpowers z) x)) := by
          rintro ⟨y, g, rfl⟩; exact ⟨g, rfl⟩
        exact Nat.card_le_card_of_surjective _ hsurj
      have hne1 : Nat.card (MulAction.orbit (Subgroup.zpowers z) x) ≠ 1 := by
        intro h1
        have hsub : Subsingleton (MulAction.orbit (Subgroup.zpowers z) x) :=
          Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
        have hmem : z x ∈ MulAction.orbit (Subgroup.zpowers z) x :=
          ⟨⟨z, Subgroup.mem_zpowers z⟩, rfl⟩
        exact hkz_nfp j x (congrArg Subtype.val
          (Subsingleton.elim (⟨z x, hmem⟩ : MulAction.orbit (Subgroup.zpowers z) x)
            ⟨x, MulAction.mem_orbit_self x⟩))
      rw [he] at hle3 hne1 ⊢
      have : e = 1 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h0 | h2
        · have he0 : e = 0 := by omega
          subst he0; simp at hne1
        · have h3le : 3 ^ 2 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) h2
          omega
      rw [this]; norm_num
    have hqcard : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (resPerm j (kz j)))
        {b : B // b ∈ O j}) * 3 = (O j).card := by
      have hsig := Nat.card_congr (MulAction.selfEquivSigmaOrbits
        (Subgroup.zpowers (resPerm j (kz j))) {b : B // b ∈ O j})
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_sigma] at hsig
      simp_rw [horb3] at hsig
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hsig
      exact hsig.symm
    have hdiv : Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (resPerm j (kz j)))
        {b : B // b ∈ O j}) = (O j).card / 3 := by omega
    exact hTj_card.trans (le_of_eq hdiv)
  choose Tj hTj_card hTj_span using hTj_ex
  let liftW (j : Fin t) (w : Wj j) : U := ⟨w.2.choose, w.2.choose_spec.1.1⟩
  have hliftW_filt (j : Fin t) (w : Wj j) : (liftW j w).1 ∈ Ufilt j.val := w.2.choose_spec.1
  have hliftW_eq (j : Fin t) (w : Wj j) (b : {b : B // b ∈ O j}) :
      w.1 b = (liftW j w).1 b.1 := w.2.choose_spec.2 b
  let T : Finset U := Finset.univ.biUnion (fun j : Fin t => (Tj j).image (liftW j))
  refine ⟨T, ?_, ?_⟩
  · have hsumO : ∑ j : Fin t, (O j).card = Fintype.card B := by
      have hdisj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint O := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro b hi hj
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact hij (hi.symm.trans hj)
      have hunion : Finset.univ.biUnion O = (Finset.univ : Finset B) := by
        ext b
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, O, Finset.mem_filter, iff_true]
        exact ⟨eΩ (Quotient.mk'' b : Ω), rfl⟩
      rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ]
    have hsum_div : ∑ j : Fin t, (O j).card / 3 = Fintype.card B / 3 := by
      have h3 : 3 * ∑ j : Fin t, (O j).card / 3 = ∑ j : Fin t, (O j).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Nat.mul_div_cancel' (hO_dvd j).1
      omega
    calc T.card ≤ ∑ j : Fin t, ((Tj j).image (liftW j)).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin t, (Tj j).card := Finset.sum_le_sum (fun j _ => Finset.card_image_le)
      _ ≤ ∑ j : Fin t, (O j).card / 3 := Finset.sum_le_sum (fun j _ => hTj_card j)
      _ = Fintype.card B / 3 := hsum_div
  · let Sspan : Submodule (ZMod 3) (B → ZMod 3) :=
      Submodule.span (ZMod 3) (Subtype.val '' (T : Set U))
    have hpow_res : ∀ (j : Fin t) (m : ℕ) (b : {b : B // b ∈ O j}),
        (((kz j) ^ m).1)⁻¹ b.1 = (((resPerm j (kz j))⁻¹ ^ m) b).1 := by
      intro j m
      induction m with
      | zero => intro b; simp
      | succ m ihm =>
        intro b
        rw [pow_succ', Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply,
          pow_succ, Equiv.Perm.mul_apply]
        exact ihm ((resPerm j (kz j))⁻¹ b)
    have hdown : ∀ k : ℕ, k ≤ t → ∀ u ∈ Ufilt (t - k),
        ∃ w ∈ Sspan, u - w ∈ commSub K U := by
      intro k
      induction k with
      | zero =>
        intro _ u hu
        have hu0 : u = 0 := by
          ext b
          let j : Fin t := eΩ (Quotient.mk'' b : Ω)
          exact hu.2 j (by omega) b (by simp [O, j])
        subst hu0
        exact ⟨0, Sspan.zero_mem, by simp⟩
      | succ k ih =>
        intro hkt u hu
        let j : Fin t := ⟨t - (k + 1), by omega⟩
        have hu_j : u ∈ Ufilt j.val := hu
        let wu : Wj j := ⟨fun b => u b.1, ⟨u, hu_j, fun _ => rfl⟩⟩
        have hmem_top : wu ∈ Submodule.span (ZMod 3)
            {v : Wj j | ∃ w ∈ Tj j, ∃ r < 3, v.1 = (fun b => w.1 (((resPerm j (kz j))⁻¹ ^ r) b))} := by
          rw [hTj_span j]; trivial
        have hlift_span : ∀ v : Wj j, v ∈ Submodule.span (ZMod 3)
            {v : Wj j | ∃ w ∈ Tj j, ∃ r < 3, v.1 = (fun b => w.1 (((resPerm j (kz j))⁻¹ ^ r) b))} →
            ∃ (s c : B → ZMod 3), s ∈ Sspan ∧ c ∈ commSub K U ∧ s + c ∈ Ufilt j.val ∧
              ∀ b : {b : B // b ∈ O j}, (s + c) b.1 = v.1 b := by
          intro v hv
          induction hv using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨w, hwTj, r, _, hxr⟩
            let u₀ : B → ZMod 3 := (liftW j w).1
            have hu₀_S : u₀ ∈ Sspan :=
              Submodule.subset_span ⟨liftW j w, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem (liftW j) hwTj⟩), rfl⟩
            have hu₀_filt : u₀ ∈ Ufilt j.val := hliftW_filt j w
            let u_r : B → ZMod 3 := permActVec ((kz j) ^ r).1 u₀
            have hu_r_filt : u_r ∈ Ufilt j.val := hUfilt_inv j.val ((kz j) ^ r) u₀ hu₀_filt
            have hdiff_comm : u_r - u₀ ∈ commSub K U :=
              Submodule.subset_span ⟨(kz j) ^ r, u₀, hu₀_filt.1, rfl⟩
            refine ⟨u₀, u_r - u₀, hu₀_S, hdiff_comm, ?_, ?_⟩
            · simpa [add_sub_cancel] using hu_r_filt
            · intro b
              simp only [add_sub_cancel]
              rw [hxr]
              change u₀ ((((kz j) ^ r).1)⁻¹ b.1) = w.1 (((resPerm j (kz j))⁻¹ ^ r) b)
              rw [hliftW_eq j w (((resPerm j (kz j))⁻¹ ^ r) b), hpow_res j r b]
          | zero => exact ⟨0, 0, Sspan.zero_mem, (commSub K U).zero_mem, by simp, fun _ => rfl⟩
          | add a b _ _ iha ihb =>
            obtain ⟨s₁, c₁, hs₁, hc₁, hf₁, he₁⟩ := iha
            obtain ⟨s₂, c₂, hs₂, hc₂, hf₂, he₂⟩ := ihb
            refine ⟨s₁ + s₂, c₁ + c₂, Sspan.add_mem hs₁ hs₂, (commSub K U).add_mem hc₁ hc₂, ?_, ?_⟩
            · have : (s₁ + s₂) + (c₁ + c₂) = (s₁ + c₁) + (s₂ + c₂) := by abel
              rw [this]; exact (Ufilt j.val).add_mem hf₁ hf₂
            · intro x
              change (s₁ x.1 + s₂ x.1) + (c₁ x.1 + c₂ x.1) = a.1 x + b.1 x
              have h1 := he₁ x; have h2 := he₂ x
              change s₁ x.1 + c₁ x.1 = a.1 x at h1
              change s₂ x.1 + c₂ x.1 = b.1 x at h2
              rw [← h1, ← h2]; ring
          | smul d a _ iha =>
            obtain ⟨s₁, c₁, hs₁, hc₁, hf₁, he₁⟩ := iha
            refine ⟨d • s₁, d • c₁, Sspan.smul_mem d hs₁, (commSub K U).smul_mem d hc₁, ?_, ?_⟩
            · rw [← smul_add]; exact (Ufilt j.val).smul_mem d hf₁
            · intro x
              change d * s₁ x.1 + d * c₁ x.1 = d * a.1 x
              have h1 := he₁ x
              change s₁ x.1 + c₁ x.1 = a.1 x at h1
              rw [← h1]; ring
        obtain ⟨s, c, hsS, hcC, hsc_filt, hsc_eq⟩ := hlift_span wu hmem_top
        have hrem_filt : u - (s + c) ∈ Ufilt (t - k) := by
          refine ⟨((Ufilt j.val).sub_mem hu_j hsc_filt).1, fun i hi x hx => ?_⟩
          have hjval : j.val = t - (k + 1) := rfl
          have hil : i.val < j.val ∨ i.val = j.val := by omega
          rcases hil with hlt | heq
          · simp [hu_j.2 i hlt x hx, hsc_filt.2 i hlt x hx]
          · have hij : i = j := Fin.ext heq; subst hij
            have h1 := hsc_eq ⟨x, hx⟩; change (s + c) x = u x at h1; simp [h1]
        obtain ⟨w', hw'S, hrem_comm⟩ := ih (by omega) (u - (s + c)) hrem_filt
        refine ⟨s + w', Sspan.add_mem hsS hw'S, ?_⟩
        have hident : u - (s + w') = (u - (s + c) - w') + c := by abel
        rw [hident]; exact (commSub K U).add_mem hrem_comm hcC
    intro u hu
    exact hdown t le_rfl u (by rw [Nat.sub_self]; exact ⟨hu, fun i hi => by omega⟩)

private def perpSub {B : Type*} [Fintype B] (U : Submodule (ZMod 3) (B → ZMod 3)) :
    Submodule (ZMod 3) (B → ZMod 3) where
  carrier := {w | ∀ u ∈ U, ∑ b : B, u b * w b = 0}
  add_mem' := by
    intro x y hx hy u hu
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx u hu, hy u hu, add_zero]
  zero_mem' := by intro u _; simp
  smul_mem' := by
    intro c x hx u hu
    simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    have : ∀ b : B, u b * c * x b = c * (u b * x b) := fun b => by ring
    simp_rw [this, ← Finset.mul_sum, hx u hu, mul_zero]

private lemma perpSub_inv {B : Type*} [Fintype B] (K : Subgroup (Equiv.Perm B))
    (U : Submodule (ZMod 3) (B → ZMod 3))
    (hU : ∀ (k : K) (u : B → ZMod 3), u ∈ U → permActVec k.1 u ∈ U)
    (k : K) (w : B → ZMod 3) (hw : w ∈ perpSub U) :
    permActVec k.1 w ∈ perpSub U := by
  intro u hu
  have hu' : (fun b => u (k.1 b)) ∈ U := by
    have h1 := hU k⁻¹ u hu
    have heq : permActVec (k⁻¹).1 u = fun b => u (k.1 b) := by
      funext b; simp [permActVec]
    rwa [heq] at h1
  have h0 := hw (fun b => u (k.1 b)) hu'
  have hsum : ∑ b : B, u b * w (k.1⁻¹ b) = ∑ b : B, u (k.1 b) * w b :=
    Fintype.sum_equiv k.1⁻¹ _ _ (fun b => by simp)
  exact hsum.trans h0

private lemma finrank_perpSub {B : Type*} [Fintype B] (U : Submodule (ZMod 3) (B → ZMod 3)) :
    Module.finrank (ZMod 3) (perpSub U) = Fintype.card B - Module.finrank (ZMod 3) U := by
  classical
  let ev : (B → ZMod 3) →ₗ[ZMod 3] (U →ₗ[ZMod 3] ZMod 3) :=
    { toFun := fun w =>
        { toFun := fun u => ∑ b : B, u.1 b * w b
          map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have : ∀ b : B, c * x.1 b * w b = c * (x.1 b * w b) := fun b => by ring
            simp_rw [this, ← Finset.mul_sum] }
      map_add' := fun x y => by
        apply LinearMap.ext; intro u
        change ∑ b : B, u.1 b * (x b + y b) = (∑ b : B, u.1 b * x b) + ∑ b : B, u.1 b * y b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        apply LinearMap.ext; intro u
        change ∑ b : B, u.1 b * (c * x b) = c * ∑ b : B, u.1 b * x b
        have : ∀ b : B, u.1 b * (c * x b) = c * (u.1 b * x b) := fun b => by ring
        simp_rw [this, ← Finset.mul_sum] }
  have hker : LinearMap.ker ev = perpSub U := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h u hu => h ⟨u, hu⟩, fun h ⟨u, hu⟩ => h u hu⟩
  have hsurj : Function.Surjective ev := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    refine ⟨fun b => ψ (Pi.single b 1), ?_⟩
    apply LinearMap.ext; intro u
    change ∑ b : B, u.1 b * ψ (Pi.single b 1) = φ u
    have hdecomp : u.1 = ∑ b : B, u.1 b • Pi.single b (1 : ZMod 3) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ b : B, u.1 b * ψ (Pi.single b 1)
        = ∑ b : B, ψ (u.1 b • Pi.single b 1) :=
          Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      _ = ψ (∑ b : B, u.1 b • Pi.single b 1) := (map_sum ψ _ _).symm
      _ = ψ (U.subtype u) := by rw [← hdecomp]; rfl
      _ = φ u := by simpa using LinearMap.ext_iff.mp hψ u
  have hnull := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_fintype_fun_eq_card] at hnull
  omega

private lemma perpSub_perpSub {B : Type*} [Fintype B] (U : Submodule (ZMod 3) (B → ZMod 3)) :
    perpSub (perpSub U) = U := by
  have hle : U ≤ perpSub (perpSub U) := fun u hu w hw => by simpa [mul_comm] using hw u hu
  have hdim : Module.finrank (ZMod 3) (perpSub (perpSub U)) = Module.finrank (ZMod 3) U := by
    rw [finrank_perpSub, finrank_perpSub]
    have hleB : Module.finrank (ZMod 3) U ≤ Fintype.card B := by
      have := Submodule.finrank_le U
      rwa [Module.finrank_fintype_fun_eq_card] at this
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim.symm).symm

private abbrev InvSub (B : Type) (K : Subgroup (Equiv.Perm B)) (u : ℕ) :=
  {U : Submodule (ZMod 3) (B → ZMod 3) //
    (∀ (k : K) (v : B → ZMod 3), v ∈ U → permActVec k.1 v ∈ U) ∧
    Module.finrank (ZMod 3) U = u}

private lemma card_inv_submodules_primal_le {B : Type} [Fintype B] [DecidableEq B]
    (K : Subgroup (Equiv.Perm B)) (hK : IsPGroup 3 K)
    (hnfp : ∀ b : B, 3 ≤ Nat.card (MulAction.orbit K b)) (u : ℕ) (hu : u ≤ Fintype.card B) :
    (Nat.card (InvSub B K u) : ℝ) ≤
      2 * ((Fintype.card B : ℝ) + 1) * (3 : ℝ) ^ ((Fintype.card B - u) * (Fintype.card B / 3)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let b := Fintype.card B
  let _ : DistribMulAction K (B → ZMod 3) :=
    { smul := fun k v => permActVec k.1 v
      one_smul := fun v => by funext x; change v ((1 : Equiv.Perm B)⁻¹ x) = v x; simp
      mul_smul := fun k₁ k₂ v => by
        funext x; change v ((k₁ * k₂).1⁻¹ x) = v (k₂.1⁻¹ (k₁.1⁻¹ x))
        rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply]
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  let _ : SMulCommClass K (ZMod 3) (B → ZMod 3) := ⟨fun _ _ _ => rfl⟩
  let coinvRank (U : InvSub B K u) : ℕ :=
    Module.finrank (ZMod 3) (U.1 ⧸ (commSub K U.1).comap U.1.subtype)
  have hcoinv_le : ∀ U : InvSub B K u, coinvRank U ≤ b / 3 := by
    intro U
    obtain ⟨T, hTcard, hTspan⟩ := exists_K_gen_and_coinv_le K hK hnfp U.1 U.2.1
    let Q := U.1 ⧸ (commSub K U.1).comap U.1.subtype
    let f : (T → ZMod 3) →ₗ[ZMod 3] Q :=
      Fintype.linearCombination (ZMod 3) (fun x : T =>
        Submodule.Quotient.mk (p := (commSub K U.1).comap U.1.subtype) x.1)
    have hsurj : Function.Surjective f := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        obtain ⟨w, hwspan, hdiff⟩ := hTspan x.1 x.2
        have hw_in_range : ∃ c : T → ZMod 3,
            (∑ t : T, c t • (t.1.1 : B → ZMod 3)) = w := by
          have hset : Set.range (fun t : T => (t.1.1 : B → ZMod 3)) =
              Subtype.val '' (T : Set U.1) := by
            ext y
            constructor
            · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hmem : w ∈ Submodule.span (ZMod 3) (Set.range (fun t : T => (t.1.1 : B → ZMod 3))) := by
            rwa [hset]
          exact (Submodule.mem_span_range_iff_exists_fun (ZMod 3)).mp hmem
        obtain ⟨c, hc⟩ := hw_in_range
        refine ⟨c, ?_⟩
        have hfval : f c = Submodule.Quotient.mk
            (⟨∑ t : T, c t • t.1.1,
              Submodule.sum_mem U.1 fun t _ => U.1.smul_mem (c t) t.1.2⟩ : U.1) := by
          simp only [f, Fintype.linearCombination_apply]
          have h1 : ∀ i : T, c i • Submodule.Quotient.mk
              (p := (commSub K U.1).comap U.1.subtype) i.1 =
              Submodule.mkQ ((commSub K U.1).comap U.1.subtype) (c i • i.1) :=
            fun i => (map_smul (Submodule.mkQ _) (c i) i.1).symm
          simp_rw [h1, ← map_sum]
          change Submodule.Quotient.mk (∑ i : T, c i • i.1) = _
          congr 1; apply Subtype.ext; simp
        rw [hfval, Submodule.Quotient.eq]
        change (∑ t : T, c t • t.1.1) - x.1 ∈ commSub K U.1
        rw [hc]
        simpa using (commSub K U.1).neg_mem hdiff
    have hfr := LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfr
    exact hfr.trans hTcard
  have hper_r : ∀ r : Fin (b / 3 + 1),
      (Nat.card {U : InvSub B K u // coinvRank U = r.val} : ℝ) ≤
        2 * (3 : ℝ) ^ ((b - u) * (b / 3)) := by
    intro r
    let RType := {U : InvSub B K u // coinvRank U = r.val}
    let _ : Fintype RType := Fintype.ofFinite _
    let Fiber (U : RType) :=
      {tup : Fin r.val → U.1.1 //
        LinearIndependent (ZMod 3) (fun i =>
          Submodule.Quotient.mk (p := (commSub K U.1.1).comap U.1.1.subtype) (tup i))}
    let _ : ∀ U : RType, Fintype (Fiber U) := fun _ => Fintype.ofFinite _
    let inj : (Σ U : RType, Fiber U) → (Fin r.val → (B → ZMod 3)) :=
      fun ⟨_, tup⟩ i => (tup.1 i).1
    have hinj : Function.Injective inj := by
      rintro ⟨U₁, tup₁⟩ ⟨U₂, tup₂⟩ hfn
      have hgen : ∀ (U : RType) (tup : Fiber U),
          Submodule.span (ZMod 3)
            {x : B → ZMod 3 | ∃ (k : K) (i : Fin r.val), x = permActVec k.1 (tup.1 i).1} = U.1.1 := by
        intro U tup
        let W := Submodule.span (ZMod 3)
          {x : B → ZMod 3 | ∃ (k : K) (i : Fin r.val), x = permActVec k.1 (tup.1 i).1}
        have hWU : W ≤ U.1.1 := by
          rw [Submodule.span_le]
          rintro _ ⟨k, i, rfl⟩
          exact U.1.2.1 k _ (tup.1 i).2
        have hWinv : ∀ (k : K) (w : B → ZMod 3), w ∈ W → k • w ∈ W := by
          intro k w hw
          induction hw using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨k', i, rfl⟩
            apply Submodule.subset_span
            refine ⟨k * k', i, ?_⟩
            ext a; change (tup.1 i).1 (k'.1⁻¹ (k.1⁻¹ a)) = (tup.1 i).1 ((k * k').1⁻¹ a)
            rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply]
          | zero => simp [W.zero_mem]
          | add a c _ _ iha ihc => rw [smul_add]; exact W.add_mem iha ihc
          | smul d a _ iha => rw [smul_comm]; exact W.smul_mem d iha
        have hspan : ∀ x ∈ U.1.1, ∃ w ∈ W, x - w ∈ commSub K U.1.1 := by
          intro x hx
          have htop : Submodule.span (ZMod 3) (Set.range (fun i =>
              Submodule.Quotient.mk (p := (commSub K U.1.1).comap U.1.1.subtype) (tup.1 i))) = ⊤ := by
            have hU2 : Module.finrank (ZMod 3)
                (U.1.1 ⧸ (commSub K U.1.1).comap U.1.1.subtype) = r.val := U.2
            exact LinearIndependent.span_eq_top_of_card_eq_finrank' tup.2 (by rw [Fintype.card_fin, hU2])
          have hmem : Submodule.Quotient.mk (p := (commSub K U.1.1).comap U.1.1.subtype) ⟨x, hx⟩ ∈
              Submodule.span (ZMod 3) (Set.range (fun i =>
                Submodule.Quotient.mk (p := (commSub K U.1.1).comap U.1.1.subtype) (tup.1 i))) := by
            rw [htop]; trivial
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨c, hc⟩ := hmem
          let w : B → ZMod 3 := ∑ i : Fin r.val, c i • (tup.1 i).1
          have hwW : w ∈ W := Submodule.sum_mem W fun i _ =>
            W.smul_mem (c i) (Submodule.subset_span ⟨1, i, by ext a; simp [permActVec]⟩)
          refine ⟨w, hwW, ?_⟩
          have hq : Submodule.Quotient.mk (p := (commSub K U.1.1).comap U.1.1.subtype)
              ⟨w, hWU hwW⟩ =
              Submodule.Quotient.mk (p := (commSub K U.1.1).comap U.1.1.subtype) ⟨x, hx⟩ := by
            rw [← hc]
            have h1 : ∀ i : Fin r.val, c i • Submodule.Quotient.mk
                (p := (commSub K U.1.1).comap U.1.1.subtype) (tup.1 i) =
                Submodule.mkQ ((commSub K U.1.1).comap U.1.1.subtype) (c i • tup.1 i) :=
              fun i => (map_smul (Submodule.mkQ _) (c i) (tup.1 i)).symm
            simp_rw [h1, ← map_sum]
            change Submodule.Quotient.mk ⟨w, hWU hwW⟩ = Submodule.Quotient.mk (∑ i : Fin r.val, c i • tup.1 i)
            congr 1; apply Subtype.ext; simp [w]
          have hsub := (Submodule.Quotient.eq _).mp hq.symm
          exact hsub
        exact nakayama_pgroup hK U.1.1 W hWU U.1.2.1 hWinv hspan
      have hUeq : U₁.1.1 = U₂.1.1 := by
        rw [← hgen U₁ tup₁, ← hgen U₂ tup₂]
        congr 1; ext x
        simp only [Set.mem_setOf_eq]
        constructor <;> (rintro ⟨k, i, rfl⟩; refine ⟨k, i, ?_⟩; have := congrFun hfn i; simp [inj] at this; rw [this])
      have hU12 : U₁ = U₂ := Subtype.ext (Subtype.ext hUeq)
      subst hU12
      have htup : tup₁ = tup₂ := Subtype.ext (funext fun i => Subtype.ext (congrFun hfn i))
      subst htup
      rfl
    -- Lower bound Fintype.card (Fiber U)
    have hfib_ge : ∀ U : RType,
        (∏ i ∈ Finset.range r.val, (3 ^ r.val - 3 ^ i)) * 3 ^ ((u - r.val) * r.val) ≤
          Fintype.card (Fiber U) := by
      intro U
      let Q := U.1.1 ⧸ (commSub K U.1.1).comap U.1.1.subtype
      let C := (commSub K U.1.1).comap U.1.1.subtype
      let _ : Fintype Q := Fintype.ofFinite _
      let _ : Fintype C := Fintype.ofFinite _
      have hsurj : Function.Surjective (Submodule.Quotient.mk (p := C)) :=
        Submodule.Quotient.mk_surjective C
      let sec : Q → U.1.1 := fun q => (hsurj q).choose
      have hsec : ∀ q : Q, Submodule.Quotient.mk (p := C) (sec q) = q :=
        fun q => (hsurj q).choose_spec
      let liftMap : {b : Fin r.val → Q // LinearIndependent (ZMod 3) b} × (Fin r.val → C) →
          Fiber U := fun ⟨bbar, c⟩ =>
        ⟨fun i => sec (bbar.1 i) + (c i).1, by
          have heq : (fun i => Submodule.Quotient.mk (p := C) (sec (bbar.1 i) + (c i).1)) = bbar.1 := by
            funext i
            rw [Submodule.Quotient.mk_add, hsec, (Submodule.Quotient.mk_eq_zero C).mpr (c i).2,
              add_zero]
          rw [heq]; exact bbar.2⟩
      have hlift_inj : Function.Injective liftMap := by
        rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ h
        have hfn := congrArg Subtype.val h
        have hb : b₁ = b₂ := Subtype.ext (funext fun i => by
          have hi := congrArg (Submodule.Quotient.mk (p := C)) (congrFun hfn i)
          simpa [liftMap, Submodule.Quotient.mk_add, hsec,
            (Submodule.Quotient.mk_eq_zero C).mpr] using hi)
        subst hb
        have hc : c₁ = c₂ := funext fun i => Subtype.ext (by
          have hi := congrFun hfn i
          change sec (b₁.1 i) + (c₁ i).1 = sec (b₁.1 i) + (c₂ i).1 at hi
          exact add_left_cancel hi)
        subst hc; rfl
      have hC_dim : Module.finrank (ZMod 3) C = u - r.val := by
        have h1 := Submodule.finrank_quotient_add_finrank C
        have hU2 : Module.finrank (ZMod 3) (U.1.1 ⧸ C) = r.val := U.2
        rw [hU2, U.1.2.2] at h1
        omega
      have hC_card : Fintype.card C = 3 ^ (u - r.val) := by
        rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := C), ZMod.card, hC_dim]
      have hli := card_linearIndependent_ge (p := 3) (V := Q) U.2 le_rfl
      rw [Nat.card_eq_fintype_card] at hli
      calc (∏ i ∈ Finset.range r.val, (3 ^ r.val - 3 ^ i)) * 3 ^ ((u - r.val) * r.val)
          ≤ Fintype.card {b : Fin r.val → Q // LinearIndependent (ZMod 3) b} *
              Fintype.card (Fin r.val → C) := by
            rw [Fintype.card_fun, Fintype.card_fin, hC_card, ← pow_mul]
            exact Nat.mul_le_mul_right _ hli
        _ = Fintype.card ({b : Fin r.val → Q // LinearIndependent (ZMod 3) b} × (Fin r.val → C)) :=
            (Fintype.card_prod _ _).symm
        _ ≤ Fintype.card (Fiber U) := Fintype.card_le_of_injective liftMap hlift_inj
    have hleNat : Fintype.card RType *
        ((∏ i ∈ Finset.range r.val, (3 ^ r.val - 3 ^ i)) * 3 ^ ((u - r.val) * r.val)) ≤
        3 ^ (b * r.val) := by
      calc Fintype.card RType * _
          = ∑ _ : RType, _ := by simp [Finset.sum_const]
        _ ≤ ∑ U : RType, Fintype.card (Fiber U) := Finset.sum_le_sum (fun U _ => hfib_ge U)
        _ = Fintype.card (Σ U : RType, Fiber U) := (Fintype.card_sigma).symm
        _ ≤ Fintype.card (Fin r.val → (B → ZMod 3)) := Fintype.card_le_of_injective inj hinj
        _ = 3 ^ (b * r.val) := by
            rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
    have hleR : (Fintype.card RType : ℝ) *
        (((∏ i ∈ Finset.range r.val, (3 ^ r.val - 3 ^ i) : ℕ) : ℝ) * (3 : ℝ) ^ ((u - r.val) * r.val)) ≤
        (3 : ℝ) ^ (b * r.val) := by exact_mod_cast hleNat
    -- Handle both empty and nonempty RType cleanly
    by_cases hneR : Nonempty RType
    · obtain ⟨U₀⟩ := hneR
      have hru : r.val ≤ u := by
        have h1 := Submodule.finrank_quotient_add_finrank ((commSub K U₀.1.1).comap U₀.1.1.subtype)
        have hU₀2 : Module.finrank (ZMod 3) (U₀.1.1 ⧸ (commSub K U₀.1.1).comap U₀.1.1.subtype) = r.val := U₀.2
        rw [hU₀2, U₀.1.2.2] at h1; omega
      have hprod := prod_three_pow_sub_ge r.val
      have hcomb : (1 / 2 : ℝ) * (3 : ℝ) ^ (u * r.val) ≤
          ((∏ i ∈ Finset.range r.val, (3 ^ r.val - 3 ^ i) : ℕ) : ℝ) * (3 : ℝ) ^ ((u - r.val) * r.val) := by
        have hexp : r.val * r.val + (u - r.val) * r.val = u * r.val := by
          have : r.val + (u - r.val) = u := Nat.add_sub_cancel' hru
          nlinarith
        calc (1 / 2 : ℝ) * (3 : ℝ) ^ (u * r.val)
            = ((1 / 2 : ℝ) * (3 : ℝ) ^ (r.val * r.val)) * (3 : ℝ) ^ ((u - r.val) * r.val) := by
              rw [← hexp, pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)
      have hdiv : (Fintype.card RType : ℝ) * ((1 / 2 : ℝ) * (3 : ℝ) ^ (u * r.val)) ≤
          (3 : ℝ) ^ (b * r.val) :=
        (mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg _)).trans hleR
      have hbu : b * r.val = u * r.val + (b - u) * r.val := by
        have : u + (b - u) = b := Nat.add_sub_cancel' hu
        nlinarith
      rw [hbu, pow_add] at hdiv
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ (u * r.val) := by positivity
      have hstep : (Fintype.card RType : ℝ) ≤ 2 * (3 : ℝ) ^ ((b - u) * r.val) := by
        nlinarith [mul_le_mul_of_nonneg_right hdiv (inv_pos.mpr h3pos).le, inv_mul_cancel₀ h3pos.ne']
      have hrle : r.val ≤ b / 3 := Nat.lt_succ_iff.mp r.2
      rw [Nat.card_eq_fintype_card]
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hrle)) (by norm_num))
    · rw [not_nonempty_iff] at hneR
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      simp only [Nat.cast_zero]
      positivity
  -- Sum over r : Fin (b / 3 + 1)
  let encR : InvSub B K u → Σ r : Fin (b / 3 + 1), {U : InvSub B K u // coinvRank U = r.val} :=
    fun U => ⟨⟨coinvRank U, Nat.lt_succ_of_le (hcoinv_le U)⟩, ⟨U, rfl⟩⟩
  have hencR_inj : Function.Injective encR := fun U₁ U₂ h => by
    have := congrArg (fun p => p.2.1) h; exact this
  have hsum_nat : Nat.card (InvSub B K u) ≤
      ∑ r : Fin (b / 3 + 1), Nat.card {U : InvSub B K u // coinvRank U = r.val} := by
    let _ : Fintype (InvSub B K u) := Fintype.ofFinite _
    let _ : ∀ r : Fin (b / 3 + 1), Fintype {U : InvSub B K u // coinvRank U = r.val} :=
      fun _ => Fintype.ofFinite _
    calc Nat.card (InvSub B K u)
        ≤ Nat.card (Σ r : Fin (b / 3 + 1), {U : InvSub B K u // coinvRank U = r.val}) :=
          Nat.card_le_card_of_injective encR hencR_inj
      _ = ∑ r : Fin (b / 3 + 1), Nat.card {U : InvSub B K u // coinvRank U = r.val} :=
          Nat.card_sigma
  calc (Nat.card (InvSub B K u) : ℝ)
      ≤ ∑ r : Fin (b / 3 + 1), (Nat.card {U : InvSub B K u // coinvRank U = r.val} : ℝ) := by
        exact_mod_cast hsum_nat
    _ ≤ ∑ _ : Fin (b / 3 + 1), 2 * (3 : ℝ) ^ ((b - u) * (b / 3)) :=
        Finset.sum_le_sum (fun r _ => hper_r r)
    _ = ((b / 3 + 1 : ℕ) : ℝ) * (2 * (3 : ℝ) ^ ((b - u) * (b / 3))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((b : ℝ) + 1) * (2 * (3 : ℝ) ^ ((b - u) * (b / 3))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : b / 3 + 1 ≤ b + 1 := Nat.add_le_add_right (Nat.div_le_self b 3) 1
        exact_mod_cast this
    _ = 2 * ((b : ℝ) + 1) * (3 : ℝ) ^ ((b - u) * (b / 3)) := by ring

private lemma card_inv_submodules_le {B : Type} [Fintype B] [DecidableEq B]
    (K : Subgroup (Equiv.Perm B)) (hK : IsPGroup 3 K)
    (hnfp : ∀ b : B, 3 ≤ Nat.card (MulAction.orbit K b)) (u : ℕ) (hu : u ≤ Fintype.card B) :
    (Nat.card (InvSub B K u) : ℝ) ≤
      2 * ((Fintype.card B : ℝ) + 1) *
        (3 : ℝ) ^ (min ((Fintype.card B - u : ℕ) : ℝ) (u : ℝ) * ((Fintype.card B / 3 : ℕ) : ℝ)) := by
  have h1 := card_inv_submodules_primal_le K hK hnfp u hu
  have hdual_eq : Nat.card (InvSub B K u) = Nat.card (InvSub B K (Fintype.card B - u)) := by
    refine Nat.card_congr
      { toFun := fun U => ⟨perpSub U.1, perpSub_inv K U.1 U.2.1, by rw [finrank_perpSub, U.2.2]⟩
        invFun := fun W => ⟨perpSub W.1, perpSub_inv K W.1 W.2.1, by
          rw [finrank_perpSub, W.2.2]; omega⟩
        left_inv := fun U => Subtype.ext (perpSub_perpSub U.1)
        right_inv := fun W => Subtype.ext (perpSub_perpSub W.1) }
  have h2 := hdual_eq ▸ card_inv_submodules_primal_le K hK hnfp (Fintype.card B - u) (Nat.sub_le _ _)
  have hsub2 : Fintype.card B - (Fintype.card B - u) = u := Nat.sub_sub_self hu
  rw [hsub2] at h2
  by_cases hle : ((Fintype.card B - u : ℕ) : ℝ) ≤ (u : ℝ)
  · rw [min_eq_left hle]
    convert h1 using 2
    rw [← Real.rpow_natCast, Nat.cast_mul]
  · rw [min_eq_right (le_of_not_ge hle)]
    convert h2 using 2
    rw [← Real.rpow_natCast, Nat.cast_mul]

/- --- Part P3-4: Exact quadratic inequality and strong induction on W(m) --- -/

private lemma p3_quad_ineq {f b₁ b₂ k₁ xF xB : ℝ}
    (hf0 : 0 ≤ f) (hb10 : 0 ≤ b₁) (hb20 : 0 ≤ b₂)
    (hk10 : 0 ≤ k₁) (hk1 : k₁ ≤ b₁ / 3)
    (hxF0 : 0 ≤ xF) (hxF : xF ≤ f)
    (hxB0 : 0 ≤ xB) (hxB : xB ≤ b₁ + b₂) :
    k₁ * (b₁ / 3 - k₁) + b₂ ^ 2 / 27 + (b₁ / 3 - k₁) * (2 * b₂ / 9) +
      xF * (f - xF) + ((b₁ + b₂) / 3 + k₁ + 2 * b₂ / 9) * xF +
      min xB (b₁ + b₂ - xB) * ((b₁ + b₂) / 3) + (k₁ + 2 * b₂ / 9) * xB ≤
    (f + b₁ + b₂) ^ 2 / 3 := by
  set b := b₁ + b₂ with hb_def
  set dK := k₁ + 2 * b₂ / 9 with hdK_def
  have hdK_le : dK ≤ b / 3 := by dsimp only [b, dK]; linarith
  have hminB : min xB (b - xB) * (b / 3) + dK * xB ≤ b ^ 2 / 6 + dK * b / 2 := by
    by_cases h : xB ≤ b / 2
    · have hm : min xB (b - xB) = xB := min_eq_left (by linarith)
      rw [hm]
      have h0 : 0 ≤ b / 3 + dK := by dsimp only [b, dK]; linarith
      nlinarith
    · have hm : min xB (b - xB) = b - xB := min_eq_right (by linarith)
      rw [hm]
      nlinarith
  set uF := f - xF with huF_def
  set s₁ := b₁ / 3 - k₁ with hs1_def
  have huF0 : 0 ≤ uF := by dsimp only [uF]; linarith
  have hs10 : 0 ≤ s₁ := by dsimp only [s₁]; linarith
  have hb1_eq : b₁ = 3 * (k₁ + s₁) := by dsimp only [s₁]; ring
  have hf_eq : f = uF + xF := by dsimp only [uF]; ring
  have hmain : k₁ * s₁ + b₂ ^ 2 / 27 + s₁ * (2 * b₂ / 9) +
      xF * uF + (b / 3 + dK) * xF + (b ^ 2 / 6 + dK * b / 2) ≤ (f + b) ^ 2 / 3 := by
    have hdiff : 54 * ((f + b) ^ 2 / 3 - (k₁ * s₁ + b₂ ^ 2 / 27 + s₁ * (2 * b₂ / 9) +
        xF * uF + (b / 3 + dK) * xF + (b ^ 2 / 6 + dK * b / 2))) =
      9 * (uF - xF) ^ 2 + 9 * uF ^ 2 + 9 * xF ^ 2 + b₂ ^ 2 + 9 * b₂ * k₁ +
        24 * b₂ * s₁ + 36 * b₂ * uF + 6 * b₂ * xF + 27 * k₁ * s₁ + 108 * k₁ * uF +
        81 * s₁ ^ 2 + 108 * s₁ * uF + 54 * s₁ * xF := by
      dsimp only [b, dK]
      rw [hb1_eq, hf_eq]
      ring
    have hnn : 0 ≤ 9 * (uF - xF) ^ 2 + 9 * uF ^ 2 + 9 * xF ^ 2 + b₂ ^ 2 + 9 * b₂ * k₁ +
        24 * b₂ * s₁ + 36 * b₂ * uF + 6 * b₂ * xF + 27 * k₁ * s₁ + 108 * k₁ * uF +
        81 * s₁ ^ 2 + 108 * s₁ * uF + 54 * s₁ * xF := by
      positivity
    linarith
  have hfb : f + b₁ + b₂ = f + b := by dsimp only [b]; ring
  have hrew : (b₁ + b₂) / 3 + k₁ + 2 * b₂ / 9 = b / 3 + dK := by dsimp only [b, dK]; ring
  rw [hfb, hrew]
  linarith

private lemma wreathB_gen_bound {B : Type} [Fintype B] [DecidableEq B]
    (K : Subgroup (Equiv.Perm B)) (hK : IsPGroup 3 K)
    (hnfp : ∀ b : B, 3 ≤ Nat.card (MulAction.orbit K b))
    (dK : ℕ) (gK : Fin dK → K) (hgK : Subgroup.closure (Set.range (fun i => (gK i : K))) = ⊤)
    (HB : Subgroup (WreathEl B K)) (hHB_surj : HB.map (wreathPi K) = ⊤) :
    ∃ g : Fin (Fintype.card B / 3 + dK) → HB,
      Subgroup.closure (Set.range (fun i => (g i : WreathEl B K))) = HB := by
  classical
  let U : Submodule (ZMod 3) (B → ZMod 3) :=
    { carrier := {v | (⟨v, 1⟩ : WreathEl B K) ∈ HB}
      add_mem' := by
        intro v₁ v₂ h₁ h₂
        have hm := HB.mul_mem h₁ h₂
        have hadd : (⟨v₁, 1⟩ : WreathEl B K) * ⟨v₂, 1⟩ = ⟨v₁ + v₂, 1⟩ := by
          apply wreathEl_ext
          · funext x; change v₁ x + v₂ ((1 : Equiv.Perm B)⁻¹ x) = v₁ x + v₂ x; simp
          · exact mul_one 1
        rwa [hadd] at hm
      zero_mem' := HB.one_mem
      smul_mem' := by
        intro c v hv
        have hpow : (⟨v, 1⟩ : WreathEl B K) ^ c.val ∈ HB := HB.pow_mem hv c.val
        have hpow_eq : ∀ n : ℕ, (⟨v, 1⟩ : WreathEl B K) ^ n = ⟨(n : ZMod 3) • v, 1⟩ := by
          intro n
          induction n with
          | zero => apply wreathEl_ext
                    · ext b; change (0 : ZMod 3) = ((0 : ℕ) : ZMod 3) * v b; simp
                    · rfl
          | succ n ihn =>
            rw [pow_succ, ihn]
            apply wreathEl_ext
            · funext b; change (n : ZMod 3) * v b + v b = ((n + 1 : ℕ) : ZMod 3) * v b
              push_cast; ring
            · change (1 : K) * 1 = 1; exact mul_one 1
        rw [hpow_eq c.val, ZMod.natCast_zmod_val] at hpow
        exact hpow }
  have hUinv : ∀ (k : K) (u : B → ZMod 3), u ∈ U → permActVec k.1 u ∈ U := by
    intro k u hu
    have hk : k ∈ HB.map (wreathPi K) := by rw [hHB_surj]; trivial
    obtain ⟨a, haHB, ha_perm⟩ := hk
    have hconj : a * ⟨u, 1⟩ * a⁻¹ ∈ HB := HB.mul_mem (HB.mul_mem haHB hu) (HB.inv_mem haHB)
    have hcalc : a * ⟨u, 1⟩ * a⁻¹ = ⟨permActVec k.1 u, 1⟩ := by
      apply wreathEl_ext
      · funext b
        change (a.vec b + u (a.perm.1⁻¹ b)) + -(a.vec (a.perm.1 ((a.perm * 1).1⁻¹ b))) = u (k.1⁻¹ b)
        have h1 : a.perm = k := ha_perm
        rw [mul_one, h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; ring
      · change a.perm * 1 * a.perm⁻¹ = 1; simp
    rw [hcalc] at hconj; exact hconj
  obtain ⟨T, hTcard, hTspan⟩ := exists_K_gen_and_coinv_le K hK hnfp U hUinv
  let _ : DistribMulAction K (B → ZMod 3) :=
    { smul := fun k v => permActVec k.1 v
      one_smul := fun v => by funext x; change v ((1 : Equiv.Perm B)⁻¹ x) = v x; simp
      mul_smul := fun k₁ k₂ v => by
        funext x; change v ((k₁ * k₂).1⁻¹ x) = v (k₂.1⁻¹ (k₁.1⁻¹ x))
        rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply]
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  let _ : SMulCommClass K (ZMod 3) (B → ZMod 3) := ⟨fun _ _ _ => rfl⟩
  let Wspan : Submodule (ZMod 3) (B → ZMod 3) :=
    Submodule.span (ZMod 3) {x | ∃ (k : K) (u : U), u ∈ T ∧ x = permActVec k.1 u.1}
  have hW_eq_U : Wspan = U := by
    refine nakayama_pgroup hK U Wspan ?_ hUinv ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨k, u, _, rfl⟩; exact hUinv k u.1 u.2
    · intro k w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨k', u, huT, rfl⟩
        apply Submodule.subset_span
        refine ⟨k * k', u, huT, ?_⟩
        ext a; change u.1 (k'.1⁻¹ (k.1⁻¹ a)) = u.1 ((k * k').1⁻¹ a)
        rw [Subgroup.coe_mul, mul_inv_rev, Equiv.Perm.mul_apply]
      | zero => exact Wspan.zero_mem
      | add a b _ _ iha ihb => exact Wspan.add_mem iha ihb
      | smul c a _ iha => exact Wspan.smul_mem c iha
    · intro u hu
      obtain ⟨w, hwT, hdiff⟩ := hTspan u hu
      refine ⟨w, ?_, hdiff⟩
      have hsub : Submodule.span (ZMod 3) (Subtype.val '' (T : Set U)) ≤ Wspan := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hxT, rfl⟩
        exact Submodule.subset_span ⟨1, x, hxT, by ext a; simp [permActVec]⟩
      exact hsub hwT
  -- Pack T into Fin (Fintype.card B / 3) and lifts of gK into Fin dK
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let genU : Fin (Fintype.card B / 3) → HB := fun i =>
    if hi : i.val < T.card then ⟨⟨(eT ⟨i.val, hi⟩).1.1, 1⟩, (eT ⟨i.val, hi⟩).1.2⟩ else 1
  let liftK : Fin dK → HB := fun i =>
    let hmem : gK i ∈ HB.map (wreathPi K) := by rw [hHB_surj]; trivial
    ⟨hmem.choose, hmem.choose_spec.1⟩
  have hliftK_perm : ∀ i : Fin dK, (liftK i).1.perm = gK i := fun i =>
    (show gK i ∈ HB.map (wreathPi K) by rw [hHB_surj]; trivial).choose_spec.2
  let g : Fin (Fintype.card B / 3 + dK) → HB := fun i =>
    if hi : i.val < Fintype.card B / 3 then genU ⟨i.val, hi⟩
    else liftK ⟨i.val - Fintype.card B / 3, by omega⟩
  refine ⟨g, le_antisymm ((Subgroup.closure_le HB).mpr (by rintro _ ⟨i, rfl⟩; exact (g i).2)) ?_⟩
  let L := Subgroup.closure (Set.range (fun i => (g i : WreathEl B K)))
  have hL_liftK : ∀ i : Fin dK, (liftK i).1 ∈ L := by
    intro i
    refine Subgroup.subset_closure ⟨⟨Fintype.card B / 3 + i.val, by omega⟩, ?_⟩
    have hnot : ¬ (Fintype.card B / 3 + i.val < Fintype.card B / 3) := by omega
    simp only [g, dif_neg hnot]
    have hsub : Fintype.card B / 3 + i.val - Fintype.card B / 3 = i.val := by omega
    simp [hsub]
  have hL_map : L.map (wreathPi K) = ⊤ := by
    rw [eq_top_iff, ← hgK, Subgroup.closure_le]
    rintro k ⟨i, rfl⟩
    exact ⟨(liftK i).1, hL_liftK i, hliftK_perm i⟩
  have hL_U : ∀ u ∈ U, (⟨u, 1⟩ : WreathEl B K) ∈ L := by
    intro u hu
    rw [← hW_eq_U] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, u₀, hu₀T, rfl⟩
      have hu₀L : (⟨u₀.1, 1⟩ : WreathEl B K) ∈ L := by
        let j : Fin T.card := eT.symm ⟨u₀, hu₀T⟩
        have hjlt : j.val < Fintype.card B / 3 := lt_of_lt_of_le j.isLt hTcard
        refine Subgroup.subset_closure ⟨⟨j.val, by omega⟩, ?_⟩
        simp only [g, dif_pos hjlt, genU, dif_pos j.isLt]
        have heq : eT ⟨j.val, j.isLt⟩ = ⟨u₀, hu₀T⟩ := by simp [j]
        rw [heq]
      have hkL : k ∈ L.map (wreathPi K) := by rw [hL_map]; trivial
      obtain ⟨a, haL, haperm⟩ := hkL
      have hconj : a * ⟨u₀.1, 1⟩ * a⁻¹ ∈ L := L.mul_mem (L.mul_mem haL hu₀L) (L.inv_mem haL)
      have hcalc : a * ⟨u₀.1, 1⟩ * a⁻¹ = ⟨permActVec k.1 u₀.1, 1⟩ := by
        apply wreathEl_ext
        · funext b
          change (a.vec b + u₀.1 (a.perm.1⁻¹ b)) + -(a.vec (a.perm.1 ((a.perm * 1).1⁻¹ b))) =
            u₀.1 (k.1⁻¹ b)
          have h1 : a.perm = k := haperm
          rw [mul_one, h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; ring
        · change a.perm * 1 * a.perm⁻¹ = 1; simp
      rwa [hcalc] at hconj
    | zero => exact L.one_mem
    | add a b _ _ iha ihb =>
      have hadd : (⟨a, 1⟩ : WreathEl B K) * ⟨b, 1⟩ = ⟨a + b, 1⟩ := by
        apply wreathEl_ext
        · funext x; change a x + b ((1 : Equiv.Perm B)⁻¹ x) = a x + b x; simp
        · exact mul_one 1
      rw [← hadd]; exact L.mul_mem iha ihb
    | smul c a _ iha =>
      have hpow := L.pow_mem iha c.val
      have hpow_eq : ∀ n : ℕ, (⟨a, 1⟩ : WreathEl B K) ^ n = ⟨(n : ZMod 3) • a, 1⟩ := by
        intro n
        induction n with
        | zero => apply wreathEl_ext
                  · ext b; change (0 : ZMod 3) = ((0 : ℕ) : ZMod 3) * a b; simp
                  · rfl
        | succ n ihn =>
          rw [pow_succ, ihn]
          apply wreathEl_ext
          · funext b; change (n : ZMod 3) * a b + a b = ((n + 1 : ℕ) : ZMod 3) * a b
            push_cast; ring
          · change (1 : K) * 1 = 1; exact mul_one 1
      rw [hpow_eq c.val, ZMod.natCast_zmod_val] at hpow
      exact hpow
  intro x hxHB
  have hπx : x.perm ∈ L.map (wreathPi K) := by rw [hL_map]; trivial
  obtain ⟨y, hyL, hyperm⟩ := hπx
  have hdiff : x * y⁻¹ ∈ HB := HB.mul_mem hxHB (HB.inv_mem ((Subgroup.closure_le HB).mpr
    (by rintro _ ⟨i, rfl⟩; exact (g i).2) hyL))
  have hdiff_perm : (x * y⁻¹).perm = 1 := by
    change x.perm * y.perm⁻¹ = 1
    have hy' : y.perm = x.perm := hyperm
    rw [hy', mul_inv_cancel]
  have hdiff_U : (x * y⁻¹).vec ∈ U := by
    change (⟨(x * y⁻¹).vec, 1⟩ : WreathEl B K) ∈ HB
    have : (⟨(x * y⁻¹).vec, 1⟩ : WreathEl B K) = x * y⁻¹ := wreathEl_ext rfl hdiff_perm.symm
    rw [this]; exact hdiff
  have hdiff_L : x * y⁻¹ ∈ L := by
    have : (⟨(x * y⁻¹).vec, 1⟩ : WreathEl B K) = x * y⁻¹ := wreathEl_ext rfl hdiff_perm.symm
    rw [← this]; exact hL_U _ hdiff_U
  simpa [mul_assoc] using L.mul_mem hdiff_L hyL


/- --- Part P3-4b: Modular Tag Decomposition for W(q) --- -/

private abbrev FSet {q : ℕ} (tag : Fin q → Fin 3) := {x : Fin q // tag x = 0}
private abbrev B1Set {q : ℕ} (tag : Fin q → Fin 3) := {x : Fin q // tag x = 1}
private abbrev B2Set {q : ℕ} (tag : Fin q → Fin 3) := {x : Fin q // tag x = 2}
private abbrev BSet {q : ℕ} (tag : Fin q → Fin 3) := {x : Fin q // tag x ≠ 0}

private abbrev KTag {q : ℕ} (tag : Fin q → Fin 3) :=
  {K : Subgroup (W q) //
    ∀ x : Fin q,
      (if Nat.card (MulAction.orbit (K.map (W q).subtype) x) = 1 then (0 : Fin 3)
       else if Nat.card (MulAction.orbit (K.map (W q).subtype) x) = 3 then 1 else 2) = tag x}

private abbrev SubTag {q : ℕ} (tag : Fin q → Fin 3) :=
  {H : Subgroup (WreathEl (Fin q) (W q)) //
    (fun x : Fin q =>
      if Nat.card (MulAction.orbit ((H.map (wreathPi (W q))).map (W q).subtype) x) = 1 then (0 : Fin 3)
      else if Nat.card (MulAction.orbit ((H.map (wreathPi (W q))).map (W q).subtype) x) = 3 then 1 else 2) = tag}

private lemma KTag_fixF {q : ℕ} {tag : Fin q → Fin 3} (K : KTag tag) (k : K.1) (x : FSet tag) :
    k.1.1 x.1 = x.1 := by
  have hx := K.2 x.1
  rw [x.2] at hx
  have h1 : Nat.card (MulAction.orbit (K.1.map (W q).subtype) x.1) = 1 := by
    by_contra hne1
    rw [if_neg hne1] at hx
    split_ifs at hx <;> simp at hx
  have hsub : Subsingleton (MulAction.orbit (K.1.map (W q).subtype) x.1) :=
    Finite.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  have hmem : k.1.1 x.1 ∈ MulAction.orbit (K.1.map (W q).subtype) x.1 :=
    ⟨⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩, rfl⟩
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨k.1.1 x.1, hmem⟩ : MulAction.orbit (K.1.map (W q).subtype) x.1)
    ⟨x.1, MulAction.mem_orbit_self x.1⟩)

private lemma KTag_stab_tag {q : ℕ} {tag : Fin q → Fin 3} (K : KTag tag) (k : K.1) (x : Fin q) :
    tag (k.1.1 x) = tag x := by
  rw [← K.2 (k.1.1 x), ← K.2 x]
  have horb : MulAction.orbit (K.1.map (W q).subtype) (k.1.1 x) =
      MulAction.orbit (K.1.map (W q).subtype) x := by
    change MulAction.orbit (K.1.map (W q).subtype)
      ((⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩ : K.1.map (W q).subtype) • x) = _
    exact MulAction.orbit_smul _ x
  rw [horb]

private def resK_B1 {q : ℕ} {tag : Fin q → Fin 3} (K : KTag tag) :
    K.1 →* Equiv.Perm (B1Set tag) where
  toFun k :=
    { toFun := fun x => ⟨k.1.1 x.1, (KTag_stab_tag K k x.1).trans x.2⟩
      invFun := fun x => ⟨k.1.1⁻¹ x.1, (KTag_stab_tag K k⁻¹ x.1).trans x.2⟩
      left_inv := fun x => Subtype.ext (k.1.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (k.1.1.apply_symm_apply x.1) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

private def resK_B2 {q : ℕ} {tag : Fin q → Fin 3} (K : KTag tag) :
    K.1 →* Equiv.Perm (B2Set tag) where
  toFun k :=
    { toFun := fun x => ⟨k.1.1 x.1, (KTag_stab_tag K k x.1).trans x.2⟩
      invFun := fun x => ⟨k.1.1⁻¹ x.1, (KTag_stab_tag K k⁻¹ x.1).trans x.2⟩
      left_inv := fun x => Subtype.ext (k.1.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (k.1.1.apply_symm_apply x.1) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

private def resK_B {q : ℕ} {tag : Fin q → Fin 3} (K : KTag tag) :
    K.1 →* Equiv.Perm (BSet tag) where
  toFun k :=
    { toFun := fun x => ⟨k.1.1 x.1, by rw [KTag_stab_tag K k x.1]; exact x.2⟩
      invFun := fun x => ⟨k.1.1⁻¹ x.1, by intro h0; exact x.2 ((KTag_stab_tag K k⁻¹ x.1).symm.trans h0)⟩
      left_inv := fun x => Subtype.ext (k.1.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (k.1.1.apply_symm_apply x.1) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

private lemma resK_B_inj {q : ℕ} {tag : Fin q → Fin 3} (K : KTag tag) :
    Function.Injective (resK_B K) := by
  intro k₁ k₂ h
  apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
  by_cases hx0 : tag x = 0
  · rw [KTag_fixF K k₁ ⟨x, hx0⟩, KTag_fixF K k₂ ⟨x, hx0⟩]
  · exact congrArg (fun f : Equiv.Perm (BSet tag) => (f ⟨x, hx0⟩).1) h

private lemma resK_B12_inj {q : ℕ} {tag : Fin q → Fin 3} (K : KTag tag) :
    Function.Injective (MonoidHom.prod (resK_B1 K) (resK_B2 K)) := by
  intro k₁ k₂ h
  apply resK_B_inj K
  apply Equiv.ext; intro ⟨x, hx0⟩; apply Subtype.ext
  by_cases hx1 : tag x = 1
  · exact congrArg (fun p => (p.1 ⟨x, hx1⟩).1) h
  · have hx2 : tag x = 2 := Fin.ext (by have := (tag x).isLt; omega)
    exact congrArg (fun p => (p.2 ⟨x, hx2⟩).1) h

private noncomputable def eB2 {q : ℕ} (tag : Fin q → Fin 3) :
    B2Set tag ≃ Fin (Fintype.card (B2Set tag)) :=
  Fintype.equivFin (B2Set tag)

private lemma KTag_conj {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    ∃ (σ₁ : Equiv.Perm (B1Set tag)) (σ₂ : Equiv.Perm (Fin (Fintype.card (B2Set tag)))),
      (resK_B1 K).range.map (MulAut.conj σ₁).toMonoidHom ≤ D₀ 3 (B1Set tag) ∧
      ((resK_B2 K).range.map (eB2 tag).permCongrHom.toMonoidHom).map
        (MulAut.conj σ₂).toMonoidHom ≤ W (Fintype.card (B2Set tag)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hKp : IsPGroup 3 K.1 := (W_isPGroup q).to_subgroup K.1
  have h1p : IsPGroup 3 (resK_B1 K).range :=
    hKp.of_surjective (resK_B1 K).rangeRestrict (resK_B1 K).rangeRestrict_surjective
  have h1small : ∀ x : B1Set tag, Nat.card (MulAction.orbit (resK_B1 K).range x) < 3 ^ 2 := by
    intro x
    have hx := K.2 x.1
    rw [x.2] at hx
    have h3 : Nat.card (MulAction.orbit (K.1.map (W q).subtype) x.1) = 3 := by
      split_ifs at hx with h1 h3
      · simp at hx
      · exact h3
      · simp at hx
    have eOrb : MulAction.orbit (resK_B1 K).range x ≃
        MulAction.orbit (K.1.map (W q).subtype) x.1 :=
      { toFun := fun y => ⟨y.1.1, by
          obtain ⟨⟨_, k, rfl⟩, hy⟩ := y.2
          exact ⟨⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩, congrArg Subtype.val hy⟩⟩
        invFun := fun y => ⟨⟨y.1, by
          obtain ⟨⟨_, k, hk, rfl⟩, hy⟩ := y.2
          have hy' : k.1 x.1 = y.1 := hy
          rw [← hy']; exact (KTag_stab_tag K ⟨k, hk⟩ x.1).trans x.2⟩, by
          obtain ⟨⟨_, k, hk, rfl⟩, hy⟩ := y.2
          exact ⟨⟨resK_B1 K ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩⟩, Subtype.ext hy⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eOrb, h3]; norm_num
  obtain ⟨σ₁, hσ₁⟩ := small_orbit_conj (resK_B1 K).range h1p h1small
  have h2p : IsPGroup 3 ((resK_B2 K).range.map (eB2 tag).permCongrHom.toMonoidHom) :=
    (hKp.of_surjective (resK_B2 K).rangeRestrict (resK_B2 K).rangeRestrict_surjective).map _
  obtain ⟨Q, hQ⟩ := h2p.exists_le_sylow
  obtain ⟨P₀, hP₀⟩ := W_sylow (Fintype.card (B2Set tag))
  obtain ⟨σ₂, hσ₂⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin (Fintype.card (B2Set tag)))) Q P₀
  refine ⟨σ₁, σ₂, hσ₁, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hyQ : y ∈ (Q : Subgroup (Equiv.Perm (Fin (Fintype.card (B2Set tag))))) := hQ hy
  have hyP : σ₂ * y * σ₂⁻¹ ∈ (P₀ : Subgroup (Equiv.Perm (Fin (Fintype.card (B2Set tag))))) := by
    rw [← hσ₂, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    convert hyQ using 1
    simp [MulAut.smul_def, MulAut.conj_apply]
    try group
  rwa [hP₀] at hyP

private noncomputable def σ₁Of {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    Equiv.Perm (B1Set tag) := (KTag_conj tag K).choose

private noncomputable def σ₂Of {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    Equiv.Perm (Fin (Fintype.card (B2Set tag))) := (KTag_conj tag K).choose_spec.choose

private noncomputable def φKOf {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    K.1 →* D₀ 3 (B1Set tag) × W (Fintype.card (B2Set tag)) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  { toFun := fun k =>
      (⟨MulAut.conj (σ₁Of tag K) (resK_B1 K k),
        (KTag_conj tag K).choose_spec.choose_spec.1 ⟨resK_B1 K k, ⟨k, rfl⟩, rfl⟩⟩,
       ⟨MulAut.conj (σ₂Of tag K) ((eB2 tag).permCongrHom (resK_B2 K k)),
        (KTag_conj tag K).choose_spec.choose_spec.2
          ⟨(eB2 tag).permCongrHom (resK_B2 K k), ⟨resK_B2 K k, ⟨k, rfl⟩, rfl⟩, rfl⟩⟩)
    map_one' := by ext <;> simp
    map_mul' := fun _ _ => by ext <;> simp }

private lemma φKOf_inj {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    Function.Injective (φKOf tag K) := by
  intro a c h
  apply resK_B12_inj K
  apply Prod.ext
  · exact (MulAut.conj (σ₁Of tag K)).injective (congrArg (fun p => p.1.1) h)
  · exact (eB2 tag).permCongrHom.injective ((MulAut.conj (σ₂Of tag K)).injective
      (congrArg (fun p => p.2.1) h))

private noncomputable def K'Of {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    Subgroup (D₀ 3 (B1Set tag) × W (Fintype.card (B2Set tag))) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  (φKOf tag K).range

private noncomputable def K₁Of {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    Subgroup (D₀ 3 (B1Set tag)) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  (K'Of tag K).comap (MonoidHom.inl (D₀ 3 (B1Set tag)) (W (Fintype.card (B2Set tag))))

private noncomputable def toSubmodD₀ {α : Type} [Fintype α] [DecidableEq α]
    (U : Subgroup (D₀ 3 α)) : Submodule (ZMod 3) (Fin (Fintype.card α / 3) → ZMod 3) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  { carrier := {w | (D₀_equiv 3 α).symm (Multiplicative.ofAdd w) ∈ U}
    add_mem' := fun {a c} ha hc => by
      change (D₀_equiv 3 α).symm (Multiplicative.ofAdd (a + c)) ∈ U
      rw [ofAdd_add, map_mul]; exact U.mul_mem ha hc
    zero_mem' := by
      change (D₀_equiv 3 α).symm (Multiplicative.ofAdd 0) ∈ U
      rw [ofAdd_zero, map_one]; exact U.one_mem
    smul_mem' := fun c {x} hx => by
      change (D₀_equiv 3 α).symm (Multiplicative.ofAdd (c • x)) ∈ U
      have hns : c.val • x = c • x := by
        ext i; change c.val • x i = c * x i; rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      rw [← hns, ofAdd_nsmul, map_pow]; exact U.pow_mem hx c.val }

private noncomputable def k₁Of {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) : ℕ :=
  Module.finrank (ZMod 3) (toSubmodD₀ (K₁Of tag K))

private lemma k₁Of_le {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    k₁Of tag K ≤ Fintype.card (B1Set tag) / 3 := by
  have := Submodule.finrank_le (toSubmodD₀ (K₁Of tag K))
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this

private lemma K₂Of_large {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    ∀ y : Fin (Fintype.card (B2Set tag)),
      3 ^ 2 ≤ Nat.card (MulAction.orbit
        (((K'Of tag K).map (MonoidHom.snd _ _)).map (W (Fintype.card (B2Set tag))).subtype) y) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro y
  let x : B2Set tag := (eB2 tag).symm ((σ₂Of tag K)⁻¹ y)
  have hx := K.2 x.1
  rw [x.2] at hx
  have hne1 : Nat.card (MulAction.orbit (K.1.map (W q).subtype) x.1) ≠ 1 := by
    intro h1; rw [if_pos h1] at hx; simp at hx
  have hne3 : Nat.card (MulAction.orbit (K.1.map (W q).subtype) x.1) ≠ 3 := by
    intro h3; rw [if_neg hne1, if_pos h3] at hx; simp at hx
  obtain ⟨e, he⟩ := ((W_isPGroup q).to_subgroup K.1 |>.map (W q).subtype).card_orbit x.1
  have hge9 : 3 ^ 2 ≤ Nat.card (MulAction.orbit (K.1.map (W q).subtype) x.1) := by
    rw [he] at hne1 hne3 ⊢
    have he2 : 2 ≤ e := by
      by_contra hlt; interval_cases e <;> simp_all
    exact Nat.pow_le_pow_right (by decide) he2
  have eOrb : MulAction.orbit (K.1.map (W q).subtype) x.1 ≃
      MulAction.orbit
        (((K'Of tag K).map (MonoidHom.snd _ _)).map (W (Fintype.card (B2Set tag))).subtype) y :=
    { toFun := fun z => ⟨σ₂Of tag K ((eB2 tag) ⟨z.1, by
          obtain ⟨⟨_, k, hk, rfl⟩, hz⟩ := z.2
          have hz' : k.1 x.1 = z.1 := hz
          rw [← hz']; exact (KTag_stab_tag K ⟨k, hk⟩ x.1).trans x.2⟩), by
        obtain ⟨⟨_, k, hk, rfl⟩, hz⟩ := z.2
        have hz' : k.1 x.1 = z.1 := hz
        refine ⟨⟨(φKOf tag K ⟨k, hk⟩).2.1, ?_⟩, ?_⟩
        · exact ⟨(φKOf tag K ⟨k, hk⟩).2, ⟨φKOf tag K ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, rfl⟩, rfl⟩
        · change (σ₂Of tag K * ((eB2 tag).permCongrHom (resK_B2 K ⟨k, hk⟩)) * (σ₂Of tag K)⁻¹) y = _
          simp only [Equiv.Perm.mul_apply, Equiv.permCongrHom, MulEquiv.coe_mk, Equiv.permCongr_apply]
          apply congrArg (σ₂Of tag K); apply congrArg (eB2 tag); apply Subtype.ext
          exact hz'⟩
      invFun := fun z => ⟨((eB2 tag).symm ((σ₂Of tag K)⁻¹ z.1)).1, by
        obtain ⟨⟨val, ⟨w, ⟨⟨d, w'⟩, ⟨k, hk⟩, h2⟩, hweq⟩⟩, hz⟩ := z.2
        refine ⟨⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩, ?_⟩
        have hw' : w' = w := h2
        have hfk : (φKOf tag K k).2 = w' := congrArg Prod.snd hk
        have hval : val = (φKOf tag K k).2.1 := by
          rw [← hweq]; change w.1 = (φKOf tag K k).2.1; rw [← hw', hfk]
        have hz' : val y = z.1 := hz
        rw [← hz', hval]
        change k.1.1 x.1 = ((eB2 tag).symm ((σ₂Of tag K)⁻¹
          ((σ₂Of tag K * (eB2 tag).permCongrHom (resK_B2 K k) * (σ₂Of tag K)⁻¹) y))).1
        simp [x, Equiv.permCongrHom, resK_B2]⟩
      left_inv := fun z => by ext; simp
      right_inv := fun z => by ext; simp }
  rw [← Nat.card_congr eOrb]; exact hge9

private lemma KTag_gen_bound {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    ∃ gK : Fin (k₁Of tag K + 2 * (Fintype.card (B2Set tag) / 9)) → K.1,
      Subgroup.closure (Set.range (fun i => (gK i : K.1))) = ⊤ := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let b₁ := Fintype.card (B1Set tag)
  let b₂ := Fintype.card (B2Set tag)
  let K' := K'Of tag K
  let K₁ := K₁Of tag K
  let K₂ : Subgroup (W b₂) := K'.map (MonoidHom.snd _ _)
  have hK₂p : IsPGroup 3 (K₂.map (W b₂).subtype) :=
    ((W_isPGroup b₂).to_subgroup K₂).map (W b₂).subtype
  obtain ⟨T₂, hT₂card, hT₂gen⟩ := pgroup_gen_of_large_orbits (p := 3)
    (K₂.map (W b₂).subtype) hK₂p (K₂Of_large tag K)
  rw [Fintype.card_fin] at hT₂card
  let M₁ := toSubmodD₀ K₁
  let bas : Module.Basis (Fin (k₁Of tag K)) (ZMod 3) M₁ := Module.finBasis (ZMod 3) M₁
  have hlift_K' : ∀ p ∈ K', ∃ k : K.1, φKOf tag K k = p := fun _ hp => hp
  let gen1 : Fin (k₁Of tag K) → K.1 := fun i =>
    let d : D₀ 3 (B1Set tag) := (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd (bas i).1)
    (hlift_K' (d, 1) (bas i).2).choose
  let eT₂ : Fin T₂.card ≃ T₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe T₂)).symm
  have hT₂_lift : ∀ i : Fin T₂.card, ∃ k : K.1, (φKOf tag K k).2.1 = (eT₂ i).1.1 := by
    intro i
    obtain ⟨w, ⟨⟨d, w'⟩, ⟨k, hk⟩, h2⟩, hweq⟩ := (eT₂ i).1.2
    refine ⟨k, ?_⟩
    have hw' : w' = w := h2
    have hfk : (φKOf tag K k).2 = w' := congrArg Prod.snd hk
    rw [hfk, hw']; exact hweq
  let gen2 : Fin (2 * (b₂ / 9)) → K.1 := fun i =>
    if hi : i.val < T₂.card then (hT₂_lift ⟨i.val, hi⟩).choose else 1
  let gK : Fin (k₁Of tag K + 2 * (b₂ / 9)) → K.1 := fun i =>
    if hi : i.val < k₁Of tag K then gen1 ⟨i.val, hi⟩
    else gen2 ⟨i.val - k₁Of tag K, by omega⟩
  refine ⟨gK, ?_⟩
  let L := Subgroup.closure (Set.range gK)
  rw [eq_top_iff]
  intro k _
  have hL_map2 : (L.map ((MonoidHom.snd _ _).comp (φKOf tag K))).map (W b₂).subtype =
      K₂.map (W b₂).subtype := by
    apply le_antisymm
    · rintro _ ⟨w, ⟨k', _, rfl⟩, rfl⟩
      exact ⟨(φKOf tag K k').2, ⟨φKOf tag K k', ⟨k', rfl⟩, rfl⟩, rfl⟩
    · intro x hx
      have hmem : (⟨x, hx⟩ : K₂.map (W b₂).subtype) ∈
          Subgroup.closure (T₂ : Set (K₂.map (W b₂).subtype)) := by rw [hT₂gen]; trivial
      have hT₂_in : ∀ y ∈ T₂, y.1 ∈ (L.map ((MonoidHom.snd _ _).comp (φKOf tag K))).map (W b₂).subtype := by
        intro y hyT₂
        let j : Fin T₂.card := eT₂.symm ⟨y, hyT₂⟩
        have hjlt : j.val < 2 * (b₂ / 9) := lt_of_lt_of_le j.isLt hT₂card
        have hmemL : gen2 ⟨j.val, hjlt⟩ ∈ L := by
          refine Subgroup.subset_closure ⟨⟨k₁Of tag K + j.val, by omega⟩, ?_⟩
          have hnot : ¬ (k₁Of tag K + j.val < k₁Of tag K) := by omega
          simp only [gK, dif_neg hnot]
          have hsub : k₁Of tag K + j.val - k₁Of tag K = j.val := by omega
          simp [hsub]
        refine ⟨(φKOf tag K (gen2 ⟨j.val, hjlt⟩)).2, ⟨gen2 ⟨j.val, hjlt⟩, hmemL, rfl⟩, ?_⟩
        simp only [gen2, dif_pos j.isLt]
        have hspec := (hT₂_lift ⟨j.val, j.isLt⟩).choose_spec
        have heq : (eT₂ ⟨j.val, j.isLt⟩).1 = y := by simp [j]
        simpa [heq] using hspec
      have hcl : ∀ z : K₂.map (W b₂).subtype,
          z ∈ Subgroup.closure (T₂ : Set (K₂.map (W b₂).subtype)) →
          z.1 ∈ (L.map ((MonoidHom.snd _ _).comp (φKOf tag K))).map (W b₂).subtype := by
        intro z hz
        induction hz using Subgroup.closure_induction with
        | mem y hy => exact hT₂_in y hy
        | one => exact Subgroup.one_mem _
        | mul a c _ _ iha ihc => exact Subgroup.mul_mem _ iha ihc
        | inv a _ iha => exact Subgroup.inv_mem _ iha
      exact hcl ⟨x, hx⟩ hmem
  have hL_K₁ : ∀ (d : D₀ 3 (B1Set tag)) (hd : (d, 1) ∈ K'),
      (hlift_K' (d, 1) hd).choose ∈ L := by
    intro d hd
    let v : Fin (b₁ / 3) → ZMod 3 := Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) d)
    have hvM : v ∈ M₁ := by
      change (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd v) ∈ K₁
      have heq : (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd v) = d := by simp [v]
      rw [heq]; exact hd
    have hrepr : (⟨v, hvM⟩ : M₁) = ∑ i : Fin (k₁Of tag K), (bas.repr ⟨v, hvM⟩ i) • bas i :=
      (bas.sum_repr ⟨v, hvM⟩).symm
    have hsum_in_L : ∀ (s : Finset (Fin (k₁Of tag K))) (c : Fin (k₁Of tag K) → ZMod 3),
        ∃ l ∈ L, φKOf tag K l = ((D₀_equiv 3 (B1Set tag)).symm
          (Multiplicative.ofAdd (∑ i ∈ s, c i • (bas i).1)), 1) := by
      intro s c
      induction s using Finset.induction with
      | empty => refine ⟨1, L.one_mem, ?_⟩; ext <;> simp
      | insert i s his ihs =>
        obtain ⟨l₁, hl₁L, hl₁φ⟩ := ihs
        have hgen1L : gen1 i ∈ L :=
          Subgroup.subset_closure ⟨⟨i.val, by omega⟩, by simp [gK, i.isLt]⟩
        have hgen1φ : φKOf tag K (gen1 i) =
            ((D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd (bas i).1), 1) :=
          (hlift_K' _ (bas i).2).choose_spec
        refine ⟨(gen1 i) ^ (c i).val * l₁, L.mul_mem (L.pow_mem hgen1L _) hl₁L, ?_⟩
        rw [map_mul, map_pow, hgen1φ, hl₁φ, Finset.sum_insert his]
        apply Prod.ext
        · change ((D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd (bas i).1)) ^ (c i).val *
            (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd (∑ j ∈ s, c j • (bas j).1)) =
            (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd (c i • (bas i).1 + ∑ j ∈ s, c j • (bas j).1))
          rw [← map_pow, ← map_mul, ← ofAdd_nsmul, ← ofAdd_add]
          congr 2
          have hns : (c i).val • (bas i).1 = c i • (bas i).1 := by
            ext a; change (c i).val • (bas i).1 a = c i * (bas i).1 a
            rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
          rw [hns]
        · simp
    obtain ⟨l, hlL, hlφ⟩ := hsum_in_L Finset.univ (bas.repr ⟨v, hvM⟩)
    have hsum_eq : (∑ i : Fin (k₁Of tag K), bas.repr ⟨v, hvM⟩ i • (bas i).1) = v := by
      have hval := congrArg Subtype.val hrepr
      rw [AddSubmonoidClass.coe_finset_sum] at hval
      exact hval.symm
    rw [hsum_eq] at hlφ
    have hd_eq : (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd v) = d := by simp [v]
    rw [hd_eq] at hlφ
    have hsame : l = (hlift_K' (d, 1) hd).choose :=
      φKOf_inj tag K (hlφ.trans (hlift_K' (d, 1) hd).choose_spec.symm)
    rwa [← hsame]
  have h2mem : (φKOf tag K k).2.1 ∈ (L.map ((MonoidHom.snd _ _).comp (φKOf tag K))).map (W b₂).subtype := by
    rw [hL_map2]
    exact ⟨(φKOf tag K k).2, ⟨φKOf tag K k, ⟨k, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨w, ⟨l, hlL, hl2⟩, hweq⟩ := h2mem
  have hdiff_2 : (φKOf tag K (k * l⁻¹)).2 = 1 := by
    rw [map_mul, map_inv]
    change (φKOf tag K k).2 * (φKOf tag K l).2⁻¹ = 1
    have hlw : (φKOf tag K l).2 = (φKOf tag K k).2 := Subtype.ext (by
      have h1 : (φKOf tag K l).2 = w := hl2
      rw [h1]; exact hweq)
    rw [hlw, mul_inv_cancel]
  have hdiff_K' : ((φKOf tag K (k * l⁻¹)).1, 1) ∈ K' := by
    have : ((φKOf tag K (k * l⁻¹)).1, 1) = φKOf tag K (k * l⁻¹) := Prod.ext rfl hdiff_2.symm
    rw [this]; exact ⟨k * l⁻¹, rfl⟩
  have hdiff_L : k * l⁻¹ ∈ L := by
    have h1 := hL_K₁ (φKOf tag K (k * l⁻¹)).1 hdiff_K'
    have hsame : (hlift_K' ((φKOf tag K (k * l⁻¹)).1, 1) hdiff_K').choose = k * l⁻¹ :=
      φKOf_inj tag K ((hlift_K' _ hdiff_K').choose_spec.trans (Prod.ext rfl hdiff_2.symm))
    rwa [hsame] at h1
  simpa [mul_assoc] using L.mul_mem hdiff_L hlL

private lemma card_KTag_rank_le {q : ℕ} (tag : Fin q → Fin 3)
    (k₁ : Fin (Fintype.card (B1Set tag) / 3 + 1)) :
    (Nat.card {K : KTag tag // k₁Of tag K = k₁.val} : ℝ) ≤
      ((Fintype.card (B1Set tag)).factorial : ℝ) * ((Fintype.card (B2Set tag)).factorial : ℝ) *
        (2 * (3 : ℝ) ^ (k₁.val * (Fintype.card (B1Set tag) / 3 - k₁.val))) *
        (Nat.card (Subgroup (W (Fintype.card (B2Set tag)))) : ℝ) *
        (3 : ℝ) ^ ((Fintype.card (B1Set tag) / 3 - k₁.val) * (2 * (Fintype.card (B2Set tag) / 9))) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let b₁ := Fintype.card (B1Set tag)
  let b₂ := Fintype.card (B2Set tag)
  let K₂Large := {L : Subgroup (W (Fintype.card (B2Set tag))) //
    ∀ y : Fin (Fintype.card (B2Set tag)), 3 ^ 2 ≤ Nat.card (MulAction.orbit (L.map (W (Fintype.card (B2Set tag))).subtype) y)}
  let M₁Rank := {M : Submodule (ZMod 3) (Fin (b₁ / 3) → ZMod 3) //
    Module.finrank (ZMod 3) M = k₁.val}
  let fromSubmod (M : M₁Rank) : Subgroup (D₀ 3 (B1Set tag)) :=
    { carrier := {d | Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) d) ∈ M.1}
      mul_mem' := fun {a c} ha hc => by
        change Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) (a * c)) ∈ M.1
        rw [map_mul, toAdd_mul]; exact M.1.add_mem ha hc
      one_mem' := by
        change Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) 1) ∈ M.1
        rw [map_one, toAdd_one]; exact M.1.zero_mem
      inv_mem' := fun {a} ha => by
        change Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) a⁻¹) ∈ M.1
        rw [map_inv, toAdd_inv]; exact M.1.neg_mem ha }
  let K'Fib (M : M₁Rank) (L : K₂Large) :=
    {K' : Subgroup (D₀ 3 (B1Set tag) × W (Fintype.card (B2Set tag))) //
      K' ⊓ (MonoidHom.snd (D₀ 3 (B1Set tag)) (W (Fintype.card (B2Set tag)))).ker = (fromSubmod M).map (MonoidHom.inl _ _) ∧
      K'.map (MonoidHom.snd (D₀ 3 (B1Set tag)) (W (Fintype.card (B2Set tag)))) = L.1}
  let encK : {K : KTag tag // k₁Of tag K = k₁.val} →
      Equiv.Perm (B1Set tag) × Equiv.Perm (Fin b₂) ×
        (Σ M : M₁Rank, Σ L : K₂Large, K'Fib M L) := fun K =>
    let M : M₁Rank := ⟨toSubmodD₀ (K₁Of tag K.1), K.2⟩
    let L : K₂Large :=
      ⟨(K'Of tag K.1).map (MonoidHom.snd (D₀ 3 (B1Set tag)) (W (Fintype.card (B2Set tag)))),
       K₂Of_large tag K.1⟩
    (σ₁Of tag K.1, σ₂Of tag K.1, ⟨M, ⟨L, ⟨K'Of tag K.1, by
      constructor
      · ext ⟨d, w⟩
        simp only [Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_map]
        constructor
        · rintro ⟨hmem, hw⟩
          have hw1 : w = 1 := hw
          subst hw1
          refine ⟨d, ?_, rfl⟩
          change (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd
            (Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) d))) ∈ K₁Of tag K.1
          have : (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd
            (Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) d))) = d := by simp
          rw [this]; exact hmem
        · rintro ⟨d', hd', hdeq⟩
          have h1 : d' = d := congrArg Prod.fst hdeq
          have h2 : (1 : W (Fintype.card (B2Set tag))) = w := congrArg Prod.snd hdeq
          subst h1; subst h2
          refine ⟨?_, rfl⟩
          have : (D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd
            (Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) d'))) = d' := by simp
          rw [← this]; exact hd'
      · rfl⟩⟩⟩)
  have hencK_inj : Function.Injective encK := by
    intro A C h
    have hσ₁ : σ₁Of tag A.1 = σ₁Of tag C.1 := congrArg Prod.fst h
    have hσ₂ : σ₂Of tag A.1 = σ₂Of tag C.1 := congrArg (fun p => p.2.1) h
    have hK'eq : K'Of tag A.1 = K'Of tag C.1 := by
      have : ∀ (M₁ M₂ : M₁Rank) (L₁ L₂ : K₂Large) (x₁ : K'Fib M₁ L₁) (x₂ : K'Fib M₂ L₂),
          (⟨M₁, ⟨L₁, x₁⟩⟩ : Σ M : M₁Rank, Σ L : K₂Large, K'Fib M L) = ⟨M₂, ⟨L₂, x₂⟩⟩ →
          x₁.1 = x₂.1 := by
        rintro M₁ _ L₁ _ x₁ x₂ heq; cases heq; rfl
      exact this _ _ _ _ _ _ (congrArg (fun p => p.2.2) h)
    have hle : ∀ (X Y : KTag tag), σ₁Of tag X = σ₁Of tag Y → σ₂Of tag X = σ₂Of tag Y →
        K'Of tag X = K'Of tag Y → X.1 ≤ Y.1 := by
      intro X Y hs1 hs2 hk' x hxX
      have hmem : φKOf tag X ⟨x, hxX⟩ ∈ K'Of tag Y := by rw [← hk']; exact ⟨⟨x, hxX⟩, rfl⟩
      obtain ⟨⟨y, hyY⟩, hy_eq⟩ := hmem
      have h1 : (MulAut.conj (σ₁Of tag Y)) (resK_B1 Y ⟨y, hyY⟩) =
          (MulAut.conj (σ₁Of tag X)) (resK_B1 X ⟨x, hxX⟩) := congrArg (fun p => p.1.1) hy_eq
      have h2 : (MulAut.conj (σ₂Of tag Y)) ((eB2 tag).permCongrHom (resK_B2 Y ⟨y, hyY⟩)) =
          (MulAut.conj (σ₂Of tag X)) ((eB2 tag).permCongrHom (resK_B2 X ⟨x, hxX⟩)) :=
        congrArg (fun p => p.2.1) hy_eq
      rw [hs1] at h1; rw [hs2] at h2
      have h1' : resK_B1 Y ⟨y, hyY⟩ = resK_B1 X ⟨x, hxX⟩ :=
        (MulAut.conj (σ₁Of tag Y)).injective h1
      have h2' : resK_B2 Y ⟨y, hyY⟩ = resK_B2 X ⟨x, hxX⟩ :=
        (eB2 tag).permCongrHom.injective ((MulAut.conj (σ₂Of tag Y)).injective h2)
      have hxy : y = x := by
        apply Subtype.ext; apply Equiv.ext; intro a
        by_cases ha0 : tag a = 0
        · rw [KTag_fixF Y ⟨y, hyY⟩ ⟨a, ha0⟩, KTag_fixF X ⟨x, hxX⟩ ⟨a, ha0⟩]
        · by_cases ha1 : tag a = 1
          · exact congrArg (fun f : Equiv.Perm (B1Set tag) => (f ⟨a, ha1⟩).1) h1'
          · have ha2 : tag a = 2 := Fin.ext (by have := (tag a).isLt; omega)
            exact congrArg (fun f : Equiv.Perm (B2Set tag) => (f ⟨a, ha2⟩).1) h2'
      rwa [← hxy]
    exact Subtype.ext (Subtype.ext (le_antisymm
      (hle A.1 C.1 hσ₁ hσ₂ hK'eq) (hle C.1 A.1 hσ₁.symm hσ₂.symm hK'eq.symm)))
  have hfib_le : ∀ (M : M₁Rank) (L : K₂Large),
      Nat.card (K'Fib M L) ≤ 3 ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))) := by
    intro M L
    have hLp : IsPGroup 3 (L.1.map (W b₂).subtype) :=
      ((W_isPGroup b₂).to_subgroup L.1).map (W b₂).subtype
    obtain ⟨T₂, hT₂card, hT₂gen⟩ := pgroup_gen_of_large_orbits (p := 3)
      (L.1.map (W b₂).subtype) hLp L.2
    rw [Fintype.card_fin] at hT₂card
    let eT₂ : Fin T₂.card ≃ T₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe T₂)).symm
    let gL : Fin (2 * (b₂ / 9)) → L.1 := fun i =>
      if hi : i.val < T₂.card then
        let x := (eT₂ ⟨i.val, hi⟩).1
        ⟨x.2.choose, x.2.choose_spec.1⟩
      else 1
    have hgL : Subgroup.closure (Set.range (fun i => (gL i : W b₂))) = L.1 := by
      apply le_antisymm
      · exact (Subgroup.closure_le L.1).mpr (by rintro _ ⟨i, rfl⟩; exact (gL i).2)
      · intro w hw
        have hmem : (⟨w.1, ⟨w, hw, rfl⟩⟩ : L.1.map (W b₂).subtype) ∈
            Subgroup.closure (T₂ : Set (L.1.map (W b₂).subtype)) := by rw [hT₂gen]; trivial
        have hcl : ∀ z : L.1.map (W b₂).subtype,
            z ∈ Subgroup.closure (T₂ : Set (L.1.map (W b₂).subtype)) →
            z.1 ∈ (Subgroup.closure (Set.range (fun i => (gL i : W b₂)))).map (W b₂).subtype := by
          intro z hz
          induction hz using Subgroup.closure_induction with
          | mem y hyT₂ =>
            let j : Fin T₂.card := eT₂.symm ⟨y, hyT₂⟩
            have hjlt : j.val < 2 * (b₂ / 9) := lt_of_lt_of_le j.isLt hT₂card
            refine ⟨(gL ⟨j.val, hjlt⟩ : W b₂), Subgroup.subset_closure ⟨⟨j.val, hjlt⟩, rfl⟩, ?_⟩
            simp only [gL, dif_pos j.isLt]
            have heq : (eT₂ ⟨j.val, j.isLt⟩).1 = y := by simp [j]
            have hspec := (eT₂ ⟨j.val, j.isLt⟩).1.2.choose_spec.2
            simpa [heq] using hspec
          | one => exact Subgroup.one_mem _
          | mul a c _ _ iha ihc => exact Subgroup.mul_mem _ iha ihc
          | inv a _ iha => exact Subgroup.inv_mem _ iha
        obtain ⟨w', hw'cl, hweq⟩ := hcl ⟨w.1, ⟨w, hw, rfl⟩⟩ hmem
        have : w' = w := Subtype.ext hweq
        rwa [← this]
    have hcf := card_subgroups_fiber_le (MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂))
      ((fromSubmod M).map (MonoidHom.inl _ _)) L.1 (2 * (b₂ / 9)) gL hgL
    have hker_card : Nat.card ((MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂)).ker ⧸
        ((fromSubmod M).map (MonoidHom.inl _ _)).subgroupOf
          (MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂)).ker) = 3 ^ (b₁ / 3 - k₁.val) := by
      let eKer : (MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂)).ker ≃* D₀ 3 (B1Set tag) :=
        { toFun := fun p => p.1.1
          invFun := fun d => ⟨(d, 1), rfl⟩
          left_inv := fun ⟨⟨d, w⟩, hw⟩ => by have hw1 : w = 1 := hw; subst hw1; rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      have hcard_mul := (((fromSubmod M).map (MonoidHom.inl _ _)).subgroupOf
        (MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂)).ker).card_mul_index
      have hsub_card : Nat.card (((fromSubmod M).map (MonoidHom.inl _ _)).subgroupOf
          (MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂)).ker) = 3 ^ k₁.val := by
        have eSub : (((fromSubmod M).map (MonoidHom.inl _ _)).subgroupOf
            (MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂)).ker) ≃ M.1 :=
          { toFun := fun x => ⟨Multiplicative.toAdd (D₀_equiv 3 (B1Set tag) x.1.1.1), by
              obtain ⟨d, hd, hdeq⟩ := x.2
              have h1 : d = x.1.1.1 := congrArg Prod.fst hdeq
              rw [← h1]; exact hd⟩
            invFun := fun v => ⟨⟨((D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd v.1), 1), rfl⟩,
              ⟨(D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd v.1), by
                change Multiplicative.toAdd (D₀_equiv 3 (B1Set tag)
                  ((D₀_equiv 3 (B1Set tag)).symm (Multiplicative.ofAdd v.1))) ∈ M.1
                simp [v.2], rfl⟩⟩
            left_inv := fun ⟨⟨⟨d, w⟩, hw⟩, hx⟩ => by
              have hw1 : w = 1 := hw; subst hw1; apply Subtype.ext; apply Subtype.ext; simp
            right_inv := fun v => by apply Subtype.ext; simp }
        rw [Nat.card_congr eSub, Nat.card_eq_fintype_card,
          Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, M.2]
      have htot_card : Nat.card (MonoidHom.snd (D₀ 3 (B1Set tag)) (W b₂)).ker = 3 ^ (b₁ / 3) := by
        rw [Nat.card_congr eKer.toEquiv, D₀_card]
      have hk1le : k₁.val ≤ b₁ / 3 := Nat.lt_succ_iff.mp k₁.2
      have hpow_split : 3 ^ (b₁ / 3) = 3 ^ k₁.val * 3 ^ (b₁ / 3 - k₁.val) := by
        rw [← pow_add, Nat.add_sub_cancel' hk1le]
      rw [hsub_card, htot_card, hpow_split] at hcard_mul
      have hidx := Nat.eq_of_mul_eq_mul_left (by positivity) hcard_mul
      simpa only [Subgroup.index] using hidx
    rw [hker_card, ← pow_mul] at hcf; exact hcf
  let _ : Fintype {K : KTag tag // k₁Of tag K = k₁.val} := Fintype.ofFinite _
  let _ : Fintype K₂Large := Fintype.ofFinite _
  let _ : ∀ M L, Fintype (K'Fib M L) := fun _ _ => Fintype.ofFinite _
  have hnat : Nat.card {K : KTag tag // k₁Of tag K = k₁.val} ≤
      b₁.factorial * b₂.factorial *
        (Fintype.card M₁Rank * Nat.card (Subgroup (W b₂)) *
          3 ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9)))) := by
    have hLcard : Fintype.card K₂Large ≤ Nat.card (Subgroup (W b₂)) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hsig_le : Nat.card (Σ M : M₁Rank, Σ L : K₂Large, K'Fib M L) ≤
        Fintype.card M₁Rank * Nat.card (Subgroup (W b₂)) *
          3 ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))) := by
      rw [Nat.card_sigma]
      calc ∑ M : M₁Rank, Nat.card (Σ L : K₂Large, K'Fib M L)
          = ∑ M : M₁Rank, ∑ L : K₂Large, Nat.card (K'Fib M L) :=
            Finset.sum_congr rfl fun M _ => Nat.card_sigma
        _ ≤ ∑ _ : M₁Rank, ∑ _ : K₂Large, 3 ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))) :=
            Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun L _ => hfib_le M L
        _ = Fintype.card M₁Rank * Fintype.card K₂Large *
              3 ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))) := by
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLcard)
    calc Nat.card {K : KTag tag // k₁Of tag K = k₁.val}
        ≤ Nat.card (Equiv.Perm (B1Set tag) × Equiv.Perm (Fin b₂) ×
            (Σ M : M₁Rank, Σ L : K₂Large, K'Fib M L)) :=
          Nat.card_le_card_of_injective encK hencK_inj
      _ = b₁.factorial * (b₂.factorial * Nat.card (Σ M : M₁Rank, Σ L : K₂Large, K'Fib M L)) := by
          rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm,
            Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      _ ≤ b₁.factorial * (b₂.factorial * (Fintype.card M₁Rank * Nat.card (Subgroup (W b₂)) *
            3 ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsig_le)
      _ = _ := by ring
  have hM₁_le : (Fintype.card M₁Rank : ℝ) ≤ 2 * (3 : ℝ) ^ (k₁.val * (b₁ / 3 - k₁.val)) := by
    have hfr : Module.finrank (ZMod 3) (Fin (b₁ / 3) → ZMod 3) = b₁ / 3 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have h := card_submodules_of_finrank_le (V := Fin (b₁ / 3) → ZMod 3) k₁.val
      (by rw [hfr]; exact Nat.lt_succ_iff.mp k₁.2)
    rwa [hfr] at h
  have hR : (Nat.card {K : KTag tag // k₁Of tag K = k₁.val} : ℝ) ≤
      (b₁.factorial : ℝ) * (b₂.factorial : ℝ) *
        ((Fintype.card M₁Rank : ℝ) * (Nat.card (Subgroup (W b₂)) : ℝ) *
          (3 : ℝ) ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9)))) := by
    exact_mod_cast hnat
  calc (Nat.card {K : KTag tag // k₁Of tag K = k₁.val} : ℝ)
      ≤ _ := hR
    _ ≤ (b₁.factorial : ℝ) * (b₂.factorial : ℝ) *
          ((2 * (3 : ℝ) ^ (k₁.val * (b₁ / 3 - k₁.val))) *
            (Nat.card (Subgroup (W b₂)) : ℝ) *
            (3 : ℝ) ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hM₁_le (Nat.cast_nonneg _)
    _ = _ := by ring

private lemma card_H_given_K_le {q : ℕ} (tag : Fin q → Fin 3) (K : KTag tag) :
    (Nat.card {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1} : ℝ) ≤
      ∑ uB : Fin (Fintype.card (BSet tag) + 1), ∑ uF : Fin (Fintype.card (FSet tag) + 1),
        (2 * ((Fintype.card (BSet tag) : ℝ) + 1) *
          (3 : ℝ) ^ (min ((Fintype.card (BSet tag) - uB.val : ℕ) : ℝ) (uB.val : ℝ) *
            ((Fintype.card (BSet tag) / 3 : ℕ) : ℝ))) *
        (3 : ℝ) ^ ((Fintype.card (BSet tag) - uB.val) *
          (k₁Of tag K + 2 * (Fintype.card (B2Set tag) / 9))) *
        (2 * (3 : ℝ) ^ (uF.val * (Fintype.card (FSet tag) - uF.val))) *
        (3 : ℝ) ^ ((Fintype.card (FSet tag) - uF.val) *
          (Fintype.card (BSet tag) / 3 + (k₁Of tag K + 2 * (Fintype.card (B2Set tag) / 9)))) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let f := Fintype.card (FSet tag)
  let b := Fintype.card (BSet tag)
  let b₂ := Fintype.card (B2Set tag)
  let dK := k₁Of tag K + 2 * (b₂ / 9)
  let K_B : Subgroup (Equiv.Perm (BSet tag)) := (resK_B K).range
  have hKB_p : IsPGroup 3 K_B :=
    ((W_isPGroup q).to_subgroup K.1).of_surjective (resK_B K).rangeRestrict
      (resK_B K).rangeRestrict_surjective
  have hKB_nfp : ∀ y : BSet tag, 3 ≤ Nat.card (MulAction.orbit K_B y) := by
    intro y
    have hy := K.2 y.1
    have hne1 : Nat.card (MulAction.orbit (K.1.map (W q).subtype) y.1) ≠ 1 := by
      intro h1; rw [if_pos h1] at hy; exact y.2 hy.symm
    obtain ⟨e, he⟩ := ((W_isPGroup q).to_subgroup K.1 |>.map (W q).subtype).card_orbit y.1
    have hge3 : 3 ≤ Nat.card (MulAction.orbit (K.1.map (W q).subtype) y.1) := by
      rw [he] at hne1 ⊢
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        subst he0; simp at hne1
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he1
    have eOrb : MulAction.orbit (K.1.map (W q).subtype) y.1 ≃ MulAction.orbit K_B y :=
      { toFun := fun z => ⟨⟨z.1, by
            obtain ⟨⟨_, k, hk, rfl⟩, hz⟩ := z.2
            have hz' : k.1 y.1 = z.1 := hz
            rw [← hz', KTag_stab_tag K ⟨k, hk⟩ y.1]; exact y.2⟩, by
          obtain ⟨⟨_, k, hk, rfl⟩, hz⟩ := z.2
          refine ⟨⟨resK_B K ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩⟩, ?_⟩
          apply Subtype.ext; exact hz⟩
        invFun := fun z => ⟨z.1.1, by
          obtain ⟨⟨_, k, rfl⟩, hz⟩ := z.2
          refine ⟨⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩, ?_⟩
          exact congrArg Subtype.val hz⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr eOrb]; exact hge3
  let WK : Subgroup (WreathEl (Fin q) (W q)) := K.1.comap (wreathPi (W q))
  let splitHom : WK →* Multiplicative (FSet tag → ZMod 3) × WreathEl (BSet tag) K_B :=
    { toFun := fun a =>
        (Multiplicative.ofAdd (fun x : FSet tag => a.1.vec x.1),
         ⟨fun y : BSet tag => a.1.vec y.1, ⟨resK_B K ⟨a.1.perm, a.2⟩, ⟨⟨a.1.perm, a.2⟩, rfl⟩⟩⟩)
      map_one' := by
        apply Prod.ext
        · rfl
        · apply wreathEl_ext; · funext _; rfl
          · apply Subtype.ext; ext _; rfl
      map_mul' := fun a c => by
        apply Prod.ext
        · change Multiplicative.ofAdd (fun x : FSet tag => a.1.vec x.1 + c.1.vec (a.1.perm.1⁻¹ x.1)) =
            Multiplicative.ofAdd (fun x : FSet tag => a.1.vec x.1) *
            Multiplicative.ofAdd (fun x : FSet tag => c.1.vec x.1)
          rw [← ofAdd_add]; congr 1; funext x
          have hfix : a.1.perm.1⁻¹ x.1 = x.1 := KTag_fixF K ⟨a.1.perm, a.2⟩⁻¹ x
          rw [hfix]; rfl
        · apply wreathEl_ext; · funext _; rfl
          · apply Subtype.ext; ext _; rfl }
  have hsplit_inj : Function.Injective splitHom := by
    intro a c h
    apply Subtype.ext; apply wreathEl_ext
    · funext x
      by_cases hx0 : tag x = 0
      · exact congrFun (Multiplicative.ofAdd.injective (congrArg Prod.fst h)) ⟨x, hx0⟩
      · exact congrFun (congrArg (fun p => p.2.vec) h) ⟨x, hx0⟩
    · exact congrArg Subtype.val (resK_B_inj K (congrArg (fun p => p.2.perm.1) h))
  let HSplit := {H : Subgroup (Multiplicative (FSet tag → ZMod 3) × WreathEl (BSet tag) K_B) //
    (H.map (MonoidHom.snd _ _)).map (wreathPi K_B) = ⊤}
  let toHSplit : {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1} → HSplit := fun H =>
    ⟨(H.1.1.subgroupOf WK).map splitHom, by
      rw [Subgroup.map_map, Subgroup.map_map, eq_top_iff]
      rintro ⟨_, k, rfl⟩ _
      obtain ⟨a, haH, haperm⟩ := (H.2.symm ▸ k.2 : k.1 ∈ H.1.1.map (wreathPi (W q)))
      have hap : a.perm = k.1 := haperm
      have haWK : a ∈ WK := by change a.perm ∈ K.1; rw [hap]; exact k.2
      refine ⟨⟨a, haWK⟩, haH, ?_⟩
      apply Subtype.ext
      exact congrArg (resK_B K) (Subtype.ext hap)⟩
  have htoHSplit_inj : Function.Injective toHSplit := by
    intro H₁ H₂ h
    have heq := Subgroup.map_injective hsplit_inj (congrArg Subtype.val h)
    have hle : ∀ (X Y : {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1}),
        X.1.1.subgroupOf WK = Y.1.1.subgroupOf WK → X.1.1 ≤ Y.1.1 := by
      intro X Y hXY x hxX
      have hxWK : x ∈ WK := by change x.perm ∈ K.1; rw [← X.2]; exact ⟨x, hxX, rfl⟩
      exact (hXY ▸ hxX : (⟨x, hxWK⟩ : WK) ∈ Y.1.1.subgroupOf WK)
    exact Subtype.ext (Subtype.ext (le_antisymm (hle H₁ H₂ heq) (hle H₂ H₁ heq.symm)))
  obtain ⟨gK, hgK⟩ := KTag_gen_bound tag K
  let gKB : Fin dK → K_B := fun i => ⟨resK_B K (gK i), ⟨gK i, rfl⟩⟩
  have hgKB : Subgroup.closure (Set.range (fun i => (gKB i : K_B))) = ⊤ := by
    have hall : ∀ k : K.1, (⟨resK_B K k, ⟨k, rfl⟩⟩ : K_B) ∈
        Subgroup.closure (Set.range (fun i => (gKB i : K_B))) := by
      intro k
      have hk : k ∈ Subgroup.closure (Set.range gK) := by rw [hgK]; trivial
      induction hk using Subgroup.closure_induction with
      | mem x hx => rcases hx with ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i, rfl⟩
      | one =>
        have : (⟨resK_B K 1, ⟨1, rfl⟩⟩ : K_B) = 1 := Subtype.ext (map_one _)
        rw [this]; exact Subgroup.one_mem _
      | mul x y _ _ ihx ihy =>
        have : (⟨resK_B K (x * y), ⟨x * y, rfl⟩⟩ : K_B) =
            ⟨resK_B K x, ⟨x, rfl⟩⟩ * ⟨resK_B K y, ⟨y, rfl⟩⟩ := Subtype.ext (map_mul _ _ _)
        rw [this]; exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx =>
        have : (⟨resK_B K x⁻¹, ⟨x⁻¹, rfl⟩⟩ : K_B) = (⟨resK_B K x, ⟨x, rfl⟩⟩ : K_B)⁻¹ :=
          Subtype.ext (map_inv _ _)
        rw [this]; exact Subgroup.inv_mem _ ihx
    rw [eq_top_iff]; rintro ⟨_, k, rfl⟩ _; exact hall k
  let mkKerB (uB : Fin (b + 1)) (U : InvSub (BSet tag) K_B uB.val) :
      Subgroup (WreathEl (BSet tag) K_B) :=
    { carrier := {a | a.perm = 1 ∧ a.vec ∈ U.1}
      mul_mem' := fun {x y} hx hy =>
        ⟨by change x.perm * y.perm = 1; rw [hx.1, hy.1, mul_one],
         by change (fun j => x.vec j + y.vec (x.perm.1⁻¹ j)) ∈ U.1
            have hveq : (fun j => x.vec j + y.vec ((1 : K_B).1⁻¹ j)) = x.vec + y.vec := by
              ext j; simp
            rw [hx.1, hveq]; exact U.1.add_mem hx.2 hy.2⟩
      one_mem' := ⟨rfl, U.1.zero_mem⟩
      inv_mem' := fun {x} hx =>
        ⟨by change x.perm⁻¹ = 1; rw [hx.1, inv_one],
         by change (fun j => -(x.vec (x.perm.1 j))) ∈ U.1
            have hveq : (fun j => -(x.vec ((1 : K_B).1 j))) = -x.vec := by
              ext j; simp
            rw [hx.1, hveq]; exact U.1.neg_mem hx.2⟩ }
  let HBType (uB : Fin (b + 1)) :=
    {HB : Subgroup (WreathEl (BSet tag) K_B) // HB.map (wreathPi K_B) = ⊤ ∧
      ∃ U : InvSub (BSet tag) K_B uB.val, HB ⊓ (wreathPi K_B).ker = mkKerB uB U}
  have hHB_card : ∀ uB : Fin (b + 1),
      (Nat.card (HBType uB) : ℝ) ≤
        (2 * ((b : ℝ) + 1) *
          (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ))) *
        (3 : ℝ) ^ ((b - uB.val) * dK) := by
    intro uB
    let Fib (U : InvSub (BSet tag) K_B uB.val) :=
      {HB : Subgroup (WreathEl (BSet tag) K_B) // HB ⊓ (wreathPi K_B).ker = mkKerB uB U ∧
        HB.map (wreathPi K_B) = ⊤}
    let encHB : HBType uB → Σ U : InvSub (BSet tag) K_B uB.val, Fib U :=
      fun HB => ⟨HB.2.2.choose, ⟨HB.1, HB.2.2.choose_spec, HB.2.1⟩⟩
    have hencHB_inj : Function.Injective encHB := fun A C h => by
      have : ∀ (U₁ U₂ : InvSub (BSet tag) K_B uB.val) (x₁ : Fib U₁) (x₂ : Fib U₂),
          (⟨U₁, x₁⟩ : Σ U : InvSub (BSet tag) K_B uB.val, Fib U) = ⟨U₂, x₂⟩ → x₁.1 = x₂.1 := by
        rintro U₁ _ x₁ x₂ heq; cases heq; rfl
      exact Subtype.ext (this _ _ _ _ h)
    have hfib_HB : ∀ U : InvSub (BSet tag) K_B uB.val, Nat.card (Fib U) ≤ 3 ^ ((b - uB.val) * dK) := by
      intro U
      have hcf := card_subgroups_fiber_le (wreathPi K_B) (mkKerB uB U) ⊤ dK
        (fun i => ⟨gKB i, trivial⟩) (by simpa using hgKB)
      have hker_card : Nat.card ((wreathPi K_B).ker ⧸ (mkKerB uB U).subgroupOf (wreathPi K_B).ker) =
          3 ^ (b - uB.val) := by
        have hcard_mul := ((mkKerB uB U).subgroupOf (wreathPi K_B).ker).card_mul_index
        have hsub_c : Nat.card ((mkKerB uB U).subgroupOf (wreathPi K_B).ker) = 3 ^ uB.val := by
          have eS : ((mkKerB uB U).subgroupOf (wreathPi K_B).ker) ≃ U.1 :=
            { toFun := fun x => ⟨x.1.1.vec, x.2.2⟩
              invFun := fun v => ⟨⟨⟨v.1, 1⟩, rfl⟩, ⟨rfl, v.2⟩⟩
              left_inv := fun ⟨⟨a, ha⟩, _⟩ => by
                apply Subtype.ext; apply Subtype.ext; exact wreathEl_ext rfl ha.symm
              right_inv := fun _ => rfl }
          rw [Nat.card_congr eS, Nat.card_eq_fintype_card,
            Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, U.2.2]
        have htot_c : Nat.card (wreathPi K_B).ker = 3 ^ b := by
          have eK : (wreathPi K_B).ker ≃ (BSet tag → ZMod 3) :=
            { toFun := fun x => x.1.vec
              invFun := fun v => ⟨⟨v, 1⟩, rfl⟩
              left_inv := fun ⟨a, ha⟩ => Subtype.ext (wreathEl_ext rfl ha.symm)
              right_inv := fun _ => rfl }
          rw [Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
        have hule : uB.val ≤ b := Nat.lt_succ_iff.mp uB.2
        have hsp : 3 ^ b = 3 ^ uB.val * 3 ^ (b - uB.val) := by rw [← pow_add, Nat.add_sub_cancel' hule]
        rw [hsub_c, htot_c, hsp] at hcard_mul
        simpa only [Subgroup.index] using Nat.eq_of_mul_eq_mul_left (by positivity) hcard_mul
      rw [hker_card, ← pow_mul] at hcf; exact hcf
    let _ : Fintype (InvSub (BSet tag) K_B uB.val) := Fintype.ofFinite _
    let _ : ∀ U, Fintype (Fib U) := fun _ => Fintype.ofFinite _
    have hnat : Nat.card (HBType uB) ≤ Nat.card (InvSub (BSet tag) K_B uB.val) * 3 ^ ((b - uB.val) * dK) := by
      calc Nat.card (HBType uB)
          ≤ Nat.card (Σ U : InvSub (BSet tag) K_B uB.val, Fib U) :=
            Nat.card_le_card_of_injective encHB hencHB_inj
        _ = ∑ U : InvSub (BSet tag) K_B uB.val, Nat.card (Fib U) := Nat.card_sigma
        _ ≤ ∑ _ : InvSub (BSet tag) K_B uB.val, 3 ^ ((b - uB.val) * dK) :=
            Finset.sum_le_sum fun U _ => hfib_HB U
        _ = Nat.card (InvSub (BSet tag) K_B uB.val) * 3 ^ ((b - uB.val) * dK) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    have hR : (Nat.card (HBType uB) : ℝ) ≤
        (Nat.card (InvSub (BSet tag) K_B uB.val) : ℝ) * (3 : ℝ) ^ ((b - uB.val) * dK) := by
      exact_mod_cast hnat
    exact hR.trans (mul_le_mul_of_nonneg_right
      (card_inv_submodules_le K_B hKB_p hKB_nfp uB.val (Nat.lt_succ_iff.mp uB.2)) (by positivity))
  let UFType (uF : Fin (f + 1)) :=
    {M : Submodule (ZMod 3) (FSet tag → ZMod 3) // Module.finrank (ZMod 3) M = uF.val}
  let mkKerF (uF : Fin (f + 1)) (M : UFType uF) :
      Subgroup (Multiplicative (FSet tag → ZMod 3) × WreathEl (BSet tag) K_B) :=
    { carrier := {p | p.2 = 1 ∧ Multiplicative.toAdd p.1 ∈ M.1}
      mul_mem' := fun {x y} hx hy =>
        ⟨by change x.2 * y.2 = 1; rw [hx.1, hy.1, mul_one],
         by change Multiplicative.toAdd (x.1 * y.1) ∈ M.1; rw [toAdd_mul]; exact M.1.add_mem hx.2 hy.2⟩
      one_mem' := ⟨rfl, M.1.zero_mem⟩
      inv_mem' := fun {x} hx =>
        ⟨by change x.2⁻¹ = 1; rw [hx.1, inv_one],
         by change Multiplicative.toAdd x.1⁻¹ ∈ M.1; rw [toAdd_inv]; exact M.1.neg_mem hx.2⟩ }
  let HSplitFib (uB : Fin (b + 1)) (HB : HBType uB) (uF : Fin (f + 1)) (M : UFType uF) :=
    {H : Subgroup (Multiplicative (FSet tag → ZMod 3) × WreathEl (BSet tag) K_B) //
      H ⊓ (MonoidHom.snd _ _).ker = mkKerF uF M ∧ H.map (MonoidHom.snd _ _) = HB.1}
  have hfib_HSplit : ∀ uB (HB : HBType uB) uF (M : UFType uF),
      Nat.card (HSplitFib uB HB uF M) ≤ 3 ^ ((f - uF.val) * (b / 3 + dK)) := by
    intro uB HB uF M
    obtain ⟨gHB, hgHB⟩ := wreathB_gen_bound K_B hKB_p hKB_nfp dK gKB hgKB HB.1 HB.2.1
    have hcf := card_subgroups_fiber_le
      (MonoidHom.snd (Multiplicative (FSet tag → ZMod 3)) (WreathEl (BSet tag) K_B))
      (mkKerF uF M) HB.1 (b / 3 + dK) gHB hgHB
    have hker_card : Nat.card ((MonoidHom.snd (Multiplicative (FSet tag → ZMod 3))
        (WreathEl (BSet tag) K_B)).ker ⧸
        (mkKerF uF M).subgroupOf (MonoidHom.snd _ _).ker) = 3 ^ (f - uF.val) := by
      have hcard_mul := ((mkKerF uF M).subgroupOf
        (MonoidHom.snd (Multiplicative (FSet tag → ZMod 3)) (WreathEl (BSet tag) K_B)).ker).card_mul_index
      have hsub_c : Nat.card ((mkKerF uF M).subgroupOf
          (MonoidHom.snd (Multiplicative (FSet tag → ZMod 3)) (WreathEl (BSet tag) K_B)).ker) = 3 ^ uF.val := by
        have eS : ((mkKerF uF M).subgroupOf
            (MonoidHom.snd (Multiplicative (FSet tag → ZMod 3)) (WreathEl (BSet tag) K_B)).ker) ≃ M.1 :=
          { toFun := fun x => ⟨Multiplicative.toAdd x.1.1.1, x.2.2⟩
            invFun := fun v => ⟨⟨(Multiplicative.ofAdd v.1, 1), rfl⟩, ⟨rfl, v.2⟩⟩
            left_inv := fun ⟨⟨⟨x, y⟩, hy⟩, _⟩ => by have hy1 : y = 1 := hy; subst hy1; rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr eS, Nat.card_eq_fintype_card,
          Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, M.2]
      have htot_c : Nat.card (MonoidHom.snd (Multiplicative (FSet tag → ZMod 3))
          (WreathEl (BSet tag) K_B)).ker = 3 ^ f := by
        have eK : (MonoidHom.snd (Multiplicative (FSet tag → ZMod 3))
            (WreathEl (BSet tag) K_B)).ker ≃ (FSet tag → ZMod 3) :=
          { toFun := fun x => Multiplicative.toAdd x.1.1
            invFun := fun v => ⟨(Multiplicative.ofAdd v, 1), rfl⟩
            left_inv := fun ⟨⟨x, y⟩, hy⟩ => by have hy1 : y = 1 := hy; subst hy1; rfl
            right_inv := fun _ => rfl }
        rw [Nat.card_congr eK, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      have hule : uF.val ≤ f := Nat.lt_succ_iff.mp uF.2
      have hsp : 3 ^ f = 3 ^ uF.val * 3 ^ (f - uF.val) := by rw [← pow_add, Nat.add_sub_cancel' hule]
      rw [hsub_c, htot_c, hsp] at hcard_mul
      simpa only [Subgroup.index] using Nat.eq_of_mul_eq_mul_left (by positivity) hcard_mul
    rw [hker_card, ← pow_mul] at hcf; exact hcf
  let encHS : HSplit →
      Σ uB : Fin (b + 1), Σ HB : HBType uB, Σ uF : Fin (f + 1), Σ M : UFType uF,
        HSplitFib uB HB uF M := fun H =>
    let HB := H.1.map (MonoidHom.snd _ _)
    let UB : Submodule (ZMod 3) (BSet tag → ZMod 3) :=
      { carrier := {v | (⟨v, 1⟩ : WreathEl (BSet tag) K_B) ∈ HB}
        add_mem' := fun {v₁ v₂} h₁ h₂ => by
          have hm : (⟨v₁, 1⟩ : WreathEl (BSet tag) K_B) * ⟨v₂, 1⟩ = ⟨v₁ + v₂, 1⟩ := by
            apply wreathEl_ext
            · ext j; change v₁ j + v₂ ((1 : K_B).1⁻¹ j) = v₁ j + v₂ j; simp
            · change (1 : K_B) * 1 = 1; exact mul_one 1
          change (⟨v₁ + v₂, 1⟩ : WreathEl (BSet tag) K_B) ∈ HB
          rw [← hm]; exact HB.mul_mem h₁ h₂
        zero_mem' := HB.one_mem
        smul_mem' := fun c {v} hv => by
          have hpow := HB.pow_mem hv c.val
          have hpe : ∀ n : ℕ, (⟨v, 1⟩ : WreathEl (BSet tag) K_B) ^ n = ⟨(n : ZMod 3) • v, 1⟩ := by
            intro n; induction n with
            | zero => apply wreathEl_ext
                      · ext j; change (0 : ZMod 3) = ((0 : ℕ) : ZMod 3) * v j; simp
                      · rfl
            | succ n ihn =>
              rw [pow_succ, ihn]; apply wreathEl_ext
              · funext j; change (n : ZMod 3) * v j + v j = ((n + 1 : ℕ) : ZMod 3) * v j
                push_cast; ring
              · change (1 : K_B) * 1 = 1; exact mul_one 1
          rw [hpe c.val, ZMod.natCast_zmod_val] at hpow; exact hpow }
    have hUB_inv : ∀ (k : K_B) (v : BSet tag → ZMod 3), v ∈ UB → permActVec k.1 v ∈ UB := by
      intro k v hv
      have hk : k ∈ HB.map (wreathPi K_B) := by rw [H.2]; trivial
      obtain ⟨a, haHB, ha_perm⟩ := hk
      have hconj := HB.mul_mem (HB.mul_mem haHB hv) (HB.inv_mem haHB)
      have hcalc : a * ⟨v, 1⟩ * a⁻¹ = ⟨permActVec k.1 v, 1⟩ := by
        apply wreathEl_ext
        · funext j
          change (a.vec j + v (a.perm.1⁻¹ j)) + -(a.vec (a.perm.1 ((a.perm * 1).1⁻¹ j))) = v (k.1⁻¹ j)
          have h1 : a.perm = k := ha_perm
          rw [mul_one, h1, Equiv.Perm.inv_def, Equiv.apply_symm_apply]; ring
        · change a.perm * 1 * a.perm⁻¹ = 1; simp
      rwa [hcalc] at hconj
    let uB : Fin (b + 1) := ⟨Module.finrank (ZMod 3) UB, Nat.lt_succ_of_le (by
      have := Submodule.finrank_le UB; rwa [Module.finrank_fintype_fun_eq_card] at this)⟩
    let HB' : HBType uB := ⟨HB, H.2, ⟨⟨UB, hUB_inv, rfl⟩, by
      ext a; simp only [Subgroup.mem_inf, MonoidHom.mem_ker]
      constructor
      · rintro ⟨ha, hp⟩; refine ⟨hp, ?_⟩
        change (⟨a.vec, 1⟩ : WreathEl (BSet tag) K_B) ∈ HB
        have : (⟨a.vec, 1⟩ : WreathEl (BSet tag) K_B) = a := wreathEl_ext rfl hp.symm
        rw [this]; exact ha
      · rintro ⟨hp, hv⟩; refine ⟨?_, hp⟩
        change (⟨a.vec, 1⟩ : WreathEl (BSet tag) K_B) ∈ HB at hv
        have : (⟨a.vec, 1⟩ : WreathEl (BSet tag) K_B) = a := wreathEl_ext rfl hp.symm
        rw [← this]; exact hv⟩⟩
    let MF : Submodule (ZMod 3) (FSet tag → ZMod 3) :=
      { carrier := {v | (Multiplicative.ofAdd v, (1 : WreathEl (BSet tag) K_B)) ∈ H.1}
        add_mem' := fun {v₁ v₂} h₁ h₂ => by simpa [ofAdd_add] using H.1.mul_mem h₁ h₂
        zero_mem' := H.1.one_mem
        smul_mem' := fun c {v} hv => by
          have hpow := H.1.pow_mem hv c.val
          have hns : c.val • v = c • v := by
            ext i; change c.val • v i = c * v i; rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
          have hpe : (Multiplicative.ofAdd v, (1 : WreathEl (BSet tag) K_B)) ^ c.val =
              (Multiplicative.ofAdd (c • v), 1) := by rw [Prod.pow_mk, one_pow, ← ofAdd_nsmul, hns]
          rwa [hpe] at hpow }
    let uF : Fin (f + 1) := ⟨Module.finrank (ZMod 3) MF, Nat.lt_succ_of_le (by
      have := Submodule.finrank_le MF; rwa [Module.finrank_fintype_fun_eq_card] at this)⟩
    ⟨uB, ⟨HB', ⟨uF, ⟨⟨MF, rfl⟩, ⟨H.1, by
      ext ⟨x, y⟩; simp only [Subgroup.mem_inf, MonoidHom.mem_ker]
      constructor
      · rintro ⟨hxy, hy⟩
        have hy1 : y = 1 := hy; subst hy1
        refine ⟨rfl, ?_⟩
        change (Multiplicative.ofAdd (Multiplicative.toAdd x), 1) ∈ H.1; simpa using hxy
      · rintro ⟨hy, hx⟩
        have hy1 : y = 1 := hy; subst hy1
        refine ⟨?_, rfl⟩
        change (Multiplicative.ofAdd (Multiplicative.toAdd x), 1) ∈ H.1 at hx; simpa using hx, rfl⟩⟩⟩⟩⟩
  have hencHS_inj : Function.Injective encHS := fun A C h => by
    have : ∀ (u₁ u₂ : Fin (b + 1)) (h₁ : HBType u₁) (h₂ : HBType u₂)
        (v₁ v₂ : Fin (f + 1)) (m₁ : UFType v₁) (m₂ : UFType v₂)
        (x₁ : HSplitFib u₁ h₁ v₁ m₁) (x₂ : HSplitFib u₂ h₂ v₂ m₂),
        (⟨u₁, ⟨h₁, ⟨v₁, ⟨m₁, x₁⟩⟩⟩⟩ : Σ uB : Fin (b + 1), Σ HB : HBType uB,
          Σ uF : Fin (f + 1), Σ M : UFType uF, HSplitFib uB HB uF M) =
        ⟨u₂, ⟨h₂, ⟨v₂, ⟨m₂, x₂⟩⟩⟩⟩ → x₁.1 = x₂.1 := by
      rintro u₁ _ h₁ _ v₁ _ m₁ _ x₁ x₂ heq; cases heq; rfl
    exact Subtype.ext (this _ _ _ _ _ _ _ _ _ _ h)
  let _ : ∀ uB : Fin (b + 1), Fintype (HBType uB) := fun _ => Fintype.ofFinite _
  let _ : ∀ (uB : Fin (b + 1)) (HB : HBType uB) (uF : Fin (f + 1)) (M : UFType uF),
      Fintype (HSplitFib uB HB uF M) := fun _ _ _ _ => Fintype.ofFinite _
  have hcard_HS : Nat.card HSplit ≤
      ∑ uB : Fin (b + 1), ∑ uF : Fin (f + 1),
        Nat.card (HBType uB) * Nat.card (UFType uF) * 3 ^ ((f - uF.val) * (b / 3 + dK)) := by
    calc Nat.card HSplit
        ≤ Nat.card (Σ uB : Fin (b + 1), Σ HB : HBType uB, Σ uF : Fin (f + 1),
            Σ M : UFType uF, HSplitFib uB HB uF M) :=
          Nat.card_le_card_of_injective encHS hencHS_inj
      _ = ∑ uB : Fin (b + 1), ∑ HB : HBType uB, ∑ uF : Fin (f + 1),
            ∑ M : UFType uF, Nat.card (HSplitFib uB HB uF M) := by simp_rw [Nat.card_sigma]
      _ ≤ ∑ uB : Fin (b + 1), ∑ _ : HBType uB, ∑ uF : Fin (f + 1),
            ∑ _ : UFType uF, 3 ^ ((f - uF.val) * (b / 3 + dK)) :=
          Finset.sum_le_sum fun uB _ => Finset.sum_le_sum fun HB _ =>
            Finset.sum_le_sum fun uF _ => Finset.sum_le_sum fun M _ => hfib_HSplit uB HB uF M
      _ = ∑ uB : Fin (b + 1), ∑ uF : Fin (f + 1),
            Nat.card (HBType uB) * Nat.card (UFType uF) * 3 ^ ((f - uF.val) * (b / 3 + dK)) := by
          refine Finset.sum_congr rfl fun uB _ => ?_
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Nat.card_eq_fintype_card, Finset.mul_sum]
          refine Finset.sum_congr rfl fun uF _ => ?_
          ring
  have hcard_H : Nat.card {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1} ≤ Nat.card HSplit :=
    Nat.card_le_card_of_injective toHSplit htoHSplit_inj
  have hR : (Nat.card {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1} : ℝ) ≤
      ∑ uB : Fin (b + 1), ∑ uF : Fin (f + 1),
        (Nat.card (HBType uB) : ℝ) * (Nat.card (UFType uF) : ℝ) *
          (3 : ℝ) ^ ((f - uF.val) * (b / 3 + dK)) := by exact_mod_cast hcard_H.trans hcard_HS
  refine hR.trans (Finset.sum_le_sum fun uB _ => Finset.sum_le_sum fun uF _ => ?_)
  have hUF_le : (Nat.card (UFType uF) : ℝ) ≤ 2 * (3 : ℝ) ^ (uF.val * (f - uF.val)) := by
    have hfr : Module.finrank (ZMod 3) (FSet tag → ZMod 3) = f := by
      rw [Module.finrank_fintype_fun_eq_card]
    have h := card_submodules_of_finrank_le (V := FSet tag → ZMod 3) uF.val
      (by rw [hfr]; exact Nat.lt_succ_iff.mp uF.2)
    rw [hfr, ← Nat.card_eq_fintype_card] at h
    exact h
  calc (Nat.card (HBType uB) : ℝ) * (Nat.card (UFType uF) : ℝ) *
        (3 : ℝ) ^ ((f - uF.val) * (b / 3 + dK))
      ≤ ((2 * ((b : ℝ) + 1) *
          (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ))) *
        (3 : ℝ) ^ ((b - uB.val) * dK)) *
        (2 * (3 : ℝ) ^ (uF.val * (f - uF.val))) *
        (3 : ℝ) ^ ((f - uF.val) * (b / 3 + dK)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (hHB_card uB) hUF_le (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

private lemma p3_three_pow_comb {q f b₁ b₂ b : ℕ} (hfb : f + b = q) (hb12 : b₁ + b₂ = b)
    (k₁ : Fin (b₁ / 3 + 1)) (uB : Fin (b + 1)) (uF : Fin (f + 1)) :
    (3 : ℝ) ^ (k₁.val * (b₁ / 3 - k₁.val)) *
      (3 : ℝ) ^ ((b₂ : ℝ) ^ 2 / 27) *
      (3 : ℝ) ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))) *
      (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ)) *
      (3 : ℝ) ^ ((b - uB.val) * (k₁.val + 2 * (b₂ / 9))) *
      (3 : ℝ) ^ (uF.val * (f - uF.val)) *
      (3 : ℝ) ^ ((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9)))) ≤
    (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  rw [← Real.rpow_natCast 3 (k₁.val * (b₁ / 3 - k₁.val)),
    ← Real.rpow_natCast 3 ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))),
    ← Real.rpow_natCast 3 ((b - uB.val) * (k₁.val + 2 * (b₂ / 9))),
    ← Real.rpow_natCast 3 (uF.val * (f - uF.val)),
    ← Real.rpow_natCast 3 ((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9))))]
  repeat rw [← Real.rpow_add h3pos]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk1le : k₁.val ≤ b₁ / 3 := Nat.lt_succ_iff.mp k₁.2
  have huBle : uB.val ≤ b := Nat.lt_succ_iff.mp uB.2
  have huFle : uF.val ≤ f := Nat.lt_succ_iff.mp uF.2
  have hb1div : ((b₁ / 3 : ℕ) : ℝ) ≤ (b₁ : ℝ) / 3 := by
    have hR : ((b₁ / 3 : ℕ) : ℝ) * 3 ≤ (b₁ : ℝ) := by exact_mod_cast Nat.div_mul_le_self b₁ 3
    linarith
  have hb2div : ((b₂ / 9 : ℕ) : ℝ) ≤ (b₂ : ℝ) / 9 := by
    have hR : ((b₂ / 9 : ℕ) : ℝ) * 9 ≤ (b₂ : ℝ) := by exact_mod_cast Nat.div_mul_le_self b₂ 9
    linarith
  have hbdiv : ((b / 3 : ℕ) : ℝ) ≤ (b : ℝ) / 3 := by
    have hR : ((b / 3 : ℕ) : ℝ) * 3 ≤ (b : ℝ) := by exact_mod_cast Nat.div_mul_le_self b 3
    linarith
  have hk1R : (k₁.val : ℝ) ≤ (b₁ : ℝ) / 3 :=
    (by exact_mod_cast hk1le : (k₁.val : ℝ) ≤ (b₁ / 3 : ℕ)).trans hb1div
  have hbR : (b : ℝ) = (b₁ : ℝ) + (b₂ : ℝ) := by exact_mod_cast hb12.symm
  have hqR : (q : ℝ) = (f : ℝ) + (b₁ : ℝ) + (b₂ : ℝ) := by
    have : f + b₁ + b₂ = q := by omega
    exact_mod_cast this.symm
  have hxF_eq : ((f - uF.val : ℕ) : ℝ) = (f : ℝ) - (uF.val : ℝ) := Nat.cast_sub huFle
  have hxB_eq : ((b - uB.val : ℕ) : ℝ) = (b : ℝ) - (uB.val : ℝ) := Nat.cast_sub huBle
  have hs1_le : ((b₁ / 3 - k₁.val : ℕ) : ℝ) ≤ (b₁ : ℝ) / 3 - (k₁.val : ℝ) := by
    rw [Nat.cast_sub hk1le]; linarith
  have hqineq := p3_quad_ineq (f := (f : ℝ)) (b₁ := (b₁ : ℝ)) (b₂ := (b₂ : ℝ))
    (k₁ := (k₁.val : ℝ)) (xF := (f : ℝ) - (uF.val : ℝ)) (xB := (b : ℝ) - (uB.val : ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hk1R
    (by have : (uF.val : ℝ) ≤ f := (by exact_mod_cast huFle); linarith)
    (by have : (0 : ℝ) ≤ (uF.val : ℝ) := Nat.cast_nonneg _; linarith)
    (by have : (uB.val : ℝ) ≤ b := (by exact_mod_cast huBle); linarith)
    (by have : (0 : ℝ) ≤ (uB.val : ℝ) := Nat.cast_nonneg _; rw [← hbR]; linarith)
  rw [hqR]
  have h1 : ((k₁.val * (b₁ / 3 - k₁.val) : ℕ) : ℝ) ≤ (k₁.val : ℝ) * ((b₁ : ℝ) / 3 - (k₁.val : ℝ)) := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hs1_le (Nat.cast_nonneg _)
  have h2 : (((b₁ / 3 - k₁.val) * (2 * (b₂ / 9)) : ℕ) : ℝ) ≤
      ((b₁ : ℝ) / 3 - (k₁.val : ℝ)) * (2 * (b₂ : ℝ) / 9) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul hs1_le (by linarith) (by positivity) (by linarith)
  have h3 : min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ) ≤
      min ((b : ℝ) - (uB.val : ℝ)) ((b₁ : ℝ) + (b₂ : ℝ) - ((b : ℝ) - (uB.val : ℝ))) *
        (((b₁ : ℝ) + (b₂ : ℝ)) / 3) := by
    rw [hxB_eq, ← hbR, show (b : ℝ) - ((b : ℝ) - (uB.val : ℝ)) = (uB.val : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left hbdiv (le_min (by rw [← hxB_eq]; exact Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have h4 : (((b - uB.val) * (k₁.val + 2 * (b₂ / 9)) : ℕ) : ℝ) ≤
      ((k₁.val : ℝ) + 2 * (b₂ : ℝ) / 9) * ((b : ℝ) - (uB.val : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hxB_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by rw [← hxB_eq]; exact Nat.cast_nonneg _)
  have h5 : ((uF.val * (f - uF.val) : ℕ) : ℝ) = ((f : ℝ) - (uF.val : ℝ)) * ((f : ℝ) - ((f : ℝ) - (uF.val : ℝ))) := by
    rw [Nat.cast_mul, hxF_eq]; ring
  have h6 : (((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9))) : ℕ) : ℝ) ≤
      (((b₁ : ℝ) + (b₂ : ℝ)) / 3 + (k₁.val : ℝ) + 2 * (b₂ : ℝ) / 9) * ((f : ℝ) - (uF.val : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hxF_eq, mul_comm, ← hbR]
    exact mul_le_mul_of_nonneg_right (by linarith) (by rw [← hxF_eq]; exact Nat.cast_nonneg _)
  linarith

private lemma card_subTag_le {q m : ℕ} (tag : Fin q → Fin 3)
    (hIH : (Nat.card (Subgroup (W (Fintype.card (B2Set tag)))) : ℝ) ≤
      (3 : ℝ) ^ ((Fintype.card (B2Set tag) : ℝ) ^ 2 / 27) *
        (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) :
    (Nat.card (SubTag tag) : ℝ) ≤
      (q.factorial : ℝ) * (8 * ((q : ℝ) + 1) ^ 4) *
        (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) *
        (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ)) := by
  classical
  let f := Fintype.card (FSet tag)
  let b₁ := Fintype.card (B1Set tag)
  let b₂ := Fintype.card (B2Set tag)
  let b := Fintype.card (BSet tag)
  have hfb : f + b = q := by
    have hcomp := Fintype.card_subtype_compl (fun x : Fin q => tag x = 0)
    simp only [Fintype.card_fin] at hcomp
    have hle : Fintype.card {x : Fin q // tag x = 0} ≤ q := by
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun x : Fin q => tag x = 0)
    have hb_eq : b = Fintype.card {x : Fin q // ¬ tag x = 0} := rfl
    have hf_eq : f = Fintype.card {x : Fin q // tag x = 0} := rfl
    omega
  have hb12 : b₁ + b₂ = b := by
    let eB : B1Set tag ⊕ B2Set tag ≃ BSet tag :=
      { toFun := Sum.elim (fun x => ⟨x.1, by rw [x.2]; decide⟩)
          (fun x => ⟨x.1, by rw [x.2]; decide⟩)
        invFun := fun x =>
          if h1 : tag x.1 = 1 then .inl ⟨x.1, h1⟩
          else .inr ⟨x.1, Fin.ext (by have := x.2; have := (tag x.1).isLt; omega)⟩
        left_inv := fun s => by
          cases s with
          | inl x => simp [x.2]
          | inr x =>
            have hne1 : tag x.1 ≠ 1 := by rw [x.2]; decide
            simp [hne1]
        right_inv := fun x => by by_cases h1 : tag x.1 = 1 <;> simp [h1] }
    rw [← Fintype.card_sum, Fintype.card_congr eB]
  let _ : ∀ k₁ : Fin (b₁ / 3 + 1), Fintype {K : KTag tag // k₁Of tag K = k₁.val} := fun _ => Fintype.ofFinite _
  have hSubTag_sum : Nat.card (SubTag tag) ≤
      ∑ k₁ : Fin (b₁ / 3 + 1), ∑ K : {K : KTag tag // k₁Of tag K = k₁.val},
        Nat.card {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1.1} := by
    let encS : SubTag tag → Σ k₁ : Fin (b₁ / 3 + 1), Σ K : {K : KTag tag // k₁Of tag K = k₁.val},
        {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1.1} := fun H =>
      let K : KTag tag := ⟨H.1.map (wreathPi (W q)), fun x => congrFun H.2 x⟩
      ⟨⟨k₁Of tag K, Nat.lt_succ_of_le (k₁Of_le tag K)⟩, ⟨⟨K, rfl⟩, ⟨H, rfl⟩⟩⟩
    have hinj : Function.Injective encS := fun A C h => by
      have : ∀ (k₁ k₂ : Fin (b₁ / 3 + 1)) (K₁ : {K : KTag tag // k₁Of tag K = k₁.val})
          (K₂ : {K : KTag tag // k₁Of tag K = k₂.val})
          (x₁ : {H : SubTag tag // H.1.map (wreathPi (W q)) = K₁.1.1})
          (x₂ : {H : SubTag tag // H.1.map (wreathPi (W q)) = K₂.1.1}),
          (⟨k₁, ⟨K₁, x₁⟩⟩ : Σ k₁ : Fin (b₁ / 3 + 1), Σ K : {K : KTag tag // k₁Of tag K = k₁.val},
            {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1.1}) =
          ⟨k₂, ⟨K₂, x₂⟩⟩ → x₁.1 = x₂.1 := by
        rintro k₁ _ K₁ _ x₁ x₂ heq; cases heq; rfl
      exact this _ _ _ _ _ _ h
    calc Nat.card (SubTag tag)
        ≤ Nat.card (Σ k₁ : Fin (b₁ / 3 + 1), Σ K : {K : KTag tag // k₁Of tag K = k₁.val},
            {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1.1}) :=
          Nat.card_le_card_of_injective encS hinj
      _ = ∑ k₁ : Fin (b₁ / 3 + 1), ∑ K : {K : KTag tag // k₁Of tag K = k₁.val},
            Nat.card {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1.1} := by
          simp_rw [Nat.card_sigma]
  have hbfac : b₁.factorial * b₂.factorial ≤ q.factorial := by
    have h1 : b₁.factorial * b₂.factorial ≤ (b₁ + b₂).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (n := b₁ + b₂) (k := b₁) (by omega)
      rw [Nat.add_sub_cancel_left] at this
      have hch : 1 ≤ Nat.choose (b₁ + b₂) b₁ := Nat.choose_pos (by omega)
      nlinarith
    exact h1.trans (Nat.factorial_le (by omega))
  have hbfacR : (b₁.factorial : ℝ) * (b₂.factorial : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast hbfac
  calc (Nat.card (SubTag tag) : ℝ)
      ≤ ∑ k₁ : Fin (b₁ / 3 + 1), ∑ K : {K : KTag tag // k₁Of tag K = k₁.val},
          (Nat.card {H : SubTag tag // H.1.map (wreathPi (W q)) = K.1.1} : ℝ) := by
        exact_mod_cast hSubTag_sum
    _ ≤ ∑ k₁ : Fin (b₁ / 3 + 1), ∑ K : {K : KTag tag // k₁Of tag K = k₁.val},
          ∑ uB : Fin (b + 1), ∑ uF : Fin (f + 1),
            (2 * ((b : ℝ) + 1) *
              (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ))) *
            (3 : ℝ) ^ ((b - uB.val) * (k₁.val + 2 * (b₂ / 9))) *
            (2 * (3 : ℝ) ^ (uF.val * (f - uF.val))) *
            (3 : ℝ) ^ ((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9)))) := by
        refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun K _ => ?_
        have h := card_H_given_K_le tag K.1
        simpa only [K.2] using h
    _ = ∑ k₁ : Fin (b₁ / 3 + 1),
          (Nat.card {K : KTag tag // k₁Of tag K = k₁.val} : ℝ) *
            ∑ uB : Fin (b + 1), ∑ uF : Fin (f + 1),
              (2 * ((b : ℝ) + 1) *
                (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ))) *
              (3 : ℝ) ^ ((b - uB.val) * (k₁.val + 2 * (b₂ / 9))) *
              (2 * (3 : ℝ) ^ (uF.val * (f - uF.val))) *
              (3 : ℝ) ^ ((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9)))) := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    _ ≤ ∑ k₁ : Fin (b₁ / 3 + 1),
          ((b₁.factorial : ℝ) * (b₂.factorial : ℝ) *
            (2 * (3 : ℝ) ^ (k₁.val * (b₁ / 3 - k₁.val))) *
            ((3 : ℝ) ^ ((b₂ : ℝ) ^ 2 / 27) * (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) *
            (3 : ℝ) ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9)))) *
            ∑ uB : Fin (b + 1), ∑ uF : Fin (f + 1),
              (2 * ((b : ℝ) + 1) *
                (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ))) *
              (3 : ℝ) ^ ((b - uB.val) * (k₁.val + 2 * (b₂ / 9))) *
              (2 * (3 : ℝ) ^ (uF.val * (f - uF.val))) *
              (3 : ℝ) ^ ((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9)))) := by
        refine Finset.sum_le_sum fun k₁ _ => ?_
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        refine (card_KTag_rank_le tag k₁).trans ?_
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hIH (by positivity)
    _ ≤ ∑ k₁ : Fin (b₁ / 3 + 1), ∑ uB : Fin (b + 1), ∑ uF : Fin (f + 1),
          (q.factorial : ℝ) * (8 * ((q : ℝ) + 1)) *
            (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) *
            (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ)) := by
        refine Finset.sum_le_sum fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun uB _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun uF _ => ?_
        have hbq : ((b : ℝ) + 1) ≤ (q : ℝ) + 1 := by
          have hR : (b : ℝ) ≤ q := by exact_mod_cast (show b ≤ q by omega)
          linarith
        have hrearr :
            ((b₁.factorial : ℝ) * (b₂.factorial : ℝ) *
              (2 * (3 : ℝ) ^ (k₁.val * (b₁ / 3 - k₁.val))) *
              ((3 : ℝ) ^ ((b₂ : ℝ) ^ 2 / 27) * (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) *
              (3 : ℝ) ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9)))) *
            ((2 * ((b : ℝ) + 1) *
              (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ))) *
            (3 : ℝ) ^ ((b - uB.val) * (k₁.val + 2 * (b₂ / 9))) *
            (2 * (3 : ℝ) ^ (uF.val * (f - uF.val))) *
            (3 : ℝ) ^ ((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9))))) =
            ((b₁.factorial : ℝ) * (b₂.factorial : ℝ)) * (8 * ((b : ℝ) + 1)) *
              ((3 : ℝ) ^ (k₁.val * (b₁ / 3 - k₁.val)) *
                (3 : ℝ) ^ ((b₂ : ℝ) ^ 2 / 27) *
                (3 : ℝ) ^ ((b₁ / 3 - k₁.val) * (2 * (b₂ / 9))) *
                (3 : ℝ) ^ (min ((b - uB.val : ℕ) : ℝ) (uB.val : ℝ) * ((b / 3 : ℕ) : ℝ)) *
                (3 : ℝ) ^ ((b - uB.val) * (k₁.val + 2 * (b₂ / 9))) *
                (3 : ℝ) ^ (uF.val * (f - uF.val)) *
                (3 : ℝ) ^ ((f - uF.val) * (b / 3 + (k₁.val + 2 * (b₂ / 9))))) *
              (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ)) := by ring
        rw [hrearr]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul hbfacR (by linarith) (by positivity) (by positivity))
          (p3_three_pow_comb hfb hb12 k₁ uB uF) (by positivity) (by positivity)
    _ = ((b₁ / 3 + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * ((f + 1 : ℕ) : ℝ) *
          ((q.factorial : ℝ) * (8 * ((q : ℝ) + 1)) *
            (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) *
            (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ ((q : ℝ) + 1) * ((q : ℝ) + 1) * ((q : ℝ) + 1) *
          ((q.factorial : ℝ) * (8 * ((q : ℝ) + 1)) *
            (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) *
            (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 : ((b₁ / 3 + 1 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (show b₁ / 3 + 1 ≤ q + 1 by omega)
        have h2 : ((b + 1 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (show b + 1 ≤ q + 1 by omega)
        have h3 : ((f + 1 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (show f + 1 ≤ q + 1 by omega)
        exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
    _ = _ := by ring

private lemma card_subgroups_W_le (m : ℕ) :
    (Nat.card (Subgroup (W m)) : ℝ) ≤
      (3 : ℝ) ^ ((m : ℝ) ^ 2 / 27) * (2 : ℝ) ^ (5 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : 3 ≤ m
    · rw [card_subgroups_W_eq_wreath m hm]
      set q := m / 3 with hq_def
      have hq_lt : q < m := Nat.div_lt_self (by omega) (by decide)
      have h3q : 3 * q ≤ m := Nat.mul_div_le m 3
      let tagOf (H : Subgroup (WreathEl (Fin q) (W q))) : Fin q → Fin 3 := fun x =>
        if Nat.card (MulAction.orbit ((H.map (wreathPi (W q))).map (W q).subtype) x) = 1 then 0
        else if Nat.card (MulAction.orbit ((H.map (wreathPi (W q))).map (W q).subtype) x) = 3 then 1 else 2
      have hpart_tag : Nat.card (Subgroup (WreathEl (Fin q) (W q))) ≤
          ∑ tag : Fin q → Fin 3, Nat.card (SubTag tag) := by
        let _ : Fintype (Subgroup (WreathEl (Fin q) (W q))) := Fintype.ofFinite _
        let _ : ∀ tag : Fin q → Fin 3, Fintype (SubTag tag) := fun _ => Fintype.ofFinite _
        let enc : Subgroup (WreathEl (Fin q) (W q)) → Σ tag : Fin q → Fin 3, SubTag tag :=
          fun H => ⟨tagOf H, ⟨H, rfl⟩⟩
        have hinj : Function.Injective enc := fun H₁ H₂ h => congrArg (fun p => p.2.1) h
        calc Nat.card (Subgroup (WreathEl (Fin q) (W q)))
            ≤ Nat.card (Σ tag : Fin q → Fin 3, SubTag tag) := Nat.card_le_card_of_injective enc hinj
          _ = ∑ tag : Fin q → Fin 3, Nat.card (SubTag tag) := Nat.card_sigma
      have htag_le : ∀ tag : Fin q → Fin 3,
          (Nat.card (SubTag tag) : ℝ) ≤
            (q.factorial : ℝ) * (8 * ((q : ℝ) + 1) ^ 4) *
              (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) * (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ)) := by
        intro tag
        apply card_subTag_le tag
        have hb2q : Fintype.card (B2Set tag) ≤ q := by
          have := Fintype.card_subtype_le (fun x : Fin q => tag x = 2)
          simpa only [Fintype.card_fin] using this
        have hb2m : Fintype.card (B2Set tag) < m := lt_of_le_of_lt hb2q hq_lt
        refine (ih (Fintype.card (B2Set tag)) hb2m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hlogm : 0 ≤ Real.logb 2 (m : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
        have hlog_le : Real.logb 2 (Fintype.card (B2Set tag) : ℝ) ≤ Real.logb 2 (m : ℝ) := by
          rcases Nat.eq_zero_or_pos (Fintype.card (B2Set tag)) with hb0 | hbpos
          · simp [hb0, hlogm]
          · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hbpos)
              (by exact_mod_cast hb2m.le)
        have hb2qR : (Fintype.card (B2Set tag) : ℝ) ≤ q := by exact_mod_cast hb2q
        calc 5 * (Fintype.card (B2Set tag) : ℝ) * Real.logb 2 (Fintype.card (B2Set tag) : ℝ)
            ≤ 5 * (Fintype.card (B2Set tag) : ℝ) * Real.logb 2 (m : ℝ) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ ≤ 5 * (q : ℝ) * Real.logb 2 (m : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hlogm
      have h3q_pow : ((q : ℝ) ^ 2 / 3) ≤ (m : ℝ) ^ 2 / 27 := by
        have hq3 : 3 * (q : ℝ) ≤ m := by exact_mod_cast h3q
        nlinarith [sq_nonneg (3 * (q : ℝ)), sq_nonneg (m : ℝ)]
      have hpref : (3 : ℝ) ^ q * (q.factorial : ℝ) * (8 * ((q : ℝ) + 1) ^ 4) ≤
          (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have hq3 : 3 * (q : ℝ) ≤ m := by exact_mod_cast h3q
        have h3q_fac : (3 : ℝ) ^ q * (q.factorial : ℝ) ≤ (m : ℝ) ^ q := by
          have hfac : (q.factorial : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
          calc (3 : ℝ) ^ q * (q.factorial : ℝ)
              ≤ (3 : ℝ) ^ q * (q : ℝ) ^ q := mul_le_mul_of_nonneg_left hfac (by positivity)
            _ = (3 * (q : ℝ)) ^ q := (mul_pow _ _ _).symm
            _ ≤ (m : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hq3 q
        have h8q4 : 8 * ((q : ℝ) + 1) ^ 4 ≤ (m : ℝ) ^ (2 * m) := by
          have hq1 : (q : ℝ) + 1 ≤ m := by linarith
          have h8 : (8 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          have h6 : 8 * ((q : ℝ) + 1) ^ 4 ≤ (m : ℝ) ^ (6 : ℕ) := by
            calc 8 * ((q : ℝ) + 1) ^ 4 ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 4 :=
                  mul_le_mul h8 (pow_le_pow_left₀ (by positivity) hq1 4) (by positivity) (by positivity)
              _ = (m : ℝ) ^ (6 : ℕ) := by ring
          exact h6.trans (pow_le_pow_right₀ (by linarith) (by omega : 6 ≤ 2 * m))
        have hmq : (m : ℝ) ^ q ≤ (m : ℝ) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
        have hm3m : (3 : ℝ) ^ q * (q.factorial : ℝ) * (8 * ((q : ℝ) + 1) ^ 4) ≤ (m : ℝ) ^ (3 * m) := by
          calc _ ≤ (m : ℝ) ^ q * (m : ℝ) ^ (2 * m) := mul_le_mul h3q_fac h8q4 (by positivity) (by positivity)
            _ ≤ (m : ℝ) ^ m * (m : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hmq (by positivity)
            _ = (m : ℝ) ^ (3 * m) := by rw [← pow_add]; congr 1; omega
        have hpow_eq : (m : ℝ) ^ (3 * m) = (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          have hm_log : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hm0).symm
          calc (m : ℝ) ^ (3 * m)
              = (m : ℝ) ^ ((3 * m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ = ((2 : ℝ) ^ Real.logb 2 (m : ℝ)) ^ ((3 * m : ℕ) : ℝ) :=
                congrArg (fun x : ℝ => x ^ ((3 * m : ℕ) : ℝ)) hm_log
            _ = (2 : ℝ) ^ (Real.logb 2 (m : ℝ) * ((3 * m : ℕ) : ℝ)) :=
                (Real.rpow_mul (by norm_num) _ _).symm
            _ = (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by congr 1; push_cast; ring
        exact hm3m.trans (le_of_eq hpow_eq)
      have hlog_sum : 3 * (m : ℝ) * Real.logb 2 (m : ℝ) + 5 * (q : ℝ) * Real.logb 2 (m : ℝ) ≤
          5 * (m : ℝ) * Real.logb 2 (m : ℝ) := by
        have hlogm : 0 ≤ Real.logb 2 (m : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m))
        have hq3 : 3 * (q : ℝ) ≤ m := by exact_mod_cast h3q
        nlinarith
      calc (Nat.card (Subgroup (WreathEl (Fin q) (W q))) : ℝ)
          ≤ ∑ tag : Fin q → Fin 3, (Nat.card (SubTag tag) : ℝ) := by exact_mod_cast hpart_tag
        _ ≤ ∑ _ : Fin q → Fin 3,
              (q.factorial : ℝ) * (8 * ((q : ℝ) + 1) ^ 4) *
                (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) * (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ)) :=
            Finset.sum_le_sum fun tag _ => htag_le tag
        _ = (3 : ℝ) ^ q * ((q.factorial : ℝ) * (8 * ((q : ℝ) + 1) ^ 4) *
              (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) * (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = (3 : ℝ) ^ ((q : ℝ) ^ 2 / 3) *
              (((3 : ℝ) ^ q * (q.factorial : ℝ) * (8 * ((q : ℝ) + 1) ^ 4)) *
                (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) := by ring
        _ ≤ (3 : ℝ) ^ ((m : ℝ) ^ 2 / 27) *
              ((2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ)) *
                (2 : ℝ) ^ (5 * (q : ℝ) * Real.logb 2 (m : ℝ))) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) h3q_pow)
              (mul_le_mul_of_nonneg_right hpref (by positivity)) (by positivity) (by positivity)
        _ = (3 : ℝ) ^ ((m : ℝ) ^ 2 / 27) *
              (2 : ℝ) ^ (3 * (m : ℝ) * Real.logb 2 (m : ℝ) + 5 * (q : ℝ) * Real.logb 2 (m : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]
        _ ≤ (3 : ℝ) ^ ((m : ℝ) ^ 2 / 27) * (2 : ℝ) ^ (5 * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_sum) (by positivity)
    · have hWbot : W m = ⊥ := by unfold W; rw [dif_neg hm]
      have hsub1 : Nat.card (Subgroup (W m)) ≤ 1 := by
        have : Subsingleton (W m) := by
          rw [hWbot]; exact ⟨fun a b => Subtype.ext (by rw [Subgroup.mem_bot.mp a.2, Subgroup.mem_bot.mp b.2])⟩
        have : Subsingleton (Subgroup (W m)) := ⟨fun A B => by ext x; rw [Subsingleton.elim x 1]; simp⟩
        exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
      have h1 : (Nat.card (Subgroup (W m)) : ℝ) ≤ 1 := by exact_mod_cast hsub1
      have hlogm : 0 ≤ Real.logb 2 (m : ℝ) := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp
        · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hmpos)
      have hr1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((m : ℝ) ^ 2 / 27) := Real.one_le_rpow (by norm_num) (by positivity)
      have hr2 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith

/- --- Part P3-5: Final theorem for R2.H2 --- -/

private lemma logb_two_three_div_27_le : Real.logb 2 (3 : ℝ) / 27 ≤ (1 : ℝ) / 16 := by
  have h16 : (3 : ℝ) ^ (16 : ℕ) ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
  have hlog : Real.logb 2 ((3 : ℝ) ^ (16 : ℕ)) ≤ Real.logb 2 ((2 : ℝ) ^ (27 : ℕ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h16
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  push_cast at hlog
  linarith

private theorem erdos1162_p3_bound :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1.H1 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨6, by norm_num, ?_⟩
  intro m hm
  obtain ⟨P₀, hP₀⟩ := W_sylow m
  have hcover : ∀ P : {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P},
      ∃ p : Equiv.Perm (Fin m) × Subgroup (W m),
        (p.2.map (W m).subtype).map (MulAut.conj p.1).toMonoidHom = P.1 := by
    intro P
    obtain ⟨Q, hQ⟩ := P.2.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) P₀ Q
    have hleW : P.1.map (MulAut.conj g⁻¹).toMonoidHom ≤ W m := by
      rintro _ ⟨x, hx, rfl⟩
      have hxQ : x ∈ (Q : Subgroup (Equiv.Perm (Fin m))) := hQ hx
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxQ
      rw [← hP₀]
      simpa [MulAut.smul_def, MulAut.conj_apply] using hxQ
    refine ⟨(g, (P.1.map (MulAut.conj g⁻¹).toMonoidHom).comap (W m).subtype), ?_⟩
    rw [Subgroup.map_comap_eq_self (by simpa using hleW), Subgroup.map_map]
    have hcomp : (MulAut.conj g).toMonoidHom.comp (MulAut.conj g⁻¹).toMonoidHom = MonoidHom.id _ := by
      ext x; simp [MulAut.conj_apply, mul_assoc]
    rw [hcomp, Subgroup.map_id]
  choose enc henc using hcover
  have henc_inj : Function.Injective enc := fun A B h => by
    apply Subtype.ext
    rw [← henc A, ← henc B, h]
  have hcard_nat : Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} ≤
      m.factorial * Nat.card (Subgroup (W m)) := by
    calc Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P}
        ≤ Nat.card (Equiv.Perm (Fin m) × Subgroup (W m)) :=
          Nat.card_le_card_of_injective enc henc_inj
      _ = m.factorial * Nat.card (Subgroup (W m)) := by
          rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hfac : (m.factorial : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
    have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    have h2 : (m : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm0,
        Real.rpow_natCast]
    exact h1.trans (le_of_eq h2)
  have h3pow : (3 : ℝ) ^ ((m : ℝ) ^ 2 / 27) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16) := by
    have h3log : (3 : ℝ) = (2 : ℝ) ^ Real.logb 2 (3 : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm
    calc (3 : ℝ) ^ ((m : ℝ) ^ 2 / 27)
        = ((2 : ℝ) ^ Real.logb 2 (3 : ℝ)) ^ ((m : ℝ) ^ 2 / 27) :=
          congrArg (fun x : ℝ => x ^ ((m : ℝ) ^ 2 / 27)) h3log
      _ = (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * ((m : ℝ) ^ 2 / 27)) :=
          (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have h := mul_le_mul_of_nonneg_right logb_two_three_div_27_le (sq_nonneg (m : ℝ))
          linarith
  have hR : (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ) ≤
      (m.factorial : ℝ) * (Nat.card (Subgroup (W m)) : ℝ) := by exact_mod_cast hcard_nat
  calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ)
      ≤ (m.factorial : ℝ) * (Nat.card (Subgroup (W m)) : ℝ) := hR
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
          ((3 : ℝ) ^ ((m : ℝ) ^ 2 / 27) * (2 : ℝ) ^ (5 * (m : ℝ) * Real.logb 2 (m : ℝ))) :=
        mul_le_mul hfac (card_subgroups_W_le m) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
          ((2 : ℝ) ^ ((m : ℝ) ^ 2 / 16) * (2 : ℝ) ^ (5 * (m : ℝ) * Real.logb 2 (m : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h3pow (by positivity)
    _ = (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16) *
          ((2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
            (2 : ℝ) ^ (5 * (m : ℝ) * Real.logb 2 (m : ℝ))) := by ring
    _ = (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + 6 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H1.erdos1162_p3_bound
