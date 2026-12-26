import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Classical

namespace OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1_H2

private abbrev EdgeType (n : ℕ) := {e : Sym2 (Fin n) // e ∈ Sym2.diagSetᶜ}

private noncomputable def graphEquivFinsetEdges (n : ℕ) :
    SimpleGraph (Fin n) ≃ Finset (EdgeType n) where
  toFun G := Finset.univ.filter fun e => e.1 ∈ G.edgeSet
  invFun S := SimpleGraph.fromEdgeSet
    (Subtype.val '' (S : Set (EdgeType n)))
  left_inv G := by
    have hset : Subtype.val '' ((Finset.univ.filter fun e : EdgeType n =>
        e.1 ∈ G.edgeSet) : Set (EdgeType n)) = G.edgeSet := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', _⟩, he', rfl⟩
        exact he'
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    change SimpleGraph.fromEdgeSet
      (Subtype.val '' ((Finset.univ.filter fun e : EdgeType n =>
        e.1 ∈ G.edgeSet) : Set (EdgeType n))) = G
    rw [hset, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv S := by
    ext ⟨e, he⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨⟨⟨e', he'⟩, hS, hEq⟩, _⟩
      have hsub : (⟨e', he'⟩ : EdgeType n) = ⟨e, he⟩ := Subtype.ext hEq
      rwa [← hsub]
    · intro hS
      exact ⟨⟨⟨e, he⟩, hS, rfl⟩, he⟩

private lemma card_graphEquivFinsetEdges (n : ℕ) (G : SimpleGraph (Fin n)) :
    (graphEquivFinsetEdges n G).card = G.edgeFinset.card := by
  have himg : (graphEquivFinsetEdges n G).image Subtype.val = G.edgeFinset := by
    ext e
    simp only [Finset.mem_image, graphEquivFinsetEdges, Equiv.coe_fn_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨⟨e', _⟩, he', rfl⟩
      exact he'
    · intro he
      exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

private lemma card_edgeType (n : ℕ) : Fintype.card (EdgeType n) = n.choose 2 := by
  rw [Sym2.card_diagSet_compl, Fintype.card_fin]

private lemma card_graphSlice (n k : ℕ) :
    ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun G => G.edgeFinset.card = k)).card = (n.choose 2).choose k := by
  have hbij : ((Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun G => G.edgeFinset.card = k)).card =
      ((Finset.univ : Finset (EdgeType n)).powersetCard k).card := by
    apply Finset.card_bij (fun G _ => graphEquivFinsetEdges n G)
    · intro G hG
      have hc := (Finset.mem_filter.mp hG).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (card_graphEquivFinsetEdges n G).trans hc⟩
    · intro G₁ _ G₂ _ h
      exact (graphEquivFinsetEdges n).injective h
    · intro S hS
      have hc := (Finset.mem_powersetCard.mp hS).2
      refine ⟨(graphEquivFinsetEdges n).symm S, ?_, (graphEquivFinsetEdges n).apply_symm_apply S⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← card_graphEquivFinsetEdges, (graphEquivFinsetEdges n).apply_symm_apply, hc]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, card_edgeType]

private noncomputable def incEdges (n : ℕ) (v : Fin n) : Finset (EdgeType n) :=
  Finset.univ.filter fun e => v ∈ e.1

private lemma card_incEdges_le (n : ℕ) (v : Fin n) : (incEdges n v).card ≤ n := by
  classical
  let f : EdgeType n → Fin n := fun e =>
    if hv : v ∈ e.1 then Sym2.Mem.other hv else v
  have hinj : Set.InjOn f (incEdges n v : Set (EdgeType n)) := by
    intro e₁ he₁ e₂ he₂ hfeq
    have hv₁ : v ∈ e₁.1 := (Finset.mem_filter.mp he₁).2
    have hv₂ : v ∈ e₂.1 := (Finset.mem_filter.mp he₂).2
    have hother : Sym2.Mem.other hv₁ = Sym2.Mem.other hv₂ := by
      simpa [f, hv₁, hv₂] using hfeq
    apply Subtype.ext
    rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hother]
  calc (incEdges n v).card
      ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

private lemma mem_graphEquiv_mk {n : ℕ} (G : SimpleGraph (Fin n))
    {v w : Fin n} (hne : v ≠ w) :
    (⟨s(v, w), by simp [Sym2.mk_isDiag_iff, hne]⟩ : EdgeType n) ∈ graphEquivFinsetEdges n G ↔
      G.Adj v w := by
  simp [graphEquivFinsetEdges, SimpleGraph.mem_edgeSet]

private lemma edit_deg_le_inter_sdiff {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n))
    (hsub : graphEquivFinsetEdges n G₁ ⊆ graphEquivFinsetEdges n G₂) (v : Fin n) :
    (((Finset.univ : Finset (Fin n)).filter
      (fun w => ¬ (G₁.Adj v w ↔ G₂.Adj v w))).card) ≤
    ((graphEquivFinsetEdges n G₂ \ graphEquivFinsetEdges n G₁) ∩ incEdges n v).card := by
  let D := (Finset.univ : Finset (Fin n)).filter (fun w => ¬ (G₁.Adj v w ↔ G₂.Adj v w))
  by_cases hemp : D = ∅
  · change D.card ≤ _
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hvw₀ : v ≠ w₀ := by
      intro heq
      subst heq
      have h := (Finset.mem_filter.mp hw₀).2
      simp at h
    let e₀ : EdgeType n := ⟨s(v, w₀), by simp [Sym2.mk_isDiag_iff, hvw₀]⟩
    let g : Fin n → EdgeType n := fun w =>
      if hne : v ≠ w then ⟨s(v, w), by simp [Sym2.mk_isDiag_iff, hne]⟩ else e₀
    apply Finset.card_le_card_of_injOn g
    · intro w hw
      have hdiff : ¬ (G₁.Adj v w ↔ G₂.Adj v w) := (Finset.mem_filter.mp hw).2
      have hne : v ≠ w := by
        intro heq
        subst heq
        simp at hdiff
      have hg : g w = ⟨s(v, w), by simp [Sym2.mk_isDiag_iff, hne]⟩ := dif_pos hne
      rw [hg, Finset.mem_coe, Finset.mem_inter, Finset.mem_sdiff]
      have hm₁ := mem_graphEquiv_mk G₁ hne
      have hm₂ := mem_graphEquiv_mk G₂ hne
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_contra hn₂
        have hn₁ : ⟨s(v, w), by simp [Sym2.mk_isDiag_iff, hne]⟩ ∉ graphEquivFinsetEdges n G₁ :=
          fun h₁ => hn₂ (hsub h₁)
        have ha₁ : ¬ G₁.Adj v w := fun h => hn₁ (hm₁.mpr h)
        have ha₂ : ¬ G₂.Adj v w := fun h => hn₂ (hm₂.mpr h)
        exact hdiff (iff_of_false ha₁ ha₂)
      · intro h₁
        have h₂ := hsub h₁
        exact hdiff (iff_of_true (hm₁.mp h₁) (hm₂.mp h₂))
      · simp [incEdges]
    · intro w₁ hw₁ w₂ hw₂ hgeq
      have hne₁ : v ≠ w₁ := by
        intro heq; subst heq
        have h := (Finset.mem_filter.mp hw₁).2; simp at h
      have hne₂ : v ≠ w₂ := by
        intro heq; subst heq
        have h := (Finset.mem_filter.mp hw₂).2; simp at h
      have hsym : (s(v, w₁) : Sym2 (Fin n)) = s(v, w₂) := by
        have hsub_eq : (⟨s(v, w₁), by simp [Sym2.mk_isDiag_iff, hne₁]⟩ : EdgeType n) =
            ⟨s(v, w₂), by simp [Sym2.mk_isDiag_iff, hne₂]⟩ := by
          simpa [g, hne₁, hne₂] using hgeq
        exact congrArg Subtype.val hsub_eq
      rcases Sym2.eq_iff.mp hsym with ⟨_, h12⟩ | ⟨hv2, h1v⟩
      · exact h12
      · exact False.elim (hne₁ h1v.symm)

private lemma choose_eight_le_pow (x : ℕ) : x.choose 8 ≤ x ^ 8 := by
  have h1 : x.choose 8 ≤ Nat.factorial 8 * x.choose 8 :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos 8)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow x 8)

private lemma pow_sub_seven_le_fac_mul_choose (x : ℕ) :
    (x - 7) ^ 8 ≤ Nat.factorial 8 * x.choose 8 := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.pow_sub_le_descFactorial x 8
  have heq : x + 1 - 8 = x - 7 := by omega
  rwa [heq] at h

private lemma hypergeom_moment_eight {α : Type*} [DecidableEq α]
    (Pool B : Finset α) {Δ : ℕ} (hΔ : 8 ≤ Δ) :
    Pool.card.choose 8 *
      (∑ S ∈ Pool.powersetCard Δ, ((S ∩ B).card).choose 8) =
    (Pool ∩ B).card.choose 8 * Δ.choose 8 * Pool.card.choose Δ := by
  let D := Pool ∩ B
  have hinter_eq : ∀ S ∈ Pool.powersetCard Δ, S ∩ B = S ∩ D := by
    intro S hS
    have hsub := (Finset.mem_powersetCard.mp hS).1
    ext x
    simp only [D, Finset.mem_inter]
    exact ⟨fun ⟨hxS, hxB⟩ => ⟨hxS, hsub hxS, hxB⟩, fun ⟨hxS, _, hxB⟩ => ⟨hxS, hxB⟩⟩
  have hsum_D : (∑ S ∈ Pool.powersetCard Δ, ((S ∩ B).card).choose 8) =
      ∑ S ∈ Pool.powersetCard Δ, ((S ∩ D).card).choose 8 := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [hinter_eq S hS]
  rw [hsum_D]
  have hrew : ∀ S ∈ Pool.powersetCard Δ,
      ((S ∩ D).card).choose 8 = ∑ T ∈ D.powersetCard 8, (if T ⊆ S then 1 else 0) := by
    intro S _
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    apply congrArg Finset.card
    ext T
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    tauto
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ T ∈ D.powersetCard 8,
      (∑ S ∈ Pool.powersetCard Δ, (if T ⊆ S then 1 else 0)) =
        (Pool.card - 8).choose (Δ - 8) := by
    intro T hT
    obtain ⟨hTD, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hTPool : T ⊆ Pool := hTD.trans Finset.inter_subset_left
    rw [← Finset.card_filter]
    have hbij : ((Pool.powersetCard Δ).filter (fun S => T ⊆ S)).card =
        ((Pool \ T).powersetCard (Δ - 8)).card := by
      apply Finset.card_bij (fun S _ => S \ T)
      · intro S hS
        obtain ⟨hSPow, hTS⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSPool, hScard⟩ := Finset.mem_powersetCard.mp hSPow
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSPool (Finset.Subset.refl _), ?_⟩
        rw [Finset.card_sdiff_of_subset hTS, hScard, hTcard]
      · intro S₁ hS₁ S₂ hS₂ heq
        have hTS₁ := (Finset.mem_filter.mp hS₁).2
        have hTS₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.union_sdiff_of_subset hTS₁, ← Finset.union_sdiff_of_subset hTS₂, heq]
      · intro R hR
        obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
        have hdisj : Disjoint T R :=
          Finset.disjoint_left.mpr fun x hxT hxR => (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
        have hTRPool : T ∪ R ⊆ Pool :=
          Finset.union_subset hTPool (hRsub.trans Finset.sdiff_subset)
        have hTRcard : (T ∪ R).card = Δ := by
          rw [Finset.card_union_of_disjoint hdisj, hTcard, hRcard]
          omega
        refine ⟨T ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTRPool, hTRcard⟩,
          Finset.subset_union_left⟩, ?_⟩
        exact Finset.union_sdiff_cancel_left hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTPool, hTcard]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  have hcm := Nat.choose_mul (n := Pool.card) (k := Δ) (s := 8) hΔ
  calc Pool.card.choose 8 * (D.card.choose 8 * (Pool.card - 8).choose (Δ - 8))
      = D.card.choose 8 * (Pool.card.choose 8 * (Pool.card - 8).choose (Δ - 8)) := by ring
    _ = D.card.choose 8 * (Pool.card.choose Δ * Δ.choose 8) := by rw [← hcm]
    _ = D.card.choose 8 * Δ.choose 8 * Pool.card.choose Δ := by ring

private lemma hypergeom_tail_nat {α : Type*} [DecidableEq α]
    (Pool B : Finset α) (Δ : ℕ) {L : ℕ} (hL : 8 ≤ L) :
    ((Pool.powersetCard Δ).filter (fun S => L ≤ (S ∩ B).card)).card *
      L.choose 8 * Pool.card.choose 8 ≤
    B.card ^ 8 * Δ ^ 8 * Pool.card.choose Δ := by
  by_cases hΔ : 8 ≤ Δ
  · let Bad := (Pool.powersetCard Δ).filter (fun S => L ≤ (S ∩ B).card)
    have hmarkov : Bad.card * L.choose 8 ≤
        ∑ S ∈ Pool.powersetCard Δ, ((S ∩ B).card).choose 8 := by
      calc Bad.card * L.choose 8
          = ∑ _S ∈ Bad, L.choose 8 := by rw [Finset.sum_const]; simp only [smul_eq_mul]
        _ ≤ ∑ S ∈ Bad, ((S ∩ B).card).choose 8 :=
              Finset.sum_le_sum fun S hS => Nat.choose_le_choose 8 (Finset.mem_filter.mp hS).2
        _ ≤ ∑ S ∈ Pool.powersetCard Δ, ((S ∩ B).card).choose 8 :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hmul := Nat.mul_le_mul_left (Pool.card.choose 8) hmarkov
    rw [hypergeom_moment_eight Pool B hΔ] at hmul
    have hDB : (Pool ∩ B).card.choose 8 ≤ B.card ^ 8 :=
      (Nat.choose_le_choose 8 (Finset.card_le_card Finset.inter_subset_right)).trans
        (choose_eight_le_pow B.card)
    have hΔ8 : Δ.choose 8 ≤ Δ ^ 8 := choose_eight_le_pow Δ
    calc Bad.card * L.choose 8 * Pool.card.choose 8
        = Pool.card.choose 8 * (Bad.card * L.choose 8) := by ring
      _ ≤ (Pool ∩ B).card.choose 8 * Δ.choose 8 * Pool.card.choose Δ := hmul
      _ ≤ B.card ^ 8 * Δ ^ 8 * Pool.card.choose Δ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hDB hΔ8)
  · have hlt : Δ < 8 := Nat.lt_of_not_ge hΔ
    have hemp : (Pool.powersetCard Δ).filter (fun S => L ≤ (S ∩ B).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hle
      have hScard := (Finset.mem_powersetCard.mp hS).2
      have hinter : (S ∩ B).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      omega
    rw [hemp, Finset.card_empty, zero_mul, zero_mul]
    exact Nat.zero_le _

private noncomputable def badPool (m : ℕ) (Pool : Finset (EdgeType (2 * m))) (Δ L : ℕ) :
    Finset (Finset (EdgeType (2 * m))) :=
  (Pool.powersetCard Δ).filter fun S =>
    ∃ v : Fin (2 * m), L ≤ (S ∩ incEdges (2 * m) v).card

private lemma badPool_tail_nat (m : ℕ) (Pool : Finset (EdgeType (2 * m))) (Δ : ℕ)
    {L : ℕ} (hL : 8 ≤ L) :
    (badPool m Pool Δ L).card * L.choose 8 * Pool.card.choose 8 ≤
      512 * m ^ 9 * Δ ^ 8 * Pool.card.choose Δ := by
  have hsub : badPool m Pool Δ L ⊆
      (Finset.univ : Finset (Fin (2 * m))).biUnion (fun v =>
        (Pool.powersetCard Δ).filter (fun S => L ≤ (S ∩ incEdges (2 * m) v).card)) := by
    intro S hS
    obtain ⟨hSPow, v, hv⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨hSPow, hv⟩⟩
  have hbi : (badPool m Pool Δ L).card ≤
      ∑ v : Fin (2 * m),
        ((Pool.powersetCard Δ).filter (fun S => L ≤ (S ∩ incEdges (2 * m) v).card)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc (badPool m Pool Δ L).card * L.choose 8 * Pool.card.choose 8
      ≤ (∑ v : Fin (2 * m),
          ((Pool.powersetCard Δ).filter (fun S => L ≤ (S ∩ incEdges (2 * m) v).card)).card) *
          L.choose 8 * Pool.card.choose 8 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbi)
    _ = ∑ v : Fin (2 * m),
          (((Pool.powersetCard Δ).filter (fun S => L ≤ (S ∩ incEdges (2 * m) v).card)).card *
            L.choose 8 * Pool.card.choose 8) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ _v : Fin (2 * m), ((2 * m) ^ 8 * Δ ^ 8 * Pool.card.choose Δ) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hv := hypergeom_tail_nat Pool (incEdges (2 * m) v) Δ hL
        have hinc : (incEdges (2 * m) v).card ^ 8 ≤ (2 * m) ^ 8 :=
          Nat.pow_le_pow_left (card_incEdges_le (2 * m) v) 8
        exact hv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hinc))
    _ = 512 * m ^ 9 * Δ ^ 8 * Pool.card.choose Δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [smul_eq_mul]
        ring

private lemma rpow_five_div_four_le (m : ℕ) (hm : 16 ≤ m) :
    (m : ℝ) ^ (5 / 4 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  have hm_real : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hrhs_nn : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hlhs_nn : (0 : ℝ) ≤ (m : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_nonneg hm_nn _
  rw [← pow_le_pow_iff_left₀ hlhs_nn hrhs_nn (by decide : 4 ≠ 0)]
  rw [← Real.rpow_natCast ((m : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hm_nn]
  have hexp : (5 / 4 : ℝ) * (4 : ℕ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  have h1 : (m : ℝ) ≤ ((m : ℝ) - 1) ^ 2 := by nlinarith
  have h2 : ((m : ℝ) - 1) ^ 2 ≤ ((m : ℝ) - 1) ^ 4 := by nlinarith
  have h3 : (m : ℝ) ≤ ((m : ℝ) - 1) ^ 4 := h1.trans h2
  have h4 : (m : ℝ) ^ 4 * (m : ℝ) ≤ (m : ℝ) ^ 4 * ((m : ℝ) - 1) ^ 4 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc (m : ℝ) ^ 5 = (m : ℝ) ^ 4 * (m : ℝ) := by ring
    _ ≤ (m : ℝ) ^ 4 * ((m : ℝ) - 1) ^ 4 := h4
    _ = ((m : ℝ) * ((m : ℝ) - 1)) ^ 4 := by ring

private lemma choose_two_even_real (m : ℕ) (hm : 1 ≤ m) :
    (((2 * m).choose 2 : ℕ) : ℝ) = (m : ℝ) * (2 * (m : ℝ) - 1) := by
  have hnat : (2 * m).choose 2 = m * (2 * m - 1) := by
    calc (2 * m).choose 2 = 2 * m * (2 * m - 1) / 2 := Nat.choose_two_right (2 * m)
      _ = 2 * (m * (2 * m - 1)) / 2 := by rw [mul_assoc]
      _ = m * (2 * m - 1) := Nat.mul_div_right _ (by decide : 0 < 2)
  rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
  push_cast
  ring

private lemma slice_bounds_of_typ (m : ℕ) (hm : 16 ≤ m) (j : ℕ)
    (hj : |(2 : ℝ) * (j : ℝ) - ((2 * m).choose 2 : ℝ)| ≤ (m : ℝ) ^ (5 / 4 : ℝ)) :
    j ≤ (2 * m).choose 2 ∧
      (m : ℝ) ^ 2 / 2 ≤ (j : ℝ) ∧
      (m : ℝ) ^ 2 / 2 ≤ (((2 * m).choose 2 - j : ℕ) : ℝ) := by
  let N := (2 * m).choose 2
  have hm_real : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrpow := rpow_five_div_four_le m hm
  have hN := choose_two_even_real m (by omega)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hj
  have hj_lo : (m : ℝ) ^ 2 ≤ 2 * (j : ℝ) := by nlinarith
  have hj_lt : (j : ℝ) < (N : ℝ) := by nlinarith
  have hj_le : j ≤ N := le_of_lt (by exact_mod_cast hj_lt)
  have hsub_cast : (((N - j : ℕ) : ℝ)) = (N : ℝ) - (j : ℝ) := Nat.cast_sub hj_le
  refine ⟨hj_le, by linarith, ?_⟩
  rw [hsub_cast]
  nlinarith

private lemma badPool_tail_real (m : ℕ) (Pool : Finset (EdgeType (2 * m)))
    (Δ L : ℕ) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (hm16 : 16 ≤ m)
    (ha_sqrt : 14 ≤ a * Real.sqrt (2 * m))
    (hL_gt : a * Real.sqrt (2 * m) < (L : ℝ))
    (hPool : (m : ℝ) ^ 2 / 2 ≤ (Pool.card : ℝ))
    (hΔ : (Δ : ℝ) ≤ (m : ℝ) ^ (5 / 4 : ℝ))
    (hm_large : (1024 * ((Nat.factorial 8 : ℝ) ^ 2)) /
        (((a ^ 2 / 2) ^ 4) * ((1 / 4 : ℝ) ^ 8) * ε) ≤ (m : ℝ)) :
    ((badPool m Pool Δ L).card : ℝ) ≤ (ε / 2) * (Pool.card.choose Δ : ℝ) := by
  have hm_real : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hL_real14 : (14 : ℝ) < (L : ℝ) := lt_of_le_of_lt ha_sqrt hL_gt
  have hL14 : 14 < L := by exact_mod_cast hL_real14
  have hL8 : 8 ≤ L := by omega
  have hL7 : 7 ≤ L := by omega
  have hL_sub : (a / 2) * Real.sqrt (2 * m) ≤ ((L - 7 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hL7]
    push_cast
    linarith
  have hL_sq : (a ^ 2 / 2) * (m : ℝ) ≤ ((L - 7 : ℕ) : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hL_sub 2
    have h2m_nn : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    have hlhs : ((a / 2) * Real.sqrt (2 * m)) ^ 2 = (a ^ 2 / 2) * (m : ℝ) := by
      calc ((a / 2) * Real.sqrt (2 * m)) ^ 2
          = (a / 2) ^ 2 * (Real.sqrt (2 * m)) ^ 2 := by ring
        _ = (a / 2) ^ 2 * (2 * (m : ℝ)) := by rw [Real.sq_sqrt h2m_nn]
        _ = (a ^ 2 / 2) * (m : ℝ) := by ring
    rwa [hlhs] at hsq
  have hL_pow8 : (a ^ 2 / 2) ^ 4 * (m : ℝ) ^ 4 ≤
      (Nat.factorial 8 : ℝ) * (L.choose 8 : ℝ) := by
    have h4 := pow_le_pow_left₀ (by positivity) hL_sq 4
    have hfac : ((L - 7 : ℕ) : ℝ) ^ 8 ≤ (Nat.factorial 8 : ℝ) * (L.choose 8 : ℝ) := by
      exact_mod_cast pow_sub_seven_le_fac_mul_choose L
    calc (a ^ 2 / 2) ^ 4 * (m : ℝ) ^ 4
        = ((a ^ 2 / 2) * (m : ℝ)) ^ 4 := by ring
      _ ≤ (((L - 7 : ℕ) : ℝ) ^ 2) ^ 4 := h4
      _ = ((L - 7 : ℕ) : ℝ) ^ 8 := by ring
      _ ≤ (Nat.factorial 8 : ℝ) * (L.choose 8 : ℝ) := hfac
  have hM128_real : (128 : ℝ) ≤ (Pool.card : ℝ) := by nlinarith
  have hM7 : 7 ≤ Pool.card := by
    have h128 : 128 ≤ Pool.card := by exact_mod_cast hM128_real
    omega
  have hM_sub : (1 / 4 : ℝ) * (m : ℝ) ^ 2 ≤ ((Pool.card - 7 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hM7]
    push_cast
    nlinarith
  have hM_pow8 : (1 / 4 : ℝ) ^ 8 * (m : ℝ) ^ 16 ≤
      (Nat.factorial 8 : ℝ) * (Pool.card.choose 8 : ℝ) := by
    have h8 := pow_le_pow_left₀ (by positivity) hM_sub 8
    have hfac : ((Pool.card - 7 : ℕ) : ℝ) ^ 8 ≤
        (Nat.factorial 8 : ℝ) * (Pool.card.choose 8 : ℝ) := by
      exact_mod_cast pow_sub_seven_le_fac_mul_choose Pool.card
    calc (1 / 4 : ℝ) ^ 8 * (m : ℝ) ^ 16
        = ((1 / 4 : ℝ) * (m : ℝ) ^ 2) ^ 8 := by ring
      _ ≤ ((Pool.card - 7 : ℕ) : ℝ) ^ 8 := h8
      _ ≤ (Nat.factorial 8 : ℝ) * (Pool.card.choose 8 : ℝ) := hfac
  have hΔ_pow8 : (Δ : ℝ) ^ 8 ≤ (m : ℝ) ^ 10 := by
    have h8 := pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ 8
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := le_of_lt hm_pos
    have hrp : ((m : ℝ) ^ (5 / 4 : ℝ)) ^ 8 = (m : ℝ) ^ 10 := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (5 / 4 : ℝ)) 8, ← Real.rpow_mul hm_nn]
      have hexp : (5 / 4 : ℝ) * (8 : ℕ) = ((10 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    rwa [hrp] at h8
  have hnat_ineq : ((badPool m Pool Δ L).card : ℝ) * (L.choose 8 : ℝ) * (Pool.card.choose 8 : ℝ) ≤
      512 * (m : ℝ) ^ 9 * (Δ : ℝ) ^ 8 * (Pool.card.choose Δ : ℝ) := by
    exact_mod_cast badPool_tail_nat m Pool Δ hL8
  let denConst : ℝ := ((a ^ 2 / 2) ^ 4) * ((1 / 4 : ℝ) ^ 8)
  have hden_pos : 0 < denConst := by dsimp [denConst]; positivity
  have hprod_den : denConst * (m : ℝ) ^ 20 ≤
      ((Nat.factorial 8 : ℝ) ^ 2) * ((L.choose 8 : ℝ) * (Pool.card.choose 8 : ℝ)) := by
    have hm := mul_le_mul hL_pow8 hM_pow8 (by positivity) (by positivity)
    calc denConst * (m : ℝ) ^ 20
        = ((a ^ 2 / 2) ^ 4 * (m : ℝ) ^ 4) * ((1 / 4 : ℝ) ^ 8 * (m : ℝ) ^ 16) := by
            dsimp [denConst]; ring
      _ ≤ ((Nat.factorial 8 : ℝ) * (L.choose 8 : ℝ)) *
            ((Nat.factorial 8 : ℝ) * (Pool.card.choose 8 : ℝ)) := hm
      _ = ((Nat.factorial 8 : ℝ) ^ 2) * ((L.choose 8 : ℝ) * (Pool.card.choose 8 : ℝ)) := by ring
  have hstep1 : ((badPool m Pool Δ L).card : ℝ) * (denConst * (m : ℝ) ^ 20) ≤
      512 * ((Nat.factorial 8 : ℝ) ^ 2) * (m : ℝ) ^ 19 * (Pool.card.choose Δ : ℝ) := by
    calc ((badPool m Pool Δ L).card : ℝ) * (denConst * (m : ℝ) ^ 20)
        ≤ ((badPool m Pool Δ L).card : ℝ) *
            (((Nat.factorial 8 : ℝ) ^ 2) * ((L.choose 8 : ℝ) * (Pool.card.choose 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_den (Nat.cast_nonneg _)
      _ = ((Nat.factorial 8 : ℝ) ^ 2) *
            (((badPool m Pool Δ L).card : ℝ) * (L.choose 8 : ℝ) * (Pool.card.choose 8 : ℝ)) := by ring
      _ ≤ ((Nat.factorial 8 : ℝ) ^ 2) *
            (512 * (m : ℝ) ^ 9 * (Δ : ℝ) ^ 8 * (Pool.card.choose Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hnat_ineq (by positivity)
      _ ≤ ((Nat.factorial 8 : ℝ) ^ 2) *
            (512 * (m : ℝ) ^ 9 * (m : ℝ) ^ 10 * (Pool.card.choose Δ : ℝ)) := by
          gcongr
      _ = 512 * ((Nat.factorial 8 : ℝ) ^ 2) * (m : ℝ) ^ 19 * (Pool.card.choose Δ : ℝ) := by ring
  have hm_eps : 512 * ((Nat.factorial 8 : ℝ) ^ 2) ≤ (ε / 2) * denConst * (m : ℝ) := by
    have hdiv := hm_large
    change (1024 * ((Nat.factorial 8 : ℝ) ^ 2)) / (denConst * ε) ≤ (m : ℝ) at hdiv
    rw [div_le_iff₀ (mul_pos hden_pos hε)] at hdiv
    have h1 : 2 * (512 * ((Nat.factorial 8 : ℝ) ^ 2)) = 1024 * ((Nat.factorial 8 : ℝ) ^ 2) := by ring
    have h2 : (m : ℝ) * (denConst * ε) = 2 * ((ε / 2) * denConst * (m : ℝ)) := by ring
    rw [← h1, h2] at hdiv
    exact le_of_mul_le_mul_left hdiv (by norm_num : (0 : ℝ) < 2)
  have hstep2 : 512 * ((Nat.factorial 8 : ℝ) ^ 2) * (m : ℝ) ^ 19 * (Pool.card.choose Δ : ℝ) ≤
      ((ε / 2) * (Pool.card.choose Δ : ℝ)) * (denConst * (m : ℝ) ^ 20) := by
    have hmul19 : (0 : ℝ) ≤ (m : ℝ) ^ 19 * (Pool.card.choose Δ : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_right hm_eps hmul19
    calc 512 * ((Nat.factorial 8 : ℝ) ^ 2) * (m : ℝ) ^ 19 * (Pool.card.choose Δ : ℝ)
        = (512 * ((Nat.factorial 8 : ℝ) ^ 2)) * ((m : ℝ) ^ 19 * (Pool.card.choose Δ : ℝ)) := by ring
      _ ≤ ((ε / 2) * denConst * (m : ℝ)) * ((m : ℝ) ^ 19 * (Pool.card.choose Δ : ℝ)) := h
      _ = ((ε / 2) * (Pool.card.choose Δ : ℝ)) * (denConst * (m : ℝ) ^ 20) := by ring
  have hpos_factor : 0 < denConst * (m : ℝ) ^ 20 := mul_pos hden_pos (pow_pos hm_pos 20)
  exact le_of_mul_le_mul_right (hstep1.trans hstep2) hpos_factor

end OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1_H2

open OMA.P_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1_H2

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1.H2 := by
  intro ε a hε ha
  let denConst : ℝ := ((a ^ 2 / 2) ^ 4) * ((1 / 4 : ℝ) ^ 8)
  have hden_pos : 0 < denConst := by dsimp [denConst]; positivity
  let m_a : ℕ := Nat.ceil (98 / a ^ 2)
  let m_eps : ℕ := Nat.ceil ((1024 * ((Nat.factorial 8 : ℝ) ^ 2)) / (denConst * ε))
  let m₂ : ℕ := max (max 16 m_a) m_eps
  refine ⟨m₂, fun m hm k₀ k B hk₀_typ hk_typ hk₀_bad => ?_⟩
  have hm16 : 16 ≤ m :=
    le_trans (le_trans (le_max_left 16 m_a) (le_max_left _ m_eps)) hm
  have hm_a_le : m_a ≤ m :=
    le_trans (le_trans (le_max_right 16 m_a) (le_max_left _ m_eps)) hm
  have hm_eps_le : m_eps ≤ m :=
    le_trans (le_max_right _ m_eps) hm
  have ha_sqrt : (14 : ℝ) ≤ a * Real.sqrt (2 * m) := by
    have h1 : 98 / a ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_a_le)
    have h2 : (98 : ℝ) ≤ (m : ℝ) * a ^ 2 := (div_le_iff₀ (pow_pos ha 2)).mp h1
    have h2m_nn : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
    have hsq : (a * Real.sqrt (2 * m)) ^ 2 = 2 * (a ^ 2 * (m : ℝ)) := by
      calc (a * Real.sqrt (2 * m)) ^ 2
          = a ^ 2 * (Real.sqrt (2 * m)) ^ 2 := by ring
        _ = a ^ 2 * (2 * (m : ℝ)) := by rw [Real.sq_sqrt h2m_nn]
        _ = 2 * (a ^ 2 * (m : ℝ)) := by ring
    have hnn : (0 : ℝ) ≤ a * Real.sqrt (2 * m) := by positivity
    nlinarith
  have hm_large : (1024 * ((Nat.factorial 8 : ℝ) ^ 2)) /
      (((a ^ 2 / 2) ^ 4) * ((1 / 4 : ℝ) ^ 8) * ε) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_eps_le)
  let N : ℕ := (2 * m).choose 2
  obtain ⟨hk₀_le_N, hk₀_lo, hk₀_compl_lo⟩ := slice_bounds_of_typ m hm16 k₀ hk₀_typ
  obtain ⟨hk_le_N, hk_lo, hk_compl_lo⟩ := slice_bounds_of_typ m hm16 k hk_typ
  let L : ℕ := Nat.floor (a * Real.sqrt (2 * m)) + 1
  have hL_gt : a * Real.sqrt (2 * m) < (L : ℝ) := by
    dsimp [L]
    exact_mod_cast Nat.lt_floor_add_one (a * Real.sqrt (2 * m))
  have hlt_L_imp : ∀ c : ℕ, c < L → (c : ℝ) ≤ a * Real.sqrt (2 * m) := by
    intro c hc
    have hle_fl : c ≤ Nat.floor (a * Real.sqrt (2 * m)) := Nat.lt_succ_iff.mp hc
    have hcast : (c : ℝ) ≤ (Nat.floor (a * Real.sqrt (2 * m)) : ℝ) := by exact_mod_cast hle_fl
    exact hcast.trans (Nat.floor_le (by positivity))
  let φ := graphEquivFinsetEdges (2 * m)
  let Univ : Finset (EdgeType (2 * m)) := Finset.univ
  have hUniv_card : Univ.card = N := by
    dsimp [Univ, N]
    exact card_edgeType (2 * m)
  let SliceSet (r : ℕ) : Finset (Finset (EdgeType (2 * m))) := Univ.powersetCard r
  have hSliceSet_card (r : ℕ) : (SliceSet r).card = N.choose r := by
    dsimp [SliceSet]
    rw [Finset.card_powersetCard, hUniv_card]
  have hGraphSlice₀ :
      ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun G' => G'.edgeFinset.card = k₀)).card = N.choose k₀ :=
    card_graphSlice (2 * m) k₀
  have hGraphSlice_k :
      ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun G => G.edgeFinset.card = k)).card = N.choose k :=
    card_graphSlice (2 * m) k
  let Bad₀ : Finset (Finset (EdgeType (2 * m))) :=
    (SliceSet k₀).filter (fun A => φ.symm A ∉ B)
  have hBad₀_card_eq :
      Bad₀.card = ((Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
        (fun G' => G'.edgeFinset.card = k₀ ∧ G' ∉ B)).card := by
    apply Finset.card_bij (fun A _ => φ.symm A)
    · intro A hA
      obtain ⟨hAS, hnotP⟩ := Finset.mem_filter.mp hA
      have hAc : A.card = k₀ := (Finset.mem_powersetCard.mp hAS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hnotP⟩
      rw [← card_graphEquivFinsetEdges (2 * m), φ.apply_symm_apply, hAc]
    · intro A₁ _ A₂ _ h
      exact φ.symm.injective h
    · intro G' hG'
      obtain ⟨_, hcG', hnotP⟩ := Finset.mem_filter.mp hG'
      refine ⟨φ G', Finset.mem_filter.mpr ⟨?_, ?_⟩, φ.symm_apply_apply G'⟩
      · exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (card_graphEquivFinsetEdges (2 * m) G').trans hcG'⟩
      · rwa [φ.symm_apply_apply]
  have hBad₀_le : (Bad₀.card : ℝ) ≤ (ε / 2) * (N.choose k₀ : ℝ) := by
    rw [hBad₀_card_eq, ← hGraphSlice₀]
    exact hk₀_bad
  let TargetBadGraphs := (Finset.univ : Finset (SimpleGraph (Fin (2 * m)))).filter
    (fun G => G.edgeFinset.card = k ∧
      ¬ ∃ G' : SimpleGraph (Fin (2 * m)),
        G'.edgeFinset.card = k₀ ∧ G' ∈ B ∧
        ∀ v : Fin (2 * m),
          (((Finset.univ : Finset (Fin (2 * m))).filter
            (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))).card : ℝ) ≤
            a * Real.sqrt (2 * m))
  let TargetBadSet : Finset (Finset (EdgeType (2 * m))) := TargetBadGraphs.image φ
  have hTarget_card_eq : TargetBadSet.card = TargetBadGraphs.card :=
    Finset.card_image_of_injective _ φ.injective
  have hTarget_sub_slice : TargetBadSet ⊆ SliceSet k := by
    intro C hC
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hC
    have hcG := (Finset.mem_filter.mp hG).2.1
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (card_graphEquivFinsetEdges (2 * m) G).trans hcG⟩
  have hno_good_sub : ∀ C ∈ TargetBadSet, ∀ A ∈ SliceSet k₀,
      A ⊆ C → (∀ v : Fin (2 * m), ((C \ A) ∩ incEdges (2 * m) v).card < L) → A ∈ Bad₀ := by
    intro C hC A hAS hAC hsmall
    refine Finset.mem_filter.mpr ⟨hAS, fun hPA => ?_⟩
    obtain ⟨G, hG_mem, hφG⟩ := Finset.mem_image.mp hC
    obtain ⟨_, _, hnotEx⟩ := Finset.mem_filter.mp hG_mem
    apply hnotEx
    let G' := φ.symm A
    have hφG' : φ G' = A := φ.apply_symm_apply A
    have hAc : A.card = k₀ := (Finset.mem_powersetCard.mp hAS).2
    refine ⟨G', ?_, hPA, fun v => ?_⟩
    · rw [← card_graphEquivFinsetEdges (2 * m), hφG', hAc]
    · have hsub_φ : φ G' ⊆ φ G := by rwa [hφG', hφG]
      have hdeg := edit_deg_le_inter_sdiff G' G hsub_φ v
      rw [hφG', hφG] at hdeg
      have hiff_eq : ((Finset.univ : Finset (Fin (2 * m))).filter
          (fun w => ¬ (G.Adj v w ↔ G'.Adj v w))) =
          ((Finset.univ : Finset (Fin (2 * m))).filter
            (fun w => ¬ (G'.Adj v w ↔ G.Adj v w))) := by
        ext w
        simp [iff_comm]
      rw [hiff_eq]
      exact hlt_L_imp _ (lt_of_le_of_lt hdeg (hsmall v))
  have hno_good_sup : ∀ C ∈ TargetBadSet, ∀ A ∈ SliceSet k₀,
      C ⊆ A → (∀ v : Fin (2 * m), ((A \ C) ∩ incEdges (2 * m) v).card < L) → A ∈ Bad₀ := by
    intro C hC A hAS hCA hsmall
    refine Finset.mem_filter.mpr ⟨hAS, fun hPA => ?_⟩
    obtain ⟨G, hG_mem, hφG⟩ := Finset.mem_image.mp hC
    obtain ⟨_, _, hnotEx⟩ := Finset.mem_filter.mp hG_mem
    apply hnotEx
    let G' := φ.symm A
    have hφG' : φ G' = A := φ.apply_symm_apply A
    have hAc : A.card = k₀ := (Finset.mem_powersetCard.mp hAS).2
    refine ⟨G', ?_, hPA, fun v => ?_⟩
    · rw [← card_graphEquivFinsetEdges (2 * m), hφG', hAc]
    · have hsub_φ : φ G ⊆ φ G' := by rwa [hφG, hφG']
      have hdeg := edit_deg_le_inter_sdiff G G' hsub_φ v
      rw [hφG, hφG'] at hdeg
      exact hlt_L_imp _ (lt_of_le_of_lt hdeg (hsmall v))
  suffices hMain : (TargetBadSet.card : ℝ) ≤ ε * (N.choose k : ℝ) by
    have hMain' : (TargetBadGraphs.card : ℝ) ≤ ε * (N.choose k : ℝ) := by
      rwa [← hTarget_card_eq]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
      (le_trans hMain' (mul_le_mul_of_nonneg_left ?_ (le_of_lt hε)))
    · intro G hG
      obtain ⟨_, hc, hnot⟩ := Finset.mem_filter.mp hG
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ G, hc, ?_⟩
      rintro ⟨G', hc', hP', hed'⟩
      apply hnot
      refine ⟨G', hc', hP', fun v => ?_⟩
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hed' v)
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
    · rw [← hGraphSlice_k]
  by_cases hkk : k₀ ≤ k
  · let Δ : ℕ := k - k₀
    have hΔ_bound : (Δ : ℝ) ≤ (m : ℝ) ^ (5 / 4 : ℝ) := by
      dsimp [Δ]
      rw [Nat.cast_sub hkk]
      obtain ⟨h0_lo, _⟩ := abs_le.mp hk₀_typ
      obtain ⟨_, hk_hi⟩ := abs_le.mp hk_typ
      linarith
    let LeftPairs := TargetBadSet.biUnion (fun C =>
      (C.powersetCard k₀).image (fun A => (A, C \ A)))
    let Right₁ := Bad₀.biUnion (fun A =>
      ((Aᶜ).powersetCard Δ).image (fun S => (A, S)))
    let Right₂ := (SliceSet k₀).biUnion (fun A =>
      (badPool m (Aᶜ) Δ L).image (fun S => (A, S)))
    have hLeft_sub : LeftPairs ⊆ Right₁ ∪ Right₂ := by
      intro p hp
      obtain ⟨C, hC, hpC⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨A, hAC_pow, rfl⟩ := Finset.mem_image.mp hpC
      obtain ⟨hAC, hAc⟩ := Finset.mem_powersetCard.mp hAC_pow
      have hCc : C.card = k := (Finset.mem_powersetCard.mp (hTarget_sub_slice hC)).2
      have hAS : A ∈ SliceSet k₀ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩
      have hCA_pow : C \ A ∈ (Aᶜ).powersetCard Δ := by
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        · rw [Finset.card_sdiff_of_subset hAC, hCc, hAc]
      by_cases hbadS : ∃ v : Fin (2 * m), L ≤ ((C \ A) ∩ incEdges (2 * m) v).card
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨A, hAS, ?_⟩
        exact Finset.mem_image.mpr ⟨C \ A, Finset.mem_filter.mpr ⟨hCA_pow, hbadS⟩, rfl⟩
      · push_neg at hbadS
        have hABad : A ∈ Bad₀ := hno_good_sub C hC A hAS hAC hbadS
        apply Finset.mem_union_left
        refine Finset.mem_biUnion.mpr ⟨A, hABad, ?_⟩
        exact Finset.mem_image.mpr ⟨C \ A, hCA_pow, rfl⟩
    have hLeft_card : LeftPairs.card = TargetBadSet.card * (k.choose k₀) := by
      have hdisj : (TargetBadSet : Set (Finset (EdgeType (2 * m)))).PairwiseDisjoint
          (fun C => (C.powersetCard k₀).image (fun A => (A, C \ A))) := by
        intro C₁ _ C₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨A₂, hA₂, heq⟩ := Finset.mem_image.mp hp₂
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        subst h1
        have hs₁ := (Finset.mem_powersetCard.mp hA₁).1
        have hs₂ := (Finset.mem_powersetCard.mp hA₂).1
        rw [← Finset.union_sdiff_of_subset hs₁, ← Finset.union_sdiff_of_subset hs₂, h2]
      rw [Finset.card_biUnion hdisj]
      have hfib : ∀ C ∈ TargetBadSet,
          ((C.powersetCard k₀).image (fun A => (A, C \ A))).card = k.choose k₀ := by
        intro C hC
        have hinj : Function.Injective (fun A : Finset (EdgeType (2 * m)) => (A, C \ A)) :=
          fun _ _ h => (Prod.mk.inj h).1
        rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
          (Finset.mem_powersetCard.mp (hTarget_sub_slice hC)).2]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hAc_card : ∀ A ∈ SliceSet k₀, (Aᶜ).card = N - k₀ := by
      intro A hA
      rw [Finset.card_compl, card_edgeType, (Finset.mem_powersetCard.mp hA).2]
    have hRight₁_card : Right₁.card ≤ Bad₀.card * ((N - k₀).choose Δ) := by
      calc Right₁.card
          ≤ ∑ A ∈ Bad₀, (((Aᶜ).powersetCard Δ).image (fun S => (A, S))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ Bad₀, ((N - k₀).choose Δ) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAS : A ∈ SliceSet k₀ := (Finset.mem_filter.mp hA).1
            calc (((Aᶜ).powersetCard Δ).image (fun S => (A, S))).card
                ≤ ((Aᶜ).powersetCard Δ).card := Finset.card_image_le
              _ = (N - k₀).choose Δ := by rw [Finset.card_powersetCard, hAc_card A hAS]
        _ = Bad₀.card * ((N - k₀).choose Δ) := by rw [Finset.sum_const, smul_eq_mul]
    have hRight₂_real : (Right₂.card : ℝ) ≤
        (N.choose k₀ : ℝ) * ((ε / 2) * ((N - k₀).choose Δ : ℝ)) := by
      have hnat : Right₂.card ≤ ∑ A ∈ SliceSet k₀, (badPool m (Aᶜ) Δ L).card := by
        calc Right₂.card
            ≤ ∑ A ∈ SliceSet k₀, ((badPool m (Aᶜ) Δ L).image (fun S => (A, S))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ A ∈ SliceSet k₀, (badPool m (Aᶜ) Δ L).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
      have hcast : (Right₂.card : ℝ) ≤ ∑ A ∈ SliceSet k₀, ((badPool m (Aᶜ) Δ L).card : ℝ) := by
        exact_mod_cast hnat
      calc (Right₂.card : ℝ)
          ≤ ∑ A ∈ SliceSet k₀, ((badPool m (Aᶜ) Δ L).card : ℝ) := hcast
        _ ≤ ∑ _A ∈ SliceSet k₀, ((ε / 2) * ((N - k₀).choose Δ : ℝ)) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hcardA := hAc_card A hA
            have hPool_lo : (m : ℝ) ^ 2 / 2 ≤ ((Aᶜ).card : ℝ) := by
              rw [hcardA]
              exact hk₀_compl_lo
            have htail := badPool_tail_real m (Aᶜ) Δ L hε ha hm16 ha_sqrt hL_gt
              hPool_lo hΔ_bound hm_large
            rwa [hcardA] at htail
        _ = (N.choose k₀ : ℝ) * ((ε / 2) * ((N - k₀).choose Δ : ℝ)) := by
            rw [Finset.sum_const, hSliceSet_card, nsmul_eq_mul]
    have htot_nat : LeftPairs.card ≤ Right₁.card + Right₂.card :=
      (Finset.card_le_card hLeft_sub).trans (Finset.card_union_le _ _)
    have htot_real : (TargetBadSet.card : ℝ) * (k.choose k₀ : ℝ) ≤
        (Right₁.card : ℝ) + (Right₂.card : ℝ) := by
      rw [hLeft_card] at htot_nat
      exact_mod_cast htot_nat
    have hRight₁_real : (Right₁.card : ℝ) ≤
        ((ε / 2) * (N.choose k₀ : ℝ)) * ((N - k₀).choose Δ : ℝ) := by
      have h1 : (Right₁.card : ℝ) ≤ (Bad₀.card : ℝ) * ((N - k₀).choose Δ : ℝ) := by
        exact_mod_cast hRight₁_card
      exact h1.trans (mul_le_mul_of_nonneg_right hBad₀_le (Nat.cast_nonneg _))
    have hcm_nat : N.choose k * k.choose k₀ = N.choose k₀ * (N - k₀).choose Δ :=
      Nat.choose_mul hkk
    have hcm_real : (N.choose k₀ : ℝ) * ((N - k₀).choose Δ : ℝ) =
        (N.choose k : ℝ) * (k.choose k₀ : ℝ) := by
      exact_mod_cast hcm_nat.symm
    have hcomb : (TargetBadSet.card : ℝ) * (k.choose k₀ : ℝ) ≤
        (ε * (N.choose k : ℝ)) * (k.choose k₀ : ℝ) := by
      calc (TargetBadSet.card : ℝ) * (k.choose k₀ : ℝ)
          ≤ ((ε / 2) * (N.choose k₀ : ℝ)) * ((N - k₀).choose Δ : ℝ) +
              (N.choose k₀ : ℝ) * ((ε / 2) * ((N - k₀).choose Δ : ℝ)) := by
            linarith
        _ = ε * ((N.choose k₀ : ℝ) * ((N - k₀).choose Δ : ℝ)) := by ring
        _ = (ε * (N.choose k : ℝ)) * (k.choose k₀ : ℝ) := by rw [hcm_real]; ring
    have hpos_ck : (0 : ℝ) < (k.choose k₀ : ℝ) := by
      exact_mod_cast Nat.choose_pos hkk
    exact le_of_mul_le_mul_right hcomb hpos_ck
  · have hk_le : k ≤ k₀ := le_of_not_ge hkk
    let Δ : ℕ := k₀ - k
    have hΔ_bound : (Δ : ℝ) ≤ (m : ℝ) ^ (5 / 4 : ℝ) := by
      dsimp [Δ]
      rw [Nat.cast_sub hk_le]
      obtain ⟨_, h0_hi⟩ := abs_le.mp hk₀_typ
      obtain ⟨hk_lo', _⟩ := abs_le.mp hk_typ
      linarith
    let LeftPairs' := TargetBadSet.biUnion (fun C =>
      ((Cᶜ).powersetCard Δ).image (fun S => (C ∪ S, S)))
    let Right₁' := Bad₀.biUnion (fun A =>
      (A.powersetCard Δ).image (fun S => (A, S)))
    let Right₂' := (SliceSet k₀).biUnion (fun A =>
      (badPool m A Δ L).image (fun S => (A, S)))
    have hLeft_sub' : LeftPairs' ⊆ Right₁' ∪ Right₂' := by
      intro p hp
      obtain ⟨C, hC, hpC⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨S, hSC_pow, rfl⟩ := Finset.mem_image.mp hpC
      obtain ⟨hSCc, hSc⟩ := Finset.mem_powersetCard.mp hSC_pow
      have hCc : C.card = k := (Finset.mem_powersetCard.mp (hTarget_sub_slice hC)).2
      have hdisj : Disjoint C S :=
        Finset.disjoint_left.mpr fun x hxC hxS => (Finset.mem_compl.mp (hSCc hxS)) hxC
      have hAc : (C ∪ S).card = k₀ := by
        rw [Finset.card_union_of_disjoint hdisj, hCc, hSc]
        omega
      have hAS : C ∪ S ∈ SliceSet k₀ :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩
      have hSAC : (C ∪ S) \ C = S := Finset.union_sdiff_cancel_left hdisj
      have hSA_pow : S ∈ (C ∪ S).powersetCard Δ :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hSc⟩
      by_cases hbadS : ∃ v : Fin (2 * m), L ≤ (S ∩ incEdges (2 * m) v).card
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨C ∪ S, hAS, ?_⟩
        exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSA_pow, hbadS⟩, rfl⟩
      · push_neg at hbadS
        have hbadAC : ∀ v : Fin (2 * m), (((C ∪ S) \ C) ∩ incEdges (2 * m) v).card < L := by
          rwa [hSAC]
        have hABad : C ∪ S ∈ Bad₀ :=
          hno_good_sup C hC (C ∪ S) hAS Finset.subset_union_left hbadAC
        apply Finset.mem_union_left
        refine Finset.mem_biUnion.mpr ⟨C ∪ S, hABad, ?_⟩
        exact Finset.mem_image.mpr ⟨S, hSA_pow, rfl⟩
    have hLeft_card' : LeftPairs'.card = TargetBadSet.card * ((N - k).choose Δ) := by
      have hdisj : (TargetBadSet : Set (Finset (EdgeType (2 * m)))).PairwiseDisjoint
          (fun C => ((Cᶜ).powersetCard Δ).image (fun S => (C ∪ S, S))) := by
        intro C₁ _ C₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
        obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨S₂, hS₂, heq⟩ := Finset.mem_image.mp hp₂
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        subst h2
        have hd₁ : Disjoint C₁ S₂ :=
          Finset.disjoint_left.mpr fun x hxC hxS =>
            (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hS₁).1 hxS)) hxC
        have hd₂ : Disjoint C₂ S₂ :=
          Finset.disjoint_left.mpr fun x hxC hxS =>
            (Finset.mem_compl.mp ((Finset.mem_powersetCard.mp hS₂).1 hxS)) hxC
        rw [← Finset.union_sdiff_cancel_right hd₁, ← Finset.union_sdiff_cancel_right hd₂, h1]
      rw [Finset.card_biUnion hdisj]
      have hfib : ∀ C ∈ TargetBadSet,
          (((Cᶜ).powersetCard Δ).image (fun S => (C ∪ S, S))).card = (N - k).choose Δ := by
        intro C hC
        have hinj : Function.Injective (fun S : Finset (EdgeType (2 * m)) => (C ∪ S, S)) :=
          fun _ _ h => (Prod.mk.inj h).2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
          Finset.card_compl, card_edgeType,
          (Finset.mem_powersetCard.mp (hTarget_sub_slice hC)).2]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hRight₁_card' : Right₁'.card ≤ Bad₀.card * (k₀.choose Δ) := by
      calc Right₁'.card
          ≤ ∑ A ∈ Bad₀, ((A.powersetCard Δ).image (fun S => (A, S))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ Bad₀, (k₀.choose Δ) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAc : A.card = k₀ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
            calc ((A.powersetCard Δ).image (fun S => (A, S))).card
                ≤ (A.powersetCard Δ).card := Finset.card_image_le
              _ = k₀.choose Δ := by rw [Finset.card_powersetCard, hAc]
        _ = Bad₀.card * (k₀.choose Δ) := by rw [Finset.sum_const, smul_eq_mul]
    have hRight₂_real' : (Right₂'.card : ℝ) ≤
        (N.choose k₀ : ℝ) * ((ε / 2) * (k₀.choose Δ : ℝ)) := by
      have hnat : Right₂'.card ≤ ∑ A ∈ SliceSet k₀, (badPool m A Δ L).card := by
        calc Right₂'.card
            ≤ ∑ A ∈ SliceSet k₀, ((badPool m A Δ L).image (fun S => (A, S))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ A ∈ SliceSet k₀, (badPool m A Δ L).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
      have hcast : (Right₂'.card : ℝ) ≤ ∑ A ∈ SliceSet k₀, ((badPool m A Δ L).card : ℝ) := by
        exact_mod_cast hnat
      calc (Right₂'.card : ℝ)
          ≤ ∑ A ∈ SliceSet k₀, ((badPool m A Δ L).card : ℝ) := hcast
        _ ≤ ∑ _A ∈ SliceSet k₀, ((ε / 2) * (k₀.choose Δ : ℝ)) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAc : A.card = k₀ := (Finset.mem_powersetCard.mp hA).2
            have hPool_lo : (m : ℝ) ^ 2 / 2 ≤ (A.card : ℝ) := by
              rw [hAc]
              exact hk₀_lo
            have htail := badPool_tail_real m A Δ L hε ha hm16 ha_sqrt hL_gt
              hPool_lo hΔ_bound hm_large
            rwa [hAc] at htail
        _ = (N.choose k₀ : ℝ) * ((ε / 2) * (k₀.choose Δ : ℝ)) := by
            rw [Finset.sum_const, hSliceSet_card, nsmul_eq_mul]
    have htot_nat' : LeftPairs'.card ≤ Right₁'.card + Right₂'.card :=
      (Finset.card_le_card hLeft_sub').trans (Finset.card_union_le _ _)
    have htot_real' : (TargetBadSet.card : ℝ) * ((N - k).choose Δ : ℝ) ≤
        (Right₁'.card : ℝ) + (Right₂'.card : ℝ) := by
      rw [hLeft_card'] at htot_nat'
      exact_mod_cast htot_nat'
    have hRight₁_real' : (Right₁'.card : ℝ) ≤
        ((ε / 2) * (N.choose k₀ : ℝ)) * (k₀.choose Δ : ℝ) := by
      have h1 : (Right₁'.card : ℝ) ≤ (Bad₀.card : ℝ) * (k₀.choose Δ : ℝ) := by
        exact_mod_cast hRight₁_card'
      exact h1.trans (mul_le_mul_of_nonneg_right hBad₀_le (Nat.cast_nonneg _))
    have hcm_nat' : N.choose k₀ * k₀.choose Δ = N.choose k * (N - k).choose Δ := by
      dsimp [Δ]
      rw [Nat.choose_symm hk_le]
      exact Nat.choose_mul hk_le
    have hcm_real' : (N.choose k₀ : ℝ) * (k₀.choose Δ : ℝ) =
        (N.choose k : ℝ) * ((N - k).choose Δ : ℝ) := by
      exact_mod_cast hcm_nat'
    have hcomb' : (TargetBadSet.card : ℝ) * ((N - k).choose Δ : ℝ) ≤
        (ε * (N.choose k : ℝ)) * ((N - k).choose Δ : ℝ) := by
      calc (TargetBadSet.card : ℝ) * ((N - k).choose Δ : ℝ)
          ≤ ((ε / 2) * (N.choose k₀ : ℝ)) * (k₀.choose Δ : ℝ) +
              (N.choose k₀ : ℝ) * ((ε / 2) * (k₀.choose Δ : ℝ)) := by
            linarith
        _ = ε * ((N.choose k₀ : ℝ) * (k₀.choose Δ : ℝ)) := by ring
        _ = (ε * (N.choose k : ℝ)) * ((N - k).choose Δ : ℝ) := by rw [hcm_real']; ring
    have hΔ_le_Nk : Δ ≤ N - k := by dsimp [Δ]; omega
    have hpos_cNk : (0 : ℝ) < ((N - k).choose Δ : ℝ) := by
      exact_mod_cast Nat.choose_pos hΔ_le_Nk
    exact le_of_mul_le_mul_right hcomb' hpos_cNk
