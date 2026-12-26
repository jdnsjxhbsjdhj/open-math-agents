import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of H1 (Theorem 3.1 of Roney-Dougal and Tracey, arXiv:2503.05416, p = 2, d = 1/4):
-- Subdirect products of bounded-order 2-groups whose normal subgroups are normally generated
-- by at most n_i / 4 elements.

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H2_R1_H1

open scoped BigOperators

private lemma finite_subgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private lemma logb_two_natCast_nonneg (m : ℕ) : 0 ≤ Real.logb 2 (m : ℝ) := by
  cases m with
  | zero => simp [Real.logb_zero]
  | succ m =>
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_pos m

private lemma isPGroup_pi {ι : Type*} [Finite ι] {Q : ι → Type*} [∀ i, Group (Q i)]
    (hQ : ∀ i, IsPGroup 2 (Q i)) : IsPGroup 2 (∀ i, Q i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro g
  choose r hr using fun i => hQ i (g i)
  refine ⟨Finset.univ.sup r, ?_⟩
  funext i
  have hle : r i ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ i)
  have hmul : 2 ^ (Finset.univ.sup r) = 2 ^ (r i) * 2 ^ (Finset.univ.sup r - r i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  change (g i) ^ (2 ^ (Finset.univ.sup r)) = 1
  rw [hmul, pow_mul, hr i, one_pow]

private lemma isPGroup_subgroup {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (H : Subgroup G) : IsPGroup 2 H := by
  intro ⟨x, hx⟩
  obtain ⟨r, hr⟩ := hG x
  exact ⟨r, Subtype.ext hr⟩

private lemma closure_eq_top_of_normalClosure_eq_top {H : Type*} [Group H] [Finite H]
    (hH2 : IsPGroup 2 H) {S : Set H}
    (hnc : Subgroup.normalClosure S = ⊤) :
    Subgroup.closure S = ⊤ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K : Subgroup H := Subgroup.closure S
  by_contra hne
  let Proper := Finset.univ.filter (fun M : Subgroup H => K ≤ M ∧ M ≠ ⊤)
  have hKmem : K ∈ Proper := Finset.mem_filter.mpr ⟨Finset.mem_univ K, le_rfl, hne⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image Proper (fun M => Fintype.card M) ⟨K, hKmem⟩
  have hKM : K ≤ M := (Finset.mem_filter.mp hMmem).2.1
  have hMtop : M ≠ ⊤ := (Finset.mem_filter.mp hMmem).2.2
  have hNormTop : Subgroup.normalizer (M : Set H) = ⊤ := by
    by_contra hNtop
    have hMleN : M ≤ Subgroup.normalizer (M : Set H) := Subgroup.le_normalizer
    have hNmem : Subgroup.normalizer (M : Set H) ∈ Proper :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKM.trans hMleN, hNtop⟩
    have hcardLe : Fintype.card (Subgroup.normalizer (M : Set H)) ≤ Fintype.card M :=
      hMmax _ hNmem
    have hStrict : M < Subgroup.normalizer (M : Set H) := by
      have : Group.IsNilpotent H := hH2.isNilpotent
      exact Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hMtop)
    obtain ⟨x, hxNorm, hxM⟩ := SetLike.exists_of_lt hStrict
    let emb : M ↪ Subgroup.normalizer (M : Set H) :=
      ⟨fun y => ⟨y.1, hMleN y.2⟩,
       fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxNorm⟩ : Subgroup.normalizer (M : Set H)) ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxM (hyx' ▸ hy)
    have hcardLt : Fintype.card M < Fintype.card (Subgroup.normalizer (M : Set H)) :=
      Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp hNormTop
  have hncLeM : Subgroup.normalClosure S ≤ M :=
    Subgroup.normalClosure_le_normal (Subgroup.subset_closure.trans hKM)
  rw [hnc] at hncLeM
  exact hMtop (top_le_iff.mp hncLeM)

private lemma eqRec_apply {β : Type*} {Q : β → Type*} {b₁ b₂ : β} (h : b₁ = b₂) (f : ∀ b, Q b) :
    (h ▸ f b₁ : Q b₂) = f b₂ := by
  cases h; rfl

private def piReindex {α β : Type*} (e : α ≃ β) (Q : β → Type*) [∀ b, Group (Q b)] :
    (∀ b, Q b) ≃* (∀ a, Q (e a)) :=
  { toFun := fun f a => f (e a)
    invFun := fun g b => (e.apply_symm_apply b) ▸ g (e.symm b)
    left_inv := fun f => funext fun b => eqRec_apply (e.apply_symm_apply b) f
    right_inv := fun g => funext fun a => by
      dsimp only
      have h : e.symm (e a) = a := e.symm_apply_apply a
      have h' : ∀ (a' : α) (ha : a' = a) (heq : e a' = e a), (heq ▸ g a' : Q (e a)) = g a := by
        rintro _ rfl _; rfl
      exact h' (e.symm (e a)) h (e.apply_symm_apply (e a))
    map_mul' := fun _ _ => rfl }

private abbrev NormChain (Q : Type*) [Group Q] (k : ℕ) :=
  { f : Fin k → Subgroup Q // (∀ i, (f i).Normal) ∧ Monotone f }

private lemma finite_normChain {Q : Type*} [Group Q] [Finite Q] (k : ℕ) : Finite (NormChain Q k) := by
  haveI : Finite (Subgroup Q) := finite_subgroup
  exact Subtype.finite

private lemma normChain_card_le (Q : Type*) [Group Q] [Finite Q]
    (C t : ℕ) (hQ : Nat.card Q ≤ 2 ^ C) (ht : 1 ≤ t) :
    Nat.card (NormChain Q (t + 1)) ≤
      (2 ^ (2 ^ C)) ^ (C + 1) * (2 * t) ^ C := by
  classical
  haveI : Finite (Subgroup Q) := finite_subgroup
  have hSub_le : Nat.card (Subgroup Q) ≤ 2 ^ (2 ^ C) := by
    calc Nat.card (Subgroup Q) ≤ Nat.card (Set Q) :=
          Nat.card_le_card_of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
      _ = 2 ^ Nat.card Q := by
          let _ : Fintype Q := Fintype.ofFinite Q
          rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
      _ ≤ 2 ^ (2 ^ C) := Nat.pow_le_pow_right (by decide) hQ
  have hjumps_le : ∀ f : NormChain Q (t + 1),
      (Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ)).card ≤ C := by
    intro ⟨f, _, hfMono⟩
    let J := Finset.univ.filter (fun j : Fin t => f j.castSucc ≠ f j.succ)
    have hpow : ∀ k : ℕ, (hk : k ≤ t) →
        2 ^ (J.filter (fun j : Fin t => j.val < k)).card ≤ Nat.card (f ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, pow_zero]
        exact Nat.card_pos
      | succ k ih =>
        intro hk
        have hk' : k ≤ t := Nat.le_of_succ_le hk
        let j₀ : Fin t := ⟨k, hk⟩
        have hstep_le : f j₀.castSucc ≤ f j₀.succ := hfMono (Fin.castSucc_le_succ j₀)
        have hfilt : J.filter (fun j : Fin t => j.val < k + 1) =
            if j₀ ∈ J then insert j₀ (J.filter (fun j : Fin t => j.val < k))
            else J.filter (fun j : Fin t => j.val < k) := by
          ext j
          simp only [Finset.mem_filter]
          split_ifs with hj0
          · simp only [Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨hjJ, hlt⟩
              by_cases heq : j = j₀
              · left; exact heq
              · right; refine ⟨hjJ, ?_⟩
                have : j.val ≠ k := fun h => heq (Fin.ext h)
                omega
            · rintro (rfl | ⟨hjJ, hlt⟩)
              · exact ⟨hj0, Nat.lt_succ_self k⟩
              · exact ⟨hjJ, Nat.lt_succ_of_lt hlt⟩
          · simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hjJ, hlt⟩
              refine ⟨hjJ, ?_⟩
              have hne : j ≠ j₀ := fun h => hj0 (h ▸ hjJ)
              have : j.val ≠ k := fun h => hne (Fin.ext h)
              omega
            · rintro ⟨hjJ, hlt⟩
              exact ⟨hjJ, Nat.lt_succ_of_lt hlt⟩
        rw [hfilt]
        split_ifs with hj0
        · have hnotmem : j₀ ∉ J.filter (fun j : Fin t => j.val < k) := by simp [j₀]
          rw [Finset.card_insert_of_notMem hnotmem, pow_succ]
          have hne : f j₀.castSucc ≠ f j₀.succ := (Finset.mem_filter.mp hj0).2
          have hsub : (f j₀.castSucc).subgroupOf (f j₀.succ) ≠ ⊤ := by
            intro htop; apply hne; apply le_antisymm hstep_le
            intro x hx
            have : (⟨x, hx⟩ : f j₀.succ) ∈ (f j₀.castSucc).subgroupOf (f j₀.succ) :=
              htop ▸ Subgroup.mem_top _
            exact this
          have hcard_eq : Nat.card ((f j₀.castSucc).subgroupOf (f j₀.succ)) = Nat.card (f j₀.castSucc) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hstep_le x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ((f j₀.castSucc).subgroupOf (f j₀.succ))
          have hidx_ge2 : 2 ≤ Nat.card ((f j₀.succ) ⧸ (f j₀.castSucc).subgroupOf (f j₀.succ)) := by
            have hnt : Nontrivial ((f j₀.succ) ⧸ (f j₀.castSucc).subgroupOf (f j₀.succ)) := by
              by_contra hnot
              rw [not_nontrivial_iff_subsingleton] at hnot
              apply hsub; ext x; simp only [Subgroup.mem_top, iff_true]
              have : (QuotientGroup.mk x : (f j₀.succ) ⧸ (f j₀.castSucc).subgroupOf (f j₀.succ)) = 1 :=
                Subsingleton.elim _ _
              exact (QuotientGroup.eq_one_iff _).mp this
            exact Finite.one_lt_card_iff_nontrivial.mpr hnt
          rw [hcard_eq] at hlag
          have h2le : 2 * Nat.card (f j₀.castSucc) ≤ Nat.card (f j₀.succ) := by
            rw [hlag]; exact Nat.mul_le_mul_right _ hidx_ge2
          calc 2 ^ (J.filter (fun j : Fin t => j.val < k)).card * 2
              ≤ Nat.card (f ⟨k, Nat.lt_succ_of_le hk'⟩) * 2 := Nat.mul_le_mul_right 2 (ih hk')
            _ = 2 * Nat.card (f j₀.castSucc) := by rw [mul_comm]; rfl
            _ ≤ Nat.card (f ⟨k + 1, Nat.lt_succ_of_le hk⟩) := h2le
        · have hle_card : Nat.card (f j₀.castSucc) ≤ Nat.card (f j₀.succ) :=
            Nat.card_le_card_of_injective (Subgroup.inclusion hstep_le) (Subgroup.inclusion_injective _)
          exact (ih hk').trans hle_card
    have hfull : J.filter (fun j : Fin t => j.val < t) = J := by ext j; simp
    have h1 := hpow t le_rfl
    rw [hfull] at h1
    have h2 : Nat.card (f ⟨t, Nat.lt_succ_self t⟩) ≤ 2 ^ C :=
      (Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)).trans hQ
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
  let encode : NormChain Q (t + 1) → Subgroup Q × (Fin C → Option (Fin t × Subgroup Q)) := fun f =>
    let J := Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ)
    (f.1 0, fun r =>
      if hr : r.val < J.card then
        let j := J.orderEmbOfFin rfl ⟨r.val, hr⟩
        some (j, f.1 j.succ)
      else none)
  have henc_inj : Function.Injective encode := by
    intro f₁ f₂ heq
    have h0 : f₁.1 0 = f₂.1 0 := congrArg Prod.fst heq
    have hfun : (encode f₁).2 = (encode f₂).2 := congrArg Prod.snd heq
    let J₁ := Finset.univ.filter (fun j : Fin t => f₁.1 j.castSucc ≠ f₁.1 j.succ)
    let J₂ := Finset.univ.filter (fun j : Fin t => f₂.1 j.castSucc ≠ f₂.1 j.succ)
    have hmem_pair : ∀ (j : Fin t) (H : Subgroup Q),
        (j ∈ J₁ ∧ f₁.1 j.succ = H) ↔ (j ∈ J₂ ∧ f₂.1 j.succ = H) := by
      intro j H
      have hiff : ∀ (f : NormChain Q (t + 1)),
          (j ∈ Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ) ∧ f.1 j.succ = H) ↔
            ∃ r : Fin C, (encode f).2 r = some (j, H) := by
        intro f
        let J := Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ)
        change (j ∈ J ∧ f.1 j.succ = H) ↔ ∃ r : Fin C, (encode f).2 r = some (j, H)
        constructor
        · rintro ⟨hjJ, hH⟩
          have hmem_range : j ∈ Set.range (J.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hjJ
          obtain ⟨idx, hidx⟩ := hmem_range
          have hltC : idx.val < C := lt_of_lt_of_le idx.2 (hjumps_le f)
          refine ⟨⟨idx.val, hltC⟩, ?_⟩
          dsimp only [encode]; rw [dif_pos idx.2]; congr 1
          exact Prod.ext hidx (by rw [hidx]; exact hH)
        · rintro ⟨r, hr⟩
          dsimp only [encode] at hr
          by_cases hlt : r.val < J.card
          · rw [dif_pos hlt] at hr
            have hpair := Option.some.inj hr
            have hj : J.orderEmbOfFin rfl ⟨r.val, hlt⟩ = j := congrArg Prod.fst hpair
            have hH : f.1 (J.orderEmbOfFin rfl ⟨r.val, hlt⟩).succ = H := congrArg Prod.snd hpair
            refine ⟨?_, ?_⟩
            · rw [← hj]; exact Finset.orderEmbOfFin_mem J rfl _
            · exact hj ▸ hH
          · rw [dif_neg hlt] at hr; cases hr
      rw [hiff f₁, hiff f₂, hfun]
    apply Subtype.ext; funext k; rcases k with ⟨k, hk⟩
    induction k with
    | zero => exact h0
    | succ k ih =>
      let j : Fin t := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hprev : f₁.1 j.castSucc = f₂.1 j.castSucc := ih (Nat.lt_of_succ_lt hk)
      by_cases hj1 : j ∈ J₁
      · exact ((hmem_pair j (f₁.1 j.succ)).mp ⟨hj1, rfl⟩).2.symm
      · have heq1 : f₁.1 j.castSucc = f₁.1 j.succ := by
          by_contra hne; exact hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        have hj2 : j ∉ J₂ := fun h => hj1 ((hmem_pair j (f₂.1 j.succ)).mpr ⟨h, rfl⟩).1
        have heq2 : f₂.1 j.castSucc = f₂.1 j.succ := by
          by_contra hne; exact hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        change f₁.1 j.succ = f₂.1 j.succ
        rw [← heq1, ← heq2, hprev]
  have hopt_le : Nat.card (Option (Fin t × Subgroup Q)) ≤ 2 * t * Nat.card (Subgroup Q) := by
    have hpos : 1 ≤ t * Nat.card (Subgroup Q) :=
      Nat.mul_pos ht (by have : Nonempty (Subgroup Q) := ⟨⊥⟩; exact Nat.card_pos)
    let _ : Fintype (Subgroup Q) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.card_fin]
    have hmul : 2 * t * Nat.card (Subgroup Q) = t * Nat.card (Subgroup Q) + t * Nat.card (Subgroup Q) := by ring
    omega
  calc Nat.card (NormChain Q (t + 1))
      ≤ Nat.card (Subgroup Q × (Fin C → Option (Fin t × Subgroup Q))) :=
        Nat.card_le_card_of_injective encode henc_inj
    _ = Nat.card (Subgroup Q) * (Nat.card (Option (Fin t × Subgroup Q))) ^ C := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    _ ≤ Nat.card (Subgroup Q) * (2 * t * Nat.card (Subgroup Q)) ^ C :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hopt_le C)
    _ = (Nat.card (Subgroup Q)) ^ (C + 1) * (2 * t) ^ C := by rw [mul_pow, pow_succ]; ring
    _ ≤ (2 ^ (2 ^ C)) ^ (C + 1) * (2 * t) ^ C :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hSub_le (C + 1))

/-! Upper coordinate slices and greedy re-indexing -/

private def upperSlice {t : ℕ} {Q : Fin t → Type} [∀ k, Group (Q k)]
    (H : Subgroup (∀ k : Fin t, Q k)) (i j : Fin t) : Subgroup (Q i) where
  carrier := { x : Q i | ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1 }
  one_mem' := ⟨1, H.one_mem, rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl, h₁⟩ ⟨g₂, hg₂, rfl, h₂⟩
    exact ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, rfl, fun k hk => by simp [h₁ k hk, h₂ k hk]⟩
  inv_mem' := by
    rintro _ ⟨g, hg, rfl, h₁⟩
    exact ⟨g⁻¹, H.inv_mem hg, rfl, fun k hk => by simp [h₁ k hk]⟩

private lemma upperSlice_normal {t : ℕ} {Q : Fin t → Type} [∀ k, Group (Q k)]
    (H : Subgroup (∀ k : Fin t, Q k))
    (hsub : ∀ k, Function.Surjective (fun h : H => h.1 k)) (i j : Fin t) :
    (upperSlice H i j).Normal := ⟨by
  rintro x ⟨g, hg, rfl, h1⟩ a
  obtain ⟨⟨h, hh⟩, hhi⟩ := hsub i a
  dsimp only at hhi
  refine ⟨h * g * h⁻¹, H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh), ?_, ?_⟩
  · change h i * g i * (h i)⁻¹ = a * g i * a⁻¹; rw [hhi]
  · intro k hk; change h k * g k * (h k)⁻¹ = 1; rw [h1 k hk, mul_one, mul_inv_cancel]⟩

private lemma upperSlice_mono {t : ℕ} {Q : Fin t → Type} [∀ k, Group (Q k)]
    (H : Subgroup (∀ k : Fin t, Q k)) (i : Fin t) {j₁ j₂ : Fin t} (h : j₁ ≤ j₂) :
    upperSlice H i j₁ ≤ upperSlice H i j₂ := by
  rintro x ⟨g, hg, rfl, h1⟩
  exact ⟨g, hg, rfl, fun k hk => h1 k (lt_of_le_of_lt h hk)⟩

private noncomputable def permLast {t : ℕ} (iLast : Fin (t + 1)) (σ' : Equiv.Perm (Fin t)) :
    Equiv.Perm (Fin (t + 1)) :=
  { toFun := fun k =>
      if hk : k.val < t then iLast.succAbove (σ' ⟨k.val, hk⟩) else iLast
    invFun := fun k =>
      if hk : k = iLast then Fin.last t
      else (σ'.symm (Fin.exists_succAbove_eq hk).choose).castSucc
    left_inv := fun k => by
      dsimp only
      by_cases hk : k.val < t
      · rw [dif_pos hk]
        have hne : iLast.succAbove (σ' ⟨k.val, hk⟩) ≠ iLast := Fin.succAbove_ne iLast _
        rw [dif_neg hne]
        have hch : (Fin.exists_succAbove_eq hne).choose = σ' ⟨k.val, hk⟩ :=
          Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
        rw [hch, σ'.symm_apply_apply]
        exact Fin.ext rfl
      · rw [dif_neg hk, dif_pos rfl]
        exact Fin.ext (by simp [Fin.val_last]; omega)
    right_inv := fun k => by
      dsimp only
      by_cases hk : k = iLast
      · rw [dif_pos hk]
        have hnot : ¬ (Fin.last t).val < t := by simp
        rw [dif_neg hnot, hk]
      · rw [dif_neg hk]
        have hlt : ((σ'.symm (Fin.exists_succAbove_eq hk).choose).castSucc).val < t :=
          (σ'.symm _).2
        rw [dif_pos hlt]
        have heq : (⟨((σ'.symm (Fin.exists_succAbove_eq hk).choose).castSucc).val, hlt⟩ : Fin t) =
            σ'.symm (Fin.exists_succAbove_eq hk).choose := Fin.ext rfl
        rw [heq, σ'.apply_symm_apply]
        exact (Fin.exists_succAbove_eq hk).choose_spec }

private lemma exists_good_perm :
    ∀ (t : ℕ) (n : Fin t → ℕ), (∀ i, 0 < n i) →
      ∀ (Q : Fin t → Type) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
        (H : Subgroup (∀ i : Fin t, Q i)),
      ∃ σ : Equiv.Perm (Fin t),
        ∀ i j : Fin t, i ≤ j →
          Real.logb 2 (Nat.card (upperSlice (H.map (piReindex σ Q).toMonoidHom) i j) : ℝ) / (n (σ i) : ℝ) ≤
            Real.logb 2 (Nat.card (upperSlice (H.map (piReindex σ Q).toMonoidHom) j j) : ℝ) / (n (σ j) : ℝ) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _ _ _ _ _ _
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro n hn Q _ _ H
    let score : Fin (t + 1) → ℝ := fun i =>
      Real.logb 2 (Nat.card (upperSlice H i (Fin.last t)) : ℝ) / (n i : ℝ)
    obtain ⟨iLast, _, hiLast_max⟩ :=
      Finset.exists_max_image Finset.univ score ⟨0, Finset.mem_univ 0⟩
    let H' : Subgroup (∀ j : Fin t, Q (iLast.succAbove j)) :=
      { carrier := { f | ∃ g ∈ H, g iLast = 1 ∧ ∀ j : Fin t, g (iLast.succAbove j) = f j }
        one_mem' := ⟨1, H.one_mem, rfl, fun _ => rfl⟩
        mul_mem' := by
          rintro _ _ ⟨g₁, hg₁, h1l, h1⟩ ⟨g₂, hg₂, h2l, h2⟩
          exact ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, by simp [h1l, h2l], fun j => by simp [h1 j, h2 j]⟩
        inv_mem' := by
          rintro _ ⟨g, hg, hl, h1⟩
          exact ⟨g⁻¹, H.inv_mem hg, by simp [hl], fun j => by simp [h1 j]⟩ }
    obtain ⟨σ', hσ'⟩ := ih (fun j => n (iLast.succAbove j)) (fun j => hn (iLast.succAbove j))
      (fun j => Q (iLast.succAbove j)) H'
    let σ : Equiv.Perm (Fin (t + 1)) := permLast iLast σ'
    have hσ_last : σ (Fin.last t) = iLast := by
      dsimp only [σ, permLast, Equiv.coe_fn_mk]
      have hnot : ¬ (Fin.last t).val < t := by simp
      rw [dif_neg hnot]
    have hσ_cast : ∀ j : Fin t, σ j.castSucc = iLast.succAbove (σ' j) := fun j => by
      dsimp only [σ, permLast, Equiv.coe_fn_mk]
      rw [dif_pos (show j.castSucc.val < t from j.2)]
      rfl
    refine ⟨σ, fun i j hij => ?_⟩
    by_cases hj : j = Fin.last t
    · subst hj
      have hcard_i : Nat.card (upperSlice (H.map (piReindex σ Q).toMonoidHom) i (Fin.last t)) =
          Nat.card (upperSlice H (σ i) (Fin.last t)) := by
        have heq : upperSlice (H.map (piReindex σ Q).toMonoidHom) i (Fin.last t) =
            upperSlice H (σ i) (Fin.last t) := by
          ext x
          constructor
          · rintro ⟨_, ⟨g, hg, rfl⟩, rfl, _⟩
            exact ⟨g, hg, rfl, fun k hk => absurd hk (not_lt_of_ge (Fin.le_last k))⟩
          · rintro ⟨g, hg, rfl, _⟩
            exact ⟨piReindex σ Q g, ⟨g, hg, rfl⟩, rfl, fun k hk => absurd hk (not_lt_of_ge (Fin.le_last k))⟩
        rw [heq]
      have hcard_last : Nat.card (upperSlice (H.map (piReindex σ Q).toMonoidHom) (Fin.last t) (Fin.last t)) =
          Nat.card (upperSlice H iLast (Fin.last t)) := by
        have hcard1 : Nat.card (upperSlice (H.map (piReindex σ Q).toMonoidHom) (Fin.last t) (Fin.last t)) =
            Nat.card (upperSlice H (σ (Fin.last t)) (Fin.last t)) := by
          have heq : upperSlice (H.map (piReindex σ Q).toMonoidHom) (Fin.last t) (Fin.last t) =
              upperSlice H (σ (Fin.last t)) (Fin.last t) := by
            ext x; constructor
            · rintro ⟨_, ⟨g, hg, rfl⟩, rfl, _⟩
              exact ⟨g, hg, rfl, fun k hk => absurd hk (not_lt_of_ge (Fin.le_last k))⟩
            · rintro ⟨g, hg, rfl, _⟩
              exact ⟨piReindex σ Q g, ⟨g, hg, rfl⟩, rfl, fun k hk => absurd hk (not_lt_of_ge (Fin.le_last k))⟩
          rw [heq]
        rw [hcard1, hσ_last]
      rw [hcard_i, hcard_last, hσ_last]
      exact hiLast_max (σ i) (Finset.mem_univ _)
    · have hj_lt : j.val < t := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (fun h => hj (Fin.ext h))
      have hi_lt : i.val < t := lt_of_le_of_lt hij hj_lt
      let i' : Fin t := ⟨i.val, hi_lt⟩
      let j' : Fin t := ⟨j.val, hj_lt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      have hij' : i' ≤ j' := hij
      rw [hi_eq, hj_eq]
      have hcard_eq : ∀ (a b : Fin t),
          Nat.card (upperSlice (H.map (piReindex σ Q).toMonoidHom) a.castSucc b.castSucc) =
          Nat.card (upperSlice (H'.map (piReindex σ' (fun k => Q (iLast.succAbove k))).toMonoidHom) a b) := by
        intro a b
        have hσa : σ a.castSucc = iLast.succAbove (σ' a) := hσ_cast a
        have hset : ∀ (x : Q (iLast.succAbove (σ' a))),
            (hσa.symm ▸ x : Q (σ a.castSucc)) ∈
              upperSlice (H.map (piReindex σ Q).toMonoidHom) a.castSucc b.castSucc ↔
            x ∈ upperSlice (H'.map (piReindex σ' (fun k => Q (iLast.succAbove k))).toMonoidHom) a b := by
          intro x
          constructor
          · rintro ⟨_, ⟨g, hg, rfl⟩, hga, hgtail⟩
            have hgiLast : g iLast = 1 := by
              have hlt : b.castSucc < Fin.last t := Fin.castSucc_lt_last b
              have := hgtail (Fin.last t) hlt
              change g (σ (Fin.last t)) = 1 at this
              rwa [hσ_last] at this
            refine ⟨piReindex σ' (fun k => Q (iLast.succAbove k)) (fun k => g (iLast.succAbove k)),
              ⟨fun k => g (iLast.succAbove k), ⟨g, hg, hgiLast, fun _ => rfl⟩, rfl⟩, ?_, ?_⟩
            · change g (iLast.succAbove (σ' a)) = x
              have hga' : g (σ a.castSucc) = (hσa.symm ▸ x : Q (σ a.castSucc)) := hga
              have hgen : ∀ (u : Fin (t + 1)) (hu : u = iLast.succAbove (σ' a)),
                  g u = (hu.symm ▸ x : Q u) → g (iLast.succAbove (σ' a)) = x := by
                rintro _ rfl h'; exact h'
              exact hgen _ hσa hga'
            · intro k hk
              change g (iLast.succAbove (σ' k)) = 1
              have hlt : b.castSucc < k.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hk
              have := hgtail k.castSucc hlt
              change g (σ k.castSucc) = 1 at this
              rwa [hσ_cast k] at this
          · rintro ⟨_, ⟨f, ⟨g, hg, hgiLast, hgf⟩, rfl⟩, hfa, hftail⟩
            refine ⟨piReindex σ Q g, ⟨g, hg, rfl⟩, ?_, ?_⟩
            · change g (σ a.castSucc) = (hσa.symm ▸ x : Q (σ a.castSucc))
              have h1 : g (iLast.succAbove (σ' a)) = x := by rw [hgf (σ' a)]; exact hfa
              have hgen : ∀ (u : Fin (t + 1)) (hu : u = iLast.succAbove (σ' a)),
                  g (iLast.succAbove (σ' a)) = x → g u = (hu.symm ▸ x : Q u) := by
                rintro _ rfl h'; exact h'
              exact hgen _ hσa h1
            · intro k hk
              change g (σ k) = 1
              by_cases hk_last : k = Fin.last t
              · rw [hk_last, hσ_last, hgiLast]
              · have hk_lt : k.val < t :=
                  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) (fun h => hk_last (Fin.ext h))
                let k' : Fin t := ⟨k.val, hk_lt⟩
                have hk_eq : k = k'.castSucc := Fin.ext rfl
                rw [hk_eq, hσ_cast k', hgf (σ' k')]
                exact hftail k' (Fin.castSucc_lt_castSucc_iff.mp (hk_eq ▸ hk))
        refine Nat.card_congr
          { toFun := fun y => ⟨hσa ▸ y.1, (hset (hσa ▸ y.1)).mp (by
              have hinv : (hσa.symm ▸ (hσa ▸ y.1 : Q (iLast.succAbove (σ' a))) : Q (σ a.castSucc)) = y.1 := by
                have hgen : ∀ (u : Fin (t + 1)) (hu : u = iLast.succAbove (σ' a)) (z : Q u),
                    (hu.symm ▸ (hu ▸ z : Q (iLast.succAbove (σ' a))) : Q u) = z := by
                  rintro _ rfl _; rfl
                exact hgen _ hσa y.1
              rw [hinv]; exact y.2)⟩
            invFun := fun x => ⟨hσa.symm ▸ x.1, (hset x.1).mpr x.2⟩
            left_inv := fun y => Subtype.ext (by
              have hgen : ∀ (u : Fin (t + 1)) (hu : u = iLast.succAbove (σ' a)) (z : Q u),
                  (hu.symm ▸ (hu ▸ z : Q (iLast.succAbove (σ' a))) : Q u) = z := by
                rintro _ rfl _; rfl
              exact hgen _ hσa y.1)
            right_inv := fun x => Subtype.ext (by
              have hgen : ∀ (u : Fin (t + 1)) (hu : u = iLast.succAbove (σ' a)) (z : Q (iLast.succAbove (σ' a))),
                  (hu ▸ (hu.symm ▸ z : Q u) : Q (iLast.succAbove (σ' a))) = z := by
                rintro _ rfl _; rfl
              exact hgen _ hσa x.1) }
      rw [hcard_eq i' j', hcard_eq j' j', hσ_cast i', hσ_cast j']
      exact hσ' i' j' hij'

/-! Efficient generating sets (Lemma 3.5) and fixed-tableau count (Theorem 3.7) -/

private lemma egs_normalClosure_eq_top :
    ∀ (t : ℕ) (Q : Fin t → Type) [∀ i, Group (Q i)]
      (H : Subgroup (∀ i : Fin t, Q i))
      (hsub : ∀ i, Function.Surjective (fun h : H => h.1 i))
      (X : ∀ i : Fin t, Finset (Q i))
      (hXgen : ∀ i, Subgroup.normalClosure (X i : Set (Q i)) = upperSlice H i i)
      (y : ∀ i : Fin t, X i → H)
      (hy_i : ∀ i (x : X i), (y i x).1 i = x.1)
      (hy_tail : ∀ i (x : X i) (k : Fin t), i < k → (y i x).1 k = 1),
      Subgroup.normalClosure (Set.range (fun p : Σ i : Fin t, X i => y p.1 p.2)) = (⊤ : Subgroup H) := by
  intro t
  induction t with
  | zero =>
    intro Q _ H _ _ _ _ _ _
    ext h; simp only [Subgroup.mem_top, iff_true]
    have h1 : h = 1 := Subtype.ext (funext fun i => Fin.elim0 i)
    rw [h1]; exact Subgroup.one_mem _
  | succ t ih =>
    intro Q _ H hsub X hXgen y hy_i hy_tail
    let N : Subgroup H := Subgroup.normalClosure (Set.range (fun p : Σ i : Fin (t + 1), X i => y p.1 p.2))
    let πTail : H →* (∀ i : Fin t, Q i.succ) :=
      { toFun := fun h i => h.1 i.succ, map_one' := rfl, map_mul' := fun _ _ => rfl }
    let H' : Subgroup (∀ i : Fin t, Q i.succ) := πTail.range
    let π : H →* H' := πTail.rangeRestrict
    have hπ_surj : Function.Surjective π := πTail.rangeRestrict_surjective
    -- Step 1: ker π ≤ N
    have hker_le : π.ker ≤ N := by
      let L0 : Subgroup (Q 0) :=
        { carrier := { x : Q 0 | ∃ h : H, h ∈ N ∧ h.1 0 = x ∧ ∀ k : Fin (t + 1), 0 < k → h.1 k = 1 }
          one_mem' := ⟨1, N.one_mem, rfl, fun _ _ => rfl⟩
          mul_mem' := by
            rintro _ _ ⟨h₁, hh₁, rfl, h1⟩ ⟨h₂, hh₂, rfl, h2⟩
            exact ⟨h₁ * h₂, N.mul_mem hh₁ hh₂, rfl, fun k hk => by simp [h1 k hk, h2 k hk]⟩
          inv_mem' := by
            rintro _ ⟨h, hh, rfl, h1⟩
            exact ⟨h⁻¹, N.inv_mem hh, rfl, fun k hk => by simp [h1 k hk]⟩ }
      haveI : L0.Normal := ⟨by
        rintro x ⟨h, hh, rfl, h1⟩ a
        obtain ⟨g, hg0⟩ := hsub 0 a
        dsimp only at hg0
        refine ⟨g * h * g⁻¹, Subgroup.Normal.conj_mem inferInstance h hh g, ?_, ?_⟩
        · change g.1 0 * h.1 0 * (g.1 0)⁻¹ = a * h.1 0 * a⁻¹; rw [hg0]
        · intro k hk; change g.1 k * h.1 k * (g.1 k)⁻¹ = 1; rw [h1 k hk, mul_one, mul_inv_cancel]⟩
      have hU0_le : upperSlice H 0 0 ≤ L0 := by
        rw [← hXgen 0]
        apply Subgroup.normalClosure_le_normal
        intro x hx
        refine ⟨y 0 ⟨x, hx⟩, Subgroup.subset_normalClosure ⟨⟨0, ⟨x, hx⟩⟩, rfl⟩,
          hy_i 0 ⟨x, hx⟩, hy_tail 0 ⟨x, hx⟩⟩
      intro h hh
      have htail : ∀ k : Fin (t + 1), 0 < k → h.1 k = 1 := by
        intro k hk
        have hk0 : k ≠ 0 := Fin.pos_iff_ne_zero.mp hk
        have hk_eq : k = (k.pred hk0).succ := (Fin.succ_pred k hk0).symm
        rw [hk_eq]
        exact congrFun (congrArg Subtype.val hh) (k.pred hk0)
      have h0mem : h.1 0 ∈ upperSlice H 0 0 := ⟨h.1, h.2, rfl, htail⟩
      obtain ⟨h', hh'N, hh'0, hh'tail⟩ := hU0_le h0mem
      have heq : h' = h := by
        apply Subtype.ext; funext k
        by_cases hk0 : k = 0
        · subst hk0; exact hh'0
        · have hkpos : 0 < k := Fin.pos_iff_ne_zero.mpr hk0
          rw [hh'tail k hkpos, htail k hkpos]
      rwa [← heq]
    -- Step 2: N.map π = ⊤ by IH
    have hsub' : ∀ i : Fin t, Function.Surjective (fun h : H' => h.1 i) := by
      intro i q
      obtain ⟨h, hh⟩ := hsub i.succ q
      exact ⟨π h, hh⟩
    have hU'_eq : ∀ i : Fin t, upperSlice H' i i = upperSlice H i.succ i.succ := by
      intro i; ext x; constructor
      · rintro ⟨_, ⟨h, rfl⟩, hhi, hhtail⟩
        refine ⟨h.1, h.2, hhi, fun k hk => ?_⟩
        have hk0 : k ≠ 0 := fun h0 => by subst h0; exact not_lt_zero hk
        have hpred : i < k.pred hk0 := Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hk)
        have hgt := hhtail (k.pred hk0) hpred
        change h.1 (k.pred hk0).succ = 1 at hgt
        rwa [Fin.succ_pred] at hgt
      · rintro ⟨g, hg, hgi, hgtail⟩
        exact ⟨πTail ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, hgi, fun k hk => hgtail k.succ (Fin.succ_lt_succ_iff.mpr hk)⟩
    have hmap_top : N.map π = ⊤ := by
      have hih := ih (fun i => Q i.succ) H' hsub' (fun i => X i.succ)
        (fun i => by rw [hU'_eq i]; exact hXgen i.succ)
        (fun i x => π (y i.succ x)) (fun i x => hy_i i.succ x)
        (fun i x k hk => hy_tail i.succ x k.succ (Fin.succ_lt_succ_iff.mpr hk))
      apply top_le_iff.mp
      rw [← hih]
      haveI : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ_surj
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨⟨i, x⟩, rfl⟩
      exact ⟨y i.succ x, Subgroup.subset_normalClosure ⟨⟨i.succ, x⟩, rfl⟩, rfl⟩
    -- Combine ker π ≤ N and N.map π = ⊤
    ext h; simp only [Subgroup.mem_top, iff_true]
    have hmem : π h ∈ N.map π := hmap_top ▸ Subgroup.mem_top _
    obtain ⟨n, hnN, hnh⟩ := hmem
    have hker : h * n⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hnh, mul_inv_cancel]
    have hkn : h * n⁻¹ ∈ N := hker_le hker
    simpa [mul_assoc] using N.mul_mem hkn hnN

private lemma egs_generates {t : ℕ} {Q : Fin t → Type} [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    (hQ2 : ∀ i, IsPGroup 2 (Q i))
    (H : Subgroup (∀ i : Fin t, Q i))
    (hsub : ∀ i, Function.Surjective (fun h : H => h.1 i))
    (X : ∀ i : Fin t, Finset (Q i))
    (hXgen : ∀ i, Subgroup.normalClosure (X i : Set (Q i)) = upperSlice H i i)
    (y : ∀ i : Fin t, X i → H)
    (hy_i : ∀ i (x : X i), (y i x).1 i = x.1)
    (hy_tail : ∀ i (x : X i) (k : Fin t), i < k → (y i x).1 k = 1) :
    Subgroup.closure (Set.range (fun p : Σ i : Fin t, X i => (y p.1 p.2).1)) = H := by
  have hnc := egs_normalClosure_eq_top t Q H hsub X hXgen y hy_i hy_tail
  have hcl := closure_eq_top_of_normalClosure_eq_top (isPGroup_subgroup (isPGroup_pi hQ2) H) hnc
  have hmap : (Subgroup.closure (Set.range (fun p : Σ i : Fin t, X i => y p.1 p.2))).map H.subtype = H := by
    rw [hcl, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  calc Subgroup.closure (Set.range (fun p : Σ i : Fin t, X i => (y p.1 p.2).1))
      = (Subgroup.closure (Set.range (fun p : Σ i : Fin t, X i => y p.1 p.2))).map H.subtype := by
          rw [MonoidHom.map_closure]
          congr 1; ext g; constructor
          · rintro ⟨p, rfl⟩; exact ⟨y p.1 p.2, ⟨p, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
    _ = H := hmap

private lemma card_egs_ge {t : ℕ} {Q : Fin t → Type} [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    (H : Subgroup (∀ i : Fin t, Q i))
    (X : ∀ i : Fin t, Finset (Q i))
    (hXsub : ∀ i, (X i : Set (Q i)) ⊆ upperSlice H i i) :
    ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (upperSlice H j j)) ^ (X i).card ≤
      Nat.card { y : ∀ i : Fin t, X i → (∀ k : Fin t, Q k) //
        (∀ i x, y i x ∈ H) ∧ (∀ i x, y i x i = x.1) ∧ (∀ i x k, i < k → y i x k = 1) } := by
  classical
  -- Choose lifts for every u ∈ upperSlice H j j and base lifts for every x ∈ X i
  have hlift : ∀ (j : Fin t) (u : upperSlice H j j),
      ∃ g : ∀ k : Fin t, Q k, g ∈ H ∧ g j = u.1 ∧ ∀ k : Fin t, j < k → g k = 1 :=
    fun j u => u.2
  let lift (j : Fin t) (u : upperSlice H j j) : ∀ k : Fin t, Q k := (hlift j u).choose
  have hlift_H : ∀ j u, lift j u ∈ H := fun j u => (hlift j u).choose_spec.1
  have hlift_j : ∀ j u, lift j u j = u.1 := fun j u => (hlift j u).choose_spec.2.1
  have hlift_tail : ∀ j u k, j < k → lift j u k = 1 := fun j u => (hlift j u).choose_spec.2.2
  let base (i : Fin t) (x : X i) : ∀ k : Fin t, Q k := lift i ⟨x.1, hXsub i x.2⟩
  -- For a fixed i and x, build an injective map from (∀ j : Fin i.val, upperSlice H ⟨j, _⟩ ⟨j, _⟩) to lifts
  let Dom (i : Fin t) := ∀ j : Fin i.val, upperSlice H ⟨j.val, lt_trans j.2 i.2⟩ ⟨j.val, lt_trans j.2 i.2⟩
  let prodList (i : Fin t) (f : Dom i) : List (∀ k : Fin t, Q k) :=
    (List.finRange i.val).map (fun j => lift ⟨j.val, lt_trans j.2 i.2⟩ (f j))
  let build (i : Fin t) (x : X i) (f : Dom i) : ∀ k : Fin t, Q k :=
    (prodList i f).prod * base i x
  have hlist_H : ∀ (L : List (∀ k : Fin t, Q k)), (∀ g ∈ L, g ∈ H) → L.prod ∈ H := by
    intro L hL
    induction L with
    | nil => exact H.one_mem
    | cons a l ih => exact H.mul_mem (hL a (by simp)) (ih (fun g hg => hL g (by simp [hg])))
  have hlist_one : ∀ (L : List (∀ k : Fin t, Q k)) (k : Fin t),
      (∀ g ∈ L, g k = 1) → L.prod k = 1 := by
    intro L k hL
    induction L with
    | nil => rfl
    | cons a l ih =>
      change a k * l.prod k = 1
      rw [hL a (by simp), ih (fun g hg => hL g (by simp [hg])), mul_one]
  have hbuild_H : ∀ i x f, build i x f ∈ H := fun i x f =>
    H.mul_mem (hlist_H _ (fun g hg => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; exact hlift_H _ _)) (hlift_H _ _)
  have hbuild_i : ∀ i x f, build i x f i = x.1 := fun i x f => by
    change (prodList i f).prod i * base i x i = x.1
    rw [hlist_one _ i (fun g hg => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; exact hlift_tail _ _ i j.2), one_mul]
    exact hlift_j i ⟨x.1, hXsub i x.2⟩
  have hbuild_tail : ∀ i x f k, i < k → build i x f k = 1 := fun i x f k hk => by
    change (prodList i f).prod k * base i x k = 1
    rw [hlist_one _ k (fun g hg => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; exact hlift_tail _ _ k (lt_trans j.2 hk)),
      one_mul]
    exact hlift_tail i _ k hk
  have hfinRange_split : ∀ (m : ℕ) (j : Fin m),
      List.finRange m = (List.finRange m).take j.val ++ [j] ++ (List.finRange m).drop (j.val + 1) := by
    intro m j
    have h1 := (List.take_append_drop j.val (List.finRange m)).symm
    have h2 : (List.finRange m).drop j.val = j :: (List.finRange m).drop (j.val + 1) := by
      have hjlt : j.val < (List.finRange m).length := by simp [j.2]
      rw [List.drop_eq_getElem_cons hjlt]
      simp [List.getElem_finRange]
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  have hbuild_inj : ∀ i x, Function.Injective (build i x) := by
    intro i x f₁ f₂ heq
    have hprod_eq : (prodList i f₁).prod = (prodList i f₂).prod := mul_right_cancel heq
    have hdesc : ∀ d : ℕ, ∀ j : Fin i.val, i.val - 1 - j.val ≤ d → f₁ j = f₂ j := by
      intro d
      induction d with
      | zero =>
        intro j hj
        have hdrop_nil : (List.finRange i.val).drop (j.val + 1) = [] := by
          rw [List.drop_eq_nil_iff, List.length_finRange]; omega
        have heval : ∀ f : Dom i,
            (prodList i f).prod ⟨j.val, lt_trans j.2 i.2⟩ = (f j).1 := by
          intro f
          let gfn : Fin i.val → (∀ k : Fin t, Q k) := fun a => lift ⟨a.val, lt_trans a.2 i.2⟩ (f a)
          have hL : prodList i f = ((List.finRange i.val).take j.val).map gfn ++ [gfn j] := by
            dsimp only [prodList]
            conv_lhs => rw [hfinRange_split i.val j, hdrop_nil, List.append_nil]
            rw [List.map_append]; rfl
          rw [hL, List.prod_append, List.prod_singleton]
          change (((List.finRange i.val).take j.val).map gfn).prod ⟨j.val, lt_trans j.2 i.2⟩ *
            gfn j ⟨j.val, lt_trans j.2 i.2⟩ = (f j).1
          rw [hlist_one _ ⟨j.val, lt_trans j.2 i.2⟩ (fun g hg => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
            obtain ⟨m, hm, hma⟩ := List.getElem_of_mem ha
            have hlt : a.val < j.val := by
              rw [← hma, List.getElem_take]
              simp only [List.length_take, List.length_finRange] at hm
              simp [List.getElem_finRange]; omega
            exact hlift_tail _ _ _ hlt), one_mul]
          exact hlift_j _ (f j)
        apply Subtype.ext
        rw [← heval f₁, ← heval f₂, hprod_eq]
      | succ d ihd =>
        intro j hj
        by_cases hle : i.val - 1 - j.val ≤ d
        · exact ihd j hle
        · have hdrop_eq : ((List.finRange i.val).drop (j.val + 1)).map
              (fun a => lift ⟨a.val, lt_trans a.2 i.2⟩ (f₁ a)) =
              ((List.finRange i.val).drop (j.val + 1)).map
              (fun a => lift ⟨a.val, lt_trans a.2 i.2⟩ (f₂ a)) := by
            apply List.map_congr_left
            intro a ha
            obtain ⟨m, hm, hma⟩ := List.getElem_of_mem ha
            have hgt : j.val < a.val := by
              rw [← hma, List.getElem_drop, List.getElem_finRange]
              simp only [Fin.val_cast]
              omega
            have hle_a : i.val - 1 - a.val ≤ d := by omega
            rw [ihd a hle_a]
          have heval : ∀ f : Dom i,
              (prodList i f).prod ⟨j.val, lt_trans j.2 i.2⟩ =
              (f j).1 * (((List.finRange i.val).drop (j.val + 1)).map
                (fun a => lift ⟨a.val, lt_trans a.2 i.2⟩ (f a))).prod ⟨j.val, lt_trans j.2 i.2⟩ := by
            intro f
            let gfn : Fin i.val → (∀ k : Fin t, Q k) := fun a => lift ⟨a.val, lt_trans a.2 i.2⟩ (f a)
            have hL : prodList i f =
                ((List.finRange i.val).take j.val).map gfn ++ [gfn j] ++
                ((List.finRange i.val).drop (j.val + 1)).map gfn := by
              dsimp only [prodList]
              conv_lhs => rw [hfinRange_split i.val j]
              rw [List.map_append, List.map_append]; rfl
            rw [hL, List.prod_append, List.prod_append, List.prod_singleton]
            change (((List.finRange i.val).take j.val).map gfn).prod ⟨j.val, lt_trans j.2 i.2⟩ *
              gfn j ⟨j.val, lt_trans j.2 i.2⟩ * _ = _
            rw [hlist_one _ ⟨j.val, lt_trans j.2 i.2⟩ (fun g hg => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
              obtain ⟨m, hm, hma⟩ := List.getElem_of_mem ha
              have hlt : a.val < j.val := by
                rw [← hma, List.getElem_take]
                simp only [List.length_take, List.length_finRange] at hm
                simp [List.getElem_finRange]; omega
              exact hlift_tail _ _ _ hlt), one_mul]
            exact congrArg (· * _) (hlift_j _ (f j))
          have h1 := congrFun hprod_eq ⟨j.val, lt_trans j.2 i.2⟩
          rw [heval f₁, heval f₂, hdrop_eq] at h1
          exact Subtype.ext (mul_right_cancel h1)
    funext j
    exact hdesc (i.val - 1 - j.val) j le_rfl
  let Φ : (∀ i : Fin t, X i → Dom i) →
      { y : ∀ i : Fin t, X i → (∀ k : Fin t, Q k) //
        (∀ i x, y i x ∈ H) ∧ (∀ i x, y i x i = x.1) ∧ (∀ i x k, i < k → y i x k = 1) } :=
    fun F => ⟨fun i x => build i x (F i x), ⟨fun i x => hbuild_H i x _,
      fun i x => hbuild_i i x _, fun i x k hk => hbuild_tail i x _ k hk⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    intro F₁ F₂ h
    funext i x
    exact hbuild_inj i x (congrFun (congrFun (congrArg Subtype.val h) i) x)
  have hcard_dom : ∀ i : Fin t,
      Nat.card (Dom i) = ∏ j ∈ Finset.univ.filter (· < i), Nat.card (upperSlice H j j) := by
    intro i
    rw [Nat.card_pi]
    let e : Fin i.val ≃ { j : Fin t // j ∈ Finset.univ.filter (· < i) } :=
      { toFun := fun j => ⟨⟨j.val, lt_trans j.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        invFun := fun j => ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    rw [← Finset.prod_attach (Finset.univ.filter (· < i)) (fun j => Nat.card (upperSlice H j j))]
    exact Equiv.prod_comp e (fun j => Nat.card (upperSlice H j.1 j.1))
  have hcard_total : Nat.card (∀ i : Fin t, X i → Dom i) =
      ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (upperSlice H j j)) ^ (X i).card := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.card_fun, hcard_dom i, show Nat.card ↥(X i) = (X i).card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
  rw [← hcard_total]
  exact Nat.card_le_card_of_injective Φ hΦ_inj

private lemma theorem37_algebra {t : ℕ} (n d : Fin t → ℝ) (c : Fin t → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hd0 : ∀ i, 0 ≤ d i) (hd4 : ∀ i, 4 * d i ≤ n i)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) :
    ∑ i : Fin t, d i * (∑ j ∈ Finset.univ.filter (· < i), (c i * n j - c j * n j)) ≤
      (∑ i : Fin t, n i) ^ 2 / 16 := by
  classical
  -- Rewrite LHS as ∑ i, c i * w i where w i = d i * ∑_{j < i} n j - n i * ∑_{k > i} d k
  let w : Fin t → ℝ := fun i =>
    d i * (∑ j ∈ Finset.univ.filter (· < i), n j) -
    n i * (∑ k ∈ Finset.univ.filter (i < ·), d k)
  have hswap : ∑ i : Fin t, d i * (∑ j ∈ Finset.univ.filter (· < i), (c i * n j - c j * n j)) =
      ∑ i : Fin t, c i * w i := by
    have hsplit : ∀ i : Fin t,
        d i * (∑ j ∈ Finset.univ.filter (· < i), (c i * n j - c j * n j)) =
        c i * (d i * ∑ j ∈ Finset.univ.filter (· < i), n j) -
        ∑ j ∈ Finset.univ.filter (· < i), d i * (c j * n j) := by
      intro i
      rw [Finset.sum_sub_distrib, mul_sub]
      have h1 : d i * ∑ j ∈ Finset.univ.filter (· < i), c i * n j =
          c i * (d i * ∑ j ∈ Finset.univ.filter (· < i), n j) := by
        rw [← Finset.mul_sum]; ring
      have h2 : d i * ∑ j ∈ Finset.univ.filter (· < i), c j * n j =
          ∑ j ∈ Finset.univ.filter (· < i), d i * (c j * n j) := by
        rw [Finset.mul_sum]
      rw [h1, h2]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hdouble : ∑ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), d i * (c j * n j) =
        ∑ j : Fin t, c j * (n j * ∑ i ∈ Finset.univ.filter (j < ·), d i) := by
      have h1 : ∀ i : Fin t, ∑ j ∈ Finset.univ.filter (· < i), d i * (c j * n j) =
          ∑ j : Fin t, if j < i then d i * (c j * n j) else 0 := fun i => by
        rw [Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hdouble, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; dsimp only [w]; ring
  rw [hswap]
  let I : Finset (Fin t) := Finset.univ.filter (fun i => 0 ≤ w i)
  have hFI : ∑ i : Fin t, c i * w i ≤ ∑ i ∈ I, w i := by
    calc ∑ i : Fin t, c i * w i
        ≤ ∑ i : Fin t, if 0 ≤ w i then w i else 0 := by
          apply Finset.sum_le_sum; intro i _
          split_ifs with hwi
          · have := mul_le_mul_of_nonneg_right (hc1 i) hwi; linarith
          · have hle : w i ≤ 0 := le_of_not_ge hwi
            have := mul_nonpos_of_nonneg_of_nonpos (hc0 i) hle; linarith
      _ = ∑ i ∈ I, w i := by rw [← Finset.sum_filter]
  -- Simplify ∑_{i ∈ I} w i ≤ (∑_{k ∈ I} d k) * (∑_{j ∉ I} n j)
  have hFI_le : ∑ i ∈ I, w i ≤ (∑ k ∈ I, d k) * (∑ j ∈ Iᶜ, n j) := by
    have h1 : ∑ i ∈ I, w i =
        (∑ i ∈ I, d i * ∑ j ∈ Finset.univ.filter (· < i), n j) -
        (∑ i ∈ I, n i * ∑ k ∈ Finset.univ.filter (i < ·), d k) := by
      dsimp only [w]; rw [Finset.sum_sub_distrib]
    have h2 : ∑ i ∈ I, n i * ∑ k ∈ Finset.univ.filter (i < ·), d k ≥
        ∑ k ∈ I, d k * ∑ i ∈ I.filter (· < k), n i := by
      have hl : ∑ k ∈ I, d k * ∑ i ∈ I.filter (· < k), n i =
          ∑ i ∈ I, n i * ∑ k ∈ I.filter (i < ·), d k := by
        have ha : ∀ k : Fin t, d k * ∑ i ∈ I.filter (· < k), n i =
            ∑ i ∈ I, if i < k then d k * n i else 0 := fun k => by
          rw [Finset.mul_sum, Finset.sum_filter]
        have hb' : ∀ i : Fin t, n i * ∑ k ∈ I.filter (i < ·), d k =
            ∑ k ∈ I, if i < k then d k * n i else 0 := fun i => by
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
        simp_rw [ha, hb']
        exact Finset.sum_comm
      rw [hl]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hn i)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
      · intro k _ _; exact hd0 k
    have h3 : ∑ i ∈ I, d i * ∑ j ∈ Finset.univ.filter (· < i), n j -
        ∑ i ∈ I, d i * ∑ j ∈ I.filter (· < i), n j ≤
        (∑ i ∈ I, d i) * (∑ j ∈ Iᶜ, n j) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hd0 i)
      have hsub_eq : (∑ j ∈ Finset.univ.filter (· < i), n j) - (∑ j ∈ I.filter (· < i), n j) =
          ∑ j ∈ Iᶜ.filter (· < i), n j := by
        have hunion : I.filter (· < i) ∪ Iᶜ.filter (· < i) = Finset.univ.filter (· < i) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
          tauto
        have hdisj : Disjoint (I.filter (· < i)) (Iᶜ.filter (· < i)) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
        rw [← hunion, Finset.sum_union hdisj]; ring
      rw [hsub_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hn j)
    linarith
  have hdI_le : 4 * (∑ k ∈ I, d k) ≤ ∑ k ∈ I, n k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun k _ => hd4 k)
  have hS_sum : (∑ k ∈ I, n k) + (∑ j ∈ Iᶜ, n j) = ∑ i : Fin t, n i :=
    Finset.sum_add_sum_compl I n
  have hA0 : 0 ≤ ∑ k ∈ I, n k := Finset.sum_nonneg (fun k _ => hn k)
  have hB0 : 0 ≤ ∑ j ∈ Iᶜ, n j := Finset.sum_nonneg (fun j _ => hn j)
  have hprod : (∑ k ∈ I, d k) * (∑ j ∈ Iᶜ, n j) ≤ (∑ i : Fin t, n i) ^ 2 / 16 := by
    have h1 : 4 * ((∑ k ∈ I, d k) * (∑ j ∈ Iᶜ, n j)) ≤ (∑ k ∈ I, n k) * (∑ j ∈ Iᶜ, n j) := by
      have := mul_le_mul_of_nonneg_right hdI_le hB0; linarith
    have h2 : 4 * ((∑ k ∈ I, n k) * (∑ j ∈ Iᶜ, n j)) ≤ ((∑ k ∈ I, n k) + (∑ j ∈ Iᶜ, n j)) ^ 2 := by
      nlinarith [sq_nonneg ((∑ k ∈ I, n k) - (∑ j ∈ Iᶜ, n j))]
    rw [hS_sum] at h2
    linarith
  exact hFI.trans (hFI_le.trans hprod)

private lemma card_subdir_U_le {t : ℕ} (n : Fin t → ℕ) (hn : ∀ i, 1 ≤ n i)
    (Q : Fin t → Type) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    (hQ2 : ∀ i, IsPGroup 2 (Q i))
    (hQcard : ∀ i, Nat.card (Q i) ≤ 2 ^ (n i))
    (U : ∀ i : Fin t, Fin t → Subgroup (Q i))
    (hU_le : ∀ i j : Fin t, i ≤ j →
      Real.logb 2 (Nat.card (U i j) : ℝ) / (n i : ℝ) ≤
        Real.logb 2 (Nat.card (U j j) : ℝ) / (n j : ℝ))
    (X : ∀ i : Fin t, Finset (Q i))
    (hXsub : ∀ i, (X i : Set (Q i)) ⊆ U i i)
    (hXcard : ∀ i, 4 * (X i).card ≤ n i)
    (hXgen : ∀ i, Subgroup.normalClosure (X i : Set (Q i)) = U i i) :
    (Nat.card { H : Subgroup (∀ i : Fin t, Q i) //
      (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
      ∀ i j : Fin t, i ≤ j → upperSlice H i j = U i j } : ℝ) ≤
      (2 : ℝ) ^ (((∑ i : Fin t, n i : ℕ) : ℝ) ^ 2 / 16) := by
  classical
  let SubU := { H : Subgroup (∀ i : Fin t, Q i) //
    (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
    ∀ i j : Fin t, i ≤ j → upperSlice H i j = U i j }
  haveI : Finite (Subgroup (∀ i : Fin t, Q i)) := finite_subgroup
  by_cases hemp : IsEmpty SubU
  · rw [Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero]
    positivity
  · rw [not_isEmpty_iff] at hemp
    let EGS (H : SubU) :=
      { y : ∀ i : Fin t, X i → (∀ k : Fin t, Q k) //
        (∀ i x, y i x ∈ H.1) ∧ (∀ i x, y i x i = x.1) ∧ (∀ i x k, i < k → y i x k = 1) }
    let Target := ∀ i : Fin t, X i → ∀ j : Fin i.val, U ⟨j.val, lt_trans j.2 i.2⟩ i
    let emb : (Σ H : SubU, EGS H) → Target := fun ⟨H, y⟩ i x j =>
      ⟨y.1 i x ⟨j.val, lt_trans j.2 i.2⟩, by
        have hmem : y.1 i x ⟨j.val, lt_trans j.2 i.2⟩ ∈ upperSlice H.1 ⟨j.val, lt_trans j.2 i.2⟩ i :=
          ⟨y.1 i x, y.2.1 i x, rfl, y.2.2.2 i x⟩
        rwa [H.2.2 ⟨j.val, lt_trans j.2 i.2⟩ i (le_of_lt j.2)] at hmem⟩
    have hemb_inj : Function.Injective emb := by
      rintro ⟨H₁, y₁⟩ ⟨H₂, y₂⟩ heq
      have hy_eq : y₁.1 = y₂.1 := by
        funext i x k
        rcases lt_trichotomy k i with hlt | hEq | hgt
        · exact congrArg Subtype.val (congrFun (congrFun (congrFun heq i) x) ⟨k.val, hlt⟩)
        · rw [hEq, y₁.2.2.1 i x, y₂.2.2.1 i x]
        · rw [y₁.2.2.2 i x k hgt, y₂.2.2.2 i x k hgt]
      have hH_eq : H₁ = H₂ := by
        apply Subtype.ext
        have h1 := egs_generates hQ2 H₁.1 H₁.2.1 X
          (fun i => by rw [H₁.2.2 i i le_rfl]; exact hXgen i)
          (fun i x => ⟨y₁.1 i x, y₁.2.1 i x⟩) y₁.2.2.1 y₁.2.2.2
        have h2 := egs_generates hQ2 H₂.1 H₂.2.1 X
          (fun i => by rw [H₂.2.2 i i le_rfl]; exact hXgen i)
          (fun i x => ⟨y₂.1 i x, y₂.2.1 i x⟩) y₂.2.2.1 y₂.2.2.2
        rw [← h1, ← h2]
        congr 1; ext g
        simp only [Set.mem_range]
        constructor
        · rintro ⟨p, rfl⟩; exact ⟨p, by rw [hy_eq]⟩
        · rintro ⟨p, rfl⟩; exact ⟨p, by rw [hy_eq]⟩
      subst hH_eq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hy_eq))
    let _ : Fintype SubU := Fintype.ofFinite _
    let low : ℕ := ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j j)) ^ (X i).card
    let high : ℕ := ∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), Nat.card (U j i)) ^ (X i).card
    have hlow_pos : 0 < low := by
      apply Finset.prod_pos; intro i _; apply pow_pos
      apply Finset.prod_pos; intro j _; exact Nat.card_pos
    have hcard_target : Nat.card Target = high := by
      rw [Nat.card_pi]
      apply Finset.prod_congr rfl; intro i _
      rw [Nat.card_fun, show Nat.card ↥(X i) = (X i).card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
      congr 1
      rw [Nat.card_pi]
      let e : Fin i.val ≃ { j : Fin t // j ∈ Finset.univ.filter (· < i) } :=
        { toFun := fun j => ⟨⟨j.val, lt_trans j.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          invFun := fun j => ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
      rw [← Finset.prod_attach (Finset.univ.filter (· < i)) (fun j => Nat.card (U j i))]
      exact Equiv.prod_comp e (fun j => Nat.card (U j.1 i))
    have hEGS_ge : ∀ H : SubU, low ≤ Nat.card (EGS H) := by
      intro H
      have h1 := card_egs_ge H.1 X (fun i => by rw [H.2.2 i i le_rfl]; exact hXsub i)
      refine le_trans (le_of_eq ?_) h1
      apply Finset.prod_congr rfl; intro i _
      congr 1
      apply Finset.prod_congr rfl; intro j _
      rw [H.2.2 j j le_rfl]
    have hmul_le : Nat.card SubU * low ≤ high := by
      calc Nat.card SubU * low
          = ∑ _H : SubU, low := by simp [Finset.sum_const, Nat.card_eq_fintype_card]
        _ ≤ ∑ H : SubU, Nat.card (EGS H) := Finset.sum_le_sum (fun H _ => hEGS_ge H)
        _ = Nat.card (Σ H : SubU, EGS H) := (Nat.card_sigma).symm
        _ ≤ Nat.card Target := Nat.card_le_card_of_injective emb hemb_inj
        _ = high := hcard_target
    have hsub_pos : (0 : ℝ) < (Nat.card SubU : ℝ) := by exact_mod_cast (Nat.card_pos (α := SubU))
    have hlow_posR : (0 : ℝ) < (low : ℝ) := by exact_mod_cast hlow_pos
    have hhigh_posR : (0 : ℝ) < (high : ℝ) := by
      have : 0 < high := lt_of_lt_of_le (Nat.mul_pos Nat.card_pos hlow_pos) hmul_le
      exact_mod_cast this
    have hlog_le : Real.logb 2 (Nat.card SubU : ℝ) ≤
        Real.logb 2 (high : ℝ) - Real.logb 2 (low : ℝ) := by
      have hR : (Nat.card SubU : ℝ) * (low : ℝ) ≤ (high : ℝ) := by exact_mod_cast hmul_le
      have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hsub_pos hlow_posR) hR
      rw [Real.logb_mul hsub_pos.ne' hlow_posR.ne'] at hl
      linarith
    -- Compute logb 2 high - logb 2 low
    have hlog_prod : ∀ (f : Fin t → Fin t → ℕ), (∀ i j, 0 < f i j) →
        Real.logb 2 ((∏ i : Fin t, (∏ j ∈ Finset.univ.filter (· < i), f j i) ^ (X i).card : ℕ) : ℝ) =
        ∑ i : Fin t, ((X i).card : ℝ) * ∑ j ∈ Finset.univ.filter (· < i), Real.logb 2 (f j i : ℝ) := by
      intro f hf
      simp only [Real.logb]
      rw [Nat.cast_prod, Real.log_prod (fun i _ => by
        rw [Nat.cast_pow, Nat.cast_prod]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast (hf j i).ne'))),
        Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_prod,
        Real.log_prod (fun j _ => by exact_mod_cast (hf j i).ne'),
        mul_div_assoc, Finset.sum_div]
    have hlog_high := hlog_prod (fun j i => Nat.card (U j i)) (fun _ _ => Nat.card_pos)
    have hlog_low := hlog_prod (fun j _ => Nat.card (U j j)) (fun _ _ => Nat.card_pos)
    let c : Fin t → ℝ := fun i => Real.logb 2 (Nat.card (U i i) : ℝ) / (n i : ℝ)
    have hc0 : ∀ i, 0 ≤ c i := fun i =>
      div_nonneg (logb_two_natCast_nonneg _) (Nat.cast_nonneg _)
    have hc1 : ∀ i, c i ≤ 1 := fun i => by
      have hn_pos : (0 : ℝ) < (n i : ℝ) := by exact_mod_cast (hn i)
      rw [div_le_one hn_pos]
      have hcard_le : (Nat.card (U i i) : ℝ) ≤ (2 : ℝ) ^ (n i) := by
        have h1 : Nat.card (U i i) ≤ Nat.card (Q i) :=
          Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)
        exact_mod_cast h1.trans (hQcard i)
      have hU_pos : (0 : ℝ) < (Nat.card (U i i) : ℝ) := by exact_mod_cast (Nat.card_pos (α := U i i))
      rw [Real.logb_le_iff_le_rpow (by norm_num) hU_pos, Real.rpow_natCast]
      exact hcard_le
    have hdiff_le : Real.logb 2 (high : ℝ) - Real.logb 2 (low : ℝ) ≤
        ∑ i : Fin t, ((X i).card : ℝ) * ∑ j ∈ Finset.univ.filter (· < i), (c i * (n j : ℝ) - c j * (n j : ℝ)) := by
      dsimp only [high, low]
      rw [hlog_high, hlog_low, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro i _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum; intro j hj
      have hji : j ≤ i := le_of_lt (Finset.mem_filter.mp hj).2
      have hnj_pos : (0 : ℝ) < (n j : ℝ) := by exact_mod_cast (hn j)
      have h1 : Real.logb 2 (Nat.card (U j i) : ℝ) ≤ c i * (n j : ℝ) := by
        have hle := hU_le j i hji
        exact (div_le_iff₀ hnj_pos).mp hle
      have h2 : Real.logb 2 (Nat.card (U j j) : ℝ) = c j * (n j : ℝ) := by
        dsimp only [c]; field_simp [hnj_pos.ne']
      linarith
    have halg := theorem37_algebra (fun i => (n i : ℝ)) (fun i => ((X i).card : ℝ)) c
      (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
      (fun i => by exact_mod_cast hXcard i) hc0 hc1
    have hsum_cast : (∑ i : Fin t, (n i : ℝ)) = ((∑ i : Fin t, n i : ℕ) : ℝ) := by push_cast; rfl
    rw [hsum_cast] at halg
    have hfinal_log : Real.logb 2 (Nat.card SubU : ℝ) ≤ ((∑ i : Fin t, n i : ℕ) : ℝ) ^ 2 / 16 :=
      hlog_le.trans (hdiff_le.trans halg)
    exact (Real.logb_le_iff_le_rpow (by norm_num) hsub_pos).mp hfinal_log

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H2_R1_H1

open OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro C
  let K : ℕ := 2 ^ C * (C + 1) + C + 1
  refine ⟨(K : ℝ), Nat.cast_nonneg K, ?_⟩
  intro t n hn Q _ _ hQ2 hQcard hQd
  let m : ℕ := ∑ i : Fin t, n i
  let Subdir := { H : Subgroup (∀ i : Fin t, Q i) //
    ∀ i, Function.Surjective (fun h : H => h.1 i) }
  by_cases ht : t ≤ 1
  · have hsub : Subsingleton Subdir := ⟨fun ⟨A, hAs⟩ ⟨B, hBs⟩ => by
      apply Subtype.ext
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · ext g; have : g = 1 := funext fun i => Fin.elim0 i; rw [this]; simp
      · have htop : ∀ (X : Subgroup (∀ i : Fin 1, Q i)),
            (∀ i, Function.Surjective (fun h : X => h.1 i)) → X = ⊤ := by
          intro X hXs; ext g; simp only [Subgroup.mem_top, iff_true]
          obtain ⟨⟨h, hhX⟩, hh0⟩ := hXs 0 (g 0)
          have hEq : h = g := funext fun i => by rw [Fin.eq_zero i]; exact hh0
          exact hEq ▸ hhX
        exact (htop A hAs).trans (htop B hBs).symm⟩
    have hcard1 : (Nat.card Subdir : ℝ) ≤ 1 := by
      exact_mod_cast Finite.card_le_one_iff_subsingleton.mpr hsub
    refine hcard1.trans (Real.one_le_rpow (by norm_num) ?_)
    have := logb_two_natCast_nonneg m
    positivity
  · have ht2 : 2 ≤ t := by omega
    have hm_ge2t : 2 * t ≤ m := by
      calc 2 * t = ∑ _i : Fin t, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin t, n i := Finset.sum_le_sum (fun i _ => (hn i).1)
    have hm_ge4 : 4 ≤ m := by omega
    have hlogm1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ m by omega))
    -- Good upper tableaux indexed by σ : Equiv.Perm (Fin t) and row chains in NormChain (Q (σ i)) (t + 1)
    let GoodTab (σ : Equiv.Perm (Fin t)) :=
      { ch : ∀ i : Fin t, NormChain (Q (σ i)) (t + 1) //
        ∀ i j : Fin t, i ≤ j →
          Real.logb 2 (Nat.card ((ch i).1 j.castSucc) : ℝ) / (n (σ i) : ℝ) ≤
            Real.logb 2 (Nat.card ((ch j).1 j.castSucc) : ℝ) / (n (σ j) : ℝ) }
    let Fiber (σ : Equiv.Perm (Fin t)) (U : GoodTab σ) :=
      { H : Subgroup (∀ i : Fin t, Q (σ i)) //
        (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
        ∀ i j : Fin t, i ≤ j → upperSlice H i j = (U.1 i).1 j.castSucc }
    -- Classify every H ∈ Subdir into Σ (σ : Equiv.Perm (Fin t)) (U : GoodTab σ), Fiber σ U
    let classify : Subdir → Σ (σ : Equiv.Perm (Fin t)) (U : GoodTab σ), Fiber σ U := fun H =>
      let hex := exists_good_perm t n (fun i => by have := (hn i).1; omega) Q H.1
      let σ : Equiv.Perm (Fin t) := hex.choose
      let Hσ : Subgroup (∀ i : Fin t, Q (σ i)) := H.1.map (piReindex σ Q).toMonoidHom
      have hHσ_sub : ∀ i, Function.Surjective (fun h : Hσ => h.1 i) := fun i q => by
        obtain ⟨⟨h, hh⟩, hhi⟩ := H.2 (σ i) q
        dsimp only at hhi
        exact ⟨⟨piReindex σ Q h, ⟨h, hh, rfl⟩⟩, hhi⟩
      let ch : ∀ i : Fin t, NormChain (Q (σ i)) (t + 1) := fun i =>
        ⟨fun k => if hk : k.val < t then upperSlice Hσ i ⟨k.val, hk⟩ else ⊤,
         ⟨fun k => by
            dsimp only; split_ifs with hk
            · exact upperSlice_normal Hσ hHσ_sub i ⟨k.val, hk⟩
            · exact Subgroup.normal_top,
          fun a b hab => by
            dsimp only
            by_cases ha : a.val < t <;> by_cases hb : b.val < t
            · rw [dif_pos ha, dif_pos hb]; exact upperSlice_mono Hσ i hab
            · rw [dif_pos ha, dif_neg hb]; exact le_top
            · exfalso; exact ha (lt_of_le_of_lt hab hb)
            · rw [dif_neg ha, dif_neg hb]⟩⟩
      have hch_eq : ∀ i j : Fin t, (ch i).1 j.castSucc = upperSlice Hσ i j := fun i j => by
        dsimp only [ch]
        rw [dif_pos (show j.castSucc.val < t from j.2)]
        rfl
      let U : GoodTab σ := ⟨ch, fun i j hij => by
        rw [hch_eq i j, hch_eq j j]; exact hex.choose_spec i j hij⟩
      ⟨σ, U, ⟨Hσ, hHσ_sub, fun i j _ => (hch_eq i j).symm⟩⟩
    have hcl_inj : Function.Injective classify := by
      intro H₁ H₂ heq
      have hσ : (classify H₁).1 = (classify H₂).1 := congrArg Sigma.fst heq
      have hH : ∀ (p₁ p₂ : Σ (σ : Equiv.Perm (Fin t)) (U : GoodTab σ), Fiber σ U),
          p₁ = p₂ → p₁.2.2.1.map (piReindex p₁.1 Q).symm.toMonoidHom =
            p₂.2.2.1.map (piReindex p₂.1 Q).symm.toMonoidHom := by
        rintro _ _ rfl; rfl
      have hmap := hH (classify H₁) (classify H₂) heq
      have hback : ∀ H : Subdir,
          (classify H).2.2.1.map (piReindex (classify H).1 Q).symm.toMonoidHom = H.1 := by
        intro H; dsimp only [classify]
        ext g
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨_, ⟨h, hh, rfl⟩, hgh⟩
          rw [MulEquiv.symm_apply_apply] at hgh
          exact hgh ▸ hh
        · intro hg
          exact ⟨piReindex _ Q g, ⟨g, hg, rfl⟩, MulEquiv.symm_apply_apply _ g⟩
      rw [hback H₁, hback H₂] at hmap
      exact Subtype.ext hmap
    -- Bound each Fiber σ U by 2 ^ (m^2 / 16)
    have hFiber_le : ∀ (σ : Equiv.Perm (Fin t)) (U : GoodTab σ),
        (Nat.card (Fiber σ U) : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) := by
      intro σ U
      have hX : ∀ i : Fin t, ∃ S : Finset (Q (σ i)),
          (S : Set (Q (σ i))) ⊆ ((U.1 i).1 i.castSucc : Set (Q (σ i))) ∧
          4 * S.card ≤ n (σ i) ∧ Subgroup.normalClosure (S : Set (Q (σ i))) = (U.1 i).1 i.castSucc :=
        fun i => hQd (σ i) ((U.1 i).1 i.castSucc) ((U.1 i).2.1 i.castSucc)
      choose X hXsub hXcard hXgen using hX
      have hsum_eq : ∑ i : Fin t, n (σ i) = m := Equiv.sum_comp σ n
      have h1 := card_subdir_U_le (fun i => n (σ i)) (fun i => by have := (hn (σ i)).1; omega)
        (fun i => Q (σ i)) (fun i => hQ2 (σ i)) (fun i => hQcard (σ i))
        (fun i j => (U.1 i).1 j.castSucc) U.2 X hXsub hXcard hXgen
      simpa only [hsum_eq] using h1
    -- Bound |GoodTab σ| ≤ ∏ i, |NormChain (Q i) (t + 1)|
    haveI : ∀ σ : Equiv.Perm (Fin t), Finite (GoodTab σ) := fun σ => by
      haveI : ∀ i : Fin t, Finite (NormChain (Q (σ i)) (t + 1)) := fun _ => finite_normChain _
      exact Subtype.finite
    haveI : ∀ (σ : Equiv.Perm (Fin t)) (U : GoodTab σ), Finite (Fiber σ U) := fun σ U => by
      haveI : Finite (Subgroup (∀ i : Fin t, Q (σ i))) := finite_subgroup
      exact Subtype.finite
    let _ : ∀ σ : Equiv.Perm (Fin t), Fintype (GoodTab σ) := fun _ => Fintype.ofFinite _
    have hTab_le : ∀ σ : Equiv.Perm (Fin t),
        Nat.card (GoodTab σ) ≤ ∏ i : Fin t, Nat.card (NormChain (Q i) (t + 1)) := by
      intro σ
      calc Nat.card (GoodTab σ)
          ≤ Nat.card (∀ i : Fin t, NormChain (Q (σ i)) (t + 1)) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = ∏ i : Fin t, Nat.card (NormChain (Q (σ i)) (t + 1)) := Nat.card_pi
        _ = ∏ i : Fin t, Nat.card (NormChain (Q i) (t + 1)) :=
            Equiv.prod_comp σ (fun i => Nat.card (NormChain (Q i) (t + 1)))
    have hSub_nat : Nat.card Subdir ≤
        ∑ σ : Equiv.Perm (Fin t), ∑ U : GoodTab σ, Nat.card (Fiber σ U) := by
      have h1 : Nat.card Subdir ≤ Nat.card (Σ (σ : Equiv.Perm (Fin t)) (U : GoodTab σ), Fiber σ U) :=
        Nat.card_le_card_of_injective classify hcl_inj
      rw [Nat.card_sigma] at h1
      refine h1.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro σ _
      rw [Nat.card_sigma]
    have hSub_R : (Nat.card Subdir : ℝ) ≤
        ((Nat.factorial t : ℕ) : ℝ) *
          (∏ i : Fin t, (Nat.card (NormChain (Q i) (t + 1)) : ℝ)) *
          (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) := by
      have h1 : (Nat.card Subdir : ℝ) ≤
          ∑ σ : Equiv.Perm (Fin t), ∑ U : GoodTab σ, (Nat.card (Fiber σ U) : ℝ) := by
        exact_mod_cast hSub_nat
      calc (Nat.card Subdir : ℝ)
          ≤ ∑ σ : Equiv.Perm (Fin t), ∑ U : GoodTab σ, (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) :=
            h1.trans (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun U _ => hFiber_le σ U)
        _ = ∑ σ : Equiv.Perm (Fin t), (Nat.card (GoodTab σ) : ℝ) * (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) := by
            apply Finset.sum_congr rfl; intro σ _
            simp [Finset.sum_const, Nat.card_eq_fintype_card]
        _ ≤ ∑ _σ : Equiv.Perm (Fin t),
              (∏ i : Fin t, (Nat.card (NormChain (Q i) (t + 1)) : ℝ)) * (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) := by
            apply Finset.sum_le_sum; intro σ _
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hTab_le σ
        _ = ((Nat.factorial t : ℕ) : ℝ) *
              (∏ i : Fin t, (Nat.card (NormChain (Q i) (t + 1)) : ℝ)) * (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) := by
            simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, mul_assoc]
    -- Bound t! * ∏ |NormChain (Q i) (t + 1)| ≤ 2 ^ (K * m * logb 2 m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hfac_le : ((Nat.factorial t : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (m : ℝ)) := by
      have hnat : Nat.factorial t ≤ m ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left (by omega) t)
      have hR : ((Nat.factorial t : ℕ) : ℝ) ≤ (m : ℝ) ^ t := by exact_mod_cast hnat
      have hm_eq : (m : ℝ) ^ t = (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (m : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hm_pos, Real.rpow_natCast]
      rwa [← hm_eq]
    have hfactor : ∀ i : Fin t, (Nat.card (NormChain (Q i) (t + 1)) : ℝ) ≤
        (2 : ℝ) ^ (((2 ^ C * (C + 1) + C : ℕ) : ℝ) * Real.logb 2 (m : ℝ)) := by
      intro i
      have hQi_le : Nat.card (Q i) ≤ 2 ^ C :=
        (hQcard i).trans (Nat.pow_le_pow_right (by decide) (hn i).2.le)
      have hnat := normChain_card_le (Q i) C t hQi_le (by omega)
      have hnat2 : Nat.card (NormChain (Q i) (t + 1)) ≤ 2 ^ (2 ^ C * (C + 1)) * m ^ C := by
        refine hnat.trans ?_
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_ge2t C)
      have hR : (Nat.card (NormChain (Q i) (t + 1)) : ℝ) ≤
          (2 : ℝ) ^ ((2 ^ C * (C + 1) : ℕ) : ℝ) * (m : ℝ) ^ C := by
        have h1' : (Nat.card (NormChain (Q i) (t + 1)) : ℝ) ≤
            ((2 ^ (2 ^ C * (C + 1)) * m ^ C : ℕ) : ℝ) := by exact_mod_cast hnat2
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_pow] at h1'
        exact h1'
      have hmC : (m : ℝ) ^ C = (2 : ℝ) ^ ((C : ℝ) * Real.logb 2 (m : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hm_pos, Real.rpow_natCast]
      rw [hmC, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hR
      refine hR.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hpos : (0 : ℝ) ≤ ((2 ^ C * (C + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast : ((2 ^ C * (C + 1) + C : ℕ) : ℝ) = ((2 ^ C * (C + 1) : ℕ) : ℝ) + (C : ℝ) := by
        push_cast; ring
      rw [hcast]
      nlinarith
    have hprod_le : (∏ i : Fin t, (Nat.card (NormChain (Q i) (t + 1)) : ℝ)) ≤
        (2 : ℝ) ^ ((t : ℝ) * (((2 ^ C * (C + 1) + C : ℕ) : ℝ) * Real.logb 2 (m : ℝ))) := by
      calc ∏ i : Fin t, (Nat.card (NormChain (Q i) (t + 1)) : ℝ)
          ≤ ∏ _i : Fin t, (2 : ℝ) ^ (((2 ^ C * (C + 1) + C : ℕ) : ℝ) * Real.logb 2 (m : ℝ)) :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hfactor i)
        _ = ((2 : ℝ) ^ (((2 ^ C * (C + 1) + C : ℕ) : ℝ) * Real.logb 2 (m : ℝ))) ^ t := by simp
        _ = (2 : ℝ) ^ ((t : ℝ) * (((2 ^ C * (C + 1) + C : ℕ) : ℝ) * Real.logb 2 (m : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    calc (Nat.card Subdir : ℝ)
        ≤ ((Nat.factorial t : ℕ) : ℝ) *
            (∏ i : Fin t, (Nat.card (NormChain (Q i) (t + 1)) : ℝ)) *
            (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) := hSub_R
      _ ≤ (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (m : ℝ)) *
            (2 : ℝ) ^ ((t : ℝ) * (((2 ^ C * (C + 1) + C : ℕ) : ℝ) * Real.logb 2 (m : ℝ))) *
            (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfac_le hprod_le
            (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + (K : ℝ) * (t : ℝ) * Real.logb 2 (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          have hK : (K : ℝ) = ((2 ^ C * (C + 1) + C : ℕ) : ℝ) + 1 := by
            dsimp only [K]; push_cast; ring
          rw [hK]; ring
      _ ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + (K : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have ht_le_m : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show t ≤ m by omega)
          have hKlog : 0 ≤ (K : ℝ) * Real.logb 2 (m : ℝ) := by positivity
          nlinarith
