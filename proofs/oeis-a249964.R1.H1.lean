import OMAReductions.R_oeis_a249964_R1
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒞,univ → 𝒢,mem_sdiff → 𝒥,mem_inter → 𝒦,mem_singleton → 𝒩,mem_insert → 𝒬,mem_powerset → 𝒯,card_pos → 𝒰,card_bij → 𝒱,disjoint_left → 𝒲,filter_eq_empty_iff → 𝒳,mem_compl → 𝒴,sum_congr → 𝒶,card_le_card → 𝒸,card_eq_zero → 𝒹,mem_union → 𝒻,mem_image → 𝒽,mem_powersetCard → 𝒾,subset_univ → 𝓀,one_lt_card → 𝓁,mem_product → 𝓂,mem_biUnion → 𝓃,sum_union → 𝓇,nonempty_iff_ne_empty → 𝓈,range_orderEmbOfFin → 𝓊,mem_singleton_self → 𝓋,orderEmbOfFin_mem → 𝓍,range → 𝓎,sum_singleton → 𝓐,filter_subset → 𝓑,notMem_empty → 𝓒,erase_insert → 𝓓,card_product → 𝓔,card_biUnion → 𝓖,card_le_two → 𝓗,card_eq_one → 𝓘,sum_insert → 𝓚,mem_erase → 𝓛,card_univ → 𝓜,card_fin → 𝓠,le_inf → 𝓣,inf_le → 𝓥,sum_subset → 𝓯,sum_sdiff → 𝓰,sum_le_univ_sum_of_nonneg → 𝓱,sum_le_sum_of_subset → 𝓲,sum_image → 𝓳,sum_filter → 𝓴,sum_eq_zero_iff → 𝓵,sum_eq_zero → 𝓶,sum_const → 𝓷,sum_biUnion → 𝓸,powerset_insert → 𝓹,powerset_empty → 𝓺,mem_range → 𝓻,mem_insert_self → 𝓼,mem_image_of_mem → 𝓽,inter_subset_right → 𝓾,filter_union_filter_not_eq → 𝓿,filter_subset_filter → 𝔀,eq_of_subset_of_card_le → 𝔁,dvd_sum → 𝔂,disjoint_singleton_left → 𝔃,disjoint_filter_filter_not → 𝔄,disjoint_empty_left → 𝔅,card_union_of_disjoint → 𝔇,card_union_le → 𝔈,card_singleton → 𝔉,card_sdiff_add_card_eq_card → 𝔊,card_powersetCard → 𝔍,card_pair → 𝔎,card_image_of_injective → 𝔏,card_filter_add_card_filter_not → 𝔐,card_erase_of_mem → 𝔑,card_compl → 𝔒
open Fintype renaming card_fin → 𝓆,equivFinOfCardEq → 𝓪,card_pi → 𝓫,card_le_of_surjective → 𝓬,card_coe → 𝓭
open Function renaming Surjective → 𝒪,comp_apply → 𝒵,Injective → 𝓩
open List renaming all_eq_true → 𝒿,range → 𝓅,getD_eq_getElem?_getD → 𝓌,getElem?_cons_succ → 𝓏,mem_range → 𝓦,replicate → 𝔓,getElem_range → 𝔔,getElem_map → 𝔖,getElem?_take → 𝔗,getElem?_cons_zero → 𝔘,getD_eq_getElem → 𝔙
open Nat renaming reduceEqDiff → 𝒷,zero_le → 𝓉,add_mul_div_left → 𝓙,div_eq_of_lt → 𝓢,add_assoc → 𝓧


-- Step oeis-a249964.R1.H1: hypothesis H1 of reduction oeis-a249964.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a249964_R1_H1

open OMA.S_oeis_a249964 PowerSeries

private def GoodFn (w : Fin 9 → ℕ) : Prop :=
  ∀ s : Fin 4, ¬ MaxPairEqMinRest (fun k : Fin 6 =>
    w ⟨s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩)

private instance (w : Fin 9 → ℕ) : Decidable (GoodFn w) := by
  unfold GoodFn; infer_instance

private lemma inf_eq_coe_iff {α : Type*} (S : Finset α) (hS : S.Nonempty) (v : α → ℕ) (m : ℕ) :
    ((m : ℕ) : WithTop ℕ) = S.inf (fun k => (v k : WithTop ℕ)) ↔
      (∀ k ∈ S, m ≤ v k) ∧ (∃ k ∈ S, v k = m) := by
  constructor
  · intro heq
    have hle : ∀ k ∈ S, m ≤ v k := by
      intro k hk
      have h1 : ((m : ℕ) : WithTop ℕ) ≤ (v k : WithTop ℕ) := by
        rw [heq]; exact 𝓥             hk
      exact WithTop.coe_le_coe.mp h1
    refine ⟨hle, ?_⟩
    obtain ⟨k₀, hk₀, hmin⟩ := S.exists_min_image v hS
    refine ⟨k₀, hk₀, ?_⟩
    have h1 : m ≤ v k₀ := hle k₀ hk₀
    have h2 : (v k₀ : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ) := by
      rw [heq]
      exact 𝓣             fun k hk => WithTop.coe_le_coe.mpr (hmin k hk)
    have h2' : v k₀ ≤ m := WithTop.coe_le_coe.mp h2
    omega
  · rintro ⟨hle, k₀, hk₀, hvk₀⟩
    apply le_antisymm
    · exact 𝓣             fun k hk => WithTop.coe_le_coe.mpr (hle k hk)
    · calc
        S.inf (fun k => (v k : WithTop ℕ)) ≤ (v k₀ : WithTop ℕ) := 𝓥             hk₀
        _ = ((m : ℕ) : WithTop ℕ) := by rw [hvk₀]

private lemma compl_pair_nonempty (i j : Fin 6) : ({i, j}ᶜ : Finset (Fin 6)).Nonempty := by
  have h1 : ({i, j} : Finset (Fin 6)).card ≤ 2 := 𝓗                 
  have hpos : 0 < ({i, j}ᶜ : Finset (Fin 6)).card := by
    rw [𝔒                , 𝓆               ]; omega
  exact 𝒰.mp               hpos

private lemma maxPairEqMinRest_comp {g : ℕ → ℕ} (hg : StrictMono g) (w : Fin 6 → ℕ) :
    MaxPairEqMinRest (g ∘ w) ↔ MaxPairEqMinRest w := by
  unfold MaxPairEqMinRest
  constructor <;> rintro ⟨i, j, hij, heq⟩ <;> refine ⟨i, j, hij, ?_⟩
  · have hne := compl_pair_nonempty i j
    rw [𝒵                  , 𝒵                  , ← hg.monotone.map_max] at heq
    rw [inf_eq_coe_iff _ hne] at heq ⊢
    obtain ⟨hle, k₀, hk₀, hvk₀⟩ := heq
    refine ⟨fun k hk => hg.le_iff_le.mp (hle k hk), k₀, hk₀, hg.injective hvk₀⟩
  · have hne := compl_pair_nonempty i j
    rw [𝒵                  , 𝒵                  , ← hg.monotone.map_max]
    rw [inf_eq_coe_iff _ hne] at heq ⊢
    obtain ⟨hle, k₀, hk₀, hvk₀⟩ := heq
    refine ⟨fun k hk => hg.monotone (hle k hk), k₀, hk₀, congrArg g hvk₀⟩

private lemma goodFn_comp {g : ℕ → ℕ} (hg : StrictMono g) (w : Fin 9 → ℕ) :
    GoodFn (g ∘ w) ↔ GoodFn w := by
  unfold GoodFn
  constructor <;> intro h s hbad
  · exact h s ((maxPairEqMinRest_comp hg _).mpr hbad)
  · exact h s ((maxPairEqMinRest_comp hg _).mp hbad)

private noncomputable def surjGoodCount (k : ℕ) : ℕ := by
  classical
  exact (𝒢.filter           fun y : Fin 9 → Fin k =>
    𝒪                   y ∧ GoodFn (fun i => (y i).val)).card

private lemma card_fiber_eq (n : ℕ) (S : Finset (Fin (n + 1))) :
    (𝒢.filter           fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val) ∧ 𝒢.image           x = S).card = surjGoodCount S.card := by
  classical
  let e : Fin S.card ↪o Fin (n + 1) := S.orderEmbOfFin rfl
  have he_strict : StrictMono (fun t : ℕ => if h : t < S.card then (e ⟨t, h⟩).val else n + 1 + t) := by
    intro a b hab
    by_cases ha : a < S.card <;> by_cases hb : b < S.card
    · simp only [ha, hb, ↓reduceDIte]
      exact e.strictMono (show (⟨a, ha⟩ : Fin S.card) < ⟨b, hb⟩ from hab)
    · simp only [ha, hb, ↓reduceDIte]
      have := (e ⟨a, ha⟩).isLt; omega
    · omega
    · simp only [ha, hb, ↓reduceDIte]; omega
  let φ : (Fin 9 → Fin S.card) → (Fin 9 → Fin (n + 1)) := fun y i => e (y i)
  have hφ_inj : 𝓩                  φ := by
    intro y₁ y₂ h; funext i; exact e.injective (congrFun h i)
  have hgood_iff : ∀ y : Fin 9 → Fin S.card,
      GoodFn (fun i => (φ y i).val) ↔ GoodFn (fun i => (y i).val) := by
    intro y
    have hcomp : (fun i => (φ y i).val) =
        (fun t : ℕ => if h : t < S.card then (e ⟨t, h⟩).val else n + 1 + t) ∘ (fun i => (y i).val) := by
      funext i; simp only [𝒵                  , φ, (y i).isLt, ↓reduceDIte, Fin.eta]
    rw [hcomp]; exact goodFn_comp he_strict _
  have himg_eq : 𝒢.filter           (fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val) ∧ 𝒢.image           x = S) =
      (𝒢.filter           fun y : Fin 9 → Fin S.card =>
        𝒪                   y ∧ GoodFn (fun i => (y i).val)).image φ := by
    ext x
    simp only [𝒜                , 𝒞              , true_and, 𝒽               ]
    constructor
    · rintro ⟨hgood, himg⟩
      have hmem : ∀ i : Fin 9, x i ∈ S := fun i => by rw [← himg]; exact 𝓽                       x (𝒞               i)
      have hrange : ∀ a ∈ S, ∃ j : Fin S.card, e j = a := by
        intro a ha; have := 𝓊                          S rfl
        have : a ∈ Set.range e := by rw [this]; exact ha
        exact this
      choose y hy using fun i => hrange (x i) (hmem i)
      have hφy : φ y = x := funext hy
      refine ⟨y, ⟨?_, ?_⟩, hφy⟩
      · intro j
        have hej : e j ∈ 𝒢.image           x := himg.symm ▸ 𝓍                        S rfl j
        rw [𝒽               ] at hej
        obtain ⟨i, _, hi⟩ := hej
        exact ⟨i, e.injective ((hy i).trans hi)⟩
      · exact (hgood_iff y).mp (hφy.symm ▸ hgood)
    · rintro ⟨y, ⟨hsurj, hgood⟩, rfl⟩
      refine ⟨(hgood_iff y).mpr hgood, ?_⟩
      ext a
      simp only [𝒽               , 𝒞              , true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact 𝓍                        S rfl (y i)
      · intro ha
        have hrange := 𝓊                          S rfl
        have : a ∈ Set.range e := by rw [hrange]; exact ha
        obtain ⟨j, rfl⟩ := this
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  unfold surjGoodCount
  rw [himg_eq, 𝔏                              _ hφ_inj]

private lemma a_eq_sum (n : ℕ) :
    a n = ∑ k ∈ 𝓎            10, surjGoodCount k * (n + 1).choose k := by
  classical
  have ha_eq : a n = (𝒢.filter           fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val)).card := by
    unfold a GoodFn window; congr 1
  rw [ha_eq]
  have hpart : (𝒢.filter           fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val)).card =
      ∑ S ∈ (𝒢           : Finset (Finset (Fin (n + 1)))),
        (𝒢.filter           fun x : Fin 9 → Fin (n + 1) =>
          GoodFn (fun i => (x i).val) ∧ 𝒢.image           x = S).card := by
    rw [← 𝓖                  ]
    · congr 1; ext x
      simp only [𝒜                , 𝒞              , true_and, 𝓃                 ]
      exact ⟨fun h => ⟨𝒢.image           x, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro S₁ _ S₂ _ hne
      exact 𝒲.mpr                    fun x hx1 hx2 => by
        simp only [𝒜                , 𝒞              , true_and] at hx1 hx2
        exact hne (hx1.2.symm.trans hx2.2)
  rw [hpart]
  simp_rw [card_fiber_eq]
  have hzero : ∀ k, 10 ≤ k → surjGoodCount k = 0 := by
    intro k hk
    unfold surjGoodCount
    rw [𝒹                  , 𝒳                         ]
    intro y _ ⟨hsurj, _⟩
    have hcard := 𝓬                             y hsurj
    simp only [𝓆               ] at hcard; omega
  have hsplit : ∑ S : Finset (Fin (n + 1)), surjGoodCount S.card =
      ∑ k ∈ 𝓎            10,
        ∑ S ∈ (𝒢           : Finset (Fin (n + 1))).powersetCard k, surjGoodCount S.card := by
    rw [← 𝓸                 ]
    · symm
      apply 𝓯                 (𝓀                  _)
      intro S _ hnot
      by_contra hnz
      have hlt : S.card < 10 := by
        by_contra hge; exact hnz (hzero S.card (by omega))
      apply hnot
      rw [𝓃                 ]
      exact ⟨S.card, 𝓻.mpr                hlt, 𝒾.mpr                       ⟨𝓀                  S, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      exact 𝒲.mpr                    fun S h1 h2 => by
        rw [𝒾                      ] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
  rw [hsplit]
  apply 𝒶                rfl
  intro k _
  have hconst : ∀ S ∈ (𝒢           : Finset (Fin (n + 1))).powersetCard k,
      surjGoodCount S.card = surjGoodCount k := by
    intro S hS; rw [(𝒾.mp                       hS).2]
  rw [𝒶                rfl hconst, 𝓷               , 𝔍                       ,
      𝓜               , 𝓆               , smul_eq_mul, mul_comm]

-- === Certificate DP for surjGoodCount k (k = 0..9) ===

private def pop9 (u : ℕ) : ℕ :=
  (u % 2) + ((u / 2) % 2) + ((u / 4) % 2) + ((u / 8) % 2) +
  ((u / 16) % 2) + ((u / 32) % 2) + ((u / 64) % 2) + ((u / 128) % 2) + ((u / 256) % 2)

private def validWin (u a w : ℕ) : Bool :=
  let uw := pop9 (u &&& w)
  let aw := pop9 (a &&& w)
  if uw == 6 then aw ≤ 2 else if uw == 5 then aw ≤ 1 else true

private def validStep (u a : ℕ) : Bool :=
  validWin u a 63 && validWin u a 126 && validWin u a 252 && validWin u a 504

private def surj : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => (k + 1) * (surj m (k + 1) + surj m k)

private def surjRow (m : ℕ) : List ℕ := (𝓅          10).map (surj m)

private def addRow : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addRow xs ys

private def shiftRow (xs : List ℕ) : List ℕ := 0 :: xs.take 9

private def cert : ℕ → List ℕ
  | 31 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 47 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 55 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 59 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 61 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 62 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 63 => [0, 0, 5, 100, 600, 1200, 720, 0, 0, 0]
  | 94 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 95 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 110 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 111 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 118 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 119 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 122 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 123 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 124 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 125 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 126 => [0, 0, 1, 44, 456, 1104, 720, 0, 0, 0]
  | 127 => [0, 0, 5, 200, 1990, 7180, 10344, 5040, 0, 0]
  | 159 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 175 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 183 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 187 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 188 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 189 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 190 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 191 => [0, 0, 5, 204, 2134, 7676, 10728, 5040, 0, 0]
  | 220 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 221 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 222 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 223 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 236 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 237 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 238 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 239 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 244 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 245 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 246 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 247 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 248 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 249 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 250 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 251 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 252 => [0, 0, 1, 44, 456, 1104, 720, 0, 0, 0]
  | 253 => [0, 0, 1, 91, 1522, 6608, 10152, 5040, 0, 0]
  | 254 => [0, 0, 1, 72, 1168, 5572, 9408, 5040, 0, 0]
  | 255 => [0, 0, 5, 385, 6186, 35546, 89064, 99384, 40320, 0]
  | 287 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 303 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 311 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 315 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 317 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 318 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 319 => [0, 0, 10, 315, 2800, 9000, 11520, 5040, 0, 0]
  | 350 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 351 => [0, 0, 10, 447, 3680, 10600, 12384, 5040, 0, 0]
  | 366 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 367 => [0, 0, 10, 447, 3680, 10600, 12384, 5040, 0, 0]
  | 374 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 375 => [0, 0, 10, 447, 3680, 10600, 12384, 5040, 0, 0]
  | 376 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 377 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 378 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 379 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 380 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 381 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 382 => [0, 0, 1, 91, 1522, 6608, 10152, 5040, 0, 0]
  | 383 => [0, 0, 5, 393, 6539, 37888, 93732, 102144, 40320, 0]
  | 415 => [0, 0, 20, 705, 4900, 12500, 13320, 5040, 0, 0]
  | 431 => [0, 0, 20, 705, 4900, 12500, 13320, 5040, 0, 0]
  | 439 => [0, 0, 20, 705, 4900, 12500, 13320, 5040, 0, 0]
  | 440 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 441 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 442 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 443 => [0, 0, 7, 346, 3120, 9640, 11880, 5040, 0, 0]
  | 444 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 445 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 446 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 447 => [0, 0, 5, 398, 6864, 39878, 97392, 104184, 40320, 0]
  | 472 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 473 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 474 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 475 => [0, 0, 20, 705, 4900, 12500, 13320, 5040, 0, 0]
  | 476 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 477 => [0, 0, 10, 447, 3680, 10600, 12384, 5040, 0, 0]
  | 478 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 479 => [0, 0, 5, 533, 8692, 46872, 107328, 108864, 40320, 0]
  | 488 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 489 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 490 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 491 => [0, 0, 20, 705, 4900, 12500, 13320, 5040, 0, 0]
  | 492 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 493 => [0, 0, 10, 447, 3680, 10600, 12384, 5040, 0, 0]
  | 494 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 495 => [0, 0, 5, 533, 8692, 46872, 107328, 108864, 40320, 0]
  | 496 => [0, 0, 5, 70, 180, 120, 0, 0, 0, 0]
  | 497 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 498 => [0, 0, 10, 225, 1000, 1500, 720, 0, 0, 0]
  | 499 => [0, 0, 20, 705, 4900, 12500, 13320, 5040, 0, 0]
  | 500 => [0, 0, 5, 144, 776, 1344, 720, 0, 0, 0]
  | 501 => [0, 0, 10, 447, 3680, 10600, 12384, 5040, 0, 0]
  | 502 => [0, 0, 5, 281, 2728, 8892, 11448, 5040, 0, 0]
  | 503 => [0, 0, 5, 533, 8692, 46872, 107328, 108864, 40320, 0]
  | 504 => [0, 0, 5, 100, 600, 1200, 720, 0, 0, 0]
  | 505 => [0, 0, 10, 315, 2800, 9000, 11520, 5040, 0, 0]
  | 506 => [0, 0, 5, 204, 2134, 7676, 10728, 5040, 0, 0]
  | 507 => [0, 0, 5, 398, 6864, 39878, 97392, 104184, 40320, 0]
  | 508 => [0, 0, 5, 200, 1990, 7180, 10344, 5040, 0, 0]
  | 509 => [0, 0, 5, 393, 6539, 37888, 93732, 102144, 40320, 0]
  | 510 => [0, 0, 5, 385, 6186, 35546, 89064, 99384, 40320, 0]
  | 511 => [0, 0, 15, 1548, 31302, 229870, 782104, 1339128, 1119456, 362880]
  | u => surjRow (pop9 u)

private def stepAux : ℕ → ℕ → ℕ → List ℕ
  | 0, u, a => if a != 0 && validStep u a then shiftRow (cert (u - a)) else 𝔓              10 0
  | d + 1, u, a =>
    if (u >>> d) % 2 == 1 then addRow (stepAux d u a) (stepAux d u (a + (1 <<< d)))
    else stepAux d u a

private def activeList : List ℕ := [31, 47, 55, 59, 61, 62, 63, 94, 95, 110, 111, 118, 119, 122, 123, 124, 125, 126, 127, 159, 175, 183, 187, 188, 189, 190, 191, 220, 221, 222, 223, 236, 237, 238, 239, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 287, 303, 311, 315, 317, 318, 319, 350, 351, 366, 367, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 415, 431, 439, 440, 441, 442, 443, 444, 445, 446, 447, 472, 473, 474, 475, 476, 477, 478, 479, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]

private lemma cert_ok : activeList.all (fun u => cert u == stepAux 9 u 0) = true := by decide

private def all512 (P : ℕ → Bool) : Bool :=
  (𝓅          32).all fun a => (𝓅          16).all fun b => P (16 * a + b)

private lemma all512_spec {P : ℕ → Bool} (h : all512 P = true) (u : ℕ) (hu : u < 512) :
    P u = true := by
  have ha : u / 16 ∈ 𝓅          32 := 𝓦.mpr              (by omega)
  have hb : u % 16 ∈ 𝓅          16 := 𝓦.mpr              (by omega)
  have h1 := 𝒿.mp                h (u / 16) ha
  have h2 := 𝒿.mp                h1 (u % 16) hb
  rwa [show 16 * (u / 16) + u % 16 = u by omega] at h2

private lemma activeList_iff :
    all512 (fun u =>
      (u ∈ activeList) == (5 ≤ pop9 (u &&& 63) || 5 ≤ pop9 (u &&& 126) ||
        5 ≤ pop9 (u &&& 252) || 5 ≤ pop9 (u &&& 504))) = true := by decide

private lemma cert_inactive_eq :
    all512 (fun u =>
      (u ∈ activeList) || (cert u == surjRow (pop9 u))) = true := by decide

private def win (s : Fin 4) : Finset (Fin 9) :=
  𝒢.filter           fun i : Fin 9 => s.val ≤ i.val ∧ i.val < s.val + 6

private def winMask (s : Fin 4) : ℕ :=
  match s.val with
  | 0 => 63
  | 1 => 126
  | 2 => 252
  | _ => 504

private def toMask (U : Finset (Fin 9)) : ℕ := ∑ i ∈ U, 2 ^ i.val

private def ofMask (u : ℕ) : Finset (Fin 9) :=
  𝒢.filter           fun i : Fin 9 => (u >>> i.val) % 2 = 1

private lemma toMask_lt (U : Finset (Fin 9)) : toMask U < 512 := by
  unfold toMask
  calc
    ∑ i ∈ U, 2 ^ i.val ≤ ∑ i : Fin 9, 2 ^ i.val :=
      𝓱                                (fun _ => 𝓉           _)
    _ < 512 := by decide

private lemma bit_toMask (U : Finset (Fin 9)) (i : Fin 9) :
    (toMask U >>> i.val) % 2 = if i ∈ U then 1 else 0 := by
  unfold toMask
  have hshift : ∀ x : ℕ, x >>> i.val = x / 2 ^ i.val := fun x => Nat.shiftRight_eq_div_pow x i.val
  rw [hshift]
  have hsum : (∑ j ∈ U, 2 ^ j.val) =
      (∑ j ∈ U.filter (fun j => j.val < i.val), 2 ^ j.val) +
      (if i ∈ U then 2 ^ i.val else 0) +
      (∑ j ∈ U.filter (fun j => i.val < j.val), 2 ^ j.val) := by
    have hsplit1 : U = U.filter (fun j => j.val < i.val) ∪ U.filter (fun j => ¬ j.val < i.val) :=
      (𝓿                                 _ U).symm
    have hdisj1 : Disjoint (U.filter (fun j => j.val < i.val)) (U.filter (fun j => ¬ j.val < i.val)) :=
      𝔄                                 _ _ _
    conv_lhs => rw [hsplit1]
    rw [𝓇                hdisj1]
    have hsplit2 : U.filter (fun j => ¬ j.val < i.val) =
        (if i ∈ U then {i} else ∅) ∪ U.filter (fun j => i.val < j.val) := by
      ext j
      simp only [𝒜                , 𝒻               ]
      split_ifs with hi
      · simp only [𝒩                   ]
        constructor
        · rintro ⟨hjU, hge⟩
          by_cases heq : j = i
          · exact Or.inl heq
          · exact Or.inr ⟨hjU, by have := Fin.ext_iff.not.mp heq; omega⟩
        · rintro (rfl | ⟨hjU, hgt⟩)
          · exact ⟨hi, by omega⟩
          · exact ⟨hjU, by omega⟩
      · simp only [𝓒                  , false_or]
        constructor
        · rintro ⟨hjU, hge⟩
          have hne : j ≠ i := fun h => hi (h ▸ hjU)
          exact ⟨hjU, by have := Fin.ext_iff.not.mp hne; omega⟩
        · rintro ⟨hjU, hgt⟩; exact ⟨hjU, by omega⟩
    have hdisj2 : Disjoint (if i ∈ U then {i} else ∅) (U.filter (fun j => i.val < j.val)) := by
      split_ifs
      · rw [𝔃                             , 𝒜                ]; omega
      · exact 𝔅                          _
    rw [hsplit2, 𝓇                hdisj2]
    have hsing : ∑ j ∈ (if i ∈ U then ({i} : Finset (Fin 9)) else ∅), 2 ^ j.val =
        if i ∈ U then 2 ^ i.val else 0 := by
      split_ifs <;> simp
    rw [hsing, add_assoc]
  have hlo : ∑ j ∈ U.filter (fun j => j.val < i.val), 2 ^ j.val < 2 ^ i.val := by
    calc
      ∑ j ∈ U.filter (fun j => j.val < i.val), 2 ^ j.val
        ≤ ∑ j ∈ 𝒢.filter           (fun j : Fin 9 => j.val < i.val), 2 ^ j.val :=
          𝓲                           (𝔀                           _ (𝓀                  _))
      _ < 2 ^ i.val := by fin_cases i <;> decide
  have hhi : 2 * 2 ^ i.val ∣ ∑ j ∈ U.filter (fun j => i.val < j.val), 2 ^ j.val := by
    apply 𝔂             
    intro j hj
    have hgt : i.val < j.val := (𝒜.mp                 hj).2
    refine ⟨2 ^ (j.val - (i.val + 1)), ?_⟩
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  obtain ⟨q, hq⟩ := hhi
  rw [hsum, hq]
  have hpos : 0 < 2 ^ i.val := by positivity
  split_ifs with hi
  · have hrew : (∑ j ∈ U.filter (fun j => j.val < i.val), 2 ^ j.val) + 2 ^ i.val + 2 * 2 ^ i.val * q =
        (∑ j ∈ U.filter (fun j => j.val < i.val), 2 ^ j.val) + 2 ^ i.val * (1 + 2 * q) := by ring
    rw [hrew, 𝓙                    _ _ hpos, 𝓢                hlo, zero_add]
    omega
  · have hrew : (∑ j ∈ U.filter (fun j => j.val < i.val), 2 ^ j.val) + 0 + 2 * 2 ^ i.val * q =
        (∑ j ∈ U.filter (fun j => j.val < i.val), 2 ^ j.val) + 2 ^ i.val * (2 * q) := by ring
    rw [hrew, 𝓙                    _ _ hpos, 𝓢                hlo, zero_add]
    omega

private lemma ofMask_toMask (U : Finset (Fin 9)) : ofMask (toMask U) = U := by
  ext i
  simp only [ofMask, 𝒜                , 𝒞              , true_and, bit_toMask]
  split_ifs <;> simp_all

private lemma pop9_toMask (U : Finset (Fin 9)) : pop9 (toMask U) = U.card := by
  have hcheck : all512 (fun x => pop9 x == (ofMask x).card) = true := by decide
  have h1 := eq_of_beq (all512_spec hcheck (toMask U) (toMask_lt U))
  rwa [ofMask_toMask] at h1

private lemma toMask_inter_win (U : Finset (Fin 9)) (s : Fin 4) :
    toMask (U ∩ win s) = toMask U &&& winMask s := by
  have hcheck : all512 (fun x =>
      [0, 1, 2, 3].all (fun t =>
        if h : t < 4 then toMask (ofMask x ∩ win ⟨t, h⟩) == (x &&& winMask ⟨t, h⟩) else true)) = true := by
    decide
  have h1 := all512_spec hcheck (toMask U) (toMask_lt U)
  have hs_mem : s.val ∈ [0, 1, 2, 3] := by fin_cases s <;> decide
  have h2 := 𝒿.mp                h1 s.val hs_mem
  simp only [s.isLt, ↓reduceDIte, Fin.eta, ofMask_toMask] at h2
  exact eq_of_beq h2

private lemma toMask_sdiff {U A : Finset (Fin 9)} (hA : A ⊆ U) :
    toMask (U \ A) = toMask U - toMask A := by
  unfold toMask
  have hsum := 𝓰                hA (f := fun i : Fin 9 => 2 ^ i.val)
  omega

private lemma toMask_eq_zero_iff (A : Finset (Fin 9)) : toMask A = 0 ↔ A = ∅ := by
  unfold toMask
  rw [𝓵                     ]
  constructor
  · intro h; ext i; simp only [𝓒                  , iff_false]
    intro hi
    have h0 := h i hi
    have hpos : 0 < 2 ^ i.val := by positivity
    omega
  · rintro rfl i hi; simp at hi

private def ValidStepF (U A : Finset (Fin 9)) : Prop :=
  ∀ s : Fin 4,
    ((U ∩ win s).card = 6 → (A ∩ win s).card ≤ 2) ∧
    ((U ∩ win s).card = 5 → (A ∩ win s).card ≤ 1)

private instance (U A : Finset (Fin 9)) : Decidable (ValidStepF U A) := by
  unfold ValidStepF; infer_instance

private lemma validStep_iff (U A : Finset (Fin 9)) :
    validStep (toMask U) (toMask A) = true ↔ ValidStepF U A := by
  unfold validStep validWin ValidStepF
  simp only [Bool.and_eq_true]
  have hcard : ∀ s : Fin 4,
      pop9 (toMask U &&& winMask s) = (U ∩ win s).card ∧
      pop9 (toMask A &&& winMask s) = (A ∩ win s).card := by
    intro s
    rw [← toMask_inter_win, ← toMask_inter_win, pop9_toMask, pop9_toMask]
    exact ⟨rfl, rfl⟩
  have h0 : pop9 (toMask U &&& 63) = (U ∩ win 0).card ∧ pop9 (toMask A &&& 63) = (A ∩ win 0).card := hcard 0
  have h1 : pop9 (toMask U &&& 126) = (U ∩ win 1).card ∧ pop9 (toMask A &&& 126) = (A ∩ win 1).card := hcard 1
  have h2 : pop9 (toMask U &&& 252) = (U ∩ win 2).card ∧ pop9 (toMask A &&& 252) = (A ∩ win 2).card := hcard 2
  have h3 : pop9 (toMask U &&& 504) = (U ∩ win 3).card ∧ pop9 (toMask A &&& 504) = (A ∩ win 3).card := hcard 3
  rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  constructor
  · rintro ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ s
    fin_cases s
    · split_ifs at c0 <;> simp_all
    · split_ifs at c1 <;> simp_all
    · split_ifs at c2 <;> simp_all
    · split_ifs at c3 <;> simp_all
  · intro h
    have s0 := h 0; have s1 := h 1; have s2 := h 2; have s3 := h 3
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all

private def GoodPeel : (U : Finset (Fin 9)) → (k : ℕ) → (U → Fin k) → Prop
  | U, 0, _ => U = ∅
  | U, k + 1, y =>
    let A : Finset (Fin 9) := U.filter fun i => ∃ h : i ∈ U, y ⟨i, h⟩ = 0
    A.Nonempty ∧ ValidStepF U A ∧
      GoodPeel (U \ A) k (fun i =>
        (y ⟨i.1, (𝒥.mp                i.2).1⟩).pred (by
          intro hz
          have hmemA : i.1 ∈ A := 𝒜.mpr                 ⟨(𝒥.mp                i.2).1, ⟨_, hz⟩⟩
          exact (𝒥.mp                i.2).2 hmemA))

private def NoBadPairOn {U : Finset (Fin 9)} {k : ℕ} (S : Finset (Fin 9)) (y : U → Fin k) : Prop :=
  ¬ ∃ i j : U, i ≠ j ∧ i.1 ∈ S ∧ j.1 ∈ S ∧
    ((max (y i).val (y j).val : ℕ) : WithTop ℕ) =
      (𝒢.filter           (fun r : U => r.1 ∈ S ∧ r ≠ i ∧ r ≠ j)).inf (fun r => ((y r).val : WithTop ℕ))

private def UniqueMinOn {U : Finset (Fin 9)} {k : ℕ} (S : Finset (Fin 9)) (y : U → Fin k) : Prop :=
  (𝒢.filter           fun i : U => i.1 ∈ S ∧ ∀ j : U, j.1 ∈ S → y i ≤ y j).card = 1

private def GoodOn (U : Finset (Fin 9)) (k : ℕ) (y : U → Fin k) : Prop :=
  𝒪                   y ∧
  ∀ s : Fin 4,
    ((U ∩ win s).card = 6 → NoBadPairOn (win s) y) ∧
    ((U ∩ win s).card = 5 → UniqueMinOn (win s) y)

private lemma card_sub_mem {U S : Finset (Fin 9)} :
    (𝒢.filter           (fun i : U => i.1 ∈ S)).card = (U ∩ S).card := by
  refine 𝒱               (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi; simp only [𝒜                , 𝒞              , true_and] at hi; exact 𝒦.mpr                ⟨i.2, hi⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro x hx; obtain ⟨hxU, hxS⟩ := 𝒦.mp                hx
    exact ⟨⟨x, hxU⟩, by simp [hxS], rfl⟩

private lemma peel_step_window {U : Finset (Fin 9)} {k : ℕ} (y : U → Fin (k + 1)) (s : Fin 4) :
    let A : Finset (Fin 9) := U.filter fun i => ∃ h : i ∈ U, y ⟨i, h⟩ = 0
    let y' : ↥(U \ A) → Fin k := fun i =>
      (y ⟨i.1, (𝒥.mp                i.2).1⟩).pred (by
        intro hz
        exact (𝒥.mp                i.2).2 (𝒜.mpr                 ⟨(𝒥.mp                i.2).1, (𝒥.mp                i.2).1, hz⟩))
    (((U ∩ win s).card = 6 → NoBadPairOn (win s) y) ∧
     ((U ∩ win s).card = 5 → UniqueMinOn (win s) y)) ↔
    (((U ∩ win s).card = 6 → (A ∩ win s).card ≤ 2) ∧
     ((U ∩ win s).card = 5 → (A ∩ win s).card ≤ 1) ∧
     (((U \ A) ∩ win s).card = 6 → NoBadPairOn (win s) y') ∧
     (((U \ A) ∩ win s).card = 5 → UniqueMinOn (win s) y')) := by
  intro A y'
  have hAsub : A ⊆ U := 𝓑                    _ U
  have hUAsplit : (U ∩ win s).card = ((U \ A) ∩ win s).card + (A ∩ win s).card := by
    have hu : (U \ A) ∩ win s ∪ (A ∩ win s) = U ∩ win s := by
      ext x; simp only [𝒻               , 𝒦               , 𝒥               ]
      constructor
      · rintro (⟨⟨hxU, _⟩, hxw⟩ | ⟨hxA, hxw⟩)
        · exact ⟨hxU, hxw⟩
        · exact ⟨hAsub hxA, hxw⟩
      · rintro ⟨hxU, hxw⟩
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxA, hxw⟩
        · exact Or.inl ⟨⟨hxU, hxA⟩, hxw⟩
    have hd : Disjoint ((U \ A) ∩ win s) (A ∩ win s) := by
      rw [𝒲                   ]; intro x h1 h2
      exact (𝒥.mp                (𝒦.mp                h1).1).2 (𝒦.mp                h2).1
    rw [← hu, 𝔇                             hd]
  have hy_zero_iff : ∀ i : U, y i = 0 ↔ i.1 ∈ A := by
    intro i
    constructor
    · intro h; exact 𝒜.mpr                 ⟨i.2, i.2, h⟩
    · intro h; obtain ⟨_, _, h0⟩ := 𝒜.mp                 h; exact h0
  have hy_val_pred : ∀ i : ↥(U \ A), (y ⟨i.1, (𝒥.mp                i.2).1⟩).val = (y' i).val + 1 := by
    intro i
    have hnz : y ⟨i.1, (𝒥.mp                i.2).1⟩ ≠ 0 := by
      intro hz; exact (𝒥.mp                i.2).2 ((hy_zero_iff _).mp hz)
    have hsucc : (y' i).succ = y ⟨i.1, (𝒥.mp                i.2).1⟩ := Fin.succ_pred _ hnz
    rw [← hsucc]; rfl
  have hcard_le6 : (U ∩ win s).card ≤ 6 := by
    have h1 : (U ∩ win s).card ≤ (win s).card := 𝒸                   𝓾                        
    have h2 : (win s).card = 6 := by fin_cases s <;> decide
    omega
  have hcard_lt : (U ∩ win s).card ≤ 4 ∨ (U ∩ win s).card = 5 ∨ (U ∩ win s).card = 6 := by omega
  rcases hcard_lt with hle4 | hc5 | hc6
  · have h1 : ((U \ A) ∩ win s).card ≤ 4 := by omega
    constructor <;> intro _ <;> refine ⟨by omega, ?_⟩
    · refine ⟨by omega, by omega, by omega⟩
    · omega
  · have hUAn6 : ¬ ((U \ A) ∩ win s).card = 6 := by omega
    simp only [hc5, hUAn6, 𝒷               , false_implies, true_and, true_implies]
    have hBcases : (A ∩ win s).card = 0 ∨ (A ∩ win s).card = 1 ∨ 2 ≤ (A ∩ win s).card := by omega
    rcases hBcases with hB0 | hB1 | hB2
    · have hUA5 : ((U \ A) ∩ win s).card = 5 := by omega
      simp only [hB0, hUA5, 𝓉          , true_implies, true_and]
      have hnoA : ∀ i : U, i.1 ∈ win s → i.1 ∉ A := by
        intro i hiw hiA
        have : 0 < (A ∩ win s).card := 𝒰.mpr               ⟨i.1, 𝒦.mpr                ⟨hiA, hiw⟩⟩
        omega
      unfold UniqueMinOn
      suffices hceq : (𝒢.filter           fun i : U => i.1 ∈ win s ∧ ∀ j : U, j.1 ∈ win s → y i ≤ y j).card =
          (𝒢.filter           fun i : ↥(U \ A) => i.1 ∈ win s ∧ ∀ j : ↥(U \ A), j.1 ∈ win s → y' i ≤ y' j).card by
        rw [hceq]
      refine 𝒱               (fun i hi => ⟨i.1, 𝒥.mpr                ⟨i.2, hnoA i (𝒜.mp                 hi).2.1⟩⟩) ?_ ?_ ?_
      · intro i hi
        obtain ⟨_, hiw, hmin⟩ := 𝒜.mp                 hi
        simp only [𝒜                , 𝒞              , true_and, hiw]
        intro j hjw
        have hle := hmin ⟨j.1, (𝒥.mp                j.2).1⟩ hjw
        have hv1 := hy_val_pred ⟨i.1, 𝒥.mpr                ⟨i.2, hnoA i hiw⟩⟩
        have hv2 := hy_val_pred j
        have hi_eq : (⟨i.1, i.2⟩ : U) = i := rfl
        have hv1' : (y i).val = (y' ⟨i.1, 𝒥.mpr                ⟨i.2, hnoA i hiw⟩⟩).val + 1 := by
          simpa only [hi_eq] using hv1
        exact Fin.le_def.mpr (by have := Fin.le_def.mp hle; omega)
      · intro a _ b _ h; exact Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h)
      · intro i hi
        obtain ⟨_, hiw, hmin⟩ := 𝒜.mp                 hi
        refine ⟨⟨i.1, (𝒥.mp                i.2).1⟩, ?_, Subtype.ext rfl⟩
        simp only [𝒜                , 𝒞              , true_and, hiw]
        intro j hjw
        have hjUA : j.1 ∈ U \ A := 𝒥.mpr                ⟨j.2, hnoA j hjw⟩
        have hle := hmin ⟨j.1, hjUA⟩ hjw
        have hv1 := hy_val_pred i
        have hv2 := hy_val_pred ⟨j.1, hjUA⟩
        have hj_eq : (⟨j.1, j.2⟩ : U) = j := rfl
        have hv2' : (y j).val = (y' ⟨j.1, hjUA⟩).val + 1 := by
          simpa only [hj_eq] using hv2
        exact Fin.le_def.mpr (by have := Fin.le_def.mp hle; omega)
    · have hUA4 : ¬ ((U \ A) ∩ win s).card = 5 := by omega
      simp only [hB1, hUA4, le_refl, false_implies, true_and, iff_true]
      unfold UniqueMinOn
      obtain ⟨x₀, hx₀⟩ := 𝓘.mp                  hB1
      have hx₀_mem : x₀ ∈ A ∩ win s := by rw [hx₀]; exact 𝓋                         x₀
      have hx₀U : x₀ ∈ U := hAsub (𝒦.mp                hx₀_mem).1
      have hx₀w : x₀ ∈ win s := (𝒦.mp                hx₀_mem).2
      have hset : (𝒢.filter           fun i : U => i.1 ∈ win s ∧ ∀ j : U, j.1 ∈ win s → y i ≤ y j) =
          {⟨x₀, hx₀U⟩} := by
        ext i
        simp only [𝒜                , 𝒞              , true_and, 𝒩                   ]
        constructor
        · rintro ⟨hiw, hmin⟩
          have hle := hmin ⟨x₀, hx₀U⟩ hx₀w
          have hx0z : y ⟨x₀, hx₀U⟩ = 0 := (hy_zero_iff ⟨x₀, hx₀U⟩).mpr (𝒦.mp                hx₀_mem).1
          have hiz : y i = 0 := Fin.ext (by have := Fin.le_def.mp hle; rw [hx0z] at this; exact Nat.eq_zero_of_le_zero this)
          have hiB : i.1 ∈ A ∩ win s := 𝒦.mpr                ⟨(hy_zero_iff i).mp hiz, hiw⟩
          rw [hx₀, 𝒩                   ] at hiB
          exact Subtype.ext hiB
        · rintro rfl
          refine ⟨hx₀w, fun j _ => ?_⟩
          have hx0z : y ⟨x₀, hx₀U⟩ = 0 := (hy_zero_iff ⟨x₀, hx₀U⟩).mpr (𝒦.mp                hx₀_mem).1
          rw [hx0z]; exact Fin.zero_le _
      rw [hset, 𝔉                    ]
    · have hUA4 : ¬ ((U \ A) ∩ win s).card = 5 := by omega
      simp only [show ¬ (A ∩ win s).card ≤ 1 by omega, hUA4, false_and, iff_false]
      unfold UniqueMinOn
      have hsub : (𝒢.filter           fun i : U => i.1 ∈ A ∩ win s) ⊆
          (𝒢.filter           fun i : U => i.1 ∈ win s ∧ ∀ j : U, j.1 ∈ win s → y i ≤ y j) := by
        intro i hi
        have hiB := (𝒜.mp                 hi).2
        simp only [𝒜                , 𝒞              , true_and]
        refine ⟨(𝒦.mp                hiB).2, fun j _ => ?_⟩
        rw [(hy_zero_iff i).mpr (𝒦.mp                hiB).1]; exact Fin.zero_le _
      have hcard_B : (𝒢.filter           fun i : U => i.1 ∈ A ∩ win s).card = (A ∩ win s).card := by
        rw [card_sub_mem]
        congr 1; ext x; simp only [𝒦               ]
        exact ⟨fun ⟨_, hxA, hxw⟩ => ⟨hxA, hxw⟩, fun ⟨hxA, hxw⟩ => ⟨hAsub hxA, hxA, hxw⟩⟩
      have hge := 𝒸                   hsub
      rw [hcard_B] at hge
      omega
  · simp only [hc6, 𝒷               , false_implies, and_true, true_implies]
    have hrest_ne : ∀ i j : U, (𝒢.filter           fun r : U => r.1 ∈ win s ∧ r ≠ i ∧ r ≠ j).Nonempty := by
      intro i j
      have htot : (𝒢.filter           fun r : U => r.1 ∈ win s).card = 6 := by
        rw [card_sub_mem]; exact hc6
      have hsub : (𝒢.filter           fun r : U => r.1 ∈ win s) ⊆
          (𝒢.filter           fun r : U => r.1 ∈ win s ∧ r ≠ i ∧ r ≠ j) ∪ {i, j} := by
        intro r hr
        simp only [𝒻               , 𝒜                , 𝒞              , true_and, 𝒬                ,
          𝒩                   ] at hr ⊢
        by_cases h1 : r = i
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : r = j
          · exact Or.inr (Or.inr h2)
          · exact Or.inl ⟨hr, h1, h2⟩
      have hle := 𝒸                   hsub
      have hun := 𝔈                    (𝒢.filter           fun r : U => r.1 ∈ win s ∧ r ≠ i ∧ r ≠ j) {i, j}
      have h2 : ({i, j} : Finset U).card ≤ 2 := 𝓗                 
      exact 𝒰.mp               (by omega)
    have hBcases : (A ∩ win s).card = 0 ∨ (A ∩ win s).card = 1 ∨ (A ∩ win s).card = 2 ∨ 3 ≤ (A ∩ win s).card := by omega
    rcases hBcases with hB0 | hB1 | hB2 | hB3
    · have hUA6 : ((U \ A) ∩ win s).card = 6 := by omega
      simp only [hB0, hUA6, 𝓉          , 𝒷               , false_implies, true_implies, true_and, and_true]
      have hnoA : ∀ i : U, i.1 ∈ win s → i.1 ∉ A := by
        intro i hiw hiA
        have : 0 < (A ∩ win s).card := 𝒰.mpr               ⟨i.1, 𝒦.mpr                ⟨hiA, hiw⟩⟩
        omega
      have hrest_ne' : ∀ i j : ↥(U \ A), (𝒢.filter           fun r : ↥(U \ A) => r.1 ∈ win s ∧ r ≠ i ∧ r ≠ j).Nonempty := by
        intro i j
        obtain ⟨r, hr⟩ := hrest_ne ⟨i.1, (𝒥.mp                i.2).1⟩ ⟨j.1, (𝒥.mp                j.2).1⟩
        obtain ⟨_, hrw, hri, hrj⟩ := 𝒜.mp                 hr
        refine ⟨⟨r.1, 𝒥.mpr                ⟨r.2, hnoA r hrw⟩⟩, ?_⟩
        simp only [𝒜                , 𝒞              , true_and, hrw]
        exact ⟨fun h => hri (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h)),
               fun h => hrj (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h))⟩
      unfold NoBadPairOn
      apply not_congr
      constructor
      · rintro ⟨i, j, hij, hiw, hjw, heq⟩
        rw [inf_eq_coe_iff _ (hrest_ne i j)] at heq
        obtain ⟨hle, r₀, hr₀, hr₀eq⟩ := heq
        obtain ⟨_, hr₀w, hr₀i, hr₀j⟩ := 𝒜.mp                 hr₀
        let i' : ↥(U \ A) := ⟨i.1, 𝒥.mpr                ⟨i.2, hnoA i hiw⟩⟩
        let j' : ↥(U \ A) := ⟨j.1, 𝒥.mpr                ⟨j.2, hnoA j hjw⟩⟩
        let r₀' : ↥(U \ A) := ⟨r₀.1, 𝒥.mpr                ⟨r₀.2, hnoA r₀ hr₀w⟩⟩
        refine ⟨i', j', fun h => hij (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h)), hiw, hjw, ?_⟩
        rw [inf_eq_coe_iff _ (hrest_ne' i' j')]
        have hvi : (y i).val = (y' i').val + 1 := by simpa [i'] using hy_val_pred i'
        have hvj : (y j).val = (y' j').val + 1 := by simpa [j'] using hy_val_pred j'
        have hvr0 : (y r₀).val = (y' r₀').val + 1 := by simpa [r₀'] using hy_val_pred r₀'
        refine ⟨?_, r₀', ?_, by omega⟩
        · intro r hr
          obtain ⟨_, hrw, hri, hrj⟩ := 𝒜.mp                 hr
          have hvr := hy_val_pred r
          have hle_r := hle ⟨r.1, (𝒥.mp                r.2).1⟩
            (by simp only [𝒜                , 𝒞              , true_and]
                exact ⟨hrw, fun h => hri (Subtype.ext (congrArg (fun t : U => t.1) h)),
                       fun h => hrj (Subtype.ext (congrArg (fun t : U => t.1) h))⟩)
          omega
        · simp only [𝒜                , 𝒞              , true_and]
          exact ⟨hr₀w, fun h => hr₀i (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h)),
                 fun h => hr₀j (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h))⟩
      · rintro ⟨i', j', hij, hiw, hjw, heq⟩
        rw [inf_eq_coe_iff _ (hrest_ne' i' j')] at heq
        obtain ⟨hle, r₀', hr₀', hr₀eq⟩ := heq
        obtain ⟨_, hr₀w, hr₀i, hr₀j⟩ := 𝒜.mp                 hr₀'
        let i : U := ⟨i'.1, (𝒥.mp                i'.2).1⟩
        let j : U := ⟨j'.1, (𝒥.mp                j'.2).1⟩
        let r₀ : U := ⟨r₀'.1, (𝒥.mp                r₀'.2).1⟩
        refine ⟨i, j, fun h => hij (Subtype.ext (congrArg (fun t : U => t.1) h)), hiw, hjw, ?_⟩
        rw [inf_eq_coe_iff _ (hrest_ne i j)]
        have hvi : (y i).val = (y' i').val + 1 := hy_val_pred i'
        have hvj : (y j).val = (y' j').val + 1 := hy_val_pred j'
        have hvr0 : (y r₀).val = (y' r₀').val + 1 := hy_val_pred r₀'
        refine ⟨?_, r₀, ?_, by omega⟩
        · intro r hr
          obtain ⟨_, hrw, hri, hrj⟩ := 𝒜.mp                 hr
          let r' : ↥(U \ A) := ⟨r.1, 𝒥.mpr                ⟨r.2, hnoA r hrw⟩⟩
          have hvr : (y r).val = (y' r').val + 1 := by simpa [r'] using hy_val_pred r'
          have hle_r := hle r'
            (by simp only [𝒜                , 𝒞              , true_and]
                exact ⟨hrw, fun h => hri (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h)),
                       fun h => hrj (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h))⟩)
          omega
        · simp only [𝒜                , 𝒞              , true_and]
          exact ⟨hr₀w, fun h => hr₀i (Subtype.ext (congrArg (fun t : U => t.1) h)),
                 fun h => hr₀j (Subtype.ext (congrArg (fun t : U => t.1) h))⟩
    · have hUA5 : ((U \ A) ∩ win s).card = 5 := by omega
      simp only [hB1, hUA5, show 1 ≤ 2 by decide, 𝒷               , false_implies, true_implies, true_and]
      obtain ⟨x₀, hx₀⟩ := 𝓘.mp                  hB1
      have hx₀_mem : x₀ ∈ A ∩ win s := by rw [hx₀]; exact 𝓋                         x₀
      have hx₀U : x₀ ∈ U := hAsub (𝒦.mp                hx₀_mem).1
      have hx₀w : x₀ ∈ win s := (𝒦.mp                hx₀_mem).2
      have hx₀z : y ⟨x₀, hx₀U⟩ = 0 := (hy_zero_iff ⟨x₀, hx₀U⟩).mpr (𝒦.mp                hx₀_mem).1
      have hnotA_of_ne : ∀ r : U, r.1 ∈ win s → r.1 ≠ x₀ → r.1 ∉ A := by
        intro r hrw hne hrA
        have : r.1 ∈ A ∩ win s := 𝒦.mpr                ⟨hrA, hrw⟩
        rw [hx₀, 𝒩                   ] at this; exact hne this
      have hminSet_ne : (𝒢.filter           fun i : ↥(U \ A) =>
          i.1 ∈ win s ∧ ∀ j : ↥(U \ A), j.1 ∈ win s → y' i ≤ y' j).Nonempty := by
        have hS'ne : (𝒢.filter           fun i : ↥(U \ A) => i.1 ∈ win s).Nonempty := by
          apply 𝒰.mp              
          rw [card_sub_mem, hUA5]; omega
        obtain ⟨i₀, hi₀, hmin⟩ := (𝒢.filter           fun i : ↥(U \ A) => i.1 ∈ win s).exists_min_image y' hS'ne
        refine ⟨i₀, ?_⟩
        simp only [𝒜                , 𝒞              , true_and] at hi₀ ⊢
        exact ⟨hi₀, fun j hjw => hmin j (by simp [hjw])⟩
      unfold NoBadPairOn UniqueMinOn
      constructor
      · intro hnobad
        by_contra hne1
        have hge2 : 2 ≤ (𝒢.filter           fun i : ↥(U \ A) =>
            i.1 ∈ win s ∧ ∀ j : ↥(U \ A), j.1 ∈ win s → y' i ≤ y' j).card := by
          have := 𝒰.mpr               hminSet_ne; omega
        obtain ⟨j', hj', r', hr', hjr⟩ := 𝓁.mp                  (Nat.lt_of_lt_of_le (by decide : 1 < 2) hge2)
        obtain ⟨_, hjw, hjmin⟩ := 𝒜.mp                 hj'
        obtain ⟨_, hrw, hrmin⟩ := 𝒜.mp                 hr'
        apply hnobad
        let i₀ : U := ⟨x₀, hx₀U⟩
        let j : U := ⟨j'.1, (𝒥.mp                j'.2).1⟩
        let r : U := ⟨r'.1, (𝒥.mp                r'.2).1⟩
        have hij : i₀ ≠ j := fun h => (𝒥.mp                j'.2).2 (by rw [← congrArg Subtype.val h]; exact (𝒦.mp                hx₀_mem).1)
        refine ⟨i₀, j, hij, hx₀w, hjw, ?_⟩
        rw [inf_eq_coe_iff _ (hrest_ne i₀ j)]
        have hvj : (y j).val = (y' j').val + 1 := hy_val_pred j'
        have hvr : (y r).val = (y' r').val + 1 := hy_val_pred r'
        have hjeqr : (y' j').val = (y' r').val := by
          have h1 := Fin.le_def.mp (hjmin r' hrw)
          have h2 := Fin.le_def.mp (hrmin j' hjw)
          omega
        have hmax : max (y i₀).val (y j).val = (y j).val := by rw [hx₀z]; simp
        rw [hmax]
        refine ⟨?_, r, ?_, by omega⟩
        · intro t ht
          obtain ⟨_, htw, hti0, htj⟩ := 𝒜.mp                 ht
          have htne : t.1 ≠ x₀ := fun h => hti0 (Subtype.ext h)
          let t' : ↥(U \ A) := ⟨t.1, 𝒥.mpr                ⟨t.2, hnotA_of_ne t htw htne⟩⟩
          have hvt : (y t).val = (y' t').val + 1 := by simpa [t'] using hy_val_pred t'
          have hle := Fin.le_def.mp (hjmin t' htw)
          omega
        · simp only [𝒜                , 𝒞              , true_and]
          exact ⟨hrw,
                 fun h => (𝒥.mp                r'.2).2 (by rw [congrArg (fun t : U => t.1) h]; exact (𝒦.mp                hx₀_mem).1),
                 fun h => hjr (Subtype.ext (congrArg (fun t : U => t.1) h).symm)⟩
      · intro hcard1 ⟨i, j, hij, hiw, hjw, heq⟩
        rw [inf_eq_coe_iff _ (hrest_ne i j)] at heq
        obtain ⟨hle, r₀, hr₀, hr₀eq⟩ := heq
        obtain ⟨_, hr₀w, hr₀i, hr₀j⟩ := 𝒜.mp                 hr₀
        have hi0_in : i.1 = x₀ ∨ j.1 = x₀ := by
          by_contra hnot
          push Not at hnot
          have hx0_in : ⟨x₀, hx₀U⟩ ∈ 𝒢.filter           (fun r : U => r.1 ∈ win s ∧ r ≠ i ∧ r ≠ j) := by
            simp only [𝒜                , 𝒞              , true_and, hx₀w]
            exact ⟨fun h => hnot.1 (congrArg Subtype.val h).symm,
                   fun h => hnot.2 (congrArg Subtype.val h).symm⟩
          have hle0 := hle ⟨x₀, hx₀U⟩ hx0_in
          rw [hx₀z, Fin.val_zero] at hle0
          have hi_nz : (y i).val ≠ 0 := fun h => hnotA_of_ne i hiw hnot.1 ((hy_zero_iff i).mp (Fin.ext h))
          omega
        have hpair : ∃ u : U, u.1 ∈ win s ∧ u.1 ≠ x₀ ∧
            (∀ t : U, t.1 ∈ win s → t.1 ≠ x₀ → (y u).val ≤ (y t).val) ∧
            ∃ v : U, v.1 ∈ win s ∧ v.1 ≠ x₀ ∧ v ≠ u ∧ (y v).val = (y u).val := by
          rcases hi0_in with hix | hjx
          · have hne : j.1 ≠ x₀ := fun h => hij (Subtype.ext (hix.trans h.symm))
            have hiz : (y i).val = 0 := by
              have : i = ⟨x₀, hx₀U⟩ := Subtype.ext hix; rw [this, hx₀z]; rfl
            have hmax : max (y i).val (y j).val = (y j).val := by rw [hiz]; simp
            rw [hmax] at hle hr₀eq
            refine ⟨j, hjw, hne, ?_, r₀, hr₀w, fun h => hr₀i (Subtype.ext (h.trans hix.symm)), hr₀j, hr₀eq⟩
            intro t htw htne
            by_cases htj : t = j
            · rw [htj]
            · exact hle t (by simp only [𝒜                , 𝒞              , true_and, htw]
                              exact ⟨fun h => htne ((congrArg Subtype.val h).trans hix), htj⟩)
          · have hne : i.1 ≠ x₀ := fun h => hij (Subtype.ext (h.trans hjx.symm))
            have hjz : (y j).val = 0 := by
              have : j = ⟨x₀, hx₀U⟩ := Subtype.ext hjx; rw [this, hx₀z]; rfl
            have hmax : max (y i).val (y j).val = (y i).val := by rw [hjz]; simp
            rw [hmax] at hle hr₀eq
            refine ⟨i, hiw, hne, ?_, r₀, hr₀w, fun h => hr₀j (Subtype.ext (h.trans hjx.symm)), hr₀i, hr₀eq⟩
            intro t htw htne
            by_cases hti : t = i
            · rw [hti]
            · exact hle t (by simp only [𝒜                , 𝒞              , true_and, htw]
                              exact ⟨hti, fun h => htne ((congrArg Subtype.val h).trans hjx)⟩)
        obtain ⟨u, huw, hune, humin, v, hvw, hvne, hvu, hveq⟩ := hpair
        let u' : ↥(U \ A) := ⟨u.1, 𝒥.mpr                ⟨u.2, hnotA_of_ne u huw hune⟩⟩
        let v' : ↥(U \ A) := ⟨v.1, 𝒥.mpr                ⟨v.2, hnotA_of_ne v hvw hvne⟩⟩
        have hu'_mem : u' ∈ 𝒢.filter           (fun t : ↥(U \ A) => t.1 ∈ win s ∧ ∀ z : ↥(U \ A), z.1 ∈ win s → y' t ≤ y' z) := by
          simp only [𝒜                , 𝒞              , true_and]
          refine ⟨huw, fun z hzw => ?_⟩
          have hzne : z.1 ≠ x₀ := fun h => (𝒥.mp                z.2).2 (h ▸ (𝒦.mp                hx₀_mem).1)
          have hle_z := humin ⟨z.1, (𝒥.mp                z.2).1⟩ hzw hzne
          have hvu' : (y u).val = (y' u').val + 1 := by simpa [u'] using hy_val_pred u'
          have hvz := hy_val_pred z
          exact Fin.le_def.mpr (by omega)
        have hv'_mem : v' ∈ 𝒢.filter           (fun t : ↥(U \ A) => t.1 ∈ win s ∧ ∀ z : ↥(U \ A), z.1 ∈ win s → y' t ≤ y' z) := by
          simp only [𝒜                , 𝒞              , true_and]
          refine ⟨hvw, fun z hzw => ?_⟩
          have hzne : z.1 ≠ x₀ := fun h => (𝒥.mp                z.2).2 (h ▸ (𝒦.mp                hx₀_mem).1)
          have hle_z := humin ⟨z.1, (𝒥.mp                z.2).1⟩ hzw hzne
          have hvv' : (y v).val = (y' v').val + 1 := by simpa [v'] using hy_val_pred v'
          have hvz := hy_val_pred z
          exact Fin.le_def.mpr (by omega)
        have huv' : v' ≠ u' := fun h => hvu (Subtype.ext (congrArg (fun t : ↥(U \ A) => t.1) h))
        have hgt1 : 1 < (𝒢.filter           fun t : ↥(U \ A) => t.1 ∈ win s ∧ ∀ z : ↥(U \ A), z.1 ∈ win s → y' t ≤ y' z).card :=
          𝓁.mpr                  ⟨v', hv'_mem, u', hu'_mem, huv'⟩
        omega
    · have hUAn6 : ¬ ((U \ A) ∩ win s).card = 6 := by omega
      have hUAn5 : ¬ ((U \ A) ∩ win s).card = 5 := by omega
      simp only [hB2, hUAn6, hUAn5, le_refl, false_implies, true_and, iff_true]
      rintro ⟨i, j, hij, hiw, hjw, heq⟩
      rw [inf_eq_coe_iff _ (hrest_ne i j)] at heq
      obtain ⟨hle, r₀, hr₀, hr₀eq⟩ := heq
      obtain ⟨_, hr₀w, hr₀i, hr₀j⟩ := 𝒜.mp                 hr₀
      by_cases hboth : i.1 ∈ A ∧ j.1 ∈ A
      · have hBi : i.1 ∈ A ∩ win s := 𝒦.mpr                ⟨hboth.1, hiw⟩
        have hBj : j.1 ∈ A ∩ win s := 𝒦.mpr                ⟨hboth.2, hjw⟩
        have hpair_eq : ({i.1, j.1} : Finset (Fin 9)) = A ∩ win s := by
          apply 𝔁                             
          · intro x hx; simp only [𝒬                , 𝒩                   ] at hx
            rcases hx with rfl | rfl <;> assumption
          · rw [hB2, 𝔎                (fun h => hij (Subtype.ext h))]
        have hiz : (y i).val = 0 := by rw [(hy_zero_iff i).mpr hboth.1]; rfl
        have hjz : (y j).val = 0 := by rw [(hy_zero_iff j).mpr hboth.2]; rfl
        have hr₀z : y r₀ = 0 := Fin.ext (by rw [hiz, hjz] at hr₀eq; simpa using hr₀eq)
        have hr₀B : r₀.1 ∈ A ∩ win s := 𝒦.mpr                ⟨(hy_zero_iff r₀).mp hr₀z, hr₀w⟩
        rw [← hpair_eq, 𝒬                , 𝒩                   ] at hr₀B
        rcases hr₀B with h | h
        · exact hr₀i (Subtype.ext h)
        · exact hr₀j (Subtype.ext h)
      · have hex : ∃ z ∈ A ∩ win s, z ≠ i.1 ∧ z ≠ j.1 := by
          by_contra hno
          push Not at hno
          have hsub : A ∩ win s ⊆ (if i.1 ∈ A then {i.1} else ∅) ∪ (if j.1 ∈ A then {j.1} else ∅) := by
            intro z hz
            simp only [𝒻               ]
            by_cases hzi : z = i.1
            · subst hzi; left; simp [(𝒦.mp                hz).1]
            · have hzj : z = j.1 := hno z hz hzi
              subst hzj; right; simp [(𝒦.mp                hz).1]
          have hcard := 𝒸                   hsub
          have hle1 : ((if i.1 ∈ A then ({i.1} : Finset (Fin 9)) else ∅) ∪
              (if j.1 ∈ A then {j.1} else ∅)).card ≤ 1 := by
            by_cases hiA : i.1 ∈ A <;> by_cases hjA : j.1 ∈ A
            · exact (hboth ⟨hiA, hjA⟩).elim
            · simp [hiA, hjA]
            · simp [hiA, hjA]
            · simp [hiA, hjA]
          omega
        obtain ⟨z, hzB, hzi, hzj⟩ := hex
        have hzU : z ∈ U := hAsub (𝒦.mp                hzB).1
        have hzw : z ∈ win s := (𝒦.mp                hzB).2
        have hz_in : ⟨z, hzU⟩ ∈ 𝒢.filter           (fun r : U => r.1 ∈ win s ∧ r ≠ i ∧ r ≠ j) := by
          simp only [𝒜                , 𝒞              , true_and, hzw]
          exact ⟨fun h => hzi (congrArg Subtype.val h), fun h => hzj (congrArg Subtype.val h)⟩
        have hle0 := hle ⟨z, hzU⟩ hz_in
        have hzz : (y ⟨z, hzU⟩).val = 0 := by rw [(hy_zero_iff ⟨z, hzU⟩).mpr (𝒦.mp                hzB).1]; rfl
        rw [hzz] at hle0
        have hi0 : y i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have hj0 : y j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        exact hboth ⟨(hy_zero_iff i).mp hi0, (hy_zero_iff j).mp hj0⟩
    · simp only [show ¬ (A ∩ win s).card ≤ 2 by omega, false_and, iff_false]
      intro hnobad
      obtain ⟨x₁, hx₁⟩ := 𝒰.mp               (by omega : 0 < (A ∩ win s).card)
      have hcard1 : 2 ≤ ((A ∩ win s).erase x₁).card := by rw [𝔑                        hx₁]; omega
      obtain ⟨x₂, hx₂, x₃, hx₃, hx23⟩ := 𝓁.mp                  (by omega : 1 < ((A ∩ win s).erase x₁).card)
      obtain ⟨hx21, hx2B⟩ := 𝓛.mp                hx₂
      obtain ⟨hx31, hx3B⟩ := 𝓛.mp                hx₃
      let i : U := ⟨x₁, hAsub (𝒦.mp                hx₁).1⟩
      let j : U := ⟨x₂, hAsub (𝒦.mp                hx2B).1⟩
      let r : U := ⟨x₃, hAsub (𝒦.mp                hx3B).1⟩
      apply hnobad
      refine ⟨i, j, fun h => hx21 (congrArg Subtype.val h).symm,
        (𝒦.mp                hx₁).2, (𝒦.mp                hx2B).2, ?_⟩
      rw [inf_eq_coe_iff _ (hrest_ne i j)]
      have hi0 : (y i).val = 0 := by rw [(hy_zero_iff i).mpr (𝒦.mp                hx₁).1]; rfl
      have hj0 : (y j).val = 0 := by rw [(hy_zero_iff j).mpr (𝒦.mp                hx2B).1]; rfl
      have hr0 : (y r).val = 0 := by rw [(hy_zero_iff r).mpr (𝒦.mp                hx3B).1]; rfl
      rw [hi0, hj0, max_self]
      refine ⟨fun _ _ => 𝓉           _, r, ?_, hr0⟩
      simp only [𝒜                , 𝒞              , true_and]
      exact ⟨(𝒦.mp                hx3B).2, fun h => hx31 (congrArg Subtype.val h), fun h => hx23 (congrArg Subtype.val h).symm⟩

private lemma goodPeel_iff_goodOn (U : Finset (Fin 9)) (k : ℕ) (y : U → Fin k) :
    GoodPeel U k y ↔ GoodOn U k y := by
  induction k generalizing U with
  | zero =>
    unfold GoodPeel GoodOn
    constructor
    · rintro rfl
      refine ⟨fun j => j.elim0, fun s => ⟨by simp, by simp⟩⟩
    · rintro ⟨_, _⟩
      by_contra hne
      obtain ⟨x, hx⟩ := 𝓈.mpr                            hne
      exact (y ⟨x, hx⟩).elim0
  | succ k ih =>
    let A : Finset (Fin 9) := U.filter fun i => ∃ h : i ∈ U, y ⟨i, h⟩ = 0
    let U' : Finset (Fin 9) := U \ A
    let y' : U' → Fin k := fun i =>
      (y ⟨i.1, (𝒥.mp                i.2).1⟩).pred (by
        intro hz
        exact (𝒥.mp                i.2).2 (𝒜.mpr                 ⟨(𝒥.mp                i.2).1, (𝒥.mp                i.2).1, hz⟩))
    have hsurj_iff : 𝒪                   y ↔ A.Nonempty ∧ 𝒪                   y' := by
      constructor
      · intro hs
        refine ⟨?_, ?_⟩
        · obtain ⟨i, hi⟩ := hs 0
          exact ⟨i.1, 𝒜.mpr                 ⟨i.2, i.2, hi⟩⟩
        · intro j
          obtain ⟨i, hi⟩ := hs j.succ
          have hiA : i.1 ∉ A := by
            intro hmem
            obtain ⟨_, _, hz⟩ := 𝒜.mp                 hmem
            exact Fin.succ_ne_zero j (hi.symm.trans hz)
          refine ⟨⟨i.1, 𝒥.mpr                ⟨i.2, hiA⟩⟩, ?_⟩
          apply Fin.succ_injective
          simp only [y', Fin.succ_pred]
          exact hi
      · rintro ⟨hAne, hs'⟩ j
        by_cases hj : j = 0
        · subst hj
          obtain ⟨x, hxA⟩ := hAne
          obtain ⟨hxU, _, hxz⟩ := 𝒜.mp                 hxA
          exact ⟨⟨x, hxU⟩, hxz⟩
        · obtain ⟨i, hi⟩ := hs' (j.pred hj)
          refine ⟨⟨i.1, (𝒥.mp                i.2).1⟩, ?_⟩
          have := congrArg Fin.succ hi
          simpa [y', Fin.succ_pred] using this
    change A.Nonempty ∧ ValidStepF U A ∧ GoodPeel (U \ A) k y' ↔ GoodOn U (k + 1) y
    rw [ih (U \ A) y']
    unfold GoodOn ValidStepF
    rw [hsurj_iff]
    constructor
    · rintro ⟨hAne, hstep, hs', hwin'⟩
      refine ⟨⟨hAne, hs'⟩, fun s => ?_⟩
      exact (peel_step_window y s).mpr ⟨(hstep s).1, (hstep s).2, (hwin' s).1, (hwin' s).2⟩
    · rintro ⟨⟨hAne, hs'⟩, hwin⟩
      refine ⟨hAne, fun s => ?_, hs', fun s => ?_⟩
      · have h := (peel_step_window y s).mp (hwin s)
        exact ⟨h.1, h.2.1⟩
      · have h := (peel_step_window y s).mp (hwin s)
        exact ⟨h.2.2.1, h.2.2.2⟩

private noncomputable def validCount (U : Finset (Fin 9)) (k : ℕ) : ℕ := by
  classical
  exact (𝒢.filter           fun y : U → Fin k => GoodPeel U k y).card

private lemma validCount_univ (k : ℕ) : validCount 𝒢           k = surjGoodCount k := by
  classical
  unfold validCount surjGoodCount
  refine 𝒱               (fun y _ i => y ⟨i, 𝒞               i⟩) ?_ ?_ ?_
  · intro y hy
    have hgon := (goodPeel_iff_goodOn 𝒢           k y).mp (𝒜.mp                 hy).2
    simp only [𝒜                , 𝒞              , true_and]
    refine ⟨fun j => by obtain ⟨i, hi⟩ := hgon.1 j; exact ⟨i.1, hi⟩, fun s hbad => ?_⟩
    have hc6 : (𝒢           ∩ win s).card = 6 := by fin_cases s <;> decide
    apply (hgon.2 s).1 hc6
    obtain ⟨i, j, hij, heq⟩ := hbad
    let i' : (𝒢           : Finset (Fin 9)) := ⟨⟨s.val + i.val, by omega⟩, 𝒞               _⟩
    let j' : (𝒢           : Finset (Fin 9)) := ⟨⟨s.val + j.val, by omega⟩, 𝒞               _⟩
    have hij' : i' ≠ j' := fun h => hij (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [i', j'] at this; omega))
    have hiw : i'.1 ∈ win s := by simp [win, i']
    have hjw : j'.1 ∈ win s := by simp [win, j']
    refine ⟨i', j', hij', hiw, hjw, ?_⟩
    rw [inf_eq_coe_iff _ (compl_pair_nonempty i j)] at heq
    have hne' : (𝒢.filter           fun r : (𝒢           : Finset (Fin 9)) => r.1 ∈ win s ∧ r ≠ i' ∧ r ≠ j').Nonempty := by
      obtain ⟨r, hr⟩ := compl_pair_nonempty i j
      refine ⟨⟨⟨s.val + r.val, by omega⟩, 𝒞               _⟩, ?_⟩
      simp only [𝒜                , 𝒞              , true_and, win]
      simp only [𝒴               , 𝒬                , 𝒩                   , not_or] at hr
      exact ⟨by omega, fun h => hr.1 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [i'] at this; omega)),
                       fun h => hr.2 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [j'] at this; omega))⟩
    rw [inf_eq_coe_iff _ hne']
    obtain ⟨hle, r₀, hr₀, hr₀eq⟩ := heq
    refine ⟨?_, ⟨⟨s.val + r₀.val, by omega⟩, 𝒞               _⟩, ?_, hr₀eq⟩
    · intro r hr
      obtain ⟨_, hrw, hri, hrj⟩ := 𝒜.mp                 hr
      simp only [win, 𝒜                , 𝒞              , true_and] at hrw
      let t : Fin 6 := ⟨r.1.val - s.val, by omega⟩
      have ht_in : t ∈ ({i, j}ᶜ : Finset (Fin 6)) := by
        simp only [𝒴               , 𝒬                , 𝒩                   , not_or]
        exact ⟨fun h => hri (Subtype.ext (Fin.ext (by have := congrArg Fin.val h; dsimp [t] at this; dsimp [i']; omega))),
               fun h => hrj (Subtype.ext (Fin.ext (by have := congrArg Fin.val h; dsimp [t] at this; dsimp [j']; omega)))⟩
      have := hle t ht_in
      have hrt : (⟨⟨s.val + t.val, by omega⟩, 𝒞               _⟩ : (𝒢           : Finset (Fin 9))) = r :=
        Subtype.ext (Fin.ext (by dsimp only [t]; omega))
      simpa only [hrt] using this
    · simp only [𝒜                , 𝒞              , true_and, win]
      simp only [𝒴               , 𝒬                , 𝒩                   , not_or] at hr₀
      exact ⟨by omega,
        fun h => hr₀.1 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [i'] at this; omega)),
        fun h => hr₀.2 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [j'] at this; omega))⟩
  · intro y₁ _ y₂ _ h
    funext ⟨i, _⟩; exact congrFun h i
  · intro f hf
    obtain ⟨_, hsurj, hgood⟩ := 𝒜.mp                 hf
    refine ⟨fun i => f i.1, ?_, rfl⟩
    simp only [𝒜                , 𝒞              , true_and]
    rw [goodPeel_iff_goodOn]
    refine ⟨fun j => by obtain ⟨i, hi⟩ := hsurj j; exact ⟨⟨i, 𝒞               i⟩, hi⟩,
      fun s => ⟨?_, fun h5 => by
        exfalso
        have hc6 : (𝒢           ∩ win s).card = 6 := by fin_cases s <;> decide
        omega⟩⟩
    intro _ ⟨i', j', hij', hiw, hjw, heq⟩
    apply hgood s
    simp only [win, 𝒜                , 𝒞              , true_and] at hiw hjw
    let i : Fin 6 := ⟨i'.1.val - s.val, by omega⟩
    let j : Fin 6 := ⟨j'.1.val - s.val, by omega⟩
    have hij : i ≠ j := fun h => hij' (Subtype.ext (Fin.ext (by have := congrArg Fin.val h; dsimp only [i, j] at this; omega)))
    refine ⟨i, j, hij, ?_⟩
    have hne' : (𝒢.filter           fun r : (𝒢           : Finset (Fin 9)) => r.1 ∈ win s ∧ r ≠ i' ∧ r ≠ j').Nonempty := by
      obtain ⟨r, hr⟩ := compl_pair_nonempty i j
      refine ⟨⟨⟨s.val + r.val, by omega⟩, 𝒞               _⟩, ?_⟩
      simp only [𝒜                , 𝒞              , true_and, win]
      simp only [𝒴               , 𝒬                , 𝒩                   , not_or] at hr
      exact ⟨by omega,
        fun h => hr.1 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [i] at this ⊢; omega)),
        fun h => hr.2 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [j] at this ⊢; omega))⟩
    rw [inf_eq_coe_iff _ hne'] at heq
    rw [inf_eq_coe_iff _ (compl_pair_nonempty i j)]
    obtain ⟨hle, r₀', hr₀', hr₀eq⟩ := heq
    obtain ⟨_, hr₀w, hr₀i, hr₀j⟩ := 𝒜.mp                 hr₀'
    simp only [win, 𝒜                , 𝒞              , true_and] at hr₀w
    have hi_eq : (⟨s.val + i.val, by omega⟩ : Fin 9) = i'.1 := Fin.ext (by dsimp only [i]; omega)
    have hj_eq : (⟨s.val + j.val, by omega⟩ : Fin 9) = j'.1 := Fin.ext (by dsimp only [j]; omega)
    refine ⟨?_, ⟨r₀'.1.val - s.val, by omega⟩, ?_, ?_⟩
    · intro r hr
      simp only [𝒴               , 𝒬                , 𝒩                   , not_or] at hr
      let r' : (𝒢           : Finset (Fin 9)) := ⟨⟨s.val + r.val, by omega⟩, 𝒞               _⟩
      have hr'_in : r' ∈ 𝒢.filter           (fun t : (𝒢           : Finset (Fin 9)) => t.1 ∈ win s ∧ t ≠ i' ∧ t ≠ j') := by
        simp only [𝒜                , 𝒞              , true_and, win, r']
        exact ⟨by omega,
          fun h => hr.1 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [i] at this ⊢; omega)),
          fun h => hr.2 (Fin.ext (by have := congrArg (fun t : (𝒢           : Finset (Fin 9)) => t.1.val) h; dsimp only [j] at this ⊢; omega))⟩
      have h1 := hle r' hr'_in
      dsimp only
      rw [hi_eq, hj_eq]; exact h1
    · simp only [𝒴               , 𝒬                , 𝒩                   , not_or]
      exact ⟨fun h => hr₀i (Subtype.ext (Fin.ext (by have := congrArg Fin.val h; dsimp only [i] at this; omega))),
             fun h => hr₀j (Subtype.ext (Fin.ext (by have := congrArg Fin.val h; dsimp only [j] at this; omega)))⟩
    · have hr0_eq : (⟨s.val + (r₀'.1.val - s.val), by omega⟩ : Fin 9) = r₀'.1 := Fin.ext (by dsimp only; omega)
      dsimp only
      rw [hi_eq, hj_eq, hr0_eq]; exact hr₀eq

private def snocF {m n : ℕ} (g : Fin m → Fin n) (v : Fin n) (i : Fin (m + 1)) : Fin n :=
  if h : i.val < m then g ⟨i.val, h⟩ else v

private lemma snocF_castSucc {m n : ℕ} (g : Fin m → Fin n) (v : Fin n) (i : Fin m) :
    snocF g v i.castSucc = g i := by
  simp only [snocF, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]

private lemma snocF_last {m n : ℕ} (g : Fin m → Fin n) (v : Fin n) :
    snocF g v (Fin.last m) = v := by
  simp only [snocF, Fin.val_last, lt_irrefl, ↓reduceDIte]

private lemma card_surj_fin (m k : ℕ) :
    (𝒢.filter           (𝒪                   : (Fin m → Fin k) → Prop)).card = surj m k := by
  classical
  induction m generalizing k with
  | zero =>
    cases k with
    | zero =>
      simp only [surj]
      have : (𝒢.filter           (𝒪                   : (Fin 0 → Fin 0) → Prop)) = 𝒢           := by
        ext f; simp only [𝒜                , 𝒞              , true_and, iff_true]
        intro j; exact j.elim0
      rw [this, 𝓜               , 𝓫              ]; simp
    | succ k =>
      simp only [surj]
      rw [𝒹                  , 𝒳                         ]
      intro f _ hs
      obtain ⟨i, _⟩ := hs 0; exact i.elim0
  | succ m ih =>
    cases k with
    | zero =>
      simp only [surj]
      rw [𝒹                  , 𝒳                         ]
      intro f _ _; exact (f 0).elim0
    | succ k =>
      simp only [surj]
      let S := 𝒢.filter           (𝒪                   : (Fin (m + 1) → Fin (k + 1)) → Prop)
      let S₁ := S.filter fun f => 𝒪                   (fun i : Fin m => f i.castSucc)
      let S₂ := S.filter fun f => ¬ 𝒪                   (fun i : Fin m => f i.castSucc)
      have hsplit : S.card = S₁.card + S₂.card :=
        (𝔐                                      (s := S)
          (p := fun f => 𝒪                   (fun i : Fin m => f i.castSucc))).symm
      have hS₁ : S₁.card = (k + 1) * surj m (k + 1) := by
        rw [← ih (k + 1)]
        have hbij : ((𝒢           : Finset (Fin (k + 1))) ×ˢ
            (𝒢.filter           (𝒪                   : (Fin m → Fin (k + 1)) → Prop))).card = S₁.card := by
          refine 𝒱               (fun p _ => snocF p.2 p.1) ?_ ?_ ?_
          · intro ⟨v, g⟩ hvg
            simp only [𝓂                 , 𝒞              , true_and, 𝒜                ] at hvg
            simp only [S₁, S, 𝒜                , 𝒞              , true_and]
            have hcast : (fun i : Fin m => snocF g v i.castSucc) = g := by
              funext i; exact snocF_castSucc g v i
            rw [hcast]
            exact ⟨fun y => by obtain ⟨i, hi⟩ := hvg y; exact ⟨i.castSucc, by rw [snocF_castSucc]; exact hi⟩, hvg⟩
          · intro ⟨v₁, g₁⟩ _ ⟨v₂, g₂⟩ _ h
            apply Prod.ext
            · have := congrFun h (Fin.last m); simpa [snocF_last] using this
            · funext i; have := congrFun h i.castSucc; simpa [snocF_castSucc] using this
          · intro f hf
            simp only [S₁, S, 𝒜                , 𝒞              , true_and] at hf
            refine ⟨(f (Fin.last m), fun i => f i.castSucc), by simp [hf.2], ?_⟩
            funext i; refine Fin.lastCases ?_ ?_ i
            · exact snocF_last _ _
            · intro j; exact snocF_castSucc _ _ j
        rw [← hbij, 𝓔                  , 𝓠              ]
      have hS₂ : S₂.card = (k + 1) * surj m k := by
        rw [← ih k]
        have hbij : ((𝒢           : Finset (Fin (k + 1))) ×ˢ
            (𝒢.filter           (𝒪                   : (Fin m → Fin k) → Prop))).card = S₂.card := by
          refine 𝒱               (fun p _ => snocF (fun i => p.1.succAbove (p.2 i)) p.1) ?_ ?_ ?_
          · intro ⟨v, g⟩ hvg
            simp only [𝓂                 , 𝒞              , true_and, 𝒜                ] at hvg
            simp only [S₂, S, 𝒜                , 𝒞              , true_and]
            constructor
            · intro y
              by_cases hyv : y = v
              · exact ⟨Fin.last m, by rw [snocF_last, hyv]⟩
              · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hyv
                obtain ⟨i, hi⟩ := hvg z
                exact ⟨i.castSucc, by rw [snocF_castSucc, hi, hz]⟩
            · intro hs
              obtain ⟨i, hi⟩ := hs v
              dsimp only at hi
              rw [snocF_castSucc] at hi
              exact Fin.succAbove_ne v (g i) hi
          · intro ⟨v₁, g₁⟩ _ ⟨v₂, g₂⟩ _ h
            have hv : v₁ = v₂ := by have := congrFun h (Fin.last m); simpa [snocF_last] using this
            subst hv
            apply Prod.ext
            · rfl
            · funext i
              have := congrFun h i.castSucc
              simp only [snocF_castSucc] at this
              exact Fin.succAbove_right_injective this
          · intro f hf
            simp only [S₂, S, 𝒜                , 𝒞              , true_and] at hf
            obtain ⟨hsurj, hnsurj⟩ := hf
            let v := f (Fin.last m)
            have hnev : ∀ i : Fin m, f i.castSucc ≠ v := by
              intro i hi
              apply hnsurj
              intro y
              obtain ⟨j, hj⟩ := hsurj y
              refine Fin.lastCases ?_ (fun t ht => ⟨t, ht⟩) j hj
              intro hlast
              exact ⟨i, hi.trans hlast⟩
            choose g hg using fun i : Fin m => Fin.exists_succAbove_eq (hnev i)
            refine ⟨(v, g), ?_, ?_⟩
            · simp only [𝓂                 , 𝒞              , true_and, 𝒜                ]
              intro z
              obtain ⟨j, hj⟩ := hsurj (v.succAbove z)
              refine Fin.lastCases ?_ (fun t ht => ⟨t, Fin.succAbove_right_injective ((hg t).trans ht)⟩) j hj
              intro hlast
              exact (Fin.succAbove_ne v z hlast.symm).elim
            · funext i; refine Fin.lastCases ?_ ?_ i
              · exact snocF_last _ _
              · intro j; rw [snocF_castSucc]; exact hg j
        rw [← hbij, 𝓔                  , 𝓠              ]
      rw [hsplit, hS₁, hS₂]; ring

private lemma validCount_inactive (U : Finset (Fin 9)) (k : ℕ)
    (h : ∀ s : Fin 4, (U ∩ win s).card ≤ 4) : validCount U k = surj U.card k := by
  classical
  unfold validCount
  have hiff : ∀ y : U → Fin k, GoodPeel U k y ↔ 𝒪                   y := by
    intro y
    rw [goodPeel_iff_goodOn]
    unfold GoodOn
    constructor
    · exact fun h => h.1
    · intro hs; exact ⟨hs, fun s => ⟨by have := h s; omega, by have := h s; omega⟩⟩
  simp_rw [hiff]
  let e : Fin U.card ≃ U := (𝓪                        (𝓭                U)).symm
  rw [← card_surj_fin U.card k]
  refine 𝒱               (fun y _ i => y (e i)) ?_ ?_ ?_
  · intro y hy
    simp only [𝒜                , 𝒞              , true_and] at hy ⊢
    intro j; obtain ⟨u, hu⟩ := hy j; exact ⟨e.symm u, by simpa using hu⟩
  · intro y₁ _ y₂ _ hEq
    funext u; have := congrFun hEq (e.symm u); simpa using this
  · intro g hg
    simp only [𝒜                , 𝒞              , true_and] at hg
    refine ⟨fun u => g (e.symm u), ?_, ?_⟩
    · simp only [𝒜                , 𝒞              , true_and]
      intro j; obtain ⟨i, hi⟩ := hg j; exact ⟨e i, by simpa using hi⟩
    · funext i; simp

private lemma validCount_rec (U : Finset (Fin 9)) (k : ℕ) :
    validCount U (k + 1) =
      ∑ A ∈ U.powerset.filter (fun A => A.Nonempty ∧ ValidStepF U A), validCount (U \ A) k := by
  classical
  unfold validCount
  let zeroSet (y : U → Fin (k + 1)) : Finset (Fin 9) := U.filter fun i => ∃ h : i ∈ U, y ⟨i, h⟩ = 0
  have hpart : (𝒢.filter           fun y : U → Fin (k + 1) => GoodPeel U (k + 1) y).card =
      ∑ A ∈ U.powerset.filter (fun A => A.Nonempty ∧ ValidStepF U A),
        (𝒢.filter           fun y : U → Fin (k + 1) => GoodPeel U (k + 1) y ∧ zeroSet y = A).card := by
    rw [← 𝓖                  ]
    · congr 1; ext y
      simp only [𝒜                , 𝒞              , true_and, 𝓃                 , 𝒯                  ]
      constructor
      · intro hgp
        exact ⟨zeroSet y, ⟨𝓑                    _ U, hgp.1, hgp.2.1⟩, hgp, rfl⟩
      · rintro ⟨_, _, hgp, _⟩; exact hgp
    · intro A₁ _ A₂ _ hne
      exact 𝒲.mpr                    fun y h1 h2 => by
        simp only [𝒜                , 𝒞              , true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  apply 𝒶                rfl
  intro A hA
  obtain ⟨hAsub, hAne, hAstep⟩ := 𝒜.mp                 hA
  rw [𝒯                  ] at hAsub
  refine 𝒱              
    (fun (y : U → Fin (k + 1)) (hy : y ∈ 𝒢.filter           fun y : U → Fin (k + 1) =>
        GoodPeel U (k + 1) y ∧ zeroSet y = A) (i : ↥(U \ A)) =>
      (y ⟨i.1, (𝒥.mp                i.2).1⟩).pred (by
        intro hz
        have hmem := (𝒜.mp                 hy).2.2
        have : i.1 ∈ zeroSet y := 𝒜.mpr                 ⟨(𝒥.mp                i.2).1, _, hz⟩
        rw [hmem] at this
        exact (𝒥.mp                i.2).2 this)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨_, hgp, hzA⟩ := 𝒜.mp                 hy
    simp only [𝒜                , 𝒞              , true_and]
    rcases hgp with ⟨_, _, hrest⟩
    subst hzA
    exact hrest
  · intro y₁ hy₁ y₂ hy₂ hEq
    have hz₁ := (𝒜.mp                 hy₁).2.2
    have hz₂ := (𝒜.mp                 hy₂).2.2
    funext ⟨i, hiU⟩
    by_cases hiA : i ∈ A
    · have h1 : i ∈ zeroSet y₁ := hz₁.symm ▸ hiA
      have h2 : i ∈ zeroSet y₂ := hz₂.symm ▸ hiA
      obtain ⟨_, _, e1⟩ := 𝒜.mp                 h1
      obtain ⟨_, _, e2⟩ := 𝒜.mp                 h2
      exact e1.trans e2.symm
    · have h1 := congrFun hEq ⟨i, 𝒥.mpr                ⟨hiU, hiA⟩⟩
      dsimp only at h1
      have h2 := congrArg Fin.succ h1
      simpa only [Fin.succ_pred] using h2
  · intro y' hy'
    have hgp' := (𝒜.mp                 hy').2
    let y : U → Fin (k + 1) := fun i =>
      if h : i.1 ∈ A then 0 else (y' ⟨i.1, 𝒥.mpr                ⟨i.2, h⟩⟩).succ
    have hzy : zeroSet y = A := by
      ext i
      simp only [zeroSet, 𝒜                , y]
      constructor
      · rintro ⟨hiU, _, hz⟩
        split_ifs at hz with h
        · exact h
        · exact (Fin.succ_ne_zero _ hz).elim
      · intro hiA
        refine ⟨hAsub hiA, hAsub hiA, ?_⟩
        simp [hiA]
    refine ⟨y, ?_, ?_⟩
    · simp only [𝒜                , 𝒞              , true_and]
      refine ⟨?_, hzy⟩
      change (zeroSet y).Nonempty ∧ ValidStepF U (zeroSet y) ∧ _
      refine ⟨hzy.symm ▸ hAne, hzy.symm ▸ hAstep, ?_⟩
      have hcongr : ∀ {V₁ V₂ : Finset (Fin 9)} (hV : V₁ = V₂) {f₁ : V₁ → Fin k} {f₂ : V₂ → Fin k},
          (∀ x (h1 : x ∈ V₁) (h2 : x ∈ V₂), f₁ ⟨x, h1⟩ = f₂ ⟨x, h2⟩) →
          GoodPeel V₂ k f₂ → GoodPeel V₁ k f₁ := by
        intro V₁ V₂ hV f₁ f₂ hf h2
        subst hV
        have : f₁ = f₂ := funext fun ⟨x, hx⟩ => hf x hx hx
        rwa [this]
      refine hcongr (congrArg (U \ ·) hzy) (fun x h1 h2 => ?_) hgp'
      have hxA : x ∉ A := (𝒥.mp                h2).2
      simp only [y, hxA, ↓reduceDIte, Fin.pred_succ]
    · funext ⟨i, hiUA⟩
      have hiA : i ∉ A := (𝒥.mp                hiUA).2
      simp only [y, hiA, ↓reduceDIte, Fin.pred_succ]

private lemma addRow_getD (xs ys : List ℕ) (j : ℕ) :
    (addRow xs ys).getD j 0 = xs.getD j 0 + ys.getD j 0 := by
  induction xs generalizing ys j with
  | nil => simp [addRow]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addRow]
    | cons y ys =>
      cases j with
      | zero => simp [addRow]
      | succ j => simpa [addRow] using ih ys j

private lemma shiftRow_getD (xs : List ℕ) (j : ℕ) (hj : j < 10) :
    (shiftRow xs).getD j 0 = match j with | 0 => 0 | k + 1 => xs.getD k 0 := by
  cases j with
  | zero => simp [shiftRow]
  | succ k =>
    simp only [shiftRow, 𝓌                         , 𝓏                      , 𝔗                 ]
    rw [if_pos (by omega)]

private lemma stepAux_getD (d : ℕ) (hd : d ≤ 9) (u a : ℕ) (j : ℕ) (hj : j < 10) :
    (stepAux d u a).getD j 0 =
      ∑ B ∈ (ofMask u ∩ 𝒢.filter           (fun i : Fin 9 => i.val < d)).powerset,
        if a + toMask B ≠ 0 ∧ validStep u (a + toMask B) = true
        then (shiftRow (cert (u - (a + toMask B)))).getD j 0 else 0 := by
  induction d generalizing a with
  | zero =>
    have hempty : ofMask u ∩ 𝒢.filter           (fun i : Fin 9 => i.val < 0) = ∅ := by
      ext i; simp
    rw [hempty, 𝓺                    , 𝓐                   ]
    have htm : toMask ∅ = 0 := by simp [toMask]
    rw [htm, add_zero]
    unfold stepAux
    by_cases hcond : a ≠ 0 ∧ validStep u a = true
    · have hb : ((a != 0) && validStep u a) = true := by simp [hcond.1, hcond.2]
      rw [if_pos hb, if_pos hcond]
    · have hb : ((a != 0) && validStep u a) = false := by
        cases hv : validStep u a <;> by_cases ha : a = 0 <;> simp_all
      rw [if_neg (by rw [hb]; decide), if_neg hcond]
      interval_cases j <;> rfl
  | succ d ih =>
    have hd9 : d < 9 := by omega
    let id_fin : Fin 9 := ⟨d, hd9⟩
    have hshift_eq : 1 <<< d = 2 ^ d := by simp [Nat.shiftLeft_eq]
    by_cases hbit : (u >>> d) % 2 = 1
    · have hStep : stepAux (d + 1) u a = addRow (stepAux d u a) (stepAux d u (a + 2 ^ d)) := by
        simp only [stepAux, hbit, beq_self_eq_true, ↓reduceIte, hshift_eq]
      rw [hStep, addRow_getD, ih (by omega) a, ih (by omega) (a + 2 ^ d)]
      set Sd := ofMask u ∩ 𝒢.filter           (fun i : Fin 9 => i.val < d)
      have hnotmem : id_fin ∉ Sd := by simp [Sd, id_fin]
      have hSd1 : ofMask u ∩ 𝒢.filter           (fun i : Fin 9 => i.val < d + 1) = insert id_fin Sd := by
        ext i; simp only [Sd, 𝒦               , 𝒜                , 𝒞              , true_and,
          𝒬                , ofMask, id_fin]
        constructor
        · rintro ⟨hu, hlt⟩
          by_cases heq : i.val = d
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hu, by omega⟩
        · rintro (rfl | ⟨hu, hlt⟩)
          · exact ⟨hbit, Nat.lt_succ_self d⟩
          · exact ⟨hu, by omega⟩
      rw [hSd1, 𝓹                     , 𝓇               ]
      · congr 1
        rw [𝓳               ]
        · apply 𝒶                rfl
          intro B hB
          have hidB : id_fin ∉ B := fun h => hnotmem (𝒯.mp                   hB h)
          have htm : toMask (insert id_fin B) = 2 ^ d + toMask B := by
            unfold toMask; rw [𝓚                 hidB]
          rw [htm, add_assoc]
        · intro B₁ hB₁ B₂ hB₂ hEq
          have h1 : id_fin ∉ B₁ := fun h => hnotmem (𝒯.mp                   hB₁ h)
          have h2 : id_fin ∉ B₂ := fun h => hnotmem (𝒯.mp                   hB₂ h)
          have := congrArg (fun S => S.erase id_fin) hEq
          simpa [𝓓                   h1, 𝓓                   h2] using this
      · rw [𝒲                   ]
        intro X hX1 hX2
        rw [𝒯                  ] at hX1
        rw [𝒽               ] at hX2
        obtain ⟨B, _, rfl⟩ := hX2
        exact hnotmem (hX1 (𝓼                      id_fin B))
    · have hStep : stepAux (d + 1) u a = stepAux d u a := by
        simp only [stepAux, show ((u >>> d) % 2 == 1) = false by simp [hbit], Bool.false_eq_true, ↓reduceIte]
      rw [hStep, ih (by omega) a]
      have hSd1 : ofMask u ∩ 𝒢.filter           (fun i : Fin 9 => i.val < d + 1) =
          ofMask u ∩ 𝒢.filter           (fun i : Fin 9 => i.val < d) := by
        ext i; simp only [𝒦               , 𝒜                , 𝒞              , true_and, ofMask]
        constructor
        · rintro ⟨hu, hlt⟩
          refine ⟨hu, ?_⟩
          by_contra hge
          have heq : i.val = d := by omega
          rw [heq] at hu; exact hbit hu
        · rintro ⟨hu, hlt⟩; exact ⟨hu, by omega⟩
      rw [hSd1]

private lemma validCount_eq_cert (U : Finset (Fin 9)) :
    ∀ k < 10, validCount U k = (cert (toMask U)).getD k 0 := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | h m ih =>
    intro k hk
    have hlt := toMask_lt U
    have hact_check := all512_spec activeList_iff (toMask U) hlt
    have hcard_w : ∀ s : Fin 4, pop9 (toMask U &&& winMask s) = (U ∩ win s).card := by
      intro s; rw [← toMask_inter_win, pop9_toMask]
    by_cases hact : toMask U ∈ activeList
    · have hcert_eq : cert (toMask U) = stepAux 9 (toMask U) 0 :=
        eq_of_beq (𝒿.mp                cert_ok (toMask U) hact)
      rw [hcert_eq, stepAux_getD 9 le_rfl (toMask U) 0 k hk]
      have hflt : ofMask (toMask U) ∩ 𝒢.filter           (fun i : Fin 9 => i.val < 9) = U := by
        rw [ofMask_toMask]; ext i; simp
      rw [hflt]
      cases k with
      | zero =>
        have hUne : U ≠ ∅ := by
          intro hU0
          subst hU0
          have : toMask ∅ = 0 := by simp [toMask]
          rw [this] at hact
          have : (0 : ℕ) ∉ activeList := by decide
          exact this hact
        have hvc0 : validCount U 0 = 0 := by
          classical
          unfold validCount GoodPeel
          rw [𝒹                  , 𝒳                         ]
          intro _ _; exact hUne
        rw [hvc0]
        symm
        apply 𝓶                 
        intro B _
        split_ifs
        · simp [shiftRow]
        · rfl
      | succ k =>
        rw [validCount_rec, 𝓴                ]
        apply 𝒶                rfl
        intro A hA
        have hAsub : A ⊆ U := 𝒯.mp                   hA
        simp only [zero_add]
        have hcond_iff : (toMask A ≠ 0 ∧ validStep (toMask U) (toMask A) = true) ↔
            (A.Nonempty ∧ ValidStepF U A) := by
          rw [ne_eq, toMask_eq_zero_iff, ← ne_eq, ← 𝓈                           , validStep_iff]
        by_cases hc : A.Nonempty ∧ ValidStepF U A
        · rw [if_pos hc, if_pos (hcond_iff.mpr hc), shiftRow_getD _ (k + 1) hk, ← toMask_sdiff hAsub]
          have hlt_card : (U \ A).card < m := by
            have h1 : (U \ A).card + A.card = U.card := 𝔊                                  hAsub
            have h2 : 0 < A.card := 𝒰.mpr               hc.1
            omega
          exact ih (U \ A).card hlt_card (U \ A) rfl k (by omega)
        · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mp h))]
    · have hinact := all512_spec cert_inactive_eq (toMask U) hlt
      simp only [hact, decide_false, Bool.false_or] at hinact
      have hcert_surj : cert (toMask U) = surjRow (pop9 (toMask U)) := eq_of_beq hinact
      have hle4 : ∀ s : Fin 4, (U ∩ win s).card ≤ 4 := by
        simp only [hact, decide_false, Bool.false_beq, Bool.not_eq_true', Bool.or_eq_false_iff,
          decide_eq_false_iff_not, not_le] at hact_check
        intro s
        have h0 : pop9 (toMask U &&& 63) = (U ∩ win 0).card := hcard_w 0
        have h1 : pop9 (toMask U &&& 126) = (U ∩ win 1).card := hcard_w 1
        have h2 : pop9 (toMask U &&& 252) = (U ∩ win 2).card := hcard_w 2
        have h3 : pop9 (toMask U &&& 504) = (U ∩ win 3).card := hcard_w 3
        fin_cases s
        · change (U ∩ win 0).card ≤ 4; omega
        · change (U ∩ win 1).card ≤ 4; omega
        · change (U ∩ win 2).card ≤ 4; omega
        · change (U ∩ win 3).card ≤ 4; omega
      rw [validCount_inactive U k hle4, hcert_surj, pop9_toMask]
      unfold surjRow
      rw [𝔙                    _ _ (by simp [hk]), 𝔖               , 𝔔                 ]

private lemma surjGoodCount_eq (k : ℕ) (hk : k < 10) :
    surjGoodCount k = ([0, 0, 15, 1548, 31302, 229870, 782104, 1339128, 1119456, 362880] : List ℕ).getD k 0 := by
  rw [← validCount_univ, validCount_eq_cert 𝒢           k hk]
  have h511 : toMask (𝒢           : Finset (Fin 9)) = 511 := by decide
  rw [h511]
  rfl

private lemma a_eq_explicit (n : ℕ) :
    (a n : ℚ) =
      15 * ((n + 1).choose 2 : ℚ) +
      1548 * ((n + 1).choose 3 : ℚ) +
      31302 * ((n + 1).choose 4 : ℚ) +
      229870 * ((n + 1).choose 5 : ℚ) +
      782104 * ((n + 1).choose 6 : ℚ) +
      1339128 * ((n + 1).choose 7 : ℚ) +
      1119456 * ((n + 1).choose 8 : ℚ) +
      362880 * ((n + 1).choose 9 : ℚ) := by
  have ha := a_eq_sum n
  have hsum : a n =
      0 * (n + 1).choose 0 + 0 * (n + 1).choose 1 + 15 * (n + 1).choose 2 +
      1548 * (n + 1).choose 3 + 31302 * (n + 1).choose 4 + 229870 * (n + 1).choose 5 +
      782104 * (n + 1).choose 6 + 1339128 * (n + 1).choose 7 +
      1119456 * (n + 1).choose 8 + 362880 * (n + 1).choose 9 := by
    rw [ha]
    have hr : 𝓎            10 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    rw [hr]
    simp only [𝓚                , 𝒬                , 𝒩                   , 𝓐                   ,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, 𝒷               , or_self, not_false_eq_true]
    rw [surjGoodCount_eq 0 (by decide), surjGoodCount_eq 1 (by decide),
        surjGoodCount_eq 2 (by decide), surjGoodCount_eq 3 (by decide),
        surjGoodCount_eq 4 (by decide), surjGoodCount_eq 5 (by decide),
        surjGoodCount_eq 6 (by decide), surjGoodCount_eq 7 (by decide),
        surjGoodCount_eq 8 (by decide), surjGoodCount_eq 9 (by decide)]
    simp only [𝓌                         , 𝔘                      , 𝓏                      ,
      Option.getD_some]
    ring
  rw [hsum]
  push_cast
  ring

private def bdiff : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, m => f m
  | d + 1, f, m => bdiff d f (m + 1) - bdiff d f m

private lemma bdiff_choose_succ (d k m : ℕ) :
    bdiff (d + 1) (fun x => (x.choose (k + 1) : ℚ)) m =
      bdiff d (fun x => (x.choose k : ℚ)) m := by
  induction d generalizing m with
  | zero => simp only [bdiff, Nat.choose_succ_succ, Nat.cast_add]; ring
  | succ d ih =>
    change bdiff (d + 1) (fun x => (x.choose (k + 1) : ℚ)) (m + 1) -
        bdiff (d + 1) (fun x => (x.choose (k + 1) : ℚ)) m =
      bdiff d (fun x => (x.choose k : ℚ)) (m + 1) -
        bdiff d (fun x => (x.choose k : ℚ)) m
    rw [ih (m + 1), ih m]

private lemma bdiff_choose_zero (d k m : ℕ) (h : k < d) :
    bdiff d (fun x => (x.choose k : ℚ)) m = 0 := by
  induction k generalizing d m with
  | zero =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    clear h
    induction d' generalizing m with
    | zero => simp [bdiff]
    | succ d' ih =>
      change bdiff (d' + 1) (fun x => (x.choose 0 : ℚ)) (m + 1) -
          bdiff (d' + 1) (fun x => (x.choose 0 : ℚ)) m = 0
      rw [ih (m + 1), ih m]; ring
  | succ k ih =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [bdiff_choose_succ]; exact ih d' m (by omega)

private lemma choose_rec10_rat (k m : ℕ) (hk : k < 10) (hm : 10 ≤ m) :
    (((m + 2).choose k : ℕ) : ℚ) -
      10 * (((m - 1 + 2).choose k : ℕ) : ℚ) + 45 * (((m - 2 + 2).choose k : ℕ) : ℚ) -
      120 * (((m - 3 + 2).choose k : ℕ) : ℚ) + 210 * (((m - 4 + 2).choose k : ℕ) : ℚ) -
      252 * (((m - 5 + 2).choose k : ℕ) : ℚ) + 210 * (((m - 6 + 2).choose k : ℕ) : ℚ) -
      120 * (((m - 7 + 2).choose k : ℕ) : ℚ) + 45 * (((m - 8 + 2).choose k : ℕ) : ℚ) -
      10 * (((m - 9 + 2).choose k : ℕ) : ℚ) + (((m - 10 + 2).choose k : ℕ) : ℚ) = 0 := by
  have hz := bdiff_choose_zero 10 k (m - 8) hk
  set r := m - 8
  have e0 : r = m - 10 + 2 := by omega
  have e1 : r + 1 = m - 9 + 2 := by omega
  have e2 : r + 2 = m - 8 + 2 := by omega
  have e3 : r + 3 = m - 7 + 2 := by omega
  have e4 : r + 4 = m - 6 + 2 := by omega
  have e5 : r + 5 = m - 5 + 2 := by omega
  have e6 : r + 6 = m - 4 + 2 := by omega
  have e7 : r + 7 = m - 3 + 2 := by omega
  have e8 : r + 8 = m - 2 + 2 := by omega
  have e9 : r + 9 = m - 1 + 2 := by omega
  have e10 : r + 10 = m + 2 := by omega
  simp only [bdiff, 𝓧            , Nat.reduceAdd] at hz
  rw [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] at hz
  linarith

private lemma coeff_mul_X_pow_mk (f : ℕ → ℚ) (d m : ℕ) :
    PowerSeries.coeff m (PowerSeries.mk f * (PowerSeries.X : PowerSeries ℚ) ^ d) =
      if d ≤ m then f (m - d) else 0 := by
  rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]

end OMA.Proof_oeis_a249964_R1_H1

theorem OMA.solution : OMA.R_oeis_a249964_R1.H1 := by
  unfold OMA.R_oeis_a249964_R1.H1
  open OMA.S_oeis_a249964 PowerSeries OMA.Proof_oeis_a249964_R1_H1 in
  have hlhs : PowerSeries.mk (fun k => (a (k + 1) : ℚ)) * (1 - X) ^ 10 =
      mk (fun k => (a (k + 1) : ℚ)) * X ^ 0 -
      C (10 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 1) +
      C (45 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 2) -
      C (120 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 3) +
      C (210 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 4) -
      C (252 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 5) +
      C (210 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 6) -
      C (120 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 7) +
      C (45 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 8) -
      C (10 : ℚ) * (mk (fun k => (a (k + 1) : ℚ)) * X ^ 9) +
      mk (fun k => (a (k + 1) : ℚ)) * X ^ 10 := by
    simp only [map_ofNat, pow_zero]
    ring
  rw [hlhs]
  have hrhs : (15 + 1443 * X + 22329 * X ^ 2 + 96055 * X ^ 3 + 145209 * X ^ 4 +
      81921 * X ^ 5 + 15359 * X ^ 6 + 549 * X ^ 7 : PowerSeries ℚ) =
      C (15 : ℚ) * X ^ 0 + C (1443 : ℚ) * X ^ 1 + C (22329 : ℚ) * X ^ 2 +
      C (96055 : ℚ) * X ^ 3 + C (145209 : ℚ) * X ^ 4 + C (81921 : ℚ) * X ^ 5 +
      C (15359 : ℚ) * X ^ 6 + C (549 : ℚ) * X ^ 7 := by
    simp only [map_ofNat, pow_zero, pow_one]
    ring
  rw [hrhs]
  ext m
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, coeff_mul_X_pow_mk, PowerSeries.coeff_X_pow]
  by_cases hm : m < 10
  · interval_cases m <;> simp only [a_eq_explicit] <;> norm_num [Nat.choose]
  · simp only [show 0 ≤ m by omega, show 1 ≤ m by omega, show 2 ≤ m by omega,
      show 3 ≤ m by omega, show 4 ≤ m by omega, show 5 ≤ m by omega,
      show 6 ≤ m by omega, show 7 ≤ m by omega, show 8 ≤ m by omega,
      show 9 ≤ m by omega, show 10 ≤ m by omega, ↓reduceIte,
      show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega,
      show m ≠ 3 by omega, show m ≠ 4 by omega, show m ≠ 5 by omega,
      show m ≠ 6 by omega, show m ≠ 7 by omega, a_eq_explicit]
    have h2 := choose_rec10_rat 2 m (by decide) (by omega)
    have h3 := choose_rec10_rat 3 m (by decide) (by omega)
    have h4 := choose_rec10_rat 4 m (by decide) (by omega)
    have h5 := choose_rec10_rat 5 m (by decide) (by omega)
    have h6 := choose_rec10_rat 6 m (by decide) (by omega)
    have h7 := choose_rec10_rat 7 m (by decide) (by omega)
    have h8 := choose_rec10_rat 8 m (by decide) (by omega)
    have h9 := choose_rec10_rat 9 m (by decide) (by omega)
    simp only [Nat.sub_zero, 𝓧            ] at h2 h3 h4 h5 h6 h7 h8 h9 ⊢
    linear_combination 15 * h2 + 1548 * h3 + 31302 * h4 + 229870 * h5 +
      782104 * h6 + 1339128 * h7 + 1119456 * h8 + 362880 * h9
