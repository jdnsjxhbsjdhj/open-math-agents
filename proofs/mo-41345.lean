import OMAStatements.S_mo_41345
open Finset renaming mem_filter → 𝒜,univ → 𝒞,mem_image → 𝒢,mem_univ → 𝒥,sum_congr → 𝒰,card_image_of_injOn → 𝒲,mem_coe → 𝒳,card_univ → 𝒴,mem_product → 𝒵,mem_singleton → 𝒶,mem_powersetCard → 𝒷,sum_const → 𝒸,card_eq_sum_card_fiberwise → 𝒻,mem_insert → 𝒽,sum_singleton → 𝒾,sum_insert → 𝓀,prod_congr → 𝓁,mem_biUnion → 𝓂,sum_fiberwise_of_maps_to → 𝓃,mem_sdiff → 𝓅,mem_attach → 𝓉,filter_eq_empty_iff → 𝓌,card_powersetCard → 𝓍,disjoint_left → 𝓏,prod_eq_zero → 𝓐,card_le_univ → 𝓑,card_le_card → 𝓒,prod_const → 𝓔,inter_univ → 𝓖,card_sdiff → 𝓗,sum_empty → 𝓘,mul_sum → 𝓙,sum_filter → 𝓧,sum_comm → 𝓨,subset_univ → 𝓩,prod_univ_sum → 𝓪,prod_singleton → 𝓫,prod_ne_zero_iff → 𝓬,prod_insert → 𝓭,prod_fiberwise_of_maps_to → 𝓮,prod_div_distrib → 𝓯,mem_union → 𝓰,card_union_of_disjoint → 𝓱,card_filter → 𝓲,card_biUnion → 𝓳,card_attach → 𝓴
open Fintype renaming card → 𝒦,card_congr → 𝒩,card_coe → 𝒬,card_fin → 𝒯,card_subtype → 𝒱,card_sigma → 𝒹,equivFinOfCardEq → 𝒿,card_perm → 𝓈,card_pi → 𝓊,card_embedding_eq → 𝓋
open Function renaming Injective → 𝒪,onFun → 𝓜
open Function.Embedding renaming ext → 𝓇
open Nat renaming cast_zero → 𝓎,factorial_ne_zero → 𝓓,cast_ne_zero → 𝓚,cast_sum → 𝓛
open Set renaming InjOn → 𝓆


/-!
# Proof of the corrected formula for four-line Latin rectangles

Proves `OMA.S_mo_41345.main` (MathOverflow 41345) by Möbius inversion on the
partition lattice of a 4-element column, followed by explicit bijections decomposing
block-constant row-injective arrays into non-singleton block matchings and
independent row completions for singleton blocks.
-/

namespace OMA.P_mo_41345

open scoped BigOperators
open OMA.S_mo_41345

/-! ## Part 1: The 15 partitions of Fin 4, big blocks, and Möbius inversion -/

/-- Canonical block labels in Fin 4 for each of the 15 set partitions. -/
private def partOf : Fin 15 → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3]
  | 1 => ![0, 0, 2, 3]
  | 2 => ![0, 1, 0, 3]
  | 3 => ![0, 1, 2, 0]
  | 4 => ![0, 1, 1, 3]
  | 5 => ![0, 1, 2, 1]
  | 6 => ![0, 1, 2, 2]
  | 7 => ![0, 0, 2, 2]
  | 8 => ![0, 1, 0, 1]
  | 9 => ![0, 1, 1, 0]
  | 10 => ![0, 1, 1, 1]
  | 11 => ![0, 1, 0, 0]
  | 12 => ![0, 0, 2, 0]
  | 13 => ![0, 0, 0, 3]
  | 14 => ![0, 0, 0, 0]

/-- Möbius coefficient mu(0, t) on the partition lattice Pi_4. -/
private def mobiusCoeff : Fin 15 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1
  | 4 => -1
  | 5 => -1
  | 6 => -1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => -6

/-- The 11 subsets of Fin 4 of size at least 2 (0..2 = U_0..U_2, 3..5 = V_0..V_2,
6..9 = 3-blocks D_0..D_3, 10 = 4-block). -/
private def inBlock : Fin 11 → Fin 4 → Bool
  | 0 => ![true, true, false, false]
  | 1 => ![true, false, true, false]
  | 2 => ![true, false, false, true]
  | 3 => ![false, false, true, true]
  | 4 => ![false, true, false, true]
  | 5 => ![false, true, true, false]
  | 6 => ![false, true, true, true]
  | 7 => ![true, false, true, true]
  | 8 => ![true, true, false, true]
  | 9 => ![true, true, true, false]
  | 10 => ![true, true, true, true]

/-- Whether partition t contains big block bk. -/
private def hasBlock : Fin 15 → Fin 11 → Bool
  | 1, 0 => true
  | 2, 1 => true
  | 3, 2 => true
  | 4, 5 => true
  | 5, 4 => true
  | 6, 3 => true
  | 7, 0 => true
  | 7, 3 => true
  | 8, 1 => true
  | 8, 4 => true
  | 9, 2 => true
  | 9, 5 => true
  | 10, 6 => true
  | 11, 7 => true
  | 12, 8 => true
  | 13, 9 => true
  | 14, 10 => true
  | _, _ => false

private def isSingleton (t : Fin 15) (i : Fin 4) : Bool :=
  decide (∀ i' : Fin 4, partOf t i' = partOf t i → i' = i)

private def respectsBool (w : Fin 4 → Fin 4) (t : Fin 15) : Bool :=
  decide (∀ i j : Fin 4, partOf t i = partOf t j → w i = w j)

private lemma mobius_fin4 : ∀ a b c d : Fin 4,
    (∑ t : Fin 15, if respectsBool ![a, b, c, d] t then mobiusCoeff t else 0) =
      if 𝒪                  ![a, b, c, d] then (1 : ℤ) else 0 := by
  decide

private lemma partOf_iff_block : ∀ (t : Fin 15) (i j : Fin 4),
    partOf t i = partOf t j ↔
      (i = j ∨ ∃ bk : Fin 11, hasBlock t bk = true ∧ inBlock bk i = true ∧ inBlock bk j = true) := by
  decide

private lemma blocks_disjoint_in_part : ∀ (t : Fin 15) (bk1 bk2 : Fin 11),
    hasBlock t bk1 = true → hasBlock t bk2 = true → bk1 ≠ bk2 → ∀ i : Fin 4,
    ¬ (inBlock bk1 i = true ∧ inBlock bk2 i = true) := by
  decide

private lemma isSingleton_iff_no_block : ∀ (t : Fin 15) (i : Fin 4),
    isSingleton t i = true ↔ ¬ ∃ bk : Fin 11, hasBlock t bk = true ∧ inBlock bk i = true := by
  decide

private lemma nonSingleton_unique_block : ∀ (t : Fin 15) (i : Fin 4),
    isSingleton t i = false →
    ∃ bk : Fin 11, (hasBlock t bk = true ∧ inBlock bk i = true) ∧
      (∀ bk' : Fin 11, hasBlock t bk' = true ∧ inBlock bk' i = true → bk' = bk) := by
  decide

private lemma inBlock_nonempty : ∀ bk : Fin 11, ∃ i : Fin 4, inBlock bk i = true := by
  decide

private lemma disjoint_blocks_iff : ∀ bk1 bk2 : Fin 11,
    (∀ i : Fin 4, ¬ (inBlock bk1 i = true ∧ inBlock bk2 i = true)) ↔
      ∃ m : Fin 3, (bk1.val = m.val ∧ bk2.val = m.val + 3) ∨
        (bk1.val = m.val + 3 ∧ bk2.val = m.val) := by
  decide

private def bigWeight : Fin 15 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1

private lemma card_blocks_of_part : ∀ t : Fin 15,
    (𝒞.filter           (fun bk : Fin 11 => hasBlock t bk = true)).card = bigWeight t := by
  decide

private lemma filter_sing_0 :
    𝒞.filter           (fun t : Fin 15 => isSingleton t 0 = true) = {0, 4, 5, 6, 10} := by
  decide

private lemma filter_sing_1 :
    𝒞.filter           (fun t : Fin 15 => isSingleton t 1 = true) = {0, 2, 3, 6, 11} := by
  decide

private lemma filter_sing_2 :
    𝒞.filter           (fun t : Fin 15 => isSingleton t 2 = true) = {0, 1, 3, 5, 12} := by
  decide

private lemma filter_sing_3 :
    𝒞.filter           (fun t : Fin 15 => isSingleton t 3 = true) = {0, 1, 2, 4, 13} := by
  decide

private lemma filter_hasBlock_U0 :
    𝒞.filter           (fun t : Fin 15 => hasBlock t 0 = true) = {1, 7} := by
  decide

private lemma filter_hasBlock_U1 :
    𝒞.filter           (fun t : Fin 15 => hasBlock t 1 = true) = {2, 8} := by
  decide

private lemma filter_hasBlock_U2 :
    𝒞.filter           (fun t : Fin 15 => hasBlock t 2 = true) = {3, 9} := by
  decide

private lemma filter_hasBlock_V0 :
    𝒞.filter           (fun t : Fin 15 => hasBlock t 3 = true) = {6, 7} := by
  decide

private lemma filter_hasBlock_V1 :
    𝒞.filter           (fun t : Fin 15 => hasBlock t 4 = true) = {5, 8} := by
  decide

private lemma filter_hasBlock_V2 :
    𝒞.filter           (fun t : Fin 15 => hasBlock t 5 = true) = {4, 9} := by
  decide

private def respects {α : Type*} (v : Fin 4 → α) (t : Fin 15) : Prop :=
  ∀ i j : Fin 4, partOf t i = partOf t j → v i = v j

private instance {α : Type*} [DecidableEq α] (v : Fin 4 → α) (t : Fin 15) :
    Decidable (respects v t) :=
  inferInstanceAs (Decidable (∀ i j : Fin 4, partOf t i = partOf t j → v i = v j))

private def normVec {α : Type*} [DecidableEq α] (v : Fin 4 → α) : Fin 4 → Fin 4 :=
  fun i =>
    if v i = v 0 then 0
    else if v i = v 1 then 1
    else if v i = v 2 then 2
    else 3

private lemma normVec_eq_iff {α : Type*} [DecidableEq α] (v : Fin 4 → α) (i j : Fin 4) :
    normVec v i = normVec v j ↔ v i = v j := by
  fin_cases i <;> fin_cases j <;> simp only [normVec] <;> split_ifs <;> simp_all [eq_comm]

private lemma mobius_vec {α : Type*} [DecidableEq α] (v : Fin 4 → α) :
    (∑ t : Fin 15, if respects v t then mobiusCoeff t else 0) =
      if 𝒪                  v then (1 : ℤ) else 0 := by
  let w := normVec v
  have hw_eq : w = ![w 0, w 1, w 2, w 3] := by
    ext i
    fin_cases i <;> rfl
  have hresp : ∀ t : Fin 15, respects v t ↔ respectsBool ![w 0, w 1, w 2, w 3] t = true := by
    intro t
    rw [respectsBool, decide_eq_true_iff]
    constructor
    · intro h i j hij
      have h1 : w i = w j := (normVec_eq_iff v i j).mpr (h i j hij)
      simpa [← hw_eq] using h1
    · intro h i j hij
      have h1 : w i = w j := by simpa [← hw_eq] using h i j hij
      exact (normVec_eq_iff v i j).mp h1
  have hinj : 𝒪                  v ↔ 𝒪                  ![w 0, w 1, w 2, w 3] := by
    rw [← hw_eq]
    constructor
    · intro h i j hij
      exact h ((normVec_eq_iff v i j).mp hij)
    · intro h i j hij
      exact h ((normVec_eq_iff v i j).mpr hij)
  simp_rw [hresp, hinj]
  exact mobius_fin4 (w 0) (w 1) (w 2) (w 3)

/-! ## Part 2: Column expansion and multinomial multiplicity count -/

private def RowInjArrays (n k : ℕ) : Finset (Fin 4 → Fin k → Fin n) :=
  𝒞.filter           fun A => ∀ i, 𝒪                  (A i)

private def ValidAFinset {k : ℕ} (p : Fin k → Fin 15) (n : ℕ) :
    Finset (Fin 4 → Fin k → Fin n) :=
  (RowInjArrays n k).filter fun A => ∀ j, respects (fun i => A i j) (p j)

private lemma card_latinRectangles_eq_sum (n k : ℕ) :
    ((latinRectangles n k).card : ℤ) =
      ∑ p : Fin k → Fin 15, (∏ j : Fin k, mobiusCoeff (p j)) * ((ValidAFinset p n).card : ℤ) := by
  have hlat : latinRectangles n k =
      (RowInjArrays n k).filter fun A => ∀ j, 𝒪                  (fun i => A i j) := by
    ext A
    simp [latinRectangles, RowInjArrays]
  rw [hlat, 𝓲                 , 𝓛           ]
  have hterm : ∀ A : Fin 4 → Fin k → Fin n,
      ((if ∀ j, 𝒪                  (fun i => A i j) then 1 else 0 : ℕ) : ℤ) =
        ∏ j : Fin k, (if 𝒪                  (fun i => A i j) then (1 : ℤ) else 0) := by
    intro A
    by_cases h : ∀ j, 𝒪                  (fun i => A i j)
    · simp [h]
    · simp only [if_neg h, 𝓎            ]
      push Not at h
      rcases h with ⟨j, hj⟩
      exact (𝓐                   (𝒥               j) (if_neg hj)).symm
  simp_rw [hterm]
  have hexp : ∀ A : Fin 4 → Fin k → Fin n,
      (∏ j : Fin k, (if 𝒪                  (fun i => A i j) then (1 : ℤ) else 0)) =
        ∑ p : Fin k → Fin 15,
          if ∀ j, respects (fun i => A i j) (p j) then ∏ j : Fin k, mobiusCoeff (p j) else 0 := by
    intro A
    have h1 : (∏ j : Fin k, (if 𝒪                  (fun i => A i j) then (1 : ℤ) else 0)) =
        ∏ j : Fin k, ∑ t : Fin 15, if respects (fun i => A i j) t then mobiusCoeff t else 0 := by
      refine 𝓁                 rfl fun j _ => ?_
      exact (mobius_vec (fun i => A i j)).symm
    rw [h1, 𝓪                   ]
    refine 𝒰                rfl fun p _ => ?_
    by_cases hp : ∀ j, respects (fun i => A i j) (p j)
    · simp [hp]
    · simp only [if_neg hp]
      push Not at hp
      rcases hp with ⟨j, hj⟩
      exact 𝓐                   (𝒥               j) (if_neg hj)
  simp_rw [hexp]
  rw [𝓨              ]
  refine 𝒰                rfl fun p _ => ?_
  rw [← 𝓧                ]
  have hfilt : (RowInjArrays n k).filter (fun A => ∀ j, respects (fun i => A i j) (p j)) =
      ValidAFinset p n := rfl
  rw [hfilt, 𝒸               , nsmul_eq_mul, mul_comm]

private def countsOf {k : ℕ} (p : Fin k → Fin 15) : Counts k :=
  fun t => ⟨(𝒞.filter           (fun j => p j = t)).card,
    Nat.lt_succ_of_le ((𝓑                   _).trans_eq (𝒯                k))⟩

private lemma countsOf_sum {k : ℕ} (p : Fin k → Fin 15) :
    (∑ t : Fin 15, (countsOf p t).val) = k := by
  have h := 𝒻                                 (f := p) (s := (𝒞           : Finset (Fin k)))
    (t := (𝒞           : Finset (Fin 15))) (fun j _ => 𝒥               _)
  simpa [countsOf, 𝒴               , 𝒯               ] using h.symm

private lemma finset_univ_fin15 :
    (𝒞           : Finset (Fin 15)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by
  decide

private lemma finset_univ_fin6 :
    (𝒞           : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by
  decide

private lemma finset_univ_fin4 :
    (𝒞           : Finset (Fin 4)) = {0, 1, 2, 3} := by
  decide

private lemma finset_univ_fin3 :
    (𝒞           : Finset (Fin 3)) = {0, 1, 2} := by
  decide

private lemma sum_fin15_nat (f : Fin 15 → ℕ) :
    (∑ t : Fin 15, f t) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
        f 10 + f 11 + f 12 + f 13 + f 14 := by
  repeat rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero]
  have h1 : Fin.succ (0 : Fin 14) = 1 := rfl
  have h2 : Fin.succ (1 : Fin 14) = 2 := rfl
  have h3 : Fin.succ (2 : Fin 14) = 3 := rfl
  have h4 : Fin.succ (3 : Fin 14) = 4 := rfl
  have h5 : Fin.succ (4 : Fin 14) = 5 := rfl
  have h6 : Fin.succ (5 : Fin 14) = 6 := rfl
  have h7 : Fin.succ (6 : Fin 14) = 7 := rfl
  have h8 : Fin.succ (7 : Fin 14) = 8 := rfl
  have h9 : Fin.succ (8 : Fin 14) = 9 := rfl
  have h10 : Fin.succ (9 : Fin 14) = 10 := rfl
  have h11 : Fin.succ (10 : Fin 14) = 11 := rfl
  have h12 : Fin.succ (11 : Fin 14) = 12 := rfl
  have h13 : Fin.succ (12 : Fin 14) = 13 := rfl
  have h14 : Fin.succ (13 : Fin 14) = 14 := rfl
  dsimp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hrec : ∀ {m : ℕ} (a : Fin m), a.succ.val = a.val + 1 := fun _ => rfl
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
    (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))))) = _
  omega

private lemma prod_mobius_countsOf {k : ℕ} (p : Fin k → Fin 15) :
    (∏ j : Fin k, mobiusCoeff (p j)) =
      (-1 : ℤ) ^ ((∑ i, beta (countsOf p) i) + epsilon (countsOf p)) *
        (2 : ℤ) ^ (∑ i, delta (countsOf p) i) * (6 : ℤ) ^ epsilon (countsOf p) := by
  have hfib := 𝓮                                (s := (𝒞           : Finset (Fin k)))
    (t := (𝒞           : Finset (Fin 15))) (g := p) (fun j _ => 𝒥               _)
    (fun j => mobiusCoeff (p j))
  have h1 : (∏ j : Fin k, mobiusCoeff (p j)) =
      ∏ t : Fin 15, (mobiusCoeff t) ^ (countsOf p t).val := by
    rw [← hfib]
    refine 𝓁                 rfl fun t _ => ?_
    have hconst : (∏ j ∈ 𝒞.filter           (fun j => p j = t), mobiusCoeff (p j)) =
        ∏ j ∈ 𝒞.filter           (fun j => p j = t), mobiusCoeff t := by
      refine 𝓁                 rfl fun j hj => ?_
      rw [(𝒜.mp                 hj).2]
    rw [hconst, 𝓔                ]
    rfl
  rw [h1, finset_univ_fin15]
  simp only [𝓭                 , 𝒽                , 𝒶                   , Fin.isValue,
    Fin.reduceEq, or_self, not_false_eq_true, 𝓫                    , mobiusCoeff, one_pow, one_mul]
  rw [finset_univ_fin6, finset_univ_fin4]
  simp only [𝓀                , 𝒽                , 𝒶                   , Fin.isValue,
    Fin.reduceEq, or_self, not_false_eq_true, 𝒾                   , beta, delta, epsilon]
  have hb0 : (⟨(0 : Fin 6).val + 1, by omega⟩ : Fin 15) = 1 := rfl
  have hb1 : (⟨(1 : Fin 6).val + 1, by omega⟩ : Fin 15) = 2 := rfl
  have hb2 : (⟨(2 : Fin 6).val + 1, by omega⟩ : Fin 15) = 3 := rfl
  have hb3 : (⟨(3 : Fin 6).val + 1, by omega⟩ : Fin 15) = 4 := rfl
  have hb4 : (⟨(4 : Fin 6).val + 1, by omega⟩ : Fin 15) = 5 := rfl
  have hb5 : (⟨(5 : Fin 6).val + 1, by omega⟩ : Fin 15) = 6 := rfl
  have hd0 : (⟨(0 : Fin 4).val + 10, by omega⟩ : Fin 15) = 10 := rfl
  have hd1 : (⟨(1 : Fin 4).val + 10, by omega⟩ : Fin 15) = 11 := rfl
  have hd2 : (⟨(2 : Fin 4).val + 10, by omega⟩ : Fin 15) = 12 := rfl
  have hd3 : (⟨(3 : Fin 4).val + 10, by omega⟩ : Fin 15) = 13 := rfl
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hd0, hd1, hd2, hd3]
  have h6 : (-6 : ℤ) ^ (countsOf p 14).val =
      (-1 : ℤ) ^ (countsOf p 14).val * (6 : ℤ) ^ (countsOf p 14).val := by
    rw [← mul_pow]
    ring_nf
  rw [h6]
  simp only [pow_add]
  ring

private lemma card_fiber_countsOf {k : ℕ} (c : Counts k) (hc : (∑ t : Fin 15, (c t).val) = k) :
    (𝒞.filter           (fun p : Fin k → Fin 15 => countsOf p = c)).card *
        (∏ t : Fin 15, (c t).val.factorial) = k.factorial := by
  have hcard : 𝒦            (Σ t : Fin 15, Fin (c t).val) = k := by
    rw [𝒹                 ]
    simpa [𝒯               ] using hc
  let e0 : (Σ t : Fin 15, Fin (c t).val) ≃ Fin k := 𝒿                        hcard
  let p0 : Fin k → Fin 15 := fun j => (e0.symm j).1
  have hp0_fiber : ∀ t : Fin 15, Nonempty ({ j : Fin k // p0 j = t } ≃ Fin (c t).val) := by
    intro t
    refine ⟨{
      toFun := fun j => ⟨(e0.symm j.1).2.val,
        lt_of_lt_of_eq (e0.symm j.1).2.isLt (congrArg (fun x => (c x).val) j.2)⟩
      invFun := fun r => ⟨e0 ⟨t, r⟩, by simp [p0]⟩
      left_inv := fun j => by
        ext1
        dsimp
        have h1 : (e0.symm j.1).1 = t := j.2
        have hpair : ∀ y : (Σ u : Fin 15, Fin (c u).val), ∀ hy : y.1 = t,
            (⟨t, ⟨y.2.val, lt_of_lt_of_eq y.2.isLt (congrArg (fun x => (c x).val) hy)⟩⟩ :
              Σ u : Fin 15, Fin (c u).val) = y := by
          rintro ⟨s, r⟩ rfl
          rfl
        have hpair2 : (⟨t, ⟨(e0.symm j.1).2.val,
            lt_of_lt_of_eq (e0.symm j.1).2.isLt (congrArg (fun x => (c x).val) h1)⟩⟩ :
            Σ u : Fin 15, Fin (c u).val) = e0.symm j.1 :=
          hpair (e0.symm j.1) h1
        rw [hpair2, Equiv.apply_symm_apply]
      right_inv := fun r => by
        ext1
        simp only [p0]
        rw [Equiv.symm_apply_apply]
    }⟩
  have hp0 : countsOf p0 = c := by
    funext t
    apply Fin.ext
    dsimp [countsOf]
    rw [← 𝒱                   ]
    obtain ⟨et⟩ := hp0_fiber t
    exact (𝒩                  et).trans (𝒯                (c t).val)
  let Target := Σ p : { p : Fin k → Fin 15 // countsOf p = c },
    Π t : Fin 15, { j : Fin k // p0 j = t } ≃ { j : Fin k // p.1 j = t }
  have ePerm : Equiv.Perm (Fin k) ≃ Target := {
    toFun := fun σ =>
      let pfun : Fin k → Fin 15 := fun j => p0 (σ.symm j)
      let e : Π t : Fin 15, { j : Fin k // p0 j = t } ≃ { j : Fin k // pfun j = t } := fun t => {
        toFun := fun j => ⟨σ j.1, by simp [pfun, j.2]⟩
        invFun := fun j => ⟨σ.symm j.1, by simpa [pfun] using j.2⟩
        left_inv := fun j => by ext; simp
        right_inv := fun j => by ext; simp
      }
      have hp : countsOf pfun = c := by
        funext t
        apply Fin.ext
        have hcardt : (𝒞.filter           (fun j => pfun j = t)).card = (c t).val := by
          rw [← 𝒱                   , ← 𝒩                  (e t), 𝒱                   ]
          exact congrArg Fin.val (congrFun hp0 t)
        simpa [countsOf] using hcardt
      ⟨⟨pfun, hp⟩, e⟩
    invFun := fun ⟨p, e⟩ =>
      (Equiv.sigmaFiberEquiv p0).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv p.1))
    left_inv := fun σ => by
      ext j
      rfl
    right_inv := fun ⟨p, e⟩ => by
      let σ : Equiv.Perm (Fin k) :=
        (Equiv.sigmaFiberEquiv p0).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv p.1))
      have hpfun : (fun j => p0 (σ.symm j)) = p.1 := by
        funext j
        have hmem := ((e (p.1 j)).symm ⟨j, rfl⟩).2
        have hstep : σ.symm j = ((e (p.1 j)).symm ⟨j, rfl⟩).1 := rfl
        rw [hstep]
        exact hmem
      have hpfun_pt : ∀ j, p0 (σ.symm j) = p.1 j := congrFun hpfun
      have hsub : (⟨fun j => p0 (σ.symm j), by
          funext t
          apply Fin.ext
          dsimp [countsOf]
          simp_rw [hpfun_pt]
          exact congrArg Fin.val (congrFun p.2 t)⟩ : { q : Fin k → Fin 15 // countsOf q = c }) = p :=
        Subtype.ext hpfun
      refine Sigma.ext hsub ?_
      have h1 : ∀ t (j : { j : Fin k // p0 j = t }), (σ j.1) = (e t j).1 := by
        intro t ⟨j, hj⟩
        subst hj
        rfl
      have hheq : ∀ (p₁ p₂ : { q : Fin k → Fin 15 // countsOf q = c }) (hp12 : p₁ = p₂)
          (e₁ : Π t : Fin 15, { j : Fin k // p0 j = t } ≃ { j : Fin k // p₁.1 j = t })
          (e₂ : Π t : Fin 15, { j : Fin k // p0 j = t } ≃ { j : Fin k // p₂.1 j = t }),
          (∀ t j, (e₁ t j).1 = (e₂ t j).1) → HEq e₁ e₂ := by
        rintro p₁ _ rfl e₁ e₂ hall
        rw [heq_iff_eq]
        funext t
        apply Equiv.ext
        intro j
        exact Subtype.ext (hall t j)
      exact hheq _ p hsub _ e h1
  }
  have hcards := 𝒩                  ePerm
  rw [𝓈                , 𝒯               , 𝒹                 ] at hcards
  have hconst : ∀ p : { q : Fin k → Fin 15 // countsOf q = c },
      𝒦            (Π t : Fin 15, { j : Fin k // p0 j = t } ≃ { j : Fin k // p.1 j = t }) =
        ∏ t : Fin 15, (c t).val.factorial := by
    intro p
    rw [𝓊              ]
    refine 𝓁                 rfl fun t _ => ?_
    have hct1 : 𝒦            { j : Fin k // p0 j = t } = (c t).val := by
      rw [𝒱                   ]
      exact congrArg Fin.val (congrFun hp0 t)
    have hct2 : 𝒦            { j : Fin k // p.1 j = t } = (c t).val := by
      rw [𝒱                   ]
      exact congrArg Fin.val (congrFun p.2 t)
    let f1 := 𝒿                        hct1
    let f2 := 𝒿                        hct2
    have eEq : ({ j : Fin k // p0 j = t } ≃ { j : Fin k // p.1 j = t }) ≃
        Equiv.Perm (Fin (c t).val) := {
      toFun := fun g => f1.symm.trans (g.trans f2)
      invFun := fun g => f1.trans (g.trans f2.symm)
      left_inv := fun g => by ext x; simp
      right_inv := fun g => by ext x; simp
    }
    rw [𝒩                  eEq, 𝓈                , 𝒯               ]
  simp_rw [hconst] at hcards
  rw [𝒸               , 𝒴               , 𝒱                   , smul_eq_mul] at hcards
  exact hcards.symm

/-! ## Part 3a: Reduction from ValidAFinset to ValidB and singleton completions -/

private abbrev BigBlock {k : ℕ} (p : Fin k → Fin 15) : Type :=
  { x : Fin k × Fin 11 // hasBlock (p x.1) x.2 = true }

private abbrev ValidB {k : ℕ} (p : Fin k → Fin 15) (n : ℕ) : Type :=
  { f : BigBlock p → Fin n //
    ∀ x y : BigBlock p, x ≠ y →
      (∃ i : Fin 4, inBlock x.1.2 i = true ∧ inBlock y.1.2 i = true) → f x ≠ f y }

private def singCols {k : ℕ} (p : Fin k → Fin 15) (i : Fin 4) : Finset (Fin k) :=
  𝒞.filter           fun j => isSingleton (p j) i = true

private def nonSingCols {k : ℕ} (p : Fin k → Fin 15) (i : Fin 4) : Finset (Fin k) :=
  𝒞.filter           fun j => isSingleton (p j) i = false

private lemma card_singCols {k : ℕ} (p : Fin k → Fin 15) (i : Fin 4) :
    (singCols p i).card =
      alpha (countsOf p) + (∑ r ∈ singletonPairs i, beta (countsOf p) r) + delta (countsOf p) i := by
  have hfib : (singCols p i).card =
      ∑ t ∈ 𝒞.filter           (fun t : Fin 15 => isSingleton t i = true), (countsOf p t).val := by
    have h := 𝒻                                 (f := p) (s := singCols p i)
      (t := 𝒞.filter           (fun t : Fin 15 => isSingleton t i = true))
      (fun j hj => 𝒜.mpr                 ⟨𝒥               _, (𝒜.mp                 hj).2⟩)
    rw [h]
    refine 𝒰                rfl fun t ht => ?_
    dsimp [countsOf]
    congr 1
    ext j
    simp only [𝒜                , 𝒥              , true_and, singCols]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (𝒜.mp                 ht).2, h⟩⟩
  rw [hfib]
  fin_cases i
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => isSingleton t 0 = true), (countsOf p t).val) =
      alpha (countsOf p) + (∑ r ∈ singletonPairs 0, beta (countsOf p) r) + delta (countsOf p) 0
    rw [filter_sing_0]
    simp only [𝓀                , 𝒽                , 𝒶                   , Fin.isValue,
      Fin.reduceEq, or_self, not_false_eq_true, 𝒾                   , alpha, beta, delta,
      singletonPairs, Matrix.cons_val_zero]
    change (countsOf p 0).val + ((countsOf p 4).val + ((countsOf p 5).val + ((countsOf p 6).val +
      (countsOf p 10).val))) = (countsOf p 0).val + ((countsOf p 4).val + ((countsOf p 5).val +
      (countsOf p 6).val)) + (countsOf p 10).val
    omega
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => isSingleton t 1 = true), (countsOf p t).val) =
      alpha (countsOf p) + (∑ r ∈ singletonPairs 1, beta (countsOf p) r) + delta (countsOf p) 1
    rw [filter_sing_1]
    simp only [𝓀                , 𝒽                , 𝒶                   , Fin.isValue,
      Fin.reduceEq, or_self, not_false_eq_true, 𝒾                   , alpha, beta, delta,
      singletonPairs, Matrix.cons_val_one]
    change (countsOf p 0).val + ((countsOf p 2).val + ((countsOf p 3).val + ((countsOf p 6).val +
      (countsOf p 11).val))) = (countsOf p 0).val + ((countsOf p 2).val + ((countsOf p 3).val +
      (countsOf p 6).val)) + (countsOf p 11).val
    omega
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => isSingleton t 2 = true), (countsOf p t).val) =
      alpha (countsOf p) + (∑ r ∈ singletonPairs 2, beta (countsOf p) r) + delta (countsOf p) 2
    rw [filter_sing_2]
    simp only [𝓀                , 𝒽                , 𝒶                   , Fin.isValue,
      Fin.reduceEq, or_self, not_false_eq_true, 𝒾                   , alpha, beta, delta,
      singletonPairs, Matrix.cons_val_two, Matrix.tail_cons]
    change (countsOf p 0).val + ((countsOf p 1).val + ((countsOf p 3).val + ((countsOf p 5).val +
      (countsOf p 12).val))) = (countsOf p 0).val + ((countsOf p 1).val + ((countsOf p 3).val +
      (countsOf p 5).val)) + (countsOf p 12).val
    omega
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => isSingleton t 3 = true), (countsOf p t).val) =
      alpha (countsOf p) + (∑ r ∈ singletonPairs 3, beta (countsOf p) r) + delta (countsOf p) 3
    rw [filter_sing_3]
    simp only [𝓀                , 𝒽                , 𝒶                   , Fin.isValue,
      Fin.reduceEq, or_self, not_false_eq_true, 𝒾                   , alpha, beta, delta,
      singletonPairs, Matrix.cons_val_three]
    change (countsOf p 0).val + ((countsOf p 1).val + ((countsOf p 2).val + ((countsOf p 4).val +
      (countsOf p 13).val))) = (countsOf p 0).val + ((countsOf p 1).val + ((countsOf p 2).val +
      (countsOf p 4).val)) + (countsOf p 13).val
    omega

private lemma card_singCols_add_nonSingCols {k : ℕ} (p : Fin k → Fin 15) (i : Fin 4) :
    (singCols p i).card + (nonSingCols p i).card = k := by
  have hdisj : Disjoint (singCols p i) (nonSingCols p i) := by
    rw [𝓏                   ]
    intro j hj1 hj2
    have h1 := (𝒜.mp                 hj1).2
    have h2 := (𝒜.mp                 hj2).2
    rw [h1] at h2
    cases h2
  have hunion : singCols p i ∪ nonSingCols p i = 𝒞           := by
    ext j
    simp only [𝓰               , 𝒜                , 𝒥              , true_and, iff_true,
      singCols, nonSingCols]
    cases isSingleton (p j) i <;> simp
  rw [← 𝓱                             hdisj, hunion, 𝒴               , 𝒯               ]

private def usedByRow {k : ℕ} (p : Fin k → Fin 15) {n : ℕ} (f : BigBlock p → Fin n)
    (i : Fin 4) : Finset (Fin n) :=
  (𝒞.filter           fun x : BigBlock p => inBlock x.1.2 i = true).image f

private noncomputable def uniqueBlock (t : Fin 15) (i : Fin 4) (h : isSingleton t i = false) :
    { bk : Fin 11 // hasBlock t bk = true ∧ inBlock bk i = true } :=
  ⟨Classical.choose (nonSingleton_unique_block t i h),
    (Classical.choose_spec (nonSingleton_unique_block t i h)).1⟩

private lemma uniqueBlock_unique (t : Fin 15) (i : Fin 4) (h : isSingleton t i = false)
    (bk : Fin 11) (h1 : hasBlock t bk = true) (h2 : inBlock bk i = true) :
    bk = (uniqueBlock t i h).1 :=
  (Classical.choose_spec (nonSingleton_unique_block t i h)).2 bk ⟨h1, h2⟩

private noncomputable def repRow (bk : Fin 11) : { i : Fin 4 // inBlock bk i = true } :=
  ⟨Classical.choose (inBlock_nonempty bk), Classical.choose_spec (inBlock_nonempty bk)⟩

private lemma card_usedByRow {k : ℕ} (p : Fin k → Fin 15) {n : ℕ} (f : ValidB p n) (i : Fin 4) :
    (usedByRow p f.1 i).card = (nonSingCols p i).card := by
  dsimp [usedByRow]
  have hinj : 𝓆         f.1 (𝒞.filter           fun x : BigBlock p => inBlock x.1.2 i = true) := by
    intro x hx y hy hxy
    by_contra hne
    have hx' := 𝒳.mp              hx
    have hy' := 𝒳.mp              hy
    exact f.2 x y hne ⟨i, (𝒜.mp                 hx').2, (𝒜.mp                 hy').2⟩ hxy
  rw [𝒲                          hinj]
  rw [← 𝒬               , ← 𝒬               ]
  refine 𝒩                  {
    toFun := fun x => ⟨x.1.1.1, by
      have hx := (𝒜.mp                 x.2).2
      dsimp [nonSingCols]
      rw [𝒜                ]
      refine ⟨𝒥               _, ?_⟩
      by_contra hnot
      have hsing : isSingleton (p x.1.1.1) i = true := by
        cases h : isSingleton (p x.1.1.1) i <;> simp_all
      exact (isSingleton_iff_no_block (p x.1.1.1) i).mp hsing ⟨x.1.1.2, x.1.2, hx⟩⟩
    invFun := fun j =>
      have hj : isSingleton (p j.1) i = false := (𝒜.mp                 j.2).2
      let ub := uniqueBlock (p j.1) i hj
      ⟨⟨(j.1, ub.1), ub.2.1⟩, 𝒜.mpr                 ⟨𝒥               _, ub.2.2⟩⟩
    left_inv := fun x => by
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · dsimp
        have hx := (𝒜.mp                 x.2).2
        have hj : isSingleton (p x.1.1.1) i = false := by
          by_contra hnot
          have hsing : isSingleton (p x.1.1.1) i = true := by
            cases h : isSingleton (p x.1.1.1) i <;> simp_all
          exact (isSingleton_iff_no_block (p x.1.1.1) i).mp hsing ⟨x.1.1.2, x.1.2, hx⟩
        exact (uniqueBlock_unique (p x.1.1.1) i hj x.1.1.2 x.1.2 hx).symm
    right_inv := fun j => by
      apply Subtype.ext
      rfl
  }

private lemma card_compl_usedByRow {k : ℕ} (p : Fin k → Fin 15) {n : ℕ} (hk : k ≤ n)
    (f : ValidB p n) (i : Fin 4) :
    𝒦            { a : Fin n // a ∉ usedByRow p f.1 i } = n - k + (singCols p i).card := by
  have h1 : 𝒦            { a : Fin n // a ∉ usedByRow p f.1 i } =
      (𝒞           \ usedByRow p f.1 i).card := by
    rw [← 𝒬               ]
    refine 𝒩                  (Equiv.subtypeEquivRight fun a => by simp)
  rw [h1, 𝓗                , 𝓖                , 𝒴               , 𝒯               ,
    card_usedByRow p f i]
  have hsum := card_singCols_add_nonSingCols p i
  omega

private abbrev SingAssign {k : ℕ} (p : Fin k → Fin 15) (n : ℕ) (f : ValidB p n) : Type :=
  Π i : Fin 4, ({ j : Fin k // j ∈ singCols p i } ↪ { a : Fin n // a ∉ usedByRow p f.1 i })

private noncomputable def validAToB {k : ℕ} (p : Fin k → Fin 15) (n : ℕ)
    (A : { A : Fin 4 → Fin k → Fin n // A ∈ ValidAFinset p n }) : ValidB p n :=
  let hA' := 𝒜.mp                 A.2
  let hrow : ∀ i, 𝒪                  (A.1 i) := (𝒜.mp                 hA'.1).2
  let hcol : ∀ j, respects (fun i => A.1 i j) (p j) := hA'.2
  ⟨fun x => A.1 (repRow x.1.2).1 x.1.1, by
    intro x y hne ⟨i, hxi, hyi⟩ hfeq
    have hAx : A.1 (repRow x.1.2).1 x.1.1 = A.1 i x.1.1 := by
      apply hcol x.1.1
      rw [partOf_iff_block]
      right
      exact ⟨x.1.2, x.2, (repRow x.1.2).2, hxi⟩
    have hAy : A.1 (repRow y.1.2).1 y.1.1 = A.1 i y.1.1 := by
      apply hcol y.1.1
      rw [partOf_iff_block]
      right
      exact ⟨y.1.2, y.2, (repRow y.1.2).2, hyi⟩
    have hcol_ne : x.1.1 ≠ y.1.1 := by
      intro hceq
      apply hne
      have hbk_eq : x.1.2 = y.1.2 := by
        by_contra hbk_ne
        have hdisj := blocks_disjoint_in_part (p x.1.1) x.1.2 y.1.2 x.2
          (hceq ▸ y.2) hbk_ne i
        exact hdisj ⟨hxi, hyi⟩
      exact Subtype.ext (Prod.ext hceq hbk_eq)
    exact hcol_ne (hrow i (hAx.symm.trans (hfeq.trans hAy)))⟩

private noncomputable def validAToSing {k : ℕ} (p : Fin k → Fin 15) (n : ℕ)
    (A : { A : Fin 4 → Fin k → Fin n // A ∈ ValidAFinset p n }) :
    SingAssign p n (validAToB p n A) :=
  fun i => {
    toFun := fun j => ⟨A.1 i j.1, by
      have hA' := 𝒜.mp                 A.2
      have hrow : ∀ i, 𝒪                  (A.1 i) := (𝒜.mp                 hA'.1).2
      have hcol : ∀ j, respects (fun i => A.1 i j) (p j) := hA'.2
      intro hmem
      dsimp [usedByRow] at hmem
      rcases 𝒢.mp                hmem with ⟨x, hx, hxval⟩
      have hx' := (𝒜.mp                 hx).2
      have hAx : (validAToB p n A).1 x = A.1 i x.1.1 := by
        apply hcol x.1.1
        rw [partOf_iff_block]
        right
        exact ⟨x.1.2, x.2, (repRow x.1.2).2, hx'⟩
      have hjeq : x.1.1 = j.1 := hrow i (hAx.symm.trans hxval)
      have hsing : isSingleton (p j.1) i = true := (𝒜.mp                 j.2).2
      exact (isSingleton_iff_no_block (p j.1) i).mp hsing ⟨x.1.2, hjeq ▸ x.2, hx'⟩⟩
    inj' := fun j1 j2 h => by
      have hrow : ∀ i, 𝒪                  (A.1 i) :=
        (𝒜.mp                 (𝒜.mp                 A.2).1).2
      exact Subtype.ext (hrow i (congrArg Subtype.val h))
  }

private noncomputable def sigmaToValidA {k : ℕ} (p : Fin k → Fin 15) (n : ℕ)
    (fg : Σ f : ValidB p n, SingAssign p n f) :
    { A : Fin 4 → Fin k → Fin n // A ∈ ValidAFinset p n } :=
  let f := fg.1
  let g := fg.2
  let A : Fin 4 → Fin k → Fin n := fun i j =>
    if h : isSingleton (p j) i = true then (g i ⟨j, 𝒜.mpr                 ⟨𝒥               _, h⟩⟩).1
    else
      let hs : isSingleton (p j) i = false := by cases h0 : isSingleton (p j) i <;> simp_all
      f.1 ⟨(j, (uniqueBlock (p j) i hs).1), (uniqueBlock (p j) i hs).2.1⟩
  have hrow : ∀ i, 𝒪                  (A i) := by
    intro i j1 j2 heq
    dsimp [A] at heq
    by_cases h1 : isSingleton (p j1) i = true <;> by_cases h2 : isSingleton (p j2) i = true
    · rw [dif_pos h1, dif_pos h2] at heq
      exact congrArg Subtype.val ((g i).inj' (Subtype.ext heq))
    · rw [dif_pos h1, dif_neg h2] at heq
      have hs2 : isSingleton (p j2) i = false := by cases h0 : isSingleton (p j2) i <;> simp_all
      let ub2 := uniqueBlock (p j2) i hs2
      have hnot := (g i ⟨j1, 𝒜.mpr                 ⟨𝒥               _, h1⟩⟩).2
      exfalso
      apply hnot
      exact 𝒢.mpr                ⟨(⟨(j2, ub2.1), ub2.2.1⟩ : BigBlock p),
        𝒜.mpr                 ⟨𝒥               _, ub2.2.2⟩, heq.symm⟩
    · rw [dif_neg h1, dif_pos h2] at heq
      have hs1 : isSingleton (p j1) i = false := by cases h0 : isSingleton (p j1) i <;> simp_all
      let ub1 := uniqueBlock (p j1) i hs1
      have hnot := (g i ⟨j2, 𝒜.mpr                 ⟨𝒥               _, h2⟩⟩).2
      exfalso
      apply hnot
      exact 𝒢.mpr                ⟨(⟨(j1, ub1.1), ub1.2.1⟩ : BigBlock p),
        𝒜.mpr                 ⟨𝒥               _, ub1.2.2⟩, heq⟩
    · rw [dif_neg h1, dif_neg h2] at heq
      have hs1 : isSingleton (p j1) i = false := by cases h0 : isSingleton (p j1) i <;> simp_all
      have hs2 : isSingleton (p j2) i = false := by cases h0 : isSingleton (p j2) i <;> simp_all
      let ub1 := uniqueBlock (p j1) i hs1
      let ub2 := uniqueBlock (p j2) i hs2
      by_contra hjne
      have hne : (⟨(j1, ub1.1), ub1.2.1⟩ : BigBlock p) ≠ ⟨(j2, ub2.1), ub2.2.1⟩ := by
        intro heqx
        exact hjne (congrArg (fun x : BigBlock p => x.1.1) heqx)
      exact f.2 _ _ hne ⟨i, ub1.2.2, ub2.2.2⟩ heq
  have hcol : ∀ j, respects (fun i => A i j) (p j) := by
    intro j i1 i2 hij
    rw [partOf_iff_block] at hij
    rcases hij with rfl | ⟨bk, hbk, hi1, hi2⟩
    · rfl
    · have h1 : isSingleton (p j) i1 = false := by
        by_contra hnot
        have hsing : isSingleton (p j) i1 = true := by cases h0 : isSingleton (p j) i1 <;> simp_all
        exact (isSingleton_iff_no_block (p j) i1).mp hsing ⟨bk, hbk, hi1⟩
      have h2 : isSingleton (p j) i2 = false := by
        by_contra hnot
        have hsing : isSingleton (p j) i2 = true := by cases h0 : isSingleton (p j) i2 <;> simp_all
        exact (isSingleton_iff_no_block (p j) i2).mp hsing ⟨bk, hbk, hi2⟩
      dsimp [A]
      rw [dif_neg (by simp [h1]), dif_neg (by simp [h2])]
      have hub1 : (uniqueBlock (p j) i1 h1).1 = bk :=
        (uniqueBlock_unique (p j) i1 h1 bk hbk hi1).symm
      have hub2 : (uniqueBlock (p j) i2 h2).1 = bk :=
        (uniqueBlock_unique (p j) i2 h2 bk hbk hi2).symm
      exact congrArg f.1 (Subtype.ext (Prod.ext rfl (hub1.trans hub2.symm)))
  ⟨A, 𝒜.mpr                 ⟨𝒜.mpr                 ⟨𝒥               _, hrow⟩, hcol⟩⟩

private noncomputable def equivValidASigma {k : ℕ} (p : Fin k → Fin 15) (n : ℕ) :
    { A : Fin 4 → Fin k → Fin n // A ∈ ValidAFinset p n } ≃
      Σ f : ValidB p n, SingAssign p n f := {
  toFun := fun A => ⟨validAToB p n A, validAToSing p n A⟩
  invFun := sigmaToValidA p n
  left_inv := fun ⟨A, hA⟩ => by
    have hcol : ∀ j, respects (fun i => A i j) (p j) := (𝒜.mp                 hA).2
    apply Subtype.ext
    funext i j
    dsimp only [validAToB, validAToSing, sigmaToValidA]
    by_cases h : isSingleton (p j) i = true
    · rw [dif_pos h]
      rfl
    · have hs : isSingleton (p j) i = false := by cases h0 : isSingleton (p j) i <;> simp_all
      rw [dif_neg h]
      apply hcol j
      rw [partOf_iff_block]
      right
      exact ⟨(uniqueBlock (p j) i hs).1, (uniqueBlock (p j) i hs).2.1,
        (repRow (uniqueBlock (p j) i hs).1).2, (uniqueBlock (p j) i hs).2.2⟩
  right_inv := fun ⟨f, g⟩ => by
    have hf_eq : validAToB p n (sigmaToValidA p n ⟨f, g⟩) = f := by
      ext x
      rcases x with ⟨⟨j, bk⟩, hbk⟩
      dsimp only [validAToB, sigmaToValidA]
      have hns : isSingleton (p j) (repRow bk).1 = false := by
        by_contra hnot
        have hs : isSingleton (p j) (repRow bk).1 = true := by
          cases h0 : isSingleton (p j) (repRow bk).1 <;> simp_all
        exact (isSingleton_iff_no_block _ _).mp hs ⟨bk, hbk, (repRow bk).2⟩
      rw [dif_neg (by simp [hns])]
      have hsub : (⟨(j, (uniqueBlock (p j) (repRow bk).1 hns).1),
          (uniqueBlock (p j) (repRow bk).1 hns).2.1⟩ : BigBlock p) = ⟨(j, bk), hbk⟩ :=
        Subtype.ext (Prod.ext rfl (uniqueBlock_unique _ _ hns bk hbk (repRow bk).2).symm)
      rw [hsub]
    apply Sigma.ext hf_eq
    have hheq : ∀ (f₁ f₂ : ValidB p n) (hf12 : f₁ = f₂)
        (g₁ : SingAssign p n f₁) (g₂ : SingAssign p n f₂),
        (∀ i j, (g₁ i j).1 = (g₂ i j).1) → HEq g₁ g₂ := by
      rintro f₁ _ rfl g₁ g₂ hall
      rw [heq_iff_eq]
      funext i
      apply 𝓇                     
      intro j
      exact Subtype.ext (hall i j)
    refine hheq _ f hf_eq _ g fun i j => ?_
    dsimp only [validAToSing, sigmaToValidA]
    exact dif_pos (𝒜.mp                 j.2).2
}

private lemma card_ValidAFinset_eq {k : ℕ} (p : Fin k → Fin 15) {n : ℕ} (hk : k ≤ n) :
    (ValidAFinset p n).card =
      𝒦            (ValidB p n) *
        ∏ i : Fin 4, (n - k + (singCols p i).card).descFactorial (singCols p i).card := by
  classical
  rw [← 𝒬               , 𝒩                  (equivValidASigma p n), 𝒹                 ]
  have hconst : ∀ f : ValidB p n,
      𝒦            (SingAssign p n f) =
        ∏ i : Fin 4, (n - k + (singCols p i).card).descFactorial (singCols p i).card := by
    intro f
    rw [𝓊              ]
    refine 𝓁                 rfl fun i _ => ?_
    rw [𝓋                        , 𝒬               , card_compl_usedByRow p hk f i]
  simp_rw [hconst]
  rw [𝒸               , 𝒴               , smul_eq_mul, mul_comm]

/-! ## Part 3b: Counting ValidB via matchings -/

private lemma card_matchings_eq {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (U : Finset α) (V : Finset β) (t : ℕ) :
    𝒦            { M : Finset (α × β) //
      (∀ ab ∈ M, ab.1 ∈ U ∧ ab.2 ∈ V) ∧
      (∀ a b1 b2, (a, b1) ∈ M → (a, b2) ∈ M → b1 = b2) ∧
      (∀ a1 a2 b, (a1, b) ∈ M → (a2, b) ∈ M → a1 = a2) ∧
      M.card = t } =
      U.card.choose t * V.card.choose t * t.factorial := by
  classical
  let Target := Σ (A : { A : Finset α // A ∈ U.powersetCard t })
    (B : { B : Finset β // B ∈ V.powersetCard t }),
    ({ a : α // a ∈ A.1 } ≃ { b : β // b ∈ B.1 })
  have e : { M : Finset (α × β) //
      (∀ ab ∈ M, ab.1 ∈ U ∧ ab.2 ∈ V) ∧
      (∀ a b1 b2, (a, b1) ∈ M → (a, b2) ∈ M → b1 = b2) ∧
      (∀ a1 a2 b, (a1, b) ∈ M → (a2, b) ∈ M → a1 = a2) ∧
      M.card = t } ≃ Target := {
    toFun := fun ⟨M, hUV, hf, hb, hcard⟩ =>
      let A : Finset α := M.image Prod.fst
      let B : Finset β := M.image Prod.snd
      have hinj1 : 𝓆         Prod.fst (M : Set (α × β)) := by
        rintro ⟨a1, b1⟩ hx ⟨a2, b2⟩ hy hxy
        dsimp at hxy
        subst hxy
        exact Prod.ext rfl (hf a1 b1 b2 (𝒳.mp              hx) (𝒳.mp              hy))
      have hinj2 : 𝓆         Prod.snd (M : Set (α × β)) := by
        rintro ⟨a1, b1⟩ hx ⟨a2, b2⟩ hy hxy
        dsimp at hxy
        subst hxy
        exact Prod.ext (hb a1 a2 b1 (𝒳.mp              hx) (𝒳.mp              hy)) rfl
      have hA : A ∈ U.powersetCard t := by
        rw [𝒷                      ]
        refine ⟨fun a ha => ?_, by rw [𝒲                          hinj1, hcard]⟩
        rcases 𝒢.mp                ha with ⟨ab, hab, rfl⟩
        exact (hUV ab hab).1
      have hB : B ∈ V.powersetCard t := by
        rw [𝒷                      ]
        refine ⟨fun b hb => ?_, by rw [𝒲                          hinj2, hcard]⟩
        rcases 𝒢.mp                hb with ⟨ab, hab, rfl⟩
        exact (hUV ab hab).2
      have exB : ∀ a : { a : α // a ∈ A }, ∃ b : { b : β // b ∈ B }, (a.1, b.1) ∈ M := by
        intro ⟨a, ha⟩
        rcases 𝒢.mp                ha with ⟨⟨a', b⟩, hab, ha'⟩
        dsimp at ha'
        subst ha'
        exact ⟨⟨b, 𝒢.mpr                ⟨⟨a', b⟩, hab, rfl⟩⟩, hab⟩
      have exA : ∀ b : { b : β // b ∈ B }, ∃ a : { a : α // a ∈ A }, (a.1, b.1) ∈ M := by
        intro ⟨b, hb⟩
        rcases 𝒢.mp                hb with ⟨⟨a, b'⟩, hab, hb'⟩
        dsimp at hb'
        subst hb'
        exact ⟨⟨a, 𝒢.mpr                ⟨⟨a, b'⟩, hab, rfl⟩⟩, hab⟩
      let σ : { a : α // a ∈ A } ≃ { b : β // b ∈ B } := {
        toFun := fun a => Classical.choose (exB a)
        invFun := fun b => Classical.choose (exA b)
        left_inv := fun a => by
          have ha := Classical.choose_spec (exB a)
          have hb1 := Classical.choose_spec (exA (Classical.choose (exB a)))
          exact Subtype.ext (hb _ _ _ hb1 ha)
        right_inv := fun b => by
          have hb1 := Classical.choose_spec (exA b)
          have ha := Classical.choose_spec (exB (Classical.choose (exA b)))
          exact Subtype.ext (hf _ _ _ ha hb1)
      }
      ⟨⟨A, hA⟩, ⟨B, hB⟩, σ⟩
    invFun := fun ⟨A, B, σ⟩ =>
      let M : Finset (α × β) := A.1.attach.image fun a => (a.1, (σ a).1)
      have hA_mem := 𝒷.mp                       A.2
      have hB_mem := 𝒷.mp                       B.2
      ⟨M, by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro ab hab
          rcases 𝒢.mp                hab with ⟨a, _, rfl⟩
          exact ⟨hA_mem.1 a.2, hB_mem.1 (σ a).2⟩
        · intro a b1 b2 h1 h2
          rcases 𝒢.mp                h1 with ⟨a1, _, ha1⟩
          rcases 𝒢.mp                h2 with ⟨a2, _, ha2⟩
          have haeq : a1 = a2 := Subtype.ext ((Prod.ext_iff.mp ha1).1.trans (Prod.ext_iff.mp ha2).1.symm)
          subst haeq
          exact (Prod.ext_iff.mp ha1).2.symm.trans (Prod.ext_iff.mp ha2).2
        · intro a1 a2 b h1 h2
          rcases 𝒢.mp                h1 with ⟨x1, _, hx1⟩
          rcases 𝒢.mp                h2 with ⟨x2, _, hx2⟩
          have hbeq : σ x1 = σ x2 := Subtype.ext ((Prod.ext_iff.mp hx1).2.trans (Prod.ext_iff.mp hx2).2.symm)
          have hxeq : x1 = x2 := σ.injective hbeq
          subst hxeq
          exact (Prod.ext_iff.mp hx1).1.symm.trans (Prod.ext_iff.mp hx2).1
        · have hinj : 𝓆         (fun a : { a : α // a ∈ A.1 } => (a.1, (σ a).1))
              (A.1.attach : Set { a : α // a ∈ A.1 }) := by
            intro x _ y _ hxy
            exact Subtype.ext (Prod.ext_iff.mp hxy).1
          rw [𝒲                          hinj, 𝓴                 , hA_mem.2]⟩
    left_inv := fun ⟨M, hUV, hf, hb, hcard⟩ => by
      ext ⟨a, b⟩
      dsimp
      rw [𝒢               ]
      constructor
      · rintro ⟨x, _, hx⟩
        rcases Prod.ext_iff.mp hx with ⟨rfl, rfl⟩
        have ha : x.1 ∈ M.image Prod.fst := x.2
        have hspec := Classical.choose_spec
          (show ∃ bb : { b : β // b ∈ M.image Prod.snd }, (x.1, bb.1) ∈ M from by
            rcases 𝒢.mp                ha with ⟨⟨a', b'⟩, hab', ha'⟩
            dsimp at ha'
            subst ha'
            exact ⟨⟨b', 𝒢.mpr                ⟨⟨x.1, b'⟩, hab', rfl⟩⟩, hab'⟩)
        exact hspec
      · intro hab
        have ha : a ∈ M.image Prod.fst := 𝒢.mpr                ⟨(a, b), hab, rfl⟩
        refine ⟨⟨a, ha⟩, 𝓉                 _ _, Prod.ext rfl ?_⟩
        have hspec := Classical.choose_spec
          (show ∃ bb : { b : β // b ∈ M.image Prod.snd }, (a, bb.1) ∈ M from by
            rcases 𝒢.mp                ha with ⟨⟨a', b'⟩, hab', ha'⟩
            dsimp at ha'
            rw [ha'] at hab'
            exact ⟨⟨b', 𝒢.mpr                ⟨⟨a, b'⟩, hab', rfl⟩⟩, hab'⟩)
        exact hf a _ b hspec hab
    right_inv := fun ⟨A, B, σ⟩ => by
      let M : Finset (α × β) := A.1.attach.image fun a => (a.1, (σ a).1)
      have hAeq : M.image Prod.fst = A.1 := by
        ext a
        simp only [M, 𝒢               , 𝓉                , true_and]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact x.2
        · intro ha
          exact ⟨(a, (σ ⟨a, ha⟩).1), ⟨⟨a, ha⟩, rfl⟩, rfl⟩
      have hBeq : M.image Prod.snd = B.1 := by
        ext b
        simp only [M, 𝒢               , 𝓉                , true_and]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact (σ x).2
        · intro hb
          exact ⟨((σ.symm ⟨b, hb⟩).1, b), ⟨σ.symm ⟨b, hb⟩, by simp⟩, rfl⟩
      have hAsub : (⟨M.image Prod.fst, by
          rw [hAeq]
          exact A.2⟩ : { X : Finset α // X ∈ U.powersetCard t }) = A :=
        Subtype.ext hAeq
      have hBsub : (⟨M.image Prod.snd, by
          rw [hBeq]
          exact B.2⟩ : { Y : Finset β // Y ∈ V.powersetCard t }) = B :=
        Subtype.ext hBeq
      have hheq : ∀ (A₁ A₂ : { X : Finset α // X ∈ U.powersetCard t }) (hA12 : A₁ = A₂)
          (B₁ B₂ : { Y : Finset β // Y ∈ V.powersetCard t }) (hB12 : B₁ = B₂)
          (σ₁ : { a : α // a ∈ A₁.1 } ≃ { b : β // b ∈ B₁.1 })
          (σ₂ : { a : α // a ∈ A₂.1 } ≃ { b : β // b ∈ B₂.1 }),
          (∀ a1 a2, a1.1 = a2.1 → (σ₁ a1).1 = (σ₂ a2).1) →
          HEq (⟨B₁, σ₁⟩ : Σ B : { Y // Y ∈ V.powersetCard t }, { a // a ∈ A₁.1 } ≃ { b // b ∈ B.1 })
              (⟨B₂, σ₂⟩ : Σ B : { Y // Y ∈ V.powersetCard t }, { a // a ∈ A₂.1 } ≃ { b // b ∈ B.1 }) := by
        rintro A₁ _ rfl B₁ _ rfl σ₁ σ₂ hall
        rw [heq_iff_eq]
        congr 1
        apply Equiv.ext
        intro a
        exact Subtype.ext (hall a a rfl)
      refine Sigma.ext hAsub (hheq _ A hAsub _ B hBsub _ σ fun a1 a2 haeq => ?_)
      dsimp
      have exB : ∃ b : { b : β // b ∈ M.image Prod.snd }, (a1.1, b.1) ∈ M := by
        rcases 𝒢.mp                a1.2 with ⟨⟨a', b'⟩, hab', ha'⟩
        dsimp at ha'
        subst ha'
        exact ⟨⟨b', 𝒢.mpr                ⟨⟨a1.1, b'⟩, hab', rfl⟩⟩, hab'⟩
      have hspec := Classical.choose_spec exB
      rcases 𝒢.mp                hspec with ⟨x, _, hx⟩
      have hx1 : x = a2 := Subtype.ext ((Prod.ext_iff.mp hx).1.trans haeq)
      subst hx1
      exact (Prod.ext_iff.mp hx).2.symm
  }
  rw [𝒩                  e, 𝒹                 ]
  have hconst : ∀ A : { A : Finset α // A ∈ U.powersetCard t },
      𝒦            (Σ B : { B : Finset β // B ∈ V.powersetCard t },
        { a : α // a ∈ A.1 } ≃ { b : β // b ∈ B.1 }) =
        V.card.choose t * t.factorial := by
    intro A
    rw [𝒹                 ]
    have hconstB : ∀ B : { B : Finset β // B ∈ V.powersetCard t },
        𝒦            ({ a : α // a ∈ A.1 } ≃ { b : β // b ∈ B.1 }) = t.factorial := by
      intro B
      have hca : 𝒦            { a : α // a ∈ A.1 } = t := by
        rw [𝒬               ]
        exact (𝒷.mp                       A.2).2
      have hcb : 𝒦            { b : β // b ∈ B.1 } = t := by
        rw [𝒬               ]
        exact (𝒷.mp                       B.2).2
      let fa := 𝒿                        hca
      let fb := 𝒿                        hcb
      have eEq : ({ a : α // a ∈ A.1 } ≃ { b : β // b ∈ B.1 }) ≃ Equiv.Perm (Fin t) := {
        toFun := fun g => fa.symm.trans (g.trans fb)
        invFun := fun g => fa.trans (g.trans fb.symm)
        left_inv := fun g => by ext x; simp
        right_inv := fun g => by ext x; simp
      }
      rw [𝒩                  eEq, 𝓈                , 𝒯               ]
    simp_rw [hconstB, 𝒸               , 𝒴               , 𝒬               , 𝓍                       ,
      smul_eq_mul]
  simp_rw [hconst, 𝒸               , 𝒴               , 𝒬               , 𝓍                       ,
    smul_eq_mul, mul_assoc]

private def U_set {k : ℕ} (p : Fin k → Fin 15) (m : Fin 3) : Finset (BigBlock p) :=
  𝒞.filter           fun x => x.1.2.val = m.val

private def V_set {k : ℕ} (p : Fin k → Fin 15) (m : Fin 3) : Finset (BigBlock p) :=
  𝒞.filter           fun x => x.1.2.val = m.val + 3

private lemma card_U_set {k : ℕ} (p : Fin k → Fin 15) (m : Fin 3) :
    (U_set p m).card = beta (countsOf p) (firstPairs m) + gamma (countsOf p) m := by
  have heq : 𝒦            { x : BigBlock p // x.1.2.val = m.val } =
      𝒦            { j : Fin k // hasBlock (p j) ⟨m.val, by omega⟩ = true } := by
    refine 𝒩                  {
      toFun := fun x => ⟨x.1.1.1, by
        have hm : x.1.1.2 = ⟨m.val, by omega⟩ := Fin.ext x.2
        simpa [hm] using x.1.2⟩
      invFun := fun j => ⟨⟨(j.1, ⟨m.val, by omega⟩), j.2⟩, rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact Fin.ext x.2.symm
      right_inv := fun j => by
        apply Subtype.ext
        rfl
    }
  have hcoe : (U_set p m).card = 𝒦            { x : BigBlock p // x.1.2.val = m.val } := by
    rw [← 𝒬               ]
    exact 𝒩                  (Equiv.subtypeEquivRight fun x =>
      𝒜.trans                 (and_iff_right (𝒥               _)))
  rw [hcoe, heq, 𝒱                   ]
  have hfib : (𝒞.filter           (fun j : Fin k => hasBlock (p j) ⟨m.val, by omega⟩ = true)).card =
      ∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t ⟨m.val, by omega⟩ = true), (countsOf p t).val := by
    have h := 𝒻                                 (f := p)
      (s := 𝒞.filter           (fun j : Fin k => hasBlock (p j) ⟨m.val, by omega⟩ = true))
      (t := 𝒞.filter           (fun t : Fin 15 => hasBlock t ⟨m.val, by omega⟩ = true))
      (fun j hj => 𝒜.mpr                 ⟨𝒥               _, (𝒜.mp                 hj).2⟩)
    rw [h]
    refine 𝒰                rfl fun t ht => ?_
    dsimp [countsOf]
    congr 1
    ext j
    simp only [𝒜                , 𝒥              , true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (𝒜.mp                 ht).2, h⟩⟩
  rw [hfib]
  fin_cases m
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t 0 = true), (countsOf p t).val) =
      beta (countsOf p) (firstPairs 0) + gamma (countsOf p) 0
    rw [filter_hasBlock_U0]
    simp [beta, gamma, firstPairs]
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t 1 = true), (countsOf p t).val) =
      beta (countsOf p) (firstPairs 1) + gamma (countsOf p) 1
    rw [filter_hasBlock_U1]
    simp [beta, gamma, firstPairs]
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t 2 = true), (countsOf p t).val) =
      beta (countsOf p) (firstPairs 2) + gamma (countsOf p) 2
    rw [filter_hasBlock_U2]
    simp [beta, gamma, firstPairs]

private lemma card_V_set {k : ℕ} (p : Fin k → Fin 15) (m : Fin 3) :
    (V_set p m).card = beta (countsOf p) (secondPairs m) + gamma (countsOf p) m := by
  have heq : 𝒦            { x : BigBlock p // x.1.2.val = m.val + 3 } =
      𝒦            { j : Fin k // hasBlock (p j) ⟨m.val + 3, by omega⟩ = true } := by
    refine 𝒩                  {
      toFun := fun x => ⟨x.1.1.1, by
        have hm : x.1.1.2 = ⟨m.val + 3, by omega⟩ := Fin.ext x.2
        simpa [hm] using x.1.2⟩
      invFun := fun j => ⟨⟨(j.1, ⟨m.val + 3, by omega⟩), j.2⟩, rfl⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact Fin.ext x.2.symm
      right_inv := fun j => by
        apply Subtype.ext
        rfl
    }
  have hcoe : (V_set p m).card = 𝒦            { x : BigBlock p // x.1.2.val = m.val + 3 } := by
    rw [← 𝒬               ]
    exact 𝒩                  (Equiv.subtypeEquivRight fun x =>
      𝒜.trans                 (and_iff_right (𝒥               _)))
  rw [hcoe, heq, 𝒱                   ]
  have hfib : (𝒞.filter           (fun j : Fin k => hasBlock (p j) ⟨m.val + 3, by omega⟩ = true)).card =
      ∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t ⟨m.val + 3, by omega⟩ = true), (countsOf p t).val := by
    have h := 𝒻                                 (f := p)
      (s := 𝒞.filter           (fun j : Fin k => hasBlock (p j) ⟨m.val + 3, by omega⟩ = true))
      (t := 𝒞.filter           (fun t : Fin 15 => hasBlock t ⟨m.val + 3, by omega⟩ = true))
      (fun j hj => 𝒜.mpr                 ⟨𝒥               _, (𝒜.mp                 hj).2⟩)
    rw [h]
    refine 𝒰                rfl fun t ht => ?_
    dsimp [countsOf]
    congr 1
    ext j
    simp only [𝒜                , 𝒥              , true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ (𝒜.mp                 ht).2, h⟩⟩
  rw [hfib]
  fin_cases m
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t 3 = true), (countsOf p t).val) =
      beta (countsOf p) (secondPairs 0) + gamma (countsOf p) 0
    rw [filter_hasBlock_V0]
    simp [beta, gamma, secondPairs]
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t 4 = true), (countsOf p t).val) =
      beta (countsOf p) (secondPairs 1) + gamma (countsOf p) 1
    rw [filter_hasBlock_V1]
    simp [beta, gamma, secondPairs]
  · change (∑ t ∈ 𝒞.filter           (fun t : Fin 15 => hasBlock t 5 = true), (countsOf p t).val) =
      beta (countsOf p) (secondPairs 2) + gamma (countsOf p) 2
    rw [filter_hasBlock_V2]
    simp [beta, gamma, secondPairs]

private lemma card_BigBlock {k : ℕ} (p : Fin k → Fin 15) :
    𝒦            (BigBlock p) =
      (∑ i, beta (countsOf p) i) + 2 * (∑ i, gamma (countsOf p) i) +
        (∑ i, delta (countsOf p) i) + epsilon (countsOf p) := by
  have e : BigBlock p ≃ Σ j : Fin k, { bk : Fin 11 // hasBlock (p j) bk = true } := {
    toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
    invFun := fun ⟨j, bk⟩ => ⟨(j, bk.1), bk.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [𝒩                  e, 𝒹                 ]
  have hterm : ∀ j : Fin k,
      𝒦            { bk : Fin 11 // hasBlock (p j) bk = true } = bigWeight (p j) := by
    intro j
    rw [𝒱                   ]
    exact card_blocks_of_part (p j)
  simp_rw [hterm]
  have hfib := 𝓃                               (s := (𝒞           : Finset (Fin k)))
    (t := (𝒞           : Finset (Fin 15))) (g := p) (fun j _ => 𝒥               _)
    (fun j => bigWeight (p j))
  rw [← hfib]
  have hconst : ∀ t : Fin 15,
      (∑ j ∈ 𝒞.filter           (fun j => p j = t), bigWeight (p j)) =
        (countsOf p t).val * bigWeight t := by
    intro t
    have h1 : (∑ j ∈ 𝒞.filter           (fun j => p j = t), bigWeight (p j)) =
        ∑ _j ∈ 𝒞.filter           (fun j => p j = t), bigWeight t := by
      refine 𝒰                rfl fun j hj => ?_
      rw [(𝒜.mp                 hj).2]
    rw [h1, 𝒸               , smul_eq_mul]
    rfl
  simp_rw [hconst]
  rw [sum_fin15_nat]
  change (countsOf p 0).val * 0 + (countsOf p 1).val * 1 + (countsOf p 2).val * 1 +
      (countsOf p 3).val * 1 + (countsOf p 4).val * 1 + (countsOf p 5).val * 1 +
      (countsOf p 6).val * 1 + (countsOf p 7).val * 2 + (countsOf p 8).val * 2 +
      (countsOf p 9).val * 2 + (countsOf p 10).val * 1 + (countsOf p 11).val * 1 +
      (countsOf p 12).val * 1 + (countsOf p 13).val * 1 + (countsOf p 14).val * 1 = _
  rw [finset_univ_fin6, finset_univ_fin3, finset_univ_fin4]
  simp only [𝓀                , 𝒽                , 𝒶                   , Fin.isValue,
    Fin.reduceEq, or_self, not_false_eq_true, 𝒾                   , beta, gamma, delta, epsilon]
  have hb0 : (⟨(0 : Fin 6).val + 1, by omega⟩ : Fin 15) = 1 := rfl
  have hb1 : (⟨(1 : Fin 6).val + 1, by omega⟩ : Fin 15) = 2 := rfl
  have hb2 : (⟨(2 : Fin 6).val + 1, by omega⟩ : Fin 15) = 3 := rfl
  have hb3 : (⟨(3 : Fin 6).val + 1, by omega⟩ : Fin 15) = 4 := rfl
  have hb4 : (⟨(4 : Fin 6).val + 1, by omega⟩ : Fin 15) = 5 := rfl
  have hb5 : (⟨(5 : Fin 6).val + 1, by omega⟩ : Fin 15) = 6 := rfl
  have hg0 : (⟨(0 : Fin 3).val + 7, by omega⟩ : Fin 15) = 7 := rfl
  have hg1 : (⟨(1 : Fin 3).val + 7, by omega⟩ : Fin 15) = 8 := rfl
  have hg2 : (⟨(2 : Fin 3).val + 7, by omega⟩ : Fin 15) = 9 := rfl
  have hd0 : (⟨(0 : Fin 4).val + 10, by omega⟩ : Fin 15) = 10 := rfl
  have hd1 : (⟨(1 : Fin 4).val + 10, by omega⟩ : Fin 15) = 11 := rfl
  have hd2 : (⟨(2 : Fin 4).val + 10, by omega⟩ : Fin 15) = 12 := rfl
  have hd3 : (⟨(3 : Fin 4).val + 10, by omega⟩ : Fin 15) = 13 := rfl
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hg0, hg1, hg2, hd0, hd1, hd2, hd3]
  omega

private def IsValidMatchingFor {k : ℕ} (p : Fin k → Fin 15) (m : Fin 3)
    (M : Finset (BigBlock p × BigBlock p)) : Prop :=
  (∀ ab ∈ M, ab.1 ∈ U_set p m ∧ ab.2 ∈ V_set p m) ∧
  (∀ a b1 b2, (a, b1) ∈ M → (a, b2) ∈ M → b1 = b2) ∧
  (∀ a1 a2 b, (a1, b) ∈ M → (a2, b) ∈ M → a1 = a2)

private abbrev Matching {k : ℕ} (p : Fin k → Fin 15) : Type :=
  Π m : Fin 3, { M : Finset (BigBlock p × BigBlock p) // IsValidMatchingFor p m M }

private def matchingOf {k : ℕ} {p : Fin k → Fin 15} {n : ℕ} (f : ValidB p n) : Matching p :=
  fun m => ⟨(U_set p m ×ˢ V_set p m).filter (fun ab => f.1 ab.1 = f.1 ab.2), by
    refine ⟨?_, ?_, ?_⟩
    · intro ab hab
      exact 𝒵.mp                  (𝒜.mp                 hab).1
    · intro a b1 b2 h1 h2
      have hb1 := (𝒵.mp                  (𝒜.mp                 h1).1).2
      have hb2 := (𝒵.mp                  (𝒜.mp                 h2).1).2
      have heq1 := (𝒜.mp                 h1).2
      have heq2 := (𝒜.mp                 h2).2
      by_contra hne
      have hm1 : b1.1.2 = ⟨m.val + 3, by omega⟩ := Fin.ext (𝒜.mp                 hb1).2
      have hm2 : b2.1.2 = ⟨m.val + 3, by omega⟩ := Fin.ext (𝒜.mp                 hb2).2
      obtain ⟨i, hi⟩ := inBlock_nonempty ⟨m.val + 3, by omega⟩
      exact f.2 b1 b2 hne ⟨i, hm1 ▸ hi, hm2 ▸ hi⟩ (heq1.symm.trans heq2)
    · intro a1 a2 b h1 h2
      have ha1 := (𝒵.mp                  (𝒜.mp                 h1).1).1
      have ha2 := (𝒵.mp                  (𝒜.mp                 h2).1).1
      have heq1 := (𝒜.mp                 h1).2
      have heq2 := (𝒜.mp                 h2).2
      by_contra hne
      have hm1 : a1.1.2 = ⟨m.val, by omega⟩ := Fin.ext (𝒜.mp                 ha1).2
      have hm2 : a2.1.2 = ⟨m.val, by omega⟩ := Fin.ext (𝒜.mp                 ha2).2
      obtain ⟨i, hi⟩ := inBlock_nonempty ⟨m.val, by omega⟩
      exact f.2 a1 a2 hne ⟨i, hm1 ▸ hi, hm2 ▸ hi⟩ (heq1.trans heq2.symm)⟩

private def matchedTargets {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) : Finset (BigBlock p) :=
  𝒞.biUnion           fun m => (M m).1.image Prod.snd

private def repBlocks {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) : Finset (BigBlock p) :=
  𝒞           \ matchedTargets M

private lemma card_matchedTargets {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) :
    (matchedTargets M).card = ∑ m : Fin 3, (M m).1.card := by
  dsimp [matchedTargets]
  rw [𝓳                  ]
  · refine 𝒰                rfl fun m _ => ?_
    have hinj : 𝓆         Prod.snd ((M m).1 : Set (BigBlock p × BigBlock p)) := by
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hxy
      dsimp at hxy
      subst hxy
      exact Prod.ext ((M m).2.2.2 a1 a2 b1 (𝒳.mp              h1) (𝒳.mp              h2)) rfl
    exact 𝒲                          hinj
  · intro m1 _ m2 _ hne
    dsimp [𝓜             ]
    rw [𝓏                   ]
    intro x hx1 hx2
    rcases 𝒢.mp                hx1 with ⟨ab1, hab1, rfl⟩
    rcases 𝒢.mp                hx2 with ⟨ab2, hab2, heq⟩
    have hv1 : ab1.2.1.2.val = m1.val + 3 := (𝒜.mp                 ((M m1).2.1 ab1 hab1).2).2
    have hv2 : ab2.2.1.2.val = m2.val + 3 := (𝒜.mp                 ((M m2).2.1 ab2 hab2).2).2
    rw [← heq] at hv1
    apply hne
    exact Fin.ext (by omega)

private lemma matched_le_BigBlock {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) :
    (∑ m : Fin 3, (M m).1.card) ≤ 𝒦            (BigBlock p) := by
  rw [← card_matchedTargets M, ← 𝒴               ]
  exact 𝓒                   (𝓩                  _)

private lemma card_repBlocks {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) :
    (repBlocks M).card = 𝒦            (BigBlock p) - ∑ m : Fin 3, (M m).1.card := by
  dsimp [repBlocks]
  rw [𝓗                , 𝓖                , 𝒴               , card_matchedTargets M]

private noncomputable def repOf {k : ℕ} {p : Fin k → Fin 15} (M : Matching p)
    (x : BigBlock p) : BigBlock p :=
  if h : ∃ m : Fin 3, ∃ a : BigBlock p, (a, x) ∈ (M m).1
  then Classical.choose (Classical.choose_spec h)
  else x

private lemma repOf_mem_repBlocks {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) (x : BigBlock p) :
    repOf M x ∈ repBlocks M := by
  dsimp [repBlocks, repOf]
  rw [𝓅               ]
  refine ⟨𝒥               _, ?_⟩
  by_cases h : ∃ m : Fin 3, ∃ a : BigBlock p, (a, x) ∈ (M m).1
  · rw [dif_pos h]
    let m := Classical.choose h
    have hm : ∃ a : BigBlock p, (a, x) ∈ (M m).1 := Classical.choose_spec h
    let a := Classical.choose hm
    have ha : (a, x) ∈ (M m).1 := Classical.choose_spec hm
    have haU : a ∈ U_set p m := ((M m).2.1 (a, x) ha).1
    have ha_val : a.1.2.val = m.val := (𝒜.mp                 haU).2
    intro hmem
    rcases 𝓂.mp                  hmem with ⟨m', _, hm'⟩
    rcases 𝒢.mp                hm' with ⟨ab, hab, hbe⟩
    have hbV : ab.2 ∈ V_set p m' := ((M m').2.1 ab hab).2
    have hb_val : ab.2.1.2.val = m'.val + 3 := (𝒜.mp                 hbV).2
    have hbe' : ab.2 = a := hbe
    rw [hbe'] at hb_val
    omega
  · rw [dif_neg h]
    intro hmem
    rcases 𝓂.mp                  hmem with ⟨m', _, hm'⟩
    rcases 𝒢.mp                hm' with ⟨ab, hab, hbe⟩
    exact h ⟨m', ab.1, hbe ▸ hab⟩

private lemma repOf_eq_iff {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) (x y : BigBlock p) :
    repOf M x = repOf M y ↔
      x = y ∨ ∃ m : Fin 3, (x, y) ∈ (M m).1 ∨ (y, x) ∈ (M m).1 := by
  dsimp [repOf]
  by_cases hx : ∃ m : Fin 3, ∃ a : BigBlock p, (a, x) ∈ (M m).1 <;>
    by_cases hy : ∃ m : Fin 3, ∃ a : BigBlock p, (a, y) ∈ (M m).1
  · rw [dif_pos hx, dif_pos hy]
    let mx := Classical.choose hx
    have hmx : ∃ a : BigBlock p, (a, x) ∈ (M mx).1 := Classical.choose_spec hx
    let ax := Classical.choose hmx
    have hax : (ax, x) ∈ (M mx).1 := Classical.choose_spec hmx
    let my := Classical.choose hy
    have hmy : ∃ a : BigBlock p, (a, y) ∈ (M my).1 := Classical.choose_spec hy
    let ay := Classical.choose hmy
    have hay : (ay, y) ∈ (M my).1 := Classical.choose_spec hmy
    change ax = ay ↔ _
    have haxU : ax.1.2.val = mx.val := (𝒜.mp                 ((M mx).2.1 _ hax).1).2
    have hayU : ay.1.2.val = my.val := (𝒜.mp                 ((M my).2.1 _ hay).1).2
    have hxV : x.1.2.val = mx.val + 3 := (𝒜.mp                 ((M mx).2.1 _ hax).2).2
    have hyV : y.1.2.val = my.val + 3 := (𝒜.mp                 ((M my).2.1 _ hay).2).2
    constructor
    · intro hxy
      left
      have haxay : ax.1.2.val = ay.1.2.val := by rw [hxy]
      have hmeq : mx = my := Fin.ext (by omega)
      have hax' : (ax, x) ∈ (M my).1 := by rw [← hmeq]; exact hax
      rw [hxy] at hax'
      exact (M my).2.2.1 ay x y hax' hay
    · rintro (rfl | ⟨m, hxy | hyx⟩)
      · have hmeq : mx = my := Fin.ext (by omega)
        have hax' : (ax, x) ∈ (M my).1 := by rw [← hmeq]; exact hax
        exact (M my).2.2.2 ax ay x hax' hay
      · have hxmU : x.1.2.val = m.val := (𝒜.mp                 ((M m).2.1 _ hxy).1).2
        omega
      · have hymU : y.1.2.val = m.val := (𝒜.mp                 ((M m).2.1 _ hyx).1).2
        omega
  · rw [dif_pos hx, dif_neg hy]
    let mx := Classical.choose hx
    have hmx : ∃ a : BigBlock p, (a, x) ∈ (M mx).1 := Classical.choose_spec hx
    let ax := Classical.choose hmx
    have hax : (ax, x) ∈ (M mx).1 := Classical.choose_spec hmx
    change ax = y ↔ _
    have haxU : ax.1.2.val = mx.val := (𝒜.mp                 ((M mx).2.1 _ hax).1).2
    have hxV : x.1.2.val = mx.val + 3 := (𝒜.mp                 ((M mx).2.1 _ hax).2).2
    constructor
    · intro heq
      right
      exact ⟨mx, Or.inr (heq ▸ hax)⟩
    · rintro (rfl | ⟨m, hxy | hyx⟩)
      · exact False.elim (hy hx)
      · exact False.elim (hy ⟨m, x, hxy⟩)
      · have hymU : y.1.2.val = m.val := (𝒜.mp                 ((M m).2.1 _ hyx).1).2
        have hxmV : x.1.2.val = m.val + 3 := (𝒜.mp                 ((M m).2.1 _ hyx).2).2
        have hmeq : mx = m := Fin.ext (by omega)
        have hax' : (ax, x) ∈ (M m).1 := by rw [← hmeq]; exact hax
        exact (M m).2.2.2 ax y x hax' hyx
  · rw [dif_neg hx, dif_pos hy]
    let my := Classical.choose hy
    have hmy : ∃ a : BigBlock p, (a, y) ∈ (M my).1 := Classical.choose_spec hy
    let ay := Classical.choose hmy
    have hay : (ay, y) ∈ (M my).1 := Classical.choose_spec hmy
    change x = ay ↔ _
    have hayU : ay.1.2.val = my.val := (𝒜.mp                 ((M my).2.1 _ hay).1).2
    have hyV : y.1.2.val = my.val + 3 := (𝒜.mp                 ((M my).2.1 _ hay).2).2
    constructor
    · intro heq
      right
      exact ⟨my, Or.inl (heq.symm ▸ hay)⟩
    · rintro (rfl | ⟨m, hxy | hyx⟩)
      · exact False.elim (hx hy)
      · have hxmU : x.1.2.val = m.val := (𝒜.mp                 ((M m).2.1 _ hxy).1).2
        have hymV : y.1.2.val = m.val + 3 := (𝒜.mp                 ((M m).2.1 _ hxy).2).2
        have hmeq : my = m := Fin.ext (by omega)
        have hay' : (ay, y) ∈ (M m).1 := by rw [← hmeq]; exact hay
        exact ((M m).2.2.2 ay x y hay' hxy).symm
      · exact False.elim (hx ⟨m, y, hyx⟩)
  · rw [dif_neg hx, dif_neg hy]
    constructor
    · intro hxy
      exact Or.inl hxy
    · rintro (hxy | ⟨m, hxy | hyx⟩)
      · exact hxy
      · exact False.elim (hy ⟨m, x, hxy⟩)
      · exact False.elim (hx ⟨m, y, hyx⟩)

private def validBToRep {k : ℕ} {p : Fin k → Fin 15} {n : ℕ} (f : ValidB p n) :
    { x : BigBlock p // x ∈ repBlocks (matchingOf f) } ↪ Fin n := {
  toFun := fun x => f.1 x.1
  inj' := fun x y hxy => by
    by_contra hne
    have hne1 : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hdisj : ∀ i : Fin 4, ¬ (inBlock x.1.1.2 i = true ∧ inBlock y.1.1.2 i = true) := by
      intro i hi
      exact f.2 x.1 y.1 hne1 ⟨i, hi⟩ hxy
    rw [disjoint_blocks_iff] at hdisj
    rcases hdisj with ⟨m, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · have hy_mem : y.1 ∈ matchedTargets (matchingOf f) := by
        dsimp [matchedTargets]
        refine 𝓂.mpr                  ⟨m, 𝒥               _, 𝒢.mpr                ⟨(x.1, y.1), ?_, rfl⟩⟩
        exact 𝒜.mpr                 ⟨𝒵.mpr                 
          ⟨𝒜.mpr                 ⟨𝒥               _, hx⟩,
           𝒜.mpr                 ⟨𝒥               _, hy⟩⟩, hxy⟩
      exact (𝓅.mp                y.2).2 hy_mem
    · have hx_mem : x.1 ∈ matchedTargets (matchingOf f) := by
        dsimp [matchedTargets]
        refine 𝓂.mpr                  ⟨m, 𝒥               _, 𝒢.mpr                ⟨(y.1, x.1), ?_, rfl⟩⟩
        exact 𝒜.mpr                 ⟨𝒵.mpr                 
          ⟨𝒜.mpr                 ⟨𝒥               _, hy⟩,
           𝒜.mpr                 ⟨𝒥               _, hx⟩⟩, hxy.symm⟩
      exact (𝓅.mp                x.2).2 hx_mem
}

private noncomputable def repToValidB {k : ℕ} {p : Fin k → Fin 15} {n : ℕ}
    (Mg : Σ M : Matching p, ({ x : BigBlock p // x ∈ repBlocks M } ↪ Fin n)) : ValidB p n :=
  let M := Mg.1
  let g := Mg.2
  ⟨fun x => g ⟨repOf M x, repOf_mem_repBlocks M x⟩, by
    intro x y hne ⟨i, hi1, hi2⟩ hfeq
    have hreq : repOf M x = repOf M y := congrArg Subtype.val (g.injective hfeq)
    rw [repOf_eq_iff] at hreq
    rcases hreq with rfl | ⟨m, hxy | hyx⟩
    · exact hne rfl
    · have hxU : x.1.2.val = m.val := (𝒜.mp                 ((M m).2.1 _ hxy).1).2
      have hyV : y.1.2.val = m.val + 3 := (𝒜.mp                 ((M m).2.1 _ hxy).2).2
      exact ((disjoint_blocks_iff x.1.2 y.1.2).mpr ⟨m, Or.inl ⟨hxU, hyV⟩⟩) i ⟨hi1, hi2⟩
    · have hyU : y.1.2.val = m.val := (𝒜.mp                 ((M m).2.1 _ hyx).1).2
      have hxV : x.1.2.val = m.val + 3 := (𝒜.mp                 ((M m).2.1 _ hyx).2).2
      exact ((disjoint_blocks_iff x.1.2 y.1.2).mpr ⟨m, Or.inr ⟨hxV, hyU⟩⟩) i ⟨hi1, hi2⟩⟩

private lemma validBToRep_apply {k : ℕ} {p : Fin k → Fin 15} {n : ℕ} (f : ValidB p n)
    (x : { x : BigBlock p // x ∈ repBlocks (matchingOf f) }) :
    validBToRep f x = f.1 x.1 := rfl

private lemma repToValidB_apply {k : ℕ} {p : Fin k → Fin 15} {n : ℕ}
    (M : Matching p) (g : { x : BigBlock p // x ∈ repBlocks M } ↪ Fin n) (x : BigBlock p) :
    (repToValidB ⟨M, g⟩).1 x = g ⟨repOf M x, repOf_mem_repBlocks M x⟩ := rfl

private lemma sigma_matching_ext {k : ℕ} {p : Fin k → Fin 15} {n : ℕ}
    {M₁ M₂ : Matching p} (hM : M₁ = M₂)
    (g₁ : { x : BigBlock p // x ∈ repBlocks M₁ } ↪ Fin n)
    (g₂ : { x : BigBlock p // x ∈ repBlocks M₂ } ↪ Fin n)
    (hall : ∀ x1 x2, x1.1 = x2.1 → g₁ x1 = g₂ x2) :
    (⟨M₁, g₁⟩ : Σ M : Matching p, { x : BigBlock p // x ∈ repBlocks M } ↪ Fin n) = ⟨M₂, g₂⟩ := by
  subst hM
  congr 1
  apply 𝓇                     
  intro x
  exact hall x x rfl

private lemma equivValidBMatching_left_inv {k : ℕ} (p : Fin k → Fin 15) (n : ℕ) (f : ValidB p n) :
    repToValidB ⟨matchingOf f, validBToRep f⟩ = f := by
  apply Subtype.ext
  funext x
  rw [repToValidB_apply, validBToRep_apply]
  have hrep : repOf (matchingOf f) x = x ∨
      ∃ m : Fin 3, (repOf (matchingOf f) x, x) ∈ (matchingOf f m).1 := by
    dsimp [repOf]
    split_ifs with h
    · exact Or.inr ⟨Classical.choose h, Classical.choose_spec (Classical.choose_spec h)⟩
    · exact Or.inl rfl
  rcases hrep with h | ⟨m, hm⟩
  · exact congrArg f.1 h
  · exact (𝒜.mp                 hm).2

private lemma equivValidBMatching_right_inv {k : ℕ} (p : Fin k → Fin 15) (n : ℕ)
    (Mg : Σ M : Matching p, ({ x : BigBlock p // x ∈ repBlocks M } ↪ Fin n)) :
    (⟨matchingOf (repToValidB Mg), validBToRep (repToValidB Mg)⟩ :
      Σ M : Matching p, ({ x : BigBlock p // x ∈ repBlocks M } ↪ Fin n)) = Mg := by
  rcases Mg with ⟨M, g⟩
  have hMeq : matchingOf (repToValidB ⟨M, g⟩) = M := by
    funext m
    ext ⟨a, b⟩
    dsimp only [matchingOf]
    rw [𝒜                , 𝒵                 , repToValidB_apply, repToValidB_apply]
    constructor
    · rintro ⟨⟨haU, hbV⟩, heq⟩
      have hreq : repOf M a = repOf M b := congrArg Subtype.val (g.injective heq)
      rw [repOf_eq_iff] at hreq
      have ha_val : a.1.2.val = m.val := (𝒜.mp                 haU).2
      have hb_val : b.1.2.val = m.val + 3 := (𝒜.mp                 hbV).2
      rcases hreq with rfl | ⟨m', hab | hba⟩
      · omega
      · have hm' : a.1.2.val = m'.val := (𝒜.mp                 ((M m').2.1 _ hab).1).2
        have hmeq : m = m' := Fin.ext (by omega)
        exact hmeq ▸ hab
      · have hm' : b.1.2.val = m'.val := (𝒜.mp                 ((M m').2.1 _ hba).1).2
        omega
    · intro hab
      refine ⟨(M m).2.1 (a, b) hab, ?_⟩
      have hreq : repOf M a = repOf M b := (repOf_eq_iff M a b).mpr (Or.inr ⟨m, Or.inl hab⟩)
      exact congrArg g (Subtype.ext hreq)
  refine sigma_matching_ext hMeq _ g fun x1 x2 hx => ?_
  rw [validBToRep_apply, repToValidB_apply]
  have h1 : repOf M x1.1 = x1.1 := by
    dsimp [repOf]
    split_ifs with h
    · exfalso
      rcases h with ⟨m, a, ha⟩
      have hxmem : x1.1 ∈ matchedTargets M :=
        𝓂.mpr                  ⟨m, 𝒥               _, 𝒢.mpr                ⟨(a, x1.1), ha, rfl⟩⟩
      rw [hx] at hxmem
      exact (𝓅.mp                x2.2).2 hxmem
    · rfl
  exact congrArg g (Subtype.ext (h1.trans hx))

private noncomputable def equivValidBMatching {k : ℕ} (p : Fin k → Fin 15) (n : ℕ) :
    ValidB p n ≃ Σ M : Matching p, ({ x : BigBlock p // x ∈ repBlocks M } ↪ Fin n) := {
  toFun := fun f => ⟨matchingOf f, validBToRep f⟩
  invFun := repToValidB
  left_inv := equivValidBMatching_left_inv p n
  right_inv := equivValidBMatching_right_inv p n
}

private noncomputable def thetaOf {k : ℕ} {p : Fin k → Fin 15} (M : Matching p) :
    Fin 3 → Fin (k + 1) :=
  fun m => ⟨(M m).1.card, by
    have hinj : 𝓆         Prod.fst ((M m).1 : Set (BigBlock p × BigBlock p)) := by
      rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 hxy
      dsimp at hxy
      subst hxy
      exact Prod.ext rfl ((M m).2.2.1 a1 b1 b2 (𝒳.mp              h1) (𝒳.mp              h2))
    have hle1 : (M m).1.card ≤ (U_set p m).card := by
      rw [← 𝒲                          hinj]
      refine 𝓒                   fun a ha => ?_
      rcases 𝒢.mp                ha with ⟨ab, hab, rfl⟩
      exact ((M m).2.1 ab hab).1
    have hle2 : (U_set p m).card ≤ k := by
      have hinjU : 𝓆         (fun x : BigBlock p => x.1.1) (U_set p m) := by
        intro x hx y hy hxy
        have hx' := (𝒜.mp                 (𝒳.mp              hx)).2
        have hy' := (𝒜.mp                 (𝒳.mp              hy)).2
        exact Subtype.ext (Prod.ext hxy (Fin.ext (hx'.trans hy'.symm)))
      calc (U_set p m).card
          = ((U_set p m).image (fun x : BigBlock p => x.1.1)).card :=
            (𝒲                          hinjU).symm
        _ ≤ 𝒦            (Fin k) := 𝓑                   _
        _ = k := 𝒯                k
    omega⟩

private abbrev SizedMatching {k : ℕ} (p : Fin k → Fin 15) (m : Fin 3) (t : ℕ) : Type :=
  { M_m : Finset (BigBlock p × BigBlock p) //
    (∀ ab ∈ M_m, ab.1 ∈ U_set p m ∧ ab.2 ∈ V_set p m) ∧
    (∀ a b1 b2, (a, b1) ∈ M_m → (a, b2) ∈ M_m → b1 = b2) ∧
    (∀ a1 a2 b, (a1, b) ∈ M_m → (a2, b) ∈ M_m → a1 = a2) ∧
    M_m.card = t }

private noncomputable instance sizedMatchingFintype {k : ℕ} (p : Fin k → Fin 15)
    (m : Fin 3) (t : ℕ) : Fintype (SizedMatching p m t) := by
  classical
  exact Subtype.fintype _

private lemma card_ValidB_eq {k : ℕ} (p : Fin k → Fin 15) (n : ℕ) :
    𝒦            (ValidB p n) =
      ∑ θ : Fin 3 → Fin (k + 1),
        if (∑ m : Fin 3, (θ m).val) ≤ 𝒦            (BigBlock p) then
          (∏ m : Fin 3,
            (U_set p m).card.choose (θ m).val *
              (V_set p m).card.choose (θ m).val *
              (θ m).val.factorial) *
            n.descFactorial (𝒦            (BigBlock p) - ∑ m : Fin 3, (θ m).val)
        else 0 := by
  classical
  rw [𝒩                  (equivValidBMatching p n), 𝒹                 ]
  have hterm : ∀ M : Matching p,
      𝒦            ({ x : BigBlock p // x ∈ repBlocks M } ↪ Fin n) =
        n.descFactorial (𝒦            (BigBlock p) - ∑ m : Fin 3, (thetaOf M m).val) := by
    intro M
    rw [𝓋                        , 𝒬               , card_repBlocks M, 𝒯               ]
    rfl
  simp_rw [hterm]
  have hfib := 𝓃                               (s := (𝒞           : Finset (Matching p)))
    (t := (𝒞           : Finset (Fin 3 → Fin (k + 1)))) (g := thetaOf)
    (fun M _ => 𝒥               _)
    (fun M => n.descFactorial (𝒦            (BigBlock p) - ∑ m : Fin 3, (thetaOf M m).val))
  rw [← hfib]
  refine 𝒰                rfl fun θ _ => ?_
  by_cases hle : (∑ m : Fin 3, (θ m).val) ≤ 𝒦            (BigBlock p)
  · rw [if_pos hle]
    have hconst : ∀ M ∈ 𝒞.filter           (fun M : Matching p => thetaOf M = θ),
        n.descFactorial (𝒦            (BigBlock p) - ∑ m : Fin 3, (thetaOf M m).val) =
          n.descFactorial (𝒦            (BigBlock p) - ∑ m : Fin 3, (θ m).val) := by
      intro M hM
      rw [(𝒜.mp                 hM).2]
    rw [𝒰                rfl hconst, 𝒸               , smul_eq_mul]
    congr 1
    rw [← 𝒬               ]
    have eMatch : { M : Matching p // M ∈ 𝒞.filter           (fun M : Matching p => thetaOf M = θ) } ≃
        Π m : Fin 3, SizedMatching p m (θ m).val := {
      toFun := fun ⟨M, hM⟩ m => ⟨(M m).1, by
        refine ⟨(M m).2.1, (M m).2.2.1, (M m).2.2.2, ?_⟩
        exact congrArg Fin.val (congrFun (𝒜.mp                 hM).2 m)⟩
      invFun := fun f =>
        ⟨fun m => ⟨(f m).1, ⟨(f m).2.1, (f m).2.2.1, (f m).2.2.2.1⟩⟩,
          𝒜.mpr                 ⟨𝒥               _, by
            funext m
            apply Fin.ext
            exact (f m).2.2.2.2⟩⟩
      left_inv := fun ⟨M, hM⟩ => rfl
      right_inv := fun f => rfl
    }
    rw [𝒩                  eMatch, 𝓊              ]
    refine 𝓁                 rfl fun m _ => ?_
    convert card_matchings_eq (U_set p m) (V_set p m) (θ m).val
  · rw [if_neg hle]
    have hempty : 𝒞.filter           (fun M : Matching p => thetaOf M = θ) = ∅ := by
      rw [𝓌                         ]
      intro M _ heq
      apply hle
      rw [← heq]
      exact matched_le_BigBlock M
    rw [hempty, 𝓘               ]

/-! ## Part 4: Rational algebraic assembly -/

private lemma descFactorial_mul_sub_factorial :
    ∀ (b a : ℕ), b ≤ a → a.descFactorial b * (a - b).factorial = a.factorial := by
  intro b
  induction b with
  | zero =>
    intro a _
    simp
  | succ b ih =>
    intro a hba
    cases a with
    | zero => omega
    | succ a =>
      have hba' : b ≤ a := Nat.le_of_succ_le_succ hba
      rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ_eq_sub, mul_assoc, ih a hba',
        Nat.factorial_succ]

private lemma descFactorial_cast_rat {a b : ℕ} (h : b ≤ a) :
    ((a.descFactorial b : ℕ) : ℚ) = (a.factorial : ℚ) / ((a - b).factorial : ℚ) := by
  have hmul : ((a.descFactorial b : ℕ) : ℚ) * ((a - b).factorial : ℚ) = (a.factorial : ℚ) := by
    exact_mod_cast descFactorial_mul_sub_factorial b a h
  have hne : ((a - b).factorial : ℚ) ≠ 0 := 𝓚.mpr                (𝓓                     _)
  exact eq_div_of_mul_eq hne hmul

private lemma ValidAFinset_card_rat {k : ℕ} (p : Fin k → Fin 15) {n : ℕ} (hk : k ≤ n) :
    ((ValidAFinset p n).card : ℚ) =
      ((n.factorial : ℚ) / ((n - k).factorial : ℚ) ^ 4) *
        innerFactor n k (countsOf p) * (rowFactor n k (countsOf p) : ℚ) := by
  rw [card_ValidAFinset_eq p hk, Nat.cast_mul, card_ValidB_eq p n]
  have hrow : ((∏ i : Fin 4, (n - k + (singCols p i).card).descFactorial (singCols p i).card : ℕ) : ℚ) =
      (rowFactor n k (countsOf p) : ℚ) / ((n - k).factorial : ℚ) ^ 4 := by
    rw [Nat.cast_prod]
    have hterm : ∀ i : Fin 4,
        (((n - k + (singCols p i).card).descFactorial (singCols p i).card : ℕ) : ℚ) =
          ((n - k + alpha (countsOf p) + (∑ j ∈ singletonPairs i, beta (countsOf p) j) +
            delta (countsOf p) i).factorial : ℚ) / ((n - k).factorial : ℚ) := by
      intro i
      have hsi : (singCols p i).card ≤ n - k + (singCols p i).card := Nat.le_add_left _ _
      rw [descFactorial_cast_rat hsi, Nat.add_sub_cancel, card_singCols p i]
      have harg : n - k + (alpha (countsOf p) + (∑ r ∈ singletonPairs i, beta (countsOf p) r) +
          delta (countsOf p) i) =
          n - k + alpha (countsOf p) + (∑ j ∈ singletonPairs i, beta (countsOf p) j) +
            delta (countsOf p) i := by
        omega
      rw [harg]
    simp_rw [hterm, 𝓯                      , 𝓔                , 𝒴               , 𝒯               ]
    congr 1
    dsimp [rowFactor]
    push_cast
    rfl
  have hinner : ((∑ θ : Fin 3 → Fin (k + 1),
      if (∑ m : Fin 3, (θ m).val) ≤ 𝒦            (BigBlock p) then
        (∏ m : Fin 3,
          (U_set p m).card.choose (θ m).val *
            (V_set p m).card.choose (θ m).val *
            (θ m).val.factorial) *
          n.descFactorial (𝒦            (BigBlock p) - ∑ m : Fin 3, (θ m).val)
      else 0 : ℕ) : ℚ) = (n.factorial : ℚ) * innerFactor n k (countsOf p) := by
    rw [𝓛           ]
    dsimp [innerFactor]
    rw [𝓙             ]
    refine 𝒰                rfl fun θ _ => ?_
    rw [card_BigBlock p]
    set q0 := (∑ i, beta (countsOf p) i) + 2 * (∑ i, gamma (countsOf p) i) +
      (∑ i, delta (countsOf p) i) + epsilon (countsOf p)
    set matched := ∑ m : Fin 3, (θ m).val
    by_cases h1 : matched ≤ q0
    · by_cases h2 : q0 - matched ≤ n
      · rw [if_pos h1, if_pos ⟨h1, h2⟩]
        push_cast
        simp_rw [card_U_set, card_V_set]
        rw [descFactorial_cast_rat h2]
        ring
      · rw [if_pos h1, if_neg (fun h => h2 h.2)]
        have hlt : n < q0 - matched := Nat.lt_of_not_le h2
        rw [Nat.descFactorial_of_lt hlt, mul_zero, 𝓎            , mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 h.1), 𝓎            , mul_zero]
  rw [hrow, hinner]
  ring

end OMA.P_mo_41345

open OMA.P_mo_41345
open OMA.S_mo_41345

theorem OMA.solution : type_of% @OMA.S_mo_41345.main := by
  intro n k hk
  have hlat_q : ((latinRectangles n k).card : ℚ) =
      ∑ p : Fin k → Fin 15,
        ((∏ j : Fin k, mobiusCoeff (p j) : ℤ) : ℚ) * ((ValidAFinset p n).card : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) (card_latinRectangles_eq_sum n k)
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h
  rw [hlat_q]
  simp_rw [prod_mobius_countsOf, ValidAFinset_card_rat _ hk]
  have hfib := 𝓃                               (s := (𝒞           : Finset (Fin k → Fin 15)))
    (t := (𝒞           : Finset (Counts k))) (g := countsOf)
    (fun p _ => 𝒥               _)
    (fun p =>
      (((-1 : ℤ) ^ ((∑ i, beta (countsOf p) i) + epsilon (countsOf p)) *
          (2 : ℤ) ^ (∑ i, delta (countsOf p) i) * (6 : ℤ) ^ epsilon (countsOf p) : ℤ) : ℚ) *
        (((n.factorial : ℚ) / ((n - k).factorial : ℚ) ^ 4) *
          innerFactor n k (countsOf p) * (rowFactor n k (countsOf p) : ℚ)))
  rw [← hfib]
  dsimp [correctedCount]
  rw [𝓙             ]
  refine 𝒰                rfl fun c _ => ?_
  by_cases hc : (∑ j : Fin 15, (c j).val) = k
  · rw [if_pos hc]
    have hconst : ∀ p ∈ 𝒞.filter           (fun p : Fin k → Fin 15 => countsOf p = c),
        (((-1 : ℤ) ^ ((∑ i, beta (countsOf p) i) + epsilon (countsOf p)) *
            (2 : ℤ) ^ (∑ i, delta (countsOf p) i) * (6 : ℤ) ^ epsilon (countsOf p) : ℤ) : ℚ) *
          (((n.factorial : ℚ) / ((n - k).factorial : ℚ) ^ 4) *
            innerFactor n k (countsOf p) * (rowFactor n k (countsOf p) : ℚ)) =
          (((-1 : ℤ) ^ ((∑ i, beta c i) + epsilon c) *
              (2 : ℤ) ^ (∑ i, delta c i) * (6 : ℤ) ^ epsilon c : ℤ) : ℚ) *
            (((n.factorial : ℚ) / ((n - k).factorial : ℚ) ^ 4) *
              innerFactor n k c * (rowFactor n k c : ℚ)) := by
      intro p hp
      rw [(𝒜.mp                 hp).2]
    rw [𝒰                rfl hconst, 𝒸               , nsmul_eq_mul]
    have hcard_q : ((𝒞.filter           (fun p : Fin k → Fin 15 => countsOf p = c)).card : ℚ) =
        (k.factorial : ℚ) / (∏ j : Fin 15, ((c j).val.factorial : ℚ)) := by
      have hmul : ((𝒞.filter           (fun p : Fin k → Fin 15 => countsOf p = c)).card : ℚ) *
          (∏ j : Fin 15, ((c j).val.factorial : ℚ)) = (k.factorial : ℚ) := by
        exact_mod_cast card_fiber_countsOf c hc
      have hne : (∏ j : Fin 15, ((c j).val.factorial : ℚ)) ≠ 0 := by
        rw [𝓬                      ]
        intro j _
        exact 𝓚.mpr                (𝓓                     _)
      exact eq_div_of_mul_eq hne hmul
    rw [hcard_q]
    push_cast
    ring
  · rw [if_neg hc]
    have hempty : 𝒞.filter           (fun p : Fin k → Fin 15 => countsOf p = c) = ∅ := by
      rw [𝓌                         ]
      intro p _ heq
      apply hc
      rw [← heq]
      exact countsOf_sum p
    rw [hempty, 𝓘               , mul_zero]
