import OMAStatements.S_mo_384280
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_mo_384280

open OMA.S_mo_384280 Filter

/-! ### Section 1: Combinatorics of the Young-Fibonacci lattice `𝕐𝔽` -/

def digitEq : Digit → Digit → Bool
  | Digit.one, Digit.one => true
  | Digit.two, Digit.two => true
  | _, _ => false

lemma digitEq_iff (a b : Digit) : digitEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [digitEq]

def wordEq : FibWord → FibWord → Bool
  | [], [] => true
  | a :: u, b :: v => digitEq a b && wordEq u v
  | _, _ => false

lemma wordEq_iff : ∀ u v : FibWord, wordEq u v = true ↔ u = v
  | [], [] => by simp [wordEq]
  | [], _ :: _ => by simp [wordEq]
  | _ :: _, [] => by simp [wordEq]
  | a :: u, b :: v => by simp [wordEq, digitEq_iff, wordEq_iff u v]

/-- Duplicate-free list of upper covers of `u` in `𝕐𝔽`. -/
def coverList : FibWord → List FibWord
  | [] => [[Digit.one]]
  | Digit.one :: u => [Digit.one :: Digit.one :: u, Digit.two :: u]
  | Digit.two :: u => (Digit.one :: Digit.two :: u) :: (coverList u).map (Digit.two :: ·)

lemma mem_coverList_iff : ∀ u w : FibWord, w ∈ coverList u ↔ Covers u w
  | [], w => by
    simp only [coverList, List.mem_singleton]
    refine ⟨fun h => h ▸ Covers.prepend_one [], fun h => ?_⟩
    cases h; rfl
  | Digit.one :: u, w => by
    simp only [coverList, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, fun h => ?_⟩
    · rintro (rfl | rfl)
      · exact Covers.prepend_one _
      · exact Covers.one_to_two _
    · cases h with
      | prepend_one => exact Or.inl rfl
      | one_to_two => exact Or.inr rfl
  | Digit.two :: u, w => by
    simp only [coverList, List.mem_cons, List.mem_map]
    refine ⟨?_, fun h => ?_⟩
    · rintro (rfl | ⟨w', hw', rfl⟩)
      · exact Covers.prepend_one _
      · exact Covers.two_step ((mem_coverList_iff u w').mp hw')
    · cases h with
      | prepend_one => exact Or.inl rfl
      | two_step h' => exact Or.inr ⟨_, (mem_coverList_iff u _).mpr h', rfl⟩

lemma coverList_nodup : ∀ u : FibWord, (coverList u).Nodup
  | [] => by simp [coverList]
  | Digit.one :: u => by simp [coverList]
  | Digit.two :: u => by
    rw [coverList, List.nodup_cons]
    refine ⟨?_, (coverList_nodup u).map (fun _ _ h => List.cons.inj h |>.2)⟩
    simp

lemma covers_wordLen {u w : FibWord} (h : Covers u w) : wordLen w = wordLen u + 1 := by
  induction h with
  | prepend_one u => simp [wordLen]; omega
  | one_to_two u => simp [wordLen]; omega
  | two_step _ ih => simp [wordLen]; omega

lemma covers_one_right_iff (u t : FibWord) : Covers u (Digit.one :: t) ↔ u = t := by
  refine ⟨fun h => ?_, fun h => h ▸ Covers.prepend_one t⟩
  cases h; rfl

lemma covers_one_two_iff (y t : FibWord) :
    Covers (Digit.one :: y) (Digit.two :: t) ↔ y = t := by
  refine ⟨fun h => ?_, fun h => h ▸ Covers.one_to_two t⟩
  cases h; rfl

lemma covers_two_two_iff (x t : FibWord) :
    Covers (Digit.two :: x) (Digit.two :: t) ↔ Covers x t := by
  refine ⟨fun h => ?_, Covers.two_step⟩
  cases h with
  | two_step h' => exact h'

/-- Duplicate-free enumeration of the `n`-th rank `𝕐𝔽_n = {u ∈ 𝕐𝔽 | wordLen u = n}`. -/
def wordsOfLen : ℕ → List FibWord
  | 0 => [[]]
  | 1 => [[Digit.one]]
  | n + 2 => (wordsOfLen (n + 1)).map (Digit.one :: ·) ++ (wordsOfLen n).map (Digit.two :: ·)

lemma mem_wordsOfLen_iff : ∀ (n : ℕ) (u : FibWord), u ∈ wordsOfLen n ↔ wordLen u = n
  | 0, [] => by simp [wordsOfLen, wordLen]
  | 0, Digit.one :: _ => by simp [wordsOfLen, wordLen]
  | 0, Digit.two :: _ => by simp [wordsOfLen, wordLen]
  | 1, [] => by simp [wordsOfLen, wordLen]
  | 1, [Digit.one] => by simp [wordsOfLen, wordLen]
  | 1, Digit.one :: Digit.one :: _ => by simp [wordsOfLen, wordLen]
  | 1, Digit.one :: Digit.two :: _ => by simp [wordsOfLen, wordLen]
  | 1, Digit.two :: _ => by simp [wordsOfLen, wordLen]; omega
  | n + 2, [] => by simp [wordsOfLen, wordLen]
  | n + 2, Digit.one :: u => by
    simp [wordsOfLen, wordLen, mem_wordsOfLen_iff (n + 1) u]; omega
  | n + 2, Digit.two :: u => by
    simp [wordsOfLen, wordLen, mem_wordsOfLen_iff n u]; omega

lemma wordsOfLen_nodup : ∀ n : ℕ, (wordsOfLen n).Nodup
  | 0 => by simp [wordsOfLen]
  | 1 => by simp [wordsOfLen]
  | n + 2 => by
    rw [wordsOfLen, List.nodup_append]
    refine ⟨(wordsOfLen_nodup (n + 1)).map (fun _ _ h => (List.cons.inj h).2),
      (wordsOfLen_nodup n).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb hab
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    cases hab

/-! ### Section 2: Saturated chains and `chainCount` -/

lemma isSatChain_wordLen :
    ∀ {c : List FibWord} {u v : FibWord},
      IsSatChain u v c → wordLen u + c.length = wordLen v
  | [], u, v, h => by subst h; simp
  | w :: rest, u, v, ⟨hc, hr⟩ => by
    have h1 := covers_wordLen hc
    have h2 := isSatChain_wordLen hr
    simp only [List.length_cons]
    omega

/-- Explicit duplicate-free list of all saturated chains of `k` steps from `u` to `v`. -/
def satChains : ℕ → FibWord → FibWord → List (List FibWord)
  | 0, u, v => if wordEq u v then [[]] else []
  | k + 1, u, v => (coverList u).flatMap fun w => (satChains k w v).map (w :: ·)

lemma mem_satChains_iff :
    ∀ (k : ℕ) (u v : FibWord) (c : List FibWord),
      c ∈ satChains k u v ↔ c.length = k ∧ IsSatChain u v c
  | 0, u, v, [] => by
    by_cases h : wordEq u v = true
    · have he : u = v := (wordEq_iff u v).mp h
      subst he
      simp [satChains, h, IsSatChain]
    · have hne : u ≠ v := fun he => h ((wordEq_iff u v).mpr he)
      have hf : wordEq u v = false := Bool.eq_false_iff.mpr h
      simp [satChains, hf, IsSatChain, hne]
  | 0, u, v, _ :: _ => by
    cases h : wordEq u v <;> simp [satChains, h]
  | k + 1, u, v, [] => by simp [satChains]
  | k + 1, u, v, w :: rest => by
    simp only [satChains, List.mem_flatMap, List.mem_map, List.length_cons,
      Nat.add_right_cancel_iff, IsSatChain]
    refine ⟨?_, ?_⟩
    · rintro ⟨w', hw', rest', hrest', hcons⟩
      obtain ⟨hw_eq, hr_eq⟩ := List.cons.inj hcons
      subst hw_eq; subst hr_eq
      exact ⟨(mem_satChains_iff k w' v rest').mp hrest' |>.1,
        (mem_coverList_iff u w').mp hw', (mem_satChains_iff k w' v rest').mp hrest' |>.2⟩
    · rintro ⟨hlen, hcov, hrest⟩
      exact ⟨w, (mem_coverList_iff u w).mpr hcov, rest,
        (mem_satChains_iff k w v rest).mpr ⟨hlen, hrest⟩, rfl⟩

lemma satChains_nodup : ∀ (k : ℕ) (u v : FibWord), (satChains k u v).Nodup
  | 0, u, v => by by_cases h : wordEq u v = true <;> simp [satChains, h]
  | k + 1, u, v => by
    rw [satChains, List.nodup_flatMap]
    refine ⟨fun w _ => (satChains_nodup k w v).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine (coverList_nodup u).pairwise_of_forall_ne fun a _ b _ hab c hca hcb => ?_
    rcases List.mem_map.mp hca with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hcb with ⟨_, _, heq⟩
    exact hab (List.cons.inj heq).1.symm

lemma ncard_eq_list_length {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (s : Set α) (hs : ∀ x, x ∈ s ↔ x ∈ l) : s.ncard = l.length := by
  have hset : s = (l.toFinset : Set α) := by ext x; simp [hs x]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hl]

lemma chainCount_eq_satChains {u v : FibWord} (h : wordLen u ≤ wordLen v) :
    chainCount u v = (satChains (wordLen v - wordLen u) u v).length := by
  classical
  refine ncard_eq_list_length _ (satChains_nodup _ u v) _ fun c => ?_
  change IsSatChain u v c ↔ c ∈ satChains (wordLen v - wordLen u) u v
  rw [mem_satChains_iff]
  refine ⟨fun hc => ⟨?_, hc⟩, fun hc => hc.2⟩
  have := isSatChain_wordLen hc
  omega

lemma chainCount_of_gt {u v : FibWord} (h : wordLen v < wordLen u) : chainCount u v = 0 := by
  have hempty : {c : List FibWord | IsSatChain u v c} = ∅ := by
    ext c
    change IsSatChain u v c ↔ False
    simp only [iff_false]
    intro hc
    have := isSatChain_wordLen hc
    omega
  rw [chainCount, hempty, Set.ncard_empty]

open Classical in
lemma chainCount_of_eq_len {u v : FibWord} (h : wordLen u = wordLen v) :
    chainCount u v = if u = v then 1 else 0 := by
  rw [chainCount_eq_satChains (le_of_eq h), h, Nat.sub_self, satChains]
  by_cases huv : u = v
  · subst huv; simp [(wordEq_iff u u).mpr rfl]
  · have hf : wordEq u v = false :=
      Bool.eq_false_iff.mpr fun ht => huv ((wordEq_iff u v).mp ht)
    simp [huv, hf]

lemma chainCount_self (u : FibWord) : chainCount u u = 1 := by
  rw [chainCount_of_eq_len (rfl : wordLen u = wordLen u), if_pos rfl]

lemma chainCount_step {u v : FibWord} (h : wordLen u < wordLen v) :
    chainCount u v = ((coverList u).map fun w => chainCount w v).sum := by
  obtain ⟨k, hk⟩ : ∃ k, wordLen v - wordLen u = k + 1 := ⟨wordLen v - wordLen u - 1, by omega⟩
  rw [chainCount_eq_satChains (le_of_lt h), hk, satChains, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have hwl := covers_wordLen ((mem_coverList_iff u w).mp hw)
  have hle : wordLen w ≤ wordLen v := by omega
  have hsub : wordLen v - wordLen w = k := by omega
  rw [List.length_map, chainCount_eq_satChains hle, hsub]

open Classical in
lemma chainCount_of_succ_len {u v : FibWord} (h : wordLen v = wordLen u + 1) :
    chainCount u v = if Covers u v then 1 else 0 := by
  rw [chainCount_step (by omega)]
  have hmap : ((coverList u).map fun w => chainCount w v) =
      (coverList u).map fun w => if w = v then 1 else 0 := by
    refine List.map_congr_left fun w hw => ?_
    have hwl := covers_wordLen ((mem_coverList_iff u w).mp hw)
    exact chainCount_of_eq_len (by omega)
  rw [hmap]
  have hiff : Covers u v ↔ v ∈ coverList u := (mem_coverList_iff u v).symm
  have hsum : ∀ (l : List FibWord), l.Nodup →
      (l.map fun w => if w = v then (1 : ℕ) else 0).sum = if v ∈ l then 1 else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons, ih hl.2, List.mem_cons]
      by_cases hav : a = v
      · subst hav; simp [hl.1]
      · have hva : v ≠ a := Ne.symm hav
        simp [hav, hva]
  rw [hsum (coverList u) (coverList_nodup u)]
  by_cases hc : Covers u v
  · rw [if_pos (hiff.mp hc), if_pos hc]
  · rw [if_neg (fun hm => hc (hiff.mpr hm)), if_neg hc]

/-! ### Section 3: Exact recursion for `chainCount` and the Martin kernel -/

lemma chainCount_one_right :
    ∀ (d : ℕ) {u t : FibWord}, wordLen u ≤ wordLen t → wordLen t - wordLen u = d →
      chainCount u (Digit.one :: t) = chainCount u t
  | 0, u, t, hle, hd => by
    have heq : wordLen u = wordLen t := by omega
    have h1 : wordLen (Digit.one :: t) = wordLen u + 1 := by rw [wordLen, heq, add_comm]
    rw [chainCount_of_succ_len h1, chainCount_of_eq_len heq]
    by_cases hut : u = t
    · rw [if_pos ((covers_one_right_iff u t).mpr hut), if_pos hut]
    · rw [if_neg (fun hc => hut ((covers_one_right_iff u t).mp hc)), if_neg hut]
  | d + 1, u, t, _, hd => by
    have hlt : wordLen u < wordLen t := by omega
    have hlt1 : wordLen u < wordLen (Digit.one :: t) := by simp [wordLen]; omega
    rw [chainCount_step hlt1, chainCount_step hlt]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hwl := covers_wordLen ((mem_coverList_iff u w).mp hw)
    exact chainCount_one_right d (by omega) (by omega)

lemma list_sum_natCast_int {α : Type*} (l : List α) (f : α → ℕ) :
    (((l.map f).sum : ℕ) : ℤ) = (l.map fun a => (f a : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma list_sum_add_int {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

lemma list_sum_mul_left_int {α : Type*} (l : List α) (c : ℤ) (f : α → ℤ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

lemma list_sum_add_real {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

lemma list_sum_mul_left_real {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

lemma list_sum_mul_right_real {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_mul]

/-- Simultaneous recursion for `dim(1 y, 2 t)` and `dim(2 x, 2 t)` in `𝕐𝔽`. -/
lemma chainCount_two_right_aux (t : FibWord) :
    ∀ d : ℕ,
      (∀ y : FibWord, wordLen t + 2 - wordLen (Digit.one :: y) = d →
        (chainCount (Digit.one :: y) (Digit.two :: t) : ℤ) =
          (chainCount y t : ℤ) +
            ((wordLen t : ℤ) - (wordLen y : ℤ)) * (chainCount (Digit.one :: y) t : ℤ)) ∧
      (∀ x : FibWord, wordLen t + 2 - wordLen (Digit.two :: x) = d →
        (chainCount (Digit.two :: x) (Digit.two :: t) : ℤ) =
          (chainCount x t : ℤ) +
            ((wordLen t : ℤ) - (wordLen x : ℤ) - 1) * (chainCount (Digit.two :: x) t : ℤ))
  | 0 => by
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · simp only [wordLen] at hy
      have hyge : wordLen t + 1 ≤ wordLen y := by omega
      have h2 : chainCount y t = 0 := chainCount_of_gt (by omega)
      have h3 : chainCount (Digit.one :: y) t = 0 := chainCount_of_gt (by simp [wordLen]; omega)
      have h1 : chainCount (Digit.one :: y) (Digit.two :: t) = 0 := by
        by_cases he : wordLen y = wordLen t + 1
        · rw [chainCount_of_eq_len (by simp [wordLen]; omega), if_neg (by simp)]
        · exact chainCount_of_gt (by simp [wordLen]; omega)
      simp [h1, h2, h3]
    · simp only [wordLen] at hx
      have hxge : wordLen t ≤ wordLen x := by omega
      have h3 : chainCount (Digit.two :: x) t = 0 := chainCount_of_gt (by simp [wordLen]; omega)
      by_cases he : wordLen x = wordLen t
      · rw [chainCount_of_eq_len (by simp [wordLen]; omega), chainCount_of_eq_len he, h3]
        by_cases hxt : x = t
        · subst hxt; simp
        · have hne : Digit.two :: x ≠ Digit.two :: t := fun hc => hxt (List.cons.inj hc).2
          rw [if_neg hne, if_neg hxt]; simp
      · rw [chainCount_of_gt (by simp [wordLen]; omega), chainCount_of_gt (by omega), h3]
        simp
  | 1 => by
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · simp only [wordLen] at hy
      have he : wordLen y = wordLen t := by omega
      rw [chainCount_of_succ_len (by simp [wordLen]; omega), chainCount_of_eq_len he,
        chainCount_of_gt (by simp [wordLen]; omega)]
      by_cases hyt : y = t
      · rw [if_pos ((covers_one_two_iff y t).mpr hyt), if_pos hyt]; simp
      · rw [if_neg (fun hc => hyt ((covers_one_two_iff y t).mp hc)), if_neg hyt]; simp
    · simp only [wordLen] at hx
      have he : wordLen t = wordLen x + 1 := by omega
      rw [chainCount_of_succ_len (by simp [wordLen]; omega), chainCount_of_succ_len he,
        chainCount_of_gt (by simp [wordLen]; omega)]
      by_cases hxt : Covers x t
      · rw [if_pos ((covers_two_two_iff x t).mpr hxt), if_pos hxt]; simp
      · rw [if_neg (fun hc => hxt ((covers_two_two_iff x t).mp hc)), if_neg hxt]; simp
  | d + 2 => by
    obtain ⟨ih1, ih2⟩ := chainCount_two_right_aux t (d + 1)
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · simp only [wordLen] at hy
      have hyle : wordLen y + 1 ≤ wordLen t := by omega
      rw [chainCount_step (by simp [wordLen]; omega)]
      simp only [coverList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Nat.cast_add]
      rw [ih1 (Digit.one :: y) (by simp [wordLen]; omega), ih2 y (by simp [wordLen]; omega)]
      by_cases hlt : wordLen y + 1 < wordLen t
      · have hst := chainCount_step (u := Digit.one :: y) (v := t) (by simp [wordLen]; omega)
        simp only [coverList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero] at hst
        have hstz : (chainCount (Digit.one :: y) t : ℤ) =
            (chainCount (Digit.one :: Digit.one :: y) t : ℤ) +
              (chainCount (Digit.two :: y) t : ℤ) := by exact_mod_cast hst
        have hw1 : (wordLen (Digit.one :: y) : ℤ) = (wordLen y : ℤ) + 1 := by
          rw [wordLen]; push_cast; ring
        have hmul : ((wordLen t : ℤ) - ((wordLen y : ℤ) + 1)) *
              (chainCount (Digit.one :: Digit.one :: y) t : ℤ) +
            ((wordLen t : ℤ) - (wordLen y : ℤ) - 1) * (chainCount (Digit.two :: y) t : ℤ) =
            ((wordLen t : ℤ) - (wordLen y : ℤ) - 1) * (chainCount (Digit.one :: y) t : ℤ) := by
          rw [hstz]; ring
        rw [hw1]; linarith
      · have heq : (wordLen t : ℤ) = (wordLen y : ℤ) + 1 := by
          exact_mod_cast (by omega : wordLen t = wordLen y + 1)
        have hw1 : (wordLen (Digit.one :: y) : ℤ) = (wordLen y : ℤ) + 1 := by
          rw [wordLen]; push_cast; ring
        rw [hw1, heq]; ring
    · simp only [wordLen] at hx
      have hxle : wordLen x + 2 ≤ wordLen t := by omega
      rw [chainCount_step (by simp [wordLen]; omega)]
      simp only [coverList, List.map_cons, List.sum_cons, Nat.cast_add]
      rw [List.map_map, ih1 (Digit.two :: x) (by simp [wordLen]; omega), list_sum_natCast_int]
      simp only [Function.comp_def]
      have hmap : ((coverList x).map fun w =>
            (chainCount (Digit.two :: w) (Digit.two :: t) : ℤ)) =
          (coverList x).map fun w =>
            (chainCount w t : ℤ) +
              ((wordLen t : ℤ) - (wordLen x : ℤ) - 2) * (chainCount (Digit.two :: w) t : ℤ) := by
        refine List.map_congr_left fun w hw => ?_
        have hwl := covers_wordLen ((mem_coverList_iff x w).mp hw)
        rw [ih2 w (by simp [wordLen]; omega), hwl]
        push_cast; ring
      rw [hmap, list_sum_add_int, list_sum_mul_left_int]
      have hxt : ((coverList x).map fun w => (chainCount w t : ℤ)).sum = (chainCount x t : ℤ) := by
        rw [← list_sum_natCast_int, ← chainCount_step (by omega)]
      have hw2 : (wordLen (Digit.two :: x) : ℤ) = (wordLen x : ℤ) + 2 := by
        rw [wordLen]; push_cast; ring
      rw [hxt, hw2]
      by_cases hlt : wordLen x + 2 < wordLen t
      · have hst := chainCount_step (u := Digit.two :: x) (v := t) (by simp [wordLen]; omega)
        simp only [coverList, List.map_cons, List.sum_cons] at hst
        rw [List.map_map] at hst
        have hstz : (chainCount (Digit.two :: x) t : ℤ) =
            (chainCount (Digit.one :: Digit.two :: x) t : ℤ) +
              ((coverList x).map fun w => (chainCount (Digit.two :: w) t : ℤ)).sum := by
          rw [← list_sum_natCast_int]
          exact_mod_cast hst
        have hmul2 : ((wordLen t : ℤ) - ((wordLen x : ℤ) + 2)) *
              (chainCount (Digit.one :: Digit.two :: x) t : ℤ) +
            ((wordLen t : ℤ) - (wordLen x : ℤ) - 2) *
              ((coverList x).map fun w => (chainCount (Digit.two :: w) t : ℤ)).sum =
            ((wordLen t : ℤ) - (wordLen x : ℤ) - 2) * (chainCount (Digit.two :: x) t : ℤ) := by
          rw [hstz]; ring
        linarith
      · have heq : (wordLen t : ℤ) = (wordLen x : ℤ) + 2 := by
          exact_mod_cast (by omega : wordLen t = wordLen x + 2)
        rw [heq]; ring

lemma chainCount_two_two (x t : FibWord) :
    (chainCount (Digit.two :: x) (Digit.two :: t) : ℤ) =
      (chainCount x t : ℤ) +
        ((wordLen t : ℤ) - (wordLen x : ℤ) - 1) * (chainCount (Digit.two :: x) t : ℤ) :=
  (chainCount_two_right_aux t (wordLen t + 2 - wordLen (Digit.two :: x))).2 x rfl

lemma chainCount_nil_step {v : FibWord} (h : 0 < wordLen v) :
    chainCount [] v = chainCount [Digit.one] v := by
  rw [chainCount_step (by simp [wordLen]; omega)]
  simp [coverList]

lemma chainCount_nil_one (t : FibWord) :
    chainCount [] (Digit.one :: t) = chainCount [] t :=
  chainCount_one_right (wordLen t) (by simp [wordLen]) (by simp [wordLen])

lemma chainCount_nil_two (t : FibWord) :
    chainCount [] (Digit.two :: t) = (wordLen t + 1) * chainCount [] t := by
  rw [chainCount_nil_step (by simp [wordLen])]
  have h1 := (chainCount_two_right_aux t (wordLen t + 2 - wordLen [Digit.one])).1 [] rfl
  simp only [wordLen, Nat.cast_zero, sub_zero] at h1
  by_cases ht : wordLen t = 0
  · have htnil : t = [] := by
      cases t with | nil => rfl | cons d _ => cases d <;> simp [wordLen] at ht
    subst htnil
    have h0 : chainCount [Digit.one] [] = 0 := chainCount_of_gt (by simp [wordLen])
    rw [h0] at h1
    simp only [wordLen, zero_add, one_mul]
    exact_mod_cast h1
  · have hpos : 0 < wordLen t := Nat.pos_of_ne_zero ht
    rw [← chainCount_nil_step hpos] at h1
    have h2 : (chainCount [Digit.one] (Digit.two :: t) : ℤ) =
        ((wordLen t : ℤ) + 1) * (chainCount [] t : ℤ) := by ring_nf at h1 ⊢; linarith
    exact_mod_cast h2

lemma chainCount_nil_pos : ∀ v : FibWord, 0 < chainCount [] v
  | [] => by simp [chainCount_self]
  | Digit.one :: t => by rw [chainCount_nil_one]; exact chainCount_nil_pos t
  | Digit.two :: t => by
    rw [chainCount_nil_two]
    exact Nat.mul_pos (Nat.succ_pos _) (chainCount_nil_pos t)

lemma martinKernel_nil (v : FibWord) : martinKernel [] v = 1 :=
  div_self (Nat.cast_ne_zero.mpr (chainCount_nil_pos v).ne')

lemma martinKernel_of_gt {u v : FibWord} (h : wordLen v < wordLen u) : martinKernel u v = 0 := by
  simp [martinKernel, chainCount_of_gt h]

lemma martinKernel_of_eq_ne {u v : FibWord} (hl : wordLen u = wordLen v) (hne : u ≠ v) :
    martinKernel u v = 0 := by
  rw [martinKernel, chainCount_of_eq_len hl, if_neg hne, Nat.cast_zero, zero_div]

lemma martinKernel_step {u v : FibWord} (h : wordLen u < wordLen v) :
    martinKernel u v = ((coverList u).map fun w => martinKernel w v).sum := by
  rw [martinKernel, chainCount_step h]
  have hcast : ∀ l : List FibWord,
      (((l.map fun w => chainCount w v).sum : ℕ) : ℝ) / (chainCount [] v : ℝ) =
        (l.map fun w => martinKernel w v).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih, martinKernel]
  exact hcast (coverList u)

lemma martinKernel_one_right {u t : FibWord} (h : wordLen u ≤ wordLen t) :
    martinKernel u (Digit.one :: t) = martinKernel u t := by
  simp [martinKernel, chainCount_one_right (wordLen t - wordLen u) h rfl, chainCount_nil_one]

/-- Master Martin-kernel identity on `𝕐𝔽`:
`K(2 x, 2 t) = (1 / (|t| + 1)) K(x, t) + (1 - (|x| + 2) / (|t| + 1)) K(2 x, t)`. -/
lemma martinKernel_two_two (x t : FibWord) :
    martinKernel (Digit.two :: x) (Digit.two :: t) =
      (1 / ((wordLen t : ℝ) + 1)) * martinKernel x t +
        (1 - ((wordLen x : ℝ) + 2) / ((wordLen t : ℝ) + 1)) *
          martinKernel (Digit.two :: x) t := by
  have hd : (chainCount [] t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (chainCount_nil_pos t).ne'
  have ht1 : ((wordLen t : ℝ) + 1) ≠ 0 := by positivity
  have hcc : (chainCount (Digit.two :: x) (Digit.two :: t) : ℝ) =
      (chainCount x t : ℝ) +
        ((wordLen t : ℝ) - (wordLen x : ℝ) - 1) * (chainCount (Digit.two :: x) t : ℝ) := by
    have hz := chainCount_two_two x t
    have hr : ((chainCount (Digit.two :: x) (Digit.two :: t) : ℤ) : ℝ) =
        (((chainCount x t : ℤ) +
          ((wordLen t : ℤ) - (wordLen x : ℤ) - 1) *
            (chainCount (Digit.two :: x) t : ℤ)) : ℝ) := by exact_mod_cast hz
    simpa using hr
  simp only [martinKernel, chainCount_nil_two, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hcc]
  field_simp
  ring

/-! ### Section 4: Rank-sum identity for normalized harmonic functions -/

lemma list_sum_const_zero {α : Type*} (l : List α) : (l.map fun _ => (0 : ℝ)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => rw [List.map_cons, List.sum_cons, ih, zero_add]

lemma sum_filter_eq_single {α : Type*} (l : List α) (hl : l.Nodup) (x : α) (hx : x ∈ l)
    (f : α → ℝ) (p : α → Bool) (hpx : p x = true) (hpo : ∀ y ∈ l, y ≠ x → p y = false) :
    (l.map fun y => if p y then f y else 0).sum = f x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hxl
    · have hzero : (l.map fun y => if p y then f y else 0).sum = 0 := by
        have hm : (l.map fun y => if p y then f y else 0) = l.map fun _ => (0 : ℝ) :=
          List.map_congr_left fun y hy => by
            rw [hpo y (List.mem_cons_of_mem _ hy) (fun h => hl.1 (h ▸ hy))]; simp
        rw [hm, list_sum_const_zero]
      simp [hpx, hzero]
    · have hpa : p a = false := hpo a (List.mem_cons_self ..) (fun h => hl.1 (h ▸ hxl))
      have hsub : (l.map fun y => if p y then f y else 0).sum = f x :=
        ih hl.2 hxl fun y hy hne => hpo y (List.mem_cons_of_mem _ hy) hne
      simp [hpa, hsub]

lemma list_sum_comm_real {α β : Type*} (la : List α) (lb : List β) (f : α → β → ℝ) :
    (la.map fun a => (lb.map fun b => f a b).sum).sum =
      (lb.map fun b => (la.map fun a => f a b).sum).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (list_sum_const_zero lb).symm
  | cons a la iha =>
    simp only [List.map_cons, List.sum_cons, iha]
    exact (list_sum_add_real lb (fun b => f a b) (fun b => (la.map fun x => f x b).sum)).symm

open Classical in
/-- Backward one-step expansion `dim(z, w) = ∑_{u ∈ 𝕐𝔽_k, u ⋖ w} dim(z, u)` for `|w| = k + 1`. -/
lemma chainCount_last_step (k : ℕ) {w : FibWord} (hw : wordLen w = k + 1) :
    ∀ (d : ℕ) {z : FibWord}, wordLen z ≤ k → k - wordLen z = d →
      (chainCount z w : ℝ) =
        ((wordsOfLen k).map fun u =>
          if wordEq w u then 0
          else if (coverList u).any (wordEq w) then (chainCount z u : ℝ) else 0).sum := by
  intro d
  induction d with
  | zero =>
    intro z hle hd
    have hz : wordLen z = k := by omega
    rw [chainCount_of_succ_len (by omega)]
    have hmap : ((wordsOfLen k).map fun u =>
          if wordEq w u then (0 : ℝ)
          else if (coverList u).any (wordEq w) then (chainCount z u : ℝ) else 0) =
        (wordsOfLen k).map fun u =>
          if wordEq z u then (if Covers u w then (1 : ℝ) else 0) else 0 := by
      refine List.map_congr_left fun u hu => ?_
      have hul : wordLen u = k := (mem_wordsOfLen_iff k u).mp hu
      have hwu : wordEq w u = false :=
        Bool.eq_false_iff.mpr fun h => by have := (wordEq_iff w u).mp h; subst this; omega
      have hany : (coverList u).any (wordEq w) = true ↔ Covers u w := by
        simp only [List.any_eq_true, wordEq_iff]
        exact ⟨fun ⟨x, hx, hwx⟩ => hwx ▸ (mem_coverList_iff u x).mp hx,
          fun hc => ⟨w, (mem_coverList_iff u w).mpr hc, rfl⟩⟩
      rw [hwu, chainCount_of_eq_len (by omega : wordLen z = wordLen u)]
      by_cases hzu : z = u
      · subst hzu
        rw [(wordEq_iff z z).mpr rfl]
        by_cases hcov : Covers z w
        · rw [if_neg Bool.false_ne_true, if_pos (hany.mpr hcov), if_pos rfl, if_pos rfl,
            if_pos hcov, Nat.cast_one]
        · have hf : (coverList z).any (wordEq w) = false :=
            Bool.eq_false_iff.mpr fun ht => hcov (hany.mp ht)
          rw [if_neg Bool.false_ne_true, hf, if_neg Bool.false_ne_true, if_pos rfl, if_neg hcov]
      · have hf : wordEq z u = false :=
          Bool.eq_false_iff.mpr fun ht => hzu ((wordEq_iff z u).mp ht)
        rw [if_neg hzu, hf, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Nat.cast_zero,
          ite_self]
    rw [hmap, sum_filter_eq_single (wordsOfLen k) (wordsOfLen_nodup k) z
      ((mem_wordsOfLen_iff k z).mpr hz) _ (wordEq z) ((wordEq_iff z z).mpr rfl)
      (fun y _ hy => Bool.eq_false_iff.mpr fun ht => hy ((wordEq_iff z y).mp ht).symm)]
    by_cases hc : Covers z w <;> simp [hc]
  | succ d ih =>
    intro z _ hd
    have hlt : wordLen z < k := by omega
    rw [chainCount_step (by omega)]
    have hcast : ∀ l : List FibWord,
        (((l.map fun x => chainCount x w).sum : ℕ) : ℝ) =
          (l.map fun x => (chainCount x w : ℝ)).sum := by
      intro l; induction l with | nil => simp | cons _ _ ihl => simp [ihl]
    rw [hcast]
    have hstep : ((coverList z).map fun x => (chainCount x w : ℝ)) =
        (coverList z).map fun x =>
          ((wordsOfLen k).map fun u =>
            if wordEq w u then 0
            else if (coverList u).any (wordEq w) then (chainCount x u : ℝ) else 0).sum := by
      refine List.map_congr_left fun x hx => ?_
      have hxl := covers_wordLen ((mem_coverList_iff z x).mp hx)
      exact ih (by omega) (by omega)
    rw [hstep, list_sum_comm_real]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    have hul : wordLen u = k := (mem_wordsOfLen_iff k u).mp hu
    have hwu : wordEq w u = false :=
      Bool.eq_false_iff.mpr fun h => by have := (wordEq_iff w u).mp h; subst this; omega
    by_cases hb : (coverList u).any (wordEq w) = true
    · simp only [hwu, Bool.false_eq_true, ↓reduceIte, hb]
      rw [chainCount_step (by omega)]
      have hc2 : ∀ l : List FibWord,
          (l.map fun x => (chainCount x u : ℝ)).sum =
            (((l.map fun x => chainCount x u).sum : ℕ) : ℝ) := by
        intro l; induction l with | nil => simp | cons _ _ ihl => simp [ihl]
      exact hc2 (coverList z)
    · simp only [hwu, Bool.false_eq_true, ↓reduceIte, hb]
      exact list_sum_const_zero (coverList z)

lemma levelSum_harmonic {φ : FibWord → ℝ} {N : ℕ} (h0 : φ [] = 1)
    (hh : ∀ u : FibWord, wordLen u < N → φ u = ((coverList u).map φ).sum) :
    ∀ k : ℕ, k ≤ N →
      ((wordsOfLen k).map fun u => (chainCount [] u : ℝ) * φ u).sum = 1
  | 0, _ => by simp [wordsOfLen, chainCount_self, h0]
  | k + 1, hk => by
    have ih := levelSum_harmonic h0 hh k (by omega)
    rw [← ih]
    have hexp : ((wordsOfLen k).map fun u => (chainCount [] u : ℝ) * φ u) =
        (wordsOfLen k).map fun u =>
          ((wordsOfLen (k + 1)).map fun w =>
            (if (coverList u).any (wordEq w) then (chainCount [] u : ℝ) else 0) * φ w).sum := by
      refine List.map_congr_left fun u hu => ?_
      have hul : wordLen u = k := (mem_wordsOfLen_iff k u).mp hu
      rw [hh u (by omega), ← list_sum_mul_left_real]
      have hinner : ((coverList u).map fun w => (chainCount [] u : ℝ) * φ w).sum =
          ((coverList u).map fun w =>
            ((wordsOfLen (k + 1)).map fun w' =>
              if wordEq w w' then (chainCount [] u : ℝ) * φ w' else 0).sum).sum := by
        congr 1
        refine List.map_congr_left fun w hw => ?_
        have hwl : wordLen w = k + 1 := by
          rw [covers_wordLen ((mem_coverList_iff u w).mp hw), hul]
        exact (sum_filter_eq_single (wordsOfLen (k + 1)) (wordsOfLen_nodup (k + 1)) w
          ((mem_wordsOfLen_iff (k + 1) w).mpr hwl)
          (fun w' => (chainCount [] u : ℝ) * φ w') (wordEq w)
          ((wordEq_iff w w).mpr rfl)
          (fun y _ hy => Bool.eq_false_iff.mpr fun ht => hy ((wordEq_iff w y).mp ht).symm)).symm
      rw [hinner, list_sum_comm_real]
      congr 1
      refine List.map_congr_left fun w' _ => ?_
      by_cases hmem : w' ∈ coverList u
      · have hany : (coverList u).any (wordEq w') = true :=
          List.any_eq_true.mpr ⟨w', hmem, (wordEq_iff w' w').mpr rfl⟩
        rw [hany, if_pos rfl]
        have hs := sum_filter_eq_single (coverList u) (coverList_nodup u) w' hmem
          (fun _ => (chainCount [] u : ℝ) * φ w') (fun w => wordEq w w')
          ((wordEq_iff w' w').mpr rfl)
          (fun y _ hy => Bool.eq_false_iff.mpr fun ht => hy ((wordEq_iff y w').mp ht))
        exact hs
      · have hany : (coverList u).any (wordEq w') = false :=
          Bool.eq_false_iff.mpr fun ht => by
            obtain ⟨y, hy, hyw⟩ := List.any_eq_true.mp ht
            exact hmem ((wordEq_iff w' y).mp hyw ▸ hy)
        rw [hany, if_neg Bool.false_ne_true, zero_mul]
        have hz : ((coverList u).map fun w =>
            if wordEq w w' then (chainCount [] u : ℝ) * φ w' else 0) =
            (coverList u).map fun _ => (0 : ℝ) :=
          List.map_congr_left fun w hw => by
            have hf : wordEq w w' = false :=
              Bool.eq_false_iff.mpr fun ht => hmem ((wordEq_iff w w').mp ht ▸ hw)
            simp [hf]
        rw [hz, list_sum_const_zero]
    rw [hexp, list_sum_comm_real]
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hwl : wordLen w = k + 1 := (mem_wordsOfLen_iff (k + 1) w).mp hw
    rw [list_sum_mul_right_real]
    congr 1
    rw [chainCount_last_step k hwl k (by simp [wordLen]) (by simp [wordLen])]
    congr 1
    refine List.map_congr_left fun u hu => ?_
    have hul : wordLen u = k := (mem_wordsOfLen_iff k u).mp hu
    have hwu : wordEq w u = false :=
      Bool.eq_false_iff.mpr fun ht => by have := (wordEq_iff w u).mp ht; subst this; omega
    simp [hwu]

lemma levelSum_martinKernel (v : FibWord) {k : ℕ} (hk : k ≤ wordLen v) :
    ((wordsOfLen k).map fun u => (chainCount [] u : ℝ) * martinKernel u v).sum = 1 :=
  levelSum_harmonic (martinKernel_nil v) (fun _ hu => martinKernel_step hu) k hk

/-! ### Section 5: Closed-form moment identities `sumG` and `sumH` and AM-GM bounds -/

/-- Positions of digits `2` in `v` measured from the right: for `v = a ++ 2 :: t`, records
`|t| + 1`. -/
def twoPos : FibWord → List ℕ
  | [] => []
  | Digit.one :: t => twoPos t
  | Digit.two :: t => (wordLen t + 1) :: twoPos t

lemma twoPos_le : ∀ (v : FibWord) {d : ℕ}, d ∈ twoPos v → d + 1 ≤ wordLen v
  | [], _, h => by cases h
  | Digit.one :: t, _, h => by have := twoPos_le t h; simp [wordLen]; omega
  | Digit.two :: t, _, h => by
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [wordLen]; omega
    · have := twoPos_le t ht; simp [wordLen]; omega

/-- Truncated Goodman-Kerov product `π_m(v) = ∏_{d ∈ pos(v), d ≥ m - 1} (1 - m / d)`. -/
noncomputable def piProd (m : ℕ) : FibWord → ℝ
  | [] => 1
  | Digit.one :: t => piProd m t
  | Digit.two :: t =>
    if m - 1 ≤ wordLen t + 1 then
      (1 - (m : ℝ) / ((wordLen t : ℝ) + 1)) * piProd m t
    else 1

/-- Positive tail product `π_m^+(v) = ∏_{d ∈ pos(v), d ≥ m + 1} (1 - m / d)`. -/
noncomputable def piPlus (m : ℕ) : FibWord → ℝ
  | [] => 1
  | Digit.one :: t => piPlus m t
  | Digit.two :: t =>
    if m + 1 ≤ wordLen t + 1 then
      (1 - (m : ℝ) / ((wordLen t : ℝ) + 1)) * piPlus m t
    else 1

/-- Boundary coefficient `c_m(v)` in the second-moment identity `sumH_eq`. -/
noncomputable def cCoeff (m : ℕ) (v : FibWord) : ℝ :=
  if m - 1 ∈ twoPos v then -3 / ((m : ℝ) - 1)
  else if m ∈ twoPos v then -2 / (m : ℝ)
  else 1

noncomputable def sumG (m : ℕ) (v : FibWord) : ℝ :=
  ((wordsOfLen (m - 2)).map fun x =>
    (chainCount [] x : ℝ) * martinKernel (Digit.two :: x) v).sum

noncomputable def sumH (m : ℕ) (v : FibWord) : ℝ :=
  ((wordsOfLen (m - 2)).map fun x =>
    (chainCount [] x : ℝ) * martinKernel (Digit.two :: Digit.two :: x) v).sum

lemma list_sum_zero_real {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  rw [List.map_congr_left hf, list_sum_const_zero]

lemma piProd_eq_one_of_lt {m : ℕ} (hm : 2 ≤ m) {v : FibWord} (h : wordLen v < m) :
    piProd m v = 1 := by
  induction v with
  | nil => rfl
  | cons d t ih =>
    cases d with
    | one => exact ih (by have h' : 1 + wordLen t < m := h; omega)
    | two =>
      have h' : 2 + wordLen t < m := h
      rw [piProd, if_neg (by omega)]

lemma sumG_of_lt {m : ℕ} (hm : 2 ≤ m) {v : FibWord} (h : wordLen v < m) : sumG m v = 0 :=
  list_sum_zero_real _ _ fun x hx => by
    have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
    rw [martinKernel_of_gt (by simp [wordLen]; omega), mul_zero]

lemma sumH_of_lt {m : ℕ} (hm : 2 ≤ m) {v : FibWord} (h : wordLen v < m + 2) : sumH m v = 0 :=
  list_sum_zero_real _ _ fun x hx => by
    have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
    rw [martinKernel_of_gt (by simp [wordLen]; omega), mul_zero]

/-- Exact first-moment identity `sumG m v = (1 - π_m(v)) / m` for all `m ≥ 2` and `v ∈ 𝕐𝔽`. -/
lemma sumG_eq (m : ℕ) (hm : 2 ≤ m) :
    ∀ v : FibWord, sumG m v = (1 - piProd m v) / (m : ℝ)
  | [] => by
    rw [sumG_of_lt hm (by simp [wordLen]; omega), piProd_eq_one_of_lt hm (by simp [wordLen]; omega)]
    simp
  | Digit.one :: t => by
    have hpi : piProd m (Digit.one :: t) = piProd m t := rfl
    by_cases hlt : wordLen t < m
    · rw [hpi, piProd_eq_one_of_lt hm hlt, sub_self, zero_div]
      refine list_sum_zero_real _ _ fun x hx => ?_
      have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
      by_cases he : wordLen t + 1 = m
      · rw [martinKernel_of_eq_ne (by simp [wordLen]; omega) (by simp), mul_zero]
      · rw [martinKernel_of_gt (by simp [wordLen]; omega), mul_zero]
    · have hge : m ≤ wordLen t := by omega
      have hsame : sumG m (Digit.one :: t) = sumG m t := by
        unfold sumG
        congr 1
        refine List.map_congr_left fun x hx => ?_
        have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
        rw [martinKernel_one_right (by simp [wordLen]; omega)]
      rw [hsame, hpi, sumG_eq m hm t]
  | Digit.two :: t => by
    by_cases hd : wordLen t + 1 < m - 1
    · rw [sumG_of_lt hm (by simp [wordLen]; omega),
        piProd_eq_one_of_lt hm (by simp [wordLen]; omega)]
      simp
    · have hdge : m - 1 ≤ wordLen t + 1 := by omega
      have htle : m - 2 ≤ wordLen t := by omega
      have hpi : piProd m (Digit.two :: t) =
          (1 - (m : ℝ) / ((wordLen t : ℝ) + 1)) * piProd m t := by
        rw [piProd, if_pos hdge]
      have hexp : sumG m (Digit.two :: t) =
          (1 / ((wordLen t : ℝ) + 1)) *
            ((wordsOfLen (m - 2)).map fun x => (chainCount [] x : ℝ) * martinKernel x t).sum +
          (1 - (m : ℝ) / ((wordLen t : ℝ) + 1)) * sumG m t := by
        unfold sumG
        have hm1 : ((wordsOfLen (m - 2)).map fun x =>
              (chainCount [] x : ℝ) * martinKernel (Digit.two :: x) (Digit.two :: t)) =
            (wordsOfLen (m - 2)).map fun x =>
              (1 / ((wordLen t : ℝ) + 1)) * ((chainCount [] x : ℝ) * martinKernel x t) +
              (1 - (m : ℝ) / ((wordLen t : ℝ) + 1)) *
                ((chainCount [] x : ℝ) * martinKernel (Digit.two :: x) t) := by
          refine List.map_congr_left fun x hx => ?_
          have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
          have hxm : (wordLen x : ℝ) + 2 = (m : ℝ) := by
            exact_mod_cast (by omega : wordLen x + 2 = m)
          rw [martinKernel_two_two, hxm]
          ring
        rw [hm1, list_sum_add_real, list_sum_mul_left_real, list_sum_mul_left_real]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hd0 : ((wordLen t : ℝ) + 1) ≠ 0 := by positivity
      rw [hexp, levelSum_martinKernel t htle, sumG_eq m hm t, hpi]
      field_simp
      ring

/-- Exact second-moment identity for all `m ≥ 2` and `v ∈ 𝕐𝔽`. -/
lemma sumH_eq (m : ℕ) (hm : 2 ≤ m) :
    ∀ v : FibWord,
      sumH m v =
        1 / ((m : ℝ) * ((m : ℝ) + 2)) - piProd m v / (2 * (m : ℝ)) +
          cCoeff m v * piProd (m + 2) v / (2 * ((m : ℝ) + 2))
  | [] => by
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hc : cCoeff m [] = 1 := by simp [cCoeff, twoPos]
    rw [sumH_of_lt hm (by simp [wordLen]),
      piProd_eq_one_of_lt hm (by simp [wordLen]; omega),
      piProd_eq_one_of_lt (by omega) (by simp [wordLen]), hc]
    field_simp
    ring
  | Digit.one :: t => by
    have hpi1 : piProd m (Digit.one :: t) = piProd m t := rfl
    have hpi2 : piProd (m + 2) (Digit.one :: t) = piProd (m + 2) t := rfl
    have hc : cCoeff m (Digit.one :: t) = cCoeff m t := rfl
    rw [hpi1, hpi2, hc, ← sumH_eq m hm t]
    by_cases hlt : wordLen t < m + 2
    · rw [sumH_of_lt hm hlt]
      refine list_sum_zero_real _ _ fun x hx => ?_
      have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
      by_cases he : wordLen t + 1 = m + 2
      · rw [martinKernel_of_eq_ne (by simp [wordLen]; omega) (by simp), mul_zero]
      · rw [martinKernel_of_gt (by simp [wordLen]; omega), mul_zero]
    · unfold sumH
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
      rw [martinKernel_one_right (by simp [wordLen]; omega)]
  | Digit.two :: t => by
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    by_cases h1 : wordLen t + 1 < m - 1
    · have hn1 : m - 1 ∉ twoPos (Digit.two :: t) := fun h => by
        rcases List.mem_cons.mp h with he | ht
        · omega
        · have := twoPos_le t ht; omega
      have hn2 : m ∉ twoPos (Digit.two :: t) := fun h => by
        rcases List.mem_cons.mp h with he | ht
        · omega
        · have := twoPos_le t ht; omega
      have hc : cCoeff m (Digit.two :: t) = 1 := by simp [cCoeff, hn1, hn2]
      rw [sumH_of_lt hm (by simp [wordLen]; omega),
        piProd_eq_one_of_lt hm (by simp [wordLen]; omega),
        piProd_eq_one_of_lt (by omega) (by simp [wordLen]; omega), hc]
      field_simp
      ring
    · by_cases h2 : wordLen t + 1 = m - 1
      · have hc : cCoeff m (Digit.two :: t) = -3 / ((m : ℝ) - 1) := by
          simp [cCoeff, twoPos, h2]
        have hpt : piProd m t = 1 := piProd_eq_one_of_lt hm (by omega)
        have hdm : ((wordLen t : ℝ) + 1) = (m : ℝ) - 1 := by
          have h0 : ((wordLen t + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by rw [h2]
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at h0
          exact h0
        have hpm : piProd m (Digit.two :: t) = 1 - (m : ℝ) / ((m : ℝ) - 1) := by
          rw [piProd, if_pos (by omega : m - 1 ≤ wordLen t + 1), hpt, mul_one, hdm]
        rw [sumH_of_lt hm (by simp [wordLen]; omega), hpm,
          piProd_eq_one_of_lt (by omega) (by simp [wordLen]; omega), hc]
        field_simp
        ring
      · by_cases h3 : wordLen t + 1 = m
        · have hn1 : m - 1 ∉ twoPos (Digit.two :: t) := fun h => by
            rcases List.mem_cons.mp h with he | ht
            · omega
            · have := twoPos_le t ht; omega
          have hy2 : m ∈ twoPos (Digit.two :: t) := by simp [twoPos, h3]
          have hc : cCoeff m (Digit.two :: t) = -2 / (m : ℝ) := by simp [cCoeff, hn1, hy2]
          have hdm : ((wordLen t : ℝ) + 1) = (m : ℝ) := by exact_mod_cast h3
          have hpm : piProd m (Digit.two :: t) = 0 := by
            rw [piProd, if_pos (by omega : m - 1 ≤ wordLen t + 1), hdm, div_self hm0,
              sub_self, zero_mul]
          rw [sumH_of_lt hm (by simp [wordLen]; omega), hpm,
            piProd_eq_one_of_lt (by omega) (by simp [wordLen]; omega), hc]
          field_simp
          ring
        · have hdge : m + 1 ≤ wordLen t + 1 := by omega
          have hdge1 : m - 1 ≤ wordLen t + 1 := by omega
          have hd0 : ((wordLen t : ℝ) + 1) ≠ 0 := by positivity
          have hc : cCoeff m (Digit.two :: t) = cCoeff m t := by
            have hne1 : m - 1 ≠ wordLen t + 1 := by omega
            have hne2 : m ≠ wordLen t + 1 := by omega
            simp [cCoeff, twoPos, hne1, hne2]
          have hpm1 : piProd m (Digit.two :: t) =
              (1 - (m : ℝ) / ((wordLen t : ℝ) + 1)) * piProd m t := by
            rw [piProd, if_pos hdge1]
          have hpm2 : piProd (m + 2) (Digit.two :: t) =
              (1 - ((m : ℝ) + 2) / ((wordLen t : ℝ) + 1)) * piProd (m + 2) t := by
            rw [piProd, if_pos (by omega : m + 2 - 1 ≤ wordLen t + 1)]
            push_cast; rfl
          have hexp : sumH m (Digit.two :: t) =
              (1 / ((wordLen t : ℝ) + 1)) * sumG m t +
                (1 - ((m : ℝ) + 2) / ((wordLen t : ℝ) + 1)) * sumH m t := by
            unfold sumH sumG
            have hm_map : ((wordsOfLen (m - 2)).map fun x =>
                  (chainCount [] x : ℝ) *
                    martinKernel (Digit.two :: Digit.two :: x) (Digit.two :: t)) =
                (wordsOfLen (m - 2)).map fun x =>
                  (1 / ((wordLen t : ℝ) + 1)) *
                    ((chainCount [] x : ℝ) * martinKernel (Digit.two :: x) t) +
                  (1 - ((m : ℝ) + 2) / ((wordLen t : ℝ) + 1)) *
                    ((chainCount [] x : ℝ) *
                      martinKernel (Digit.two :: Digit.two :: x) t) := by
              refine List.map_congr_left fun x hx => ?_
              have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
              have hxm : (wordLen (Digit.two :: x) : ℝ) + 2 = (m : ℝ) + 2 := by
                simp only [wordLen]
                exact_mod_cast (by omega : 2 + wordLen x + 2 = m + 2)
              rw [martinKernel_two_two, hxm]
              ring
            rw [hm_map, list_sum_add_real, list_sum_mul_left_real, list_sum_mul_left_real]
          rw [hexp, sumG_eq m hm t, sumH_eq m hm t, hc, hpm1, hpm2]
          field_simp
          ring

lemma factor_pow_le {m d : ℕ} (hm : 2 ≤ m) (hd : m + 2 ≤ d) :
    (1 - ((m : ℝ) + 2) / (d : ℝ)) ^ m ≤ (1 - (m : ℝ) / (d : ℝ)) ^ (m + 2) := by
  have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdr : (m : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by linarith
  set a : ℝ := 1 - ((m : ℝ) + 2) / (d : ℝ)
  set b : ℝ := 1 - (m : ℝ) / (d : ℝ)
  have ha0 : 0 ≤ a := by
    change 0 ≤ 1 - ((m : ℝ) + 2) / (d : ℝ)
    rw [sub_nonneg, div_le_one hd0]; exact hdr
  have hb0 : 0 < b := by
    change 0 < 1 - (m : ℝ) / (d : ℝ)
    rw [sub_pos, div_lt_one hd0]; linarith
  have hab : a / b = 1 - 2 / ((d : ℝ) - (m : ℝ)) := by
    simp only [a, b]; field_simp; ring
  have hinv : 1 / b = 1 + (m : ℝ) / ((d : ℝ) - (m : ℝ)) := by
    simp only [b]; field_simp; ring
  have h1 : (a / b) ^ m ≤ Real.exp (-(2 * (m : ℝ) / ((d : ℝ) - (m : ℝ)))) := by
    have hle : a / b ≤ Real.exp (-2 / ((d : ℝ) - (m : ℝ))) := by
      rw [hab]
      have h0 := Real.add_one_le_exp (-2 / ((d : ℝ) - (m : ℝ)))
      have h1' : 1 - 2 / ((d : ℝ) - (m : ℝ)) = -2 / ((d : ℝ) - (m : ℝ)) + 1 := by ring
      linarith
    calc (a / b) ^ m ≤ (Real.exp (-2 / ((d : ℝ) - (m : ℝ)))) ^ m :=
          pow_le_pow_left₀ (div_nonneg ha0 hb0.le) hle m
      _ = Real.exp ((m : ℝ) * (-2 / ((d : ℝ) - (m : ℝ)))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(2 * (m : ℝ) / ((d : ℝ) - (m : ℝ)))) := by congr 1; ring
  have h2 : Real.exp (-(2 * (m : ℝ) / ((d : ℝ) - (m : ℝ)))) ≤ b ^ 2 := by
    have hle : 1 / b ≤ Real.exp ((m : ℝ) / ((d : ℝ) - (m : ℝ))) := by
      rw [hinv]
      have := Real.add_one_le_exp ((m : ℝ) / ((d : ℝ) - (m : ℝ)))
      linarith
    have hsq : (1 / b) ^ 2 ≤ Real.exp (2 * (m : ℝ) / ((d : ℝ) - (m : ℝ))) := by
      calc (1 / b) ^ 2 ≤ (Real.exp ((m : ℝ) / ((d : ℝ) - (m : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
        _ = Real.exp ((2 : ℕ) * ((m : ℝ) / ((d : ℝ) - (m : ℝ)))) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (2 * (m : ℝ) / ((d : ℝ) - (m : ℝ))) := by push_cast; congr 1; ring
    rw [Real.exp_neg]
    have hbp : 0 < (1 / b) ^ 2 := by positivity
    have hinv2 := inv_anti₀ hbp hsq
    have hsimp : ((1 / b) ^ 2)⁻¹ = b ^ 2 := by field_simp
    rwa [hsimp] at hinv2
  have h3 : (a / b) ^ m ≤ b ^ 2 := le_trans h1 h2
  rw [div_pow, div_le_iff₀ (pow_pos hb0 m)] at h3
  calc a ^ m ≤ b ^ 2 * b ^ m := h3
    _ = b ^ (m + 2) := by rw [← pow_add, add_comm]

lemma strict_moment_ineq {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((m : ℝ) + 2 - 2 * p) ^ m * p ^ 2 < (m : ℝ) ^ m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  set δ : ℝ := 1 - p
  have hδ0 : 0 < δ := by simp [δ]; linarith
  have h1 : (1 + 2 * δ / (m : ℝ)) ^ m < Real.exp (2 * δ) := by
    have hlt : 1 + 2 * δ / (m : ℝ) < Real.exp (2 * δ / (m : ℝ)) := by
      have := Real.add_one_lt_exp (by positivity : 2 * δ / (m : ℝ) ≠ 0)
      linarith
    calc (1 + 2 * δ / (m : ℝ)) ^ m < (Real.exp (2 * δ / (m : ℝ))) ^ m :=
          pow_lt_pow_left₀ hlt (by positivity) (by omega)
      _ = Real.exp ((m : ℝ) * (2 * δ / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (2 * δ) := by congr 1; field_simp
  have h2 : p ^ 2 < Real.exp (-(2 * δ)) := by
    have hlt : p < Real.exp (-δ) := by
      have := Real.add_one_lt_exp (neg_ne_zero.mpr hδ0.ne')
      simp only [δ] at this ⊢
      linarith
    calc p ^ 2 < (Real.exp (-δ)) ^ 2 := pow_lt_pow_left₀ hlt hp0.le (by norm_num)
      _ = Real.exp ((2 : ℕ) * (-δ)) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (-(2 * δ)) := by push_cast; congr 1; ring
  have h3 : (1 + 2 * δ / (m : ℝ)) ^ m * p ^ 2 < 1 := by
    calc (1 + 2 * δ / (m : ℝ)) ^ m * p ^ 2
        < Real.exp (2 * δ) * Real.exp (-(2 * δ)) :=
          mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : ((m : ℝ) + 2 - 2 * p) = (m : ℝ) * (1 + 2 * δ / (m : ℝ)) := by
    simp only [δ]; field_simp; ring
  rw [hid, mul_pow, mul_assoc]
  exact mul_lt_of_lt_one_right (pow_pos hm0 m) h3

lemma piPlus_bounds (m : ℕ) : ∀ v : FibWord, 0 ≤ piPlus m v ∧ piPlus m v ≤ 1
  | [] => ⟨zero_le_one, le_rfl⟩
  | Digit.one :: t => piPlus_bounds m t
  | Digit.two :: t => by
    rw [piPlus]
    by_cases hd : m + 1 ≤ wordLen t + 1
    · rw [if_pos hd]
      have hdr : (m : ℝ) + 1 ≤ (wordLen t : ℝ) + 1 := by exact_mod_cast hd
      have hd0 : (0 : ℝ) < (wordLen t : ℝ) + 1 := by positivity
      have hf0 : 0 ≤ 1 - (m : ℝ) / ((wordLen t : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one hd0]; linarith
      have hf1 : 1 - (m : ℝ) / ((wordLen t : ℝ) + 1) ≤ 1 := sub_le_self _ (by positivity)
      obtain ⟨ih0, ih1⟩ := piPlus_bounds m t
      exact ⟨mul_nonneg hf0 ih0, mul_le_one₀ hf1 ih0 ih1⟩
    · rw [if_neg hd]; exact ⟨zero_le_one, le_rfl⟩

lemma piProd_succ2_of_not_mem {m : ℕ} (hm : 2 ≤ m) :
    ∀ {v : FibWord}, m + 1 ∉ twoPos v →
      0 ≤ piProd (m + 2) v ∧ (piProd (m + 2) v) ^ m ≤ (piPlus m v) ^ (m + 2)
  | [], _ => by simp [piProd, piPlus]
  | Digit.one :: t, h => piProd_succ2_of_not_mem hm (v := t) h
  | Digit.two :: t, h => by
    have hnt : m + 1 ∉ twoPos t := fun ht => h (List.mem_cons_of_mem _ ht)
    have hne : wordLen t + 1 ≠ m + 1 := fun he => h (by simp [twoPos, he])
    rw [piProd, piPlus, show m + 2 - 1 = m + 1 by omega]
    by_cases hge : m + 1 ≤ wordLen t + 1
    · rw [if_pos hge, if_pos hge]
      have hd2 : m + 2 ≤ wordLen t + 1 := by omega
      have hfl := factor_pow_le hm hd2
      have hdcast : ((wordLen t + 1 : ℕ) : ℝ) = (wordLen t : ℝ) + 1 := by push_cast; rfl
      have hmcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; rfl
      rw [hdcast] at hfl
      rw [hmcast]
      have hd0 : (0 : ℝ) < (wordLen t : ℝ) + 1 := by positivity
      have hdr : (m : ℝ) + 2 ≤ (wordLen t : ℝ) + 1 := by exact_mod_cast hd2
      have ha0 : 0 ≤ 1 - ((m : ℝ) + 2) / ((wordLen t : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one hd0]; exact hdr
      have hb0 : 0 ≤ 1 - (m : ℝ) / ((wordLen t : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one hd0]; linarith
      obtain ⟨ih0, ihle⟩ := piProd_succ2_of_not_mem hm hnt
      rw [mul_pow, mul_pow]
      exact ⟨mul_nonneg ha0 ih0,
        mul_le_mul hfl ihle (pow_nonneg ih0 m) (pow_nonneg hb0 (m + 2))⟩
    · rw [if_neg hge, if_neg hge]; simp

lemma piProd_split {m : ℕ} (hm : 2 ≤ m) :
    ∀ v : FibWord,
      (m - 1 ∈ twoPos v → piProd m v = (-1 / ((m : ℝ) - 1)) * piPlus m v) ∧
      (m ∈ twoPos v → piProd m v = 0) ∧
      (m - 1 ∉ twoPos v → m ∉ twoPos v → piProd m v = piPlus m v)
  | [] => by simp [twoPos, piProd, piPlus]
  | Digit.one :: t => piProd_split hm t
  | Digit.two :: t => by
    obtain ⟨ih1, ih2, ih3⟩ := piProd_split hm t
    have hm1 : ((m : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    refine ⟨fun h => ?_, fun h => ?_, fun hn1 hn2 => ?_⟩
    · rcases List.mem_cons.mp h with he | ht
      · have hdm : ((wordLen t : ℝ) + 1) = (m : ℝ) - 1 := by
          have h0 : ((wordLen t + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by rw [he.symm]
          rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at h0
        rw [piProd, if_pos (by omega), piProd_eq_one_of_lt hm (by omega), mul_one,
          piPlus, if_neg (by omega), mul_one, hdm]
        field_simp; ring
      · have hge : m + 1 ≤ wordLen t + 1 := by have := twoPos_le t ht; omega
        rw [piProd, if_pos (by omega), piPlus, if_pos hge, ih1 ht]; ring
    · rcases List.mem_cons.mp h with he | ht
      · have hdm : ((wordLen t : ℝ) + 1) = (m : ℝ) := by exact_mod_cast he.symm
        rw [piProd, if_pos (by omega), hdm, div_self hm0, sub_self, zero_mul]
      · have hge1 : m - 1 ≤ wordLen t + 1 := by have := twoPos_le t ht; omega
        rw [piProd, if_pos hge1, ih2 ht, mul_zero]
    · have hne1 : wordLen t + 1 ≠ m - 1 := fun he => hn1 (by simp [twoPos, he])
      have hne2 : wordLen t + 1 ≠ m := fun he => hn2 (by simp [twoPos, he])
      have hnt1 : m - 1 ∉ twoPos t := fun ht => hn1 (List.mem_cons_of_mem _ ht)
      have hnt2 : m ∉ twoPos t := fun ht => hn2 (List.mem_cons_of_mem _ ht)
      by_cases hge : m + 1 ≤ wordLen t + 1
      · rw [piProd, if_pos (by omega), piPlus, if_pos hge, ih3 hnt1 hnt2]
      · rw [piProd, if_neg (by omega), piPlus, if_neg hge]

lemma piProd_succ2_nonpos_of_mem (m : ℕ) {v : FibWord} (h : m + 1 ∈ twoPos v) :
    piProd (m + 2) v ≤ 0 := by
  have hsp := (piProd_split (m := m + 2) (by omega) v).1 (by simpa using h)
  rw [hsp]
  have hpos : 0 ≤ piPlus (m + 2) v := (piPlus_bounds (m + 2) v).1
  have hneg : -1 / (((m + 2 : ℕ) : ℝ) - 1) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg (by linarith)
    have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg hneg hpos

/-! ### Section 6: Tridiagonal recurrences, harmonicity, and Plancherel formula for `σ_y` -/

lemma tridiag_det_step {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (hlast_zero : ∀ j : Fin (k + 2), j.1 < k → M (Fin.last (k + 1)) j = 0)
    (hlast_sub : M (Fin.last (k + 1)) (Fin.castSucc (Fin.last k)) = 1)
    (hlast_diag : M (Fin.last (k + 1)) (Fin.last (k + 1)) = 1)
    (hcol_zero : ∀ i : Fin (k + 1), i.1 < k →
      M (Fin.castSucc i) (Fin.last (k + 1)) = 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det -
      M (Fin.castSucc (Fin.last k)) (Fin.last (k + 1)) *
        (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det := by
  rw [Matrix.det_succ_row M (Fin.last (k + 1))]
  let j1 : Fin (k + 2) := Fin.castSucc (Fin.last k)
  let j2 : Fin (k + 2) := Fin.last (k + 1)
  have hj12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this
  rw [Fintype.sum_eq_add j1 j2 hj12 fun j ⟨h1, h2⟩ => by
    have hjlt : j.1 < k := by
      have := j.2
      have hv1 : j.1 ≠ k := fun he => h1 (Fin.ext he)
      have hv2 : j.1 ≠ k + 1 := fun he => h2 (Fin.ext he)
      omega
    simp [hlast_zero j hjlt]]
  have hsr : Fin.succAbove (Fin.last (k + 1)) = Fin.castSucc := Fin.succAbove_last
  have hsgn2 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j2 : ℕ)) = 1 := by
    have hev : (Fin.last (k + 1) : ℕ) + (j2 : ℕ) = 2 * (k + 1) := by simp [j2]; omega
    rw [hev, pow_mul]; norm_num
  have hsgn1 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j1 : ℕ)) = -1 := by
    have hod : (Fin.last (k + 1) : ℕ) + (j1 : ℕ) = 2 * k + 1 := by simp [j1]; omega
    rw [hod, pow_add, pow_mul]; norm_num
  rw [hsgn1, hsgn2, hlast_sub, hlast_diag]
  dsimp only [j2]
  rw [hsr]
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := M.submatrix Fin.castSucc j1.succAbove
  have hN : N.det = M (Fin.castSucc (Fin.last k)) (Fin.last (k + 1)) *
      (M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)).det := by
    rw [Matrix.det_succ_column N (Fin.last k), Fintype.sum_eq_single (Fin.last k) fun i hi => by
      have hilt : i.1 < k := by
        have := i.2
        have hne : i.1 ≠ k := fun he => hi (Fin.ext he)
        omega
      have hsucc : j1.succAbove (Fin.last k) = Fin.last (k + 1) := by
        simp [j1, Fin.succAbove]
      simp [N, hsucc, hcol_zero i hilt]]
    have hsgnN : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
      have hev : (Fin.last k : ℕ) + (Fin.last k : ℕ) = 2 * k := by simp; omega
      rw [hev, pow_mul]; norm_num
    have hsucc_last : j1.succAbove (Fin.last k) = Fin.last (k + 1) := by
      simp [j1, Fin.succAbove]
    have hsubN : N.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
        M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) := by
      ext a b
      have hb : j1.succAbove (Fin.castSucc b) = Fin.castSucc (Fin.castSucc b) :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [j1, Fin.lt_def])
      simp only [Matrix.submatrix_apply, N, Fin.succAbove_last, Function.comp_apply, hb]
    rw [hsgnN, hsubN]
    simp [N, hsucc_last]
  change (-1) * 1 * N.det + 1 * 1 * (M.submatrix Fin.castSucc Fin.castSucc).det = _
  rw [hN]
  ring

lemma matT_det_zero (y : ℕ → ℝ) : (matT y 0).det = 1 := Matrix.det_fin_zero

lemma matT_det_one (y : ℕ → ℝ) : (matT y 1).det = 1 := by
  rw [Matrix.det_fin_one]; simp [matT]

lemma matT_det_succ2 (y : ℕ → ℝ) (k : ℕ) :
    (matT y (k + 2)).det = (matT y (k + 1)).det - y k * (matT y k).det := by
  have h := tridiag_det_step (matT y (k + 2))
    (fun j hj => by
      simp only [matT, Matrix.of_apply, Fin.val_last]; split_ifs <;> first | rfl | omega)
    (by
      simp only [matT, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega)
    (by simp [matT])
    (fun i hi => by
      simp only [matT, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> first | rfl | omega)
  have h1 : (matT y (k + 2)).submatrix Fin.castSucc Fin.castSucc = matT y (k + 1) := by
    ext i j; simp [matT]
  have h2 : (matT y (k + 2)).submatrix (Fin.castSucc ∘ Fin.castSucc)
      (Fin.castSucc ∘ Fin.castSucc) = matT y k := by
    ext i j; simp [matT]
  have h3 : matT y (k + 2) (Fin.castSucc (Fin.last k)) (Fin.last (k + 1)) = y k := by
    simp only [matT, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | rfl | omega
  rw [h, h1, h2, h3]

lemma matS_det_zero (y : ℕ → ℝ) : (matS y 0).det = y 0 := by
  rw [Matrix.det_fin_one]; simp [matS]

lemma matS_det_one (y : ℕ → ℝ) : (matS y 1).det = y 0 - y 1 := by
  rw [Matrix.det_fin_two]
  simp [matS]

lemma matS_det_succ2 (y : ℕ → ℝ) (k : ℕ) :
    (matS y (k + 2)).det = (matS y (k + 1)).det - y (k + 2) * (matS y k).det := by
  have h := tridiag_det_step (matS y (k + 2))
    (fun j hj => by
      simp only [matS, Matrix.of_apply, Fin.val_last]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    (by
      simp only [matS, Matrix.of_apply, Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial])
    (by
      simp only [matS, Matrix.of_apply, Fin.val_last]
      rw [if_neg (by omega), if_pos trivial])
    (fun i hi => by
      simp only [matS, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
  have ha : (matS y (k + 2)).submatrix Fin.castSucc Fin.castSucc = matS y (k + 1) := by
    ext i j; simp [matS]
  have hb : (matS y (k + 2)).submatrix (Fin.castSucc ∘ Fin.castSucc)
      (Fin.castSucc ∘ Fin.castSucc) = matS y k := by
    ext i j; simp [matS]
  have hc : matS y (k + 2) (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2)) = y (k + 2) := by
    simp only [matS, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
    rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
  rw [h, ha, hb, hc]

lemma okadaSchur_nil (y : ℕ → ℝ) : okadaSchur y [] = 1 :=
  matT_det_zero y

lemma okadaSchur_two (y : ℕ → ℝ) (v : FibWord) :
    okadaSchur y (Digit.two :: v) = y (wordLen v) * okadaSchur y v := by
  rw [okadaSchur, okadaSchurAux, matS_det_zero]
  simp [shiftSeq, okadaSchur]

/-- Okada's theorem: `σ_y` is harmonic on `𝕐𝔽` for every real sequence `y`. -/
lemma okadaSchur_harmonic (y : ℕ → ℝ) :
    ∀ u : FibWord, okadaSchur y u = ((coverList u).map (okadaSchur y)).sum := by
  have haux_rep : ∀ (k : ℕ) (v : FibWord),
      okadaSchur y (List.replicate k Digit.one ++ v) = okadaSchurAux y k v := by
    intro k v
    unfold okadaSchur
    have hg : ∀ m : ℕ, okadaSchurAux y m (List.replicate k Digit.one ++ v) =
        okadaSchurAux y (m + k) v := by
      induction k with
      | zero => intro m; simp
      | succ k ih =>
        intro m
        rw [List.replicate_succ, List.cons_append, okadaSchurAux, ih (m + 1)]
        congr 1; omega
    simpa using hg 0
  have hlen_rep : ∀ (k : ℕ) (v : FibWord),
      wordLen (List.replicate k Digit.one ++ v) = k + wordLen v := by
    intro k v
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.cons_append, wordLen, ih]; omega
  have hdecomp : ∀ u : FibWord,
      (∃ k, u = List.replicate k Digit.one) ∨
        ∃ k t, u = List.replicate k Digit.one ++ Digit.two :: t := by
    intro u
    induction u with
    | nil => exact Or.inl ⟨0, rfl⟩
    | cons d u ih =>
      cases d with
      | one =>
        rcases ih with ⟨k, rfl⟩ | ⟨k, t, rfl⟩
        · exact Or.inl ⟨k + 1, by rw [List.replicate_succ]⟩
        · exact Or.inr ⟨k + 1, t, by rw [List.replicate_succ, List.cons_append]⟩
      | two => exact Or.inr ⟨0, u, rfl⟩
  have hmain : ∀ n : ℕ, ∀ u : FibWord, wordLen u = n →
      okadaSchur y u = ((coverList u).map (okadaSchur y)).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hun
      rcases hdecomp u with ⟨k, rfl⟩ | ⟨k, t, rfl⟩
      · cases k with
        | zero =>
          rw [List.replicate_zero, coverList, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, okadaSchur_nil, okadaSchur, okadaSchurAux, okadaSchurAux,
            matT_det_one]
        | succ k =>
          have hl : List.replicate (k + 1) Digit.one =
              Digit.one :: List.replicate k Digit.one := List.replicate_succ
          rw [hl, coverList]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have h1 : okadaSchur y (Digit.one :: List.replicate k Digit.one) =
              (matT y (k + 1)).det := by
            rw [← hl, ← List.append_nil (List.replicate (k + 1) Digit.one), haux_rep,
              okadaSchurAux]
          have h2 : okadaSchur y (Digit.one :: Digit.one :: List.replicate k Digit.one) =
              (matT y (k + 2)).det := by
            rw [show Digit.one :: Digit.one :: List.replicate k Digit.one =
              List.replicate (k + 2) Digit.one ++ [] by simp [List.replicate_succ],
              haux_rep, okadaSchurAux]
          have h3 : okadaSchur y (List.replicate k Digit.one) = (matT y k).det := by
            rw [← List.append_nil (List.replicate k Digit.one), haux_rep, okadaSchurAux]
          have hkl : wordLen (List.replicate k Digit.one) = k := by
            simpa [wordLen] using hlen_rep k []
          rw [okadaSchur_two, h1, h2, h3, hkl, matT_det_succ2]
          ring
      · cases k with
        | zero =>
          simp only [List.replicate_zero, List.nil_append, coverList, List.map_cons,
            List.map_map, Function.comp_def, List.sum_cons]
          have hmap : ((coverList t).map fun w => okadaSchur y (Digit.two :: w)) =
              (coverList t).map fun w => y (wordLen t + 1) * okadaSchur y w := by
            refine List.map_congr_left fun w hw => ?_
            rw [okadaSchur_two, covers_wordLen ((mem_coverList_iff t w).mp hw)]
          rw [hmap, list_sum_mul_left_real]
          have htl : wordLen t < n := by
            rw [← hun]; simp [wordLen]
          rw [← ih (wordLen t) htl t rfl, okadaSchur_two]
          have h12 : okadaSchur y (Digit.one :: Digit.two :: t) =
              (y (wordLen t) - y (wordLen t + 1)) * okadaSchur y t := by
            simp [okadaSchur, okadaSchurAux, matS_det_one, shiftSeq, add_comm 1 (wordLen t)]
          rw [h12]
          ring
        | succ k =>
          rw [List.replicate_succ, List.cons_append, coverList]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have ha : okadaSchur y (Digit.one :: (List.replicate k Digit.one ++ Digit.two :: t)) =
              (matS (shiftSeq y (wordLen t)) (k + 1)).det * okadaSchur y t := by
            have := haux_rep (k + 1) (Digit.two :: t)
            simpa [List.replicate_succ, okadaSchurAux, okadaSchur] using this
          have hb : okadaSchur y
              (Digit.one :: Digit.one :: (List.replicate k Digit.one ++ Digit.two :: t)) =
              (matS (shiftSeq y (wordLen t)) (k + 2)).det * okadaSchur y t := by
            have := haux_rep (k + 2) (Digit.two :: t)
            simpa [List.replicate_succ, okadaSchurAux, okadaSchur] using this
          have hc : okadaSchur y (List.replicate k Digit.one ++ Digit.two :: t) =
              (matS (shiftSeq y (wordLen t)) k).det * okadaSchur y t := by
            simpa [okadaSchurAux, okadaSchur] using haux_rep k (Digit.two :: t)
          have hlen : wordLen (List.replicate k Digit.one ++ Digit.two :: t) =
              k + 2 + wordLen t := by
            rw [hlen_rep, wordLen]; omega
          rw [okadaSchur_two, hlen, ha, hb, hc, matS_det_succ2]
          simp only [shiftSeq]
          ring
  exact fun u => hmain (wordLen u) u rfl

lemma levelSum_okadaSchur (y : ℕ → ℝ) (k : ℕ) :
    ((wordsOfLen k).map fun u => (chainCount [] u : ℝ) * okadaSchur y u).sum = 1 :=
  levelSum_harmonic (okadaSchur_nil y) (fun u _ => okadaSchur_harmonic y u) k le_rfl

/-- The Plancherel sequence `y_P = (1/2, 1/3, 1/4, ...)`. -/
noncomputable def yPlanch : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 2)

lemma matT_det_yPlanch : ∀ k : ℕ, (matT yPlanch k).det = 1 / (Nat.factorial k : ℝ)
  | 0 => by rw [matT_det_zero]; simp
  | 1 => by rw [matT_det_one]; simp
  | k + 2 => by
    rw [matT_det_succ2, matT_det_yPlanch (k + 1), matT_det_yPlanch k]
    simp only [yPlanch, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
    have hk2' : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp
    ring

lemma matS_det_yPlanch (r : ℕ) :
    ∀ k : ℕ, (matS (shiftSeq yPlanch r) k).det =
      (Nat.factorial (r + 1) : ℝ) / (Nat.factorial (r + k + 2) : ℝ)
  | 0 => by
    have hf : (Nat.factorial (r + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
    have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
    have hfac0 : (Nat.factorial (r + 2) : ℝ) =
        ((r : ℝ) + 2) * (Nat.factorial (r + 1) : ℝ) := by
      rw [show r + 2 = (r + 1) + 1 from rfl, Nat.factorial_succ]
      push_cast; ring
    rw [matS_det_zero]
    simp only [shiftSeq, yPlanch, zero_add, Nat.add_zero, hfac0]
    field_simp
  | 1 => by
    have hf : (Nat.factorial (r + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
    have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
    have hr3 : ((r : ℝ) + 3) ≠ 0 := by positivity
    rw [matS_det_one]
    have hfac : (Nat.factorial (r + 1 + 2) : ℝ) =
        ((r : ℝ) + 3) * (((r : ℝ) + 2) * (Nat.factorial (r + 1) : ℝ)) := by
      have : r + 1 + 2 = (r + 2) + 1 := by omega
      rw [this, Nat.factorial_succ, show r + 2 = (r + 1) + 1 from rfl, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    simp only [shiftSeq, yPlanch, zero_add, Nat.cast_add, Nat.cast_one]
    have h1r : (1 : ℝ) + (r : ℝ) + 2 = (r : ℝ) + 3 := by ring
    rw [h1r]
    field_simp
    ring
  | k + 2 => by
    rw [matS_det_succ2, matS_det_yPlanch r (k + 1), matS_det_yPlanch r k]
    have hf : (Nat.factorial (r + k + 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have ha : ((r : ℝ) + (k : ℝ) + 3) ≠ 0 := by positivity
    have hb : ((r : ℝ) + (k : ℝ) + 4) ≠ 0 := by positivity
    have hf1 : (Nat.factorial (r + (k + 1) + 2) : ℝ) =
        ((r : ℝ) + (k : ℝ) + 3) * (Nat.factorial (r + k + 2) : ℝ) := by
      rw [show r + (k + 1) + 2 = (r + k + 2) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hf2 : (Nat.factorial (r + (k + 2) + 2) : ℝ) =
        ((r : ℝ) + (k : ℝ) + 4) *
          (((r : ℝ) + (k : ℝ) + 3) * (Nat.factorial (r + k + 2) : ℝ)) := by
      rw [show r + (k + 2) + 2 = (r + (k + 1) + 2) + 1 by omega, Nat.factorial_succ,
        Nat.cast_mul, hf1]
      push_cast; ring
    have hy : shiftSeq yPlanch r (k + 2) = 1 / ((r : ℝ) + (k : ℝ) + 4) := by
      simp only [shiftSeq, yPlanch]; push_cast; congr 1; ring
    rw [hf1, hf2, hy]
    field_simp
    ring

lemma okadaSchurAux_yPlanch :
    ∀ (u : FibWord) (k : ℕ),
      okadaSchurAux yPlanch k u =
        (chainCount [] u : ℝ) / (Nat.factorial (k + wordLen u) : ℝ)
  | [], k => by simp [okadaSchurAux, matT_det_yPlanch, chainCount_self, wordLen]
  | Digit.one :: u, k => by
    rw [okadaSchurAux, okadaSchurAux_yPlanch u (k + 1), chainCount_nil_one, wordLen,
      show k + 1 + wordLen u = k + (1 + wordLen u) by omega]
  | Digit.two :: v, k => by
    rw [okadaSchurAux, matS_det_yPlanch, okadaSchurAux_yPlanch v 0, zero_add,
      chainCount_nil_two, wordLen]
    have hfv : (Nat.factorial (wordLen v) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : (Nat.factorial (k + (2 + wordLen v)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show wordLen v + k + 2 = k + (2 + wordLen v) by omega, Nat.factorial_succ]
    push_cast
    field_simp

lemma okadaSchur_yPlanch (u : FibWord) :
    okadaSchur yPlanch u = (chainCount [] u : ℝ) / (Nat.factorial (wordLen u) : ℝ) := by
  simpa [okadaSchur] using okadaSchurAux_yPlanch u 0

/-! ### Section 7: Both directions of the main equivalence -/

/-- Discrete contraction lemma for the Martin kernel along `v_n = 2^n`. -/
lemma tendsto_two_pow_step {a b : ℕ → ℝ} {c : ℕ} (hc : 2 ≤ c) {L : ℝ}
    (hb : Tendsto b atTop (nhds L))
    (hrec : ∀ n : ℕ,
      a (n + 1) = (1 / (2 * (n : ℝ) + 1)) * b n + (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * a n) :
    Tendsto a atTop (nhds (L / (c : ℝ))) := by
  have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < (c : ℝ) := by linarith
  rw [Metric.tendsto_atTop] at hb ⊢
  intro ε hε
  obtain ⟨N0, hN0⟩ := hb (ε / 2) (half_pos hε)
  let N : ℕ := max N0 c
  let e : ℕ → ℝ := fun n => |a n - L / (c : ℝ)|
  let f : ℕ → ℝ := fun n => max (e n - ε / 2) 0
  have hf_step : ∀ n : ℕ, N ≤ n →
      (2 * ((n + 1 : ℕ) : ℝ) - 1) * f (n + 1) ≤ (2 * (n : ℝ) - 1) * f n := by
    intro n hn
    have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hnc : c ≤ n := le_trans (le_max_right _ _) hn
    have hncr : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnc
    have hd0 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
    have hcoef_nn : 0 ≤ 1 - (c : ℝ) / (2 * (n : ℝ) + 1) := by
      rw [sub_nonneg, div_le_one hd0]; linarith
    have heq : a (n + 1) - L / (c : ℝ) =
        (1 / (2 * (n : ℝ) + 1)) * (b n - L) +
          (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * (a n - L / (c : ℝ)) := by
      rw [hrec n]; field_simp; ring
    have hbn : |b n - L| ≤ ε / 2 := by
      have := hN0 n hnN0; rw [Real.dist_eq] at this; exact le_of_lt this
    have he_le : e (n + 1) ≤
        (ε / 2) / (2 * (n : ℝ) + 1) + (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * e n := by
      calc e (n + 1)
          ≤ |(1 / (2 * (n : ℝ) + 1)) * (b n - L)| +
              |(1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * (a n - L / (c : ℝ))| := by
            simp only [e]; rw [heq]; exact abs_add_le _ _
        _ = (1 / (2 * (n : ℝ) + 1)) * |b n - L| +
              (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * e n := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hcoef_nn]
        _ ≤ (ε / 2) / (2 * (n : ℝ) + 1) + (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * e n := by
            have : (1 / (2 * (n : ℝ) + 1)) * |b n - L| ≤ (1 / (2 * (n : ℝ) + 1)) * (ε / 2) :=
              mul_le_mul_of_nonneg_left hbn (by positivity)
            linarith [show (1 / (2 * (n : ℝ) + 1)) * (ε / 2) = (ε / 2) / (2 * (n : ℝ) + 1) by ring]
    have hen_le : e n ≤ f n + ε / 2 := by
      have : e n - ε / 2 ≤ f n := le_max_left _ _; linarith
    have hfn_nn : 0 ≤ f n := le_max_right _ _
    have hdiff : e (n + 1) - ε / 2 ≤ (1 - 2 / (2 * (n : ℝ) + 1)) * f n := by
      have h1 : e (n + 1) ≤ (ε / 2) / (2 * (n : ℝ) + 1) +
          (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * (f n + ε / 2) := by
        linarith [mul_le_mul_of_nonneg_left hen_le hcoef_nn]
      have h2 : (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * f n ≤
          (1 - 2 / (2 * (n : ℝ) + 1)) * f n := by
        refine mul_le_mul_of_nonneg_right ?_ hfn_nn
        have : 2 / (2 * (n : ℝ) + 1) ≤ (c : ℝ) / (2 * (n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hcr hd0.le
        linarith
      have h3 : (ε / 2) / (2 * (n : ℝ) + 1) +
          (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * (ε / 2) ≤ ε / 2 := by
        have : (1 - (c : ℝ)) * (ε / 2) / (2 * (n : ℝ) + 1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
            hd0.le
        have hid : (ε / 2) / (2 * (n : ℝ) + 1) +
            (1 - (c : ℝ) / (2 * (n : ℝ) + 1)) * (ε / 2) - ε / 2 =
            (1 - (c : ℝ)) * (ε / 2) / (2 * (n : ℝ) + 1) := by field_simp; ring
        linarith
      linarith
    have hf1_le : f (n + 1) ≤ (1 - 2 / (2 * (n : ℝ) + 1)) * f n := by
      refine max_le hdiff (mul_nonneg ?_ hfn_nn)
      rw [sub_nonneg, div_le_one hd0]; linarith
    have hmul := mul_le_mul_of_nonneg_left hf1_le hd0.le
    have hlhs : (2 * ((n + 1 : ℕ) : ℝ) - 1) = 2 * (n : ℝ) + 1 := by push_cast; ring
    have hrhs : (2 * (n : ℝ) + 1) * ((1 - 2 / (2 * (n : ℝ) + 1)) * f n) =
        (2 * (n : ℝ) - 1) * f n := by field_simp; ring
    rw [hlhs]; linarith
  have hf_iter : ∀ k : ℕ, (2 * ((N + k : ℕ) : ℝ) - 1) * f (N + k) ≤ (2 * (N : ℝ) - 1) * f N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega]
      exact le_trans (hf_step (N + k) (Nat.le_add_right N k)) ih
  let C : ℝ := (2 * (N : ℝ) - 1) * f N
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε + 1)
  refine ⟨max N M, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hnc : (2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans hc (le_trans (le_max_right N0 c) hnN)
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hfnC : (2 * (n : ℝ) - 1) * f n ≤ C := by
    have := hf_iter (n - N)
    rwa [Nat.add_sub_of_le hnN] at this
  have hCnn : 0 ≤ C := by
    refine le_trans ?_ hfnC
    exact mul_nonneg hden.le (le_max_right _ _)
  have hfn_lt : f n < ε / 2 := by
    rw [← mul_lt_mul_iff_right₀ hden]
    have hMr : 2 * C / ε + 1 < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
    have hmul : C < (2 * (n : ℝ) - 1) * (ε / 2) := by
      have : 2 * C < (2 * (n : ℝ) - 2) * ε := by
        have := (mul_lt_mul_iff_left₀ hε).mpr (show 2 * C / ε < (n : ℝ) - 1 by linarith)
        have hce : 2 * C / ε * ε = 2 * C := div_mul_cancel₀ _ hε.ne'
        linarith
      linarith [hCnn]
    exact lt_of_le_of_lt hfnC hmul
  rw [Real.dist_eq]
  have : e n - ε / 2 < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hfn_lt
  linarith

lemma wordLen_replicate_two : ∀ n : ℕ, wordLen (List.replicate n Digit.two) = 2 * n
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, wordLen, wordLen_replicate_two n]; omega

lemma yPlanch_mem_martinBoundary : okadaSchur yPlanch ∈ martinBoundary := by
  let v : ℕ → FibWord := fun n => List.replicate n Digit.two
  refine ⟨v, ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => by simp only [v, wordLen_replicate_two]; omega⟩
  · have htend_two : ∀ x : FibWord,
        Tendsto (fun n => martinKernel x (v n)) atTop (nhds (okadaSchur yPlanch x)) →
        Tendsto (fun n => martinKernel (Digit.two :: x) (v n)) atTop
          (nhds (okadaSchur yPlanch (Digit.two :: x))) := by
      intro x hx
      have hrec : ∀ n : ℕ,
          martinKernel (Digit.two :: x) (v (n + 1)) =
            (1 / (2 * (n : ℝ) + 1)) * martinKernel x (v n) +
              (1 - (((wordLen x + 2 : ℕ) : ℝ) / (2 * (n : ℝ) + 1))) *
                martinKernel (Digit.two :: x) (v n) := by
        intro n
        simp only [v, List.replicate_succ]
        rw [martinKernel_two_two, wordLen_replicate_two]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have ht := tendsto_two_pow_step (a := fun n => martinKernel (Digit.two :: x) (v n))
        (c := wordLen x + 2) (by omega) hx hrec
      have hlim : okadaSchur yPlanch x / ((wordLen x + 2 : ℕ) : ℝ) =
          okadaSchur yPlanch (Digit.two :: x) := by
        rw [okadaSchur_yPlanch, okadaSchur_yPlanch, chainCount_nil_two, wordLen,
          show 2 + wordLen x = (wordLen x + 1) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        have hf : (Nat.factorial (wordLen x) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h1 : ((wordLen x : ℝ) + 1) ≠ 0 := by positivity
        have h2 : ((wordLen x : ℝ) + 2) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      rwa [hlim] at ht
    have hmain : ∀ m : ℕ, ∀ u : FibWord, wordLen u = m →
        Tendsto (fun n => martinKernel u (v n)) atTop (nhds (okadaSchur yPlanch u)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro u hum
        cases u with
        | nil =>
          simp only [martinKernel_nil, okadaSchur_nil]
          exact tendsto_const_nhds
        | cons d x =>
          cases d with
          | two =>
            refine htend_two x (ih (wordLen x) (by rw [← hum, wordLen]; omega) x rfl)
          | one =>
            let tailCovers : List FibWord :=
              match x with
              | [] => []
              | Digit.one :: s => [Digit.two :: s]
              | Digit.two :: s => (coverList s).map (Digit.two :: ·)
            have hcov_eq : coverList x = (Digit.one :: x) :: tailCovers := by
              cases x with
              | nil => rfl
              | cons dx s => cases dx <;> rfl
            have htail_tend : ∀ w ∈ tailCovers,
                Tendsto (fun n => martinKernel w (v n)) atTop (nhds (okadaSchur yPlanch w)) := by
              intro w hw
              cases x with
              | nil => simp only [tailCovers] at hw; nomatch hw
              | cons dx s =>
                cases dx with
                | one =>
                  simp only [tailCovers, List.mem_singleton] at hw
                  subst hw
                  exact htend_two s
                    (ih (wordLen s) (by rw [← hum]; simp [wordLen]; omega) s rfl)
                | two =>
                  simp only [tailCovers, List.mem_map] at hw
                  obtain ⟨s', hs', rfl⟩ := hw
                  have hsl := covers_wordLen ((mem_coverList_iff s s').mp hs')
                  exact htend_two s'
                    (ih (wordLen s') (by rw [← hum]; simp [wordLen]; omega) s' rfl)
            have hsum_tend :
                Tendsto (fun n => (tailCovers.map fun w => martinKernel w (v n)).sum) atTop
                  (nhds ((tailCovers.map (okadaSchur yPlanch)).sum)) := by
              have hlist : ∀ l : List FibWord,
                  (∀ w ∈ l, Tendsto (fun n => martinKernel w (v n)) atTop
                    (nhds (okadaSchur yPlanch w))) →
                  Tendsto (fun n => (l.map fun w => martinKernel w (v n)).sum) atTop
                    (nhds ((l.map (okadaSchur yPlanch)).sum)) := by
                intro l hl
                induction l with
                | nil => simp
                | cons a l ihl =>
                  simp only [List.map_cons, List.sum_cons]
                  exact (hl a (List.mem_cons_self ..)).add
                    (ihl fun w hw => hl w (List.mem_cons_of_mem _ hw))
              exact hlist tailCovers htail_tend
            have hx_tend := ih (wordLen x) (by rw [← hum, wordLen]; omega) x rfl
            have hsub := hx_tend.sub hsum_tend
            have hlim_eq : okadaSchur yPlanch x - (tailCovers.map (okadaSchur yPlanch)).sum =
                okadaSchur yPlanch (Digit.one :: x) := by
              have hh := okadaSchur_harmonic yPlanch x
              rw [hcov_eq, List.map_cons, List.sum_cons] at hh
              linarith
            rw [hlim_eq] at hsub
            refine hsub.congr' (eventuallyEq_iff_exists_mem.mpr
              ⟨Set.Ici (wordLen x + 1), mem_atTop _, fun n hn => ?_⟩)
            have hn' : wordLen x + 1 ≤ n := hn
            have hst := martinKernel_step (u := x) (v := v n)
              (by simp only [v, wordLen_replicate_two]; omega)
            rw [hcov_eq, List.map_cons, List.sum_cons] at hst
            linarith
    exact fun u => hmain (wordLen u) u rfl

lemma tendsto_list_sum {α : Type*} (l : List α) (f : α → ℕ → ℝ) (g : α → ℝ)
    (h : ∀ a ∈ l, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun n => (l.map fun a => f a n).sum) atTop (nhds ((l.map g).sum)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Subsequence extraction from a strict predicate holding infinitely often. -/
lemma subseq_of_frequently {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  rw [frequently_atTop] at h
  have hstep : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ P n := fun m => by
    obtain ⟨n, hn, hp⟩ := h (m + 1)
    exact ⟨n, by omega, hp⟩
  choose nxt hnxt using hstep
  obtain ⟨n0, _, hp0⟩ := h 0
  let φ : ℕ → ℕ := fun k => Nat.rec n0 (fun _ prev => nxt prev) k
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k => (hnxt (φ k)).1
  have hprop : ∀ k, P (φ k) := by
    intro k; cases k with | zero => exact hp0 | succ k => exact (hnxt (φ k)).2
  exact ⟨φ, hmono, hprop⟩

/-- Core classification: any strictly positive Okada-Schur function in the Martin boundary `E` of
`𝕐𝔽` must come from the Plancherel sequence `y i = 1 / (i + 2)`. -/
lemma eq_planch_of_mem_martinBoundary {y : ℕ → ℝ}
    (hpos : ∀ u : FibWord, 0 < okadaSchur y u)
    (hmem : okadaSchur y ∈ martinBoundary) :
    ∀ i : ℕ, y i = 1 / ((i : ℝ) + 2) := by
  obtain ⟨v, _, hv⟩ := hmem
  have hy_pos : ∀ i : ℕ, 0 < y i := by
    intro i
    have hu : ∀ j : ℕ, wordLen (List.replicate j Digit.one) = j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [List.replicate_succ, wordLen, ih, add_comm]
    let u := List.replicate i Digit.one
    have h2 := hpos (Digit.two :: u)
    rw [okadaSchur_two, hu i] at h2
    exact pos_of_mul_pos_left h2 (hpos u).le
  -- For every `m ≥ 2`, `π_m(v_n) → P m := 1 - m · y (m - 2) < 1`.
  have hpi_tend : ∀ m : ℕ, 2 ≤ m →
      Tendsto (fun n => piProd m (v n)) atTop (nhds (1 - (m : ℝ) * y (m - 2))) := by
    intro m hm
    have hG_tend : Tendsto (fun n => sumG m (v n)) atTop (nhds (y (m - 2))) := by
      have ht := tendsto_list_sum (wordsOfLen (m - 2))
        (fun x n => (chainCount [] x : ℝ) * martinKernel (Digit.two :: x) (v n))
        (fun x => (chainCount [] x : ℝ) * okadaSchur y (Digit.two :: x))
        (fun x _ => (hv (Digit.two :: x)).const_mul _)
      have hlim : ((wordsOfLen (m - 2)).map fun x =>
          (chainCount [] x : ℝ) * okadaSchur y (Digit.two :: x)).sum = y (m - 2) := by
        have hm1 : ((wordsOfLen (m - 2)).map fun x =>
              (chainCount [] x : ℝ) * okadaSchur y (Digit.two :: x)) =
            (wordsOfLen (m - 2)).map fun x =>
              y (m - 2) * ((chainCount [] x : ℝ) * okadaSchur y x) := by
          refine List.map_congr_left fun x hx => ?_
          have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
          rw [okadaSchur_two, hxl]; ring
        rw [hm1, list_sum_mul_left_real, levelSum_okadaSchur, mul_one]
      rwa [hlim] at ht
    have h1 : Tendsto (fun n => 1 - (m : ℝ) * sumG m (v n)) atTop
        (nhds (1 - (m : ℝ) * y (m - 2))) :=
      tendsto_const_nhds.sub (hG_tend.const_mul _)
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    refine h1.congr fun n => ?_
    rw [sumG_eq m hm (v n), mul_div_cancel₀ _ hm0]; ring
  have hH_tend : ∀ m : ℕ, 2 ≤ m →
      Tendsto (fun n => sumH m (v n)) atTop (nhds (y m * y (m - 2))) := by
    intro m hm
    have ht := tendsto_list_sum (wordsOfLen (m - 2))
      (fun x n => (chainCount [] x : ℝ) * martinKernel (Digit.two :: Digit.two :: x) (v n))
      (fun x => (chainCount [] x : ℝ) * okadaSchur y (Digit.two :: Digit.two :: x))
      (fun x _ => (hv (Digit.two :: Digit.two :: x)).const_mul _)
    have hlim : ((wordsOfLen (m - 2)).map fun x =>
        (chainCount [] x : ℝ) * okadaSchur y (Digit.two :: Digit.two :: x)).sum =
        y m * y (m - 2) := by
      have hm1 : ((wordsOfLen (m - 2)).map fun x =>
            (chainCount [] x : ℝ) * okadaSchur y (Digit.two :: Digit.two :: x)) =
          (wordsOfLen (m - 2)).map fun x =>
            (y m * y (m - 2)) * ((chainCount [] x : ℝ) * okadaSchur y x) := by
        refine List.map_congr_left fun x hx => ?_
        have hxl : wordLen x = m - 2 := (mem_wordsOfLen_iff _ x).mp hx
        have h2xl : wordLen (Digit.two :: x) = m := by rw [wordLen]; omega
        rw [okadaSchur_two, h2xl, okadaSchur_two, hxl]; ring
      rw [hm1, list_sum_mul_left_real, levelSum_okadaSchur, mul_one]
    rwa [hlim] at ht
  -- Fix `i : ℕ` and set `m = i + 2 ≥ 2`; we show `P = 1 - m · y i = 0`.
  intro i
  let m : ℕ := i + 2
  have hm : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  set P : ℝ := 1 - (m : ℝ) * y i
  set Q : ℝ := 1 - ((m : ℝ) + 2) * y m
  have hP_lt : P < 1 := by simp only [P]; linarith [mul_pos hm0 (hy_pos i)]
  have hQ_lt : Q < 1 := by simp only [Q]; linarith [mul_pos hm2 (hy_pos m)]
  have hPt : Tendsto (fun n => piProd m (v n)) atTop (nhds P) := by
    simpa [m, P] using hpi_tend m hm
  have hQt : Tendsto (fun n => piProd (m + 2) (v n)) atTop (nhds Q) := by
    have := hpi_tend (m + 2) (by omega)
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    simpa [Q, hcast] using this
  have hHt : Tendsto (fun n => sumH m (v n)) atTop (nhds (((1 - Q) / ((m : ℝ) + 2)) *
      ((1 - P) / (m : ℝ)))) := by
    have h1 : (1 - Q) / ((m : ℝ) + 2) = y m := by simp only [Q]; field_simp; ring
    have h2 : (1 - P) / (m : ℝ) = y i := by simp only [P]; field_simp; ring
    rw [h1, h2]
    simpa [m] using hH_tend m hm
  -- Relation from `sumH_eq` whenever `cCoeff m (v (φ k)) = C` is constant along a subsequence `φ`.
  have hrel_of_const : ∀ (C : ℝ) (φ : ℕ → ℕ), StrictMono φ →
      (∀ k, cCoeff m (v (φ k)) = C) →
      (m : ℝ) * P = ((m : ℝ) * C + 2 - 2 * P) * Q := by
    intro C φ hφ hC
    have hsubH := hHt.comp hφ.tendsto_atTop
    have hrhs : Tendsto (fun k =>
        1 / ((m : ℝ) * ((m : ℝ) + 2)) - piProd m (v (φ k)) / (2 * (m : ℝ)) +
          C * piProd (m + 2) (v (φ k)) / (2 * ((m : ℝ) + 2))) atTop
        (nhds (1 / ((m : ℝ) * ((m : ℝ) + 2)) - P / (2 * (m : ℝ)) +
          C * Q / (2 * ((m : ℝ) + 2)))) := by
      refine ((tendsto_const_nhds.sub ((hPt.comp hφ.tendsto_atTop).div_const _)).add
        (((hQt.comp hφ.tendsto_atTop).const_mul C).div_const _))
    have hcongr : Tendsto (fun k => sumH m (v (φ k))) atTop
        (nhds (1 / ((m : ℝ) * ((m : ℝ) + 2)) - P / (2 * (m : ℝ)) +
          C * Q / (2 * ((m : ℝ) + 2)))) :=
      hrhs.congr fun k => by rw [sumH_eq m hm (v (φ k)), hC k]
    have heq := tendsto_nhds_unique hsubH hcongr
    have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
    have hm2' : ((m : ℝ) + 2) ≠ 0 := hm2.ne'
    have hcleared : 2 * (1 - Q) * (1 - P) = 2 - ((m : ℝ) + 2) * P + (m : ℝ) * C * Q := by
      field_simp at heq
      linarith
    linarith
  -- Helper closing `p = 0` from `0 ≤ p ≤ 1`, `0 ≤ Q`, `Q ^ m ≤ p ^ (m + 2)`,
  -- `m · p = (m + 2 - 2 p) · Q`, and `Q < 1`.
  have hclose : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ Q →
      Q ^ m ≤ p ^ (m + 2) → (m : ℝ) * p = ((m : ℝ) + 2 - 2 * p) * Q → p = 0 := by
    intro p hp0 hp1 _ hQpow hpQ
    rcases eq_or_lt_of_le hp0 with hpz | hplt
    · exact hpz.symm
    · exfalso
      rcases eq_or_lt_of_le hp1 with hp1eq | hp1lt
      · subst hp1eq
        have : Q = 1 := by
          have : (m : ℝ) * 1 = (m : ℝ) * Q := by linarith
          exact mul_left_cancel₀ hm0.ne' this.symm
        linarith
      · have hpos_d : 0 < (m : ℝ) + 2 - 2 * p := by linarith
        have hpow_eq : ((m : ℝ) * p) ^ m = ((m : ℝ) + 2 - 2 * p) ^ m * Q ^ m := by
          rw [hpQ, mul_pow]
        have hle : ((m : ℝ) * p) ^ m ≤ ((m : ℝ) + 2 - 2 * p) ^ m * p ^ (m + 2) := by
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_left hQpow (pow_nonneg hpos_d.le m)
        have hcanc : (m : ℝ) ^ m ≤ ((m : ℝ) + 2 - 2 * p) ^ m * p ^ 2 := by
          have hpm : 0 < p ^ m := pow_pos hplt m
          refine le_of_mul_le_mul_right ?_ hpm
          calc (m : ℝ) ^ m * p ^ m = ((m : ℝ) * p) ^ m := (mul_pow _ _ _).symm
            _ ≤ ((m : ℝ) + 2 - 2 * p) ^ m * p ^ (m + 2) := hle
            _ = ((m : ℝ) + 2 - 2 * p) ^ m * p ^ 2 * p ^ m := by
              rw [mul_assoc, ← pow_add, add_comm 2 m]
        exact not_lt_of_ge hcanc (strict_moment_ineq hm hplt hp1lt)
  -- Five-way pigeonhole on membership of `m - 1`, `m`, `m + 1` in `twoPos (v n)`.
  let A1 : ℕ → Prop := fun n => m ∈ twoPos (v n)
  let A2 : ℕ → Prop := fun n => m - 1 ∈ twoPos (v n) ∧ m + 1 ∈ twoPos (v n)
  let A3 : ℕ → Prop := fun n => m - 1 ∈ twoPos (v n) ∧ m + 1 ∉ twoPos (v n)
  let A4 : ℕ → Prop := fun n => m - 1 ∉ twoPos (v n) ∧ m ∉ twoPos (v n) ∧ m + 1 ∈ twoPos (v n)
  let A5 : ℕ → Prop := fun n => m - 1 ∉ twoPos (v n) ∧ m ∉ twoPos (v n) ∧ m + 1 ∉ twoPos (v n)
  have hcover : ∀ n : ℕ, A1 n ∨ A2 n ∨ A3 n ∨ A4 n ∨ A5 n := by
    intro n
    by_cases h1 : m ∈ twoPos (v n)
    · exact Or.inl h1
    · by_cases h0 : m - 1 ∈ twoPos (v n)
      · by_cases h2 : m + 1 ∈ twoPos (v n)
        · exact Or.inr (Or.inl ⟨h0, h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h0, h2⟩))
      · by_cases h2 : m + 1 ∈ twoPos (v n)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2⟩)))
  have hfreq_all : ∃ᶠ n in atTop, A1 n ∨ A2 n ∨ A3 n ∨ A4 n ∨ A5 n :=
    Frequently.of_forall hcover
  simp only [frequently_or_distrib] at hfreq_all
  have hP_zero : P = 0 := by
    rcases hfreq_all with hf1 | hf2 | hf3 | hf4 | hf5
    · -- Case 1: `m ∈ twoPos (v n)` infinitely often ⇒ `π_m(v n) = 0` ⇒ `P = 0`.
      obtain ⟨φ, hφ, hp⟩ := subseq_of_frequently hf1
      have h0 : Tendsto (fun k => piProd m (v (φ k))) atTop (nhds 0) :=
        tendsto_const_nhds.congr fun k => ((piProd_split hm (v (φ k))).2.1 (hp k)).symm
      exact tendsto_nhds_unique (hPt.comp hφ.tendsto_atTop) h0
    · -- Case 2: `m - 1 ∈ pos` and `m + 1 ∈ pos` infinitely often.
      obtain ⟨φ, hφ, hp⟩ := subseq_of_frequently hf2
      have hrel := hrel_of_const (-3 / ((m : ℝ) - 1)) φ hφ fun k => by
        simp [cCoeff, (hp k).1]
      set p : ℝ := -((m : ℝ) - 1) * P
      have hpt : Tendsto (fun k => piPlus m (v (φ k))) atTop (nhds p) := by
        refine ((hPt.comp hφ.tendsto_atTop).const_mul (-((m : ℝ) - 1))).congr fun k => ?_
        simp only [Function.comp_apply]
        rw [(piProd_split hm (v (φ k))).1 (hp k).1]
        have : ((m : ℝ) - 1) ≠ 0 := hm1.ne'
        field_simp
      have hp0 : 0 ≤ p := ge_of_tendsto' hpt fun k => (piPlus_bounds m (v (φ k))).1
      have hp1 : p ≤ 1 := le_of_tendsto' hpt fun k => (piPlus_bounds m (v (φ k))).2
      have hQ0 : Q ≤ 0 := le_of_tendsto' (hQt.comp hφ.tendsto_atTop) fun k =>
        piProd_succ2_nonpos_of_mem m (hp k).2
      have hpQ : (m : ℝ) * p = ((m : ℝ) + 2 - 2 * p) * Q := by
        have hm1' : ((m : ℝ) - 1) ≠ 0 := hm1.ne'
        have hP_eq : P = -p / ((m : ℝ) - 1) := by simp only [p]; field_simp
        rw [hP_eq] at hrel
        field_simp at hrel
        linarith
      have hrhs_np : ((m : ℝ) + 2 - 2 * p) * Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hQ0
      have hp_eq : p = 0 := by
        have : (m : ℝ) * p ≤ 0 := by linarith
        have : p ≤ 0 := nonpos_of_mul_nonpos_right this hm0
        linarith
      have : -((m : ℝ) - 1) * P = 0 := hp_eq
      exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hm1.ne')
    · -- Case 3: `m - 1 ∈ pos` and `m + 1 ∉ pos` infinitely often.
      obtain ⟨φ, hφ, hp⟩ := subseq_of_frequently hf3
      have hrel := hrel_of_const (-3 / ((m : ℝ) - 1)) φ hφ fun k => by
        simp [cCoeff, (hp k).1]
      set p : ℝ := -((m : ℝ) - 1) * P
      have hpt : Tendsto (fun k => piPlus m (v (φ k))) atTop (nhds p) := by
        refine ((hPt.comp hφ.tendsto_atTop).const_mul (-((m : ℝ) - 1))).congr fun k => ?_
        simp only [Function.comp_apply]
        rw [(piProd_split hm (v (φ k))).1 (hp k).1]
        have : ((m : ℝ) - 1) ≠ 0 := hm1.ne'
        field_simp
      have hp0 : 0 ≤ p := ge_of_tendsto' hpt fun k => (piPlus_bounds m (v (φ k))).1
      have hp1 : p ≤ 1 := le_of_tendsto' hpt fun k => (piPlus_bounds m (v (φ k))).2
      have hQ0 : 0 ≤ Q := ge_of_tendsto' (hQt.comp hφ.tendsto_atTop) fun k =>
        (piProd_succ2_of_not_mem hm (hp k).2).1
      have hQpow : Q ^ m ≤ p ^ (m + 2) :=
        le_of_tendsto_of_tendsto' ((hQt.comp hφ.tendsto_atTop).pow m) (hpt.pow (m + 2))
          fun k => (piProd_succ2_of_not_mem hm (hp k).2).2
      have hpQ : (m : ℝ) * p = ((m : ℝ) + 2 - 2 * p) * Q := by
        have hm1' : ((m : ℝ) - 1) ≠ 0 := hm1.ne'
        have hP_eq : P = -p / ((m : ℝ) - 1) := by simp only [p]; field_simp
        rw [hP_eq] at hrel
        field_simp at hrel
        linarith
      have hp_eq : p = 0 := hclose p hp0 hp1 hQ0 hQpow hpQ
      exact (mul_eq_zero.mp hp_eq).resolve_left (neg_ne_zero.mpr hm1.ne')
    · -- Case 4: `m - 1, m ∉ pos` and `m + 1 ∈ pos` infinitely often.
      obtain ⟨φ, hφ, hp⟩ := subseq_of_frequently hf4
      have hrel := hrel_of_const 1 φ hφ fun k => by simp [cCoeff, (hp k).1, (hp k).2.1]
      have hP0 : 0 ≤ P := ge_of_tendsto' (hPt.comp hφ.tendsto_atTop) fun k => by
        simp only [Function.comp_apply]
        rw [(piProd_split hm (v (φ k))).2.2 (hp k).1 (hp k).2.1]
        exact (piPlus_bounds m (v (φ k))).1
      have hQ0 : Q ≤ 0 := le_of_tendsto' (hQt.comp hφ.tendsto_atTop) fun k =>
        piProd_succ2_nonpos_of_mem m (hp k).2.2
      have hrhs_np : ((m : ℝ) + 2 - 2 * P) * Q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hQ0
      have : P ≤ 0 := nonpos_of_mul_nonpos_right (by linarith : (m : ℝ) * P ≤ 0) hm0
      linarith
    · -- Case 5: `m - 1, m, m + 1 ∉ pos` infinitely often.
      obtain ⟨φ, hφ, hp⟩ := subseq_of_frequently hf5
      have hrel := hrel_of_const 1 φ hφ fun k => by simp [cCoeff, (hp k).1, (hp k).2.1]
      have hP_eq_plus : ∀ k, piProd m (v (φ k)) = piPlus m (v (φ k)) := fun k =>
        (piProd_split hm (v (φ k))).2.2 (hp k).1 (hp k).2.1
      have hP0 : 0 ≤ P := ge_of_tendsto' (hPt.comp hφ.tendsto_atTop) fun k => by
        simp only [Function.comp_apply, hP_eq_plus k]
        exact (piPlus_bounds m (v (φ k))).1
      have hQ0 : 0 ≤ Q := ge_of_tendsto' (hQt.comp hφ.tendsto_atTop) fun k =>
        (piProd_succ2_of_not_mem hm (hp k).2.2).1
      have hQpow : Q ^ m ≤ P ^ (m + 2) :=
        le_of_tendsto_of_tendsto' ((hQt.comp hφ.tendsto_atTop).pow m)
          ((hPt.comp hφ.tendsto_atTop).pow (m + 2)) fun k => by
            simp only [Function.comp_apply, hP_eq_plus k]
            exact (piProd_succ2_of_not_mem hm (hp k).2.2).2
      have hpQ : (m : ℝ) * P = ((m : ℝ) + 2 - 2 * P) * Q := by linarith
      exact hclose P hP0 hP_lt.le hQ0 hQpow hpQ
  have hm_eq : (m : ℝ) = (i : ℝ) + 2 := by simp only [m]; push_cast; ring
  have h1 : (m : ℝ) * y i = 1 := by simp only [P] at hP_zero; linarith
  rw [← hm_eq, eq_div_iff hm0.ne', mul_comm]
  exact h1

theorem solution_main :
    ∀ y : ℕ → ℝ,
      (∀ u : FibWord, 0 < okadaSchur y u) →
      (okadaSchur y ∈ martinBoundary ↔ ∀ i : ℕ, y i = 1 / ((i : ℝ) + 2)) := by
  intro y hpos
  refine ⟨eq_planch_of_mem_martinBoundary hpos, fun hy => ?_⟩
  have hyeq : y = yPlanch := funext hy
  rw [hyeq]
  exact yPlanch_mem_martinBoundary

end OMA.P_mo_384280

theorem OMA.solution : type_of% @OMA.S_mo_384280.main :=
  OMA.P_mo_384280.solution_main
