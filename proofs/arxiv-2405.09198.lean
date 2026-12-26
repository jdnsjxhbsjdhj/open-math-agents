import OMAStatements.S_arxiv_2405_09198
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2405_09198 Finset

lemma tele (f : ℤ → ℤ) (a : ℤ) (k : ℕ) :
    |f (a + k) - f a| ≤ ∑ x ∈ Ico a (a + k), (f (x + 1) - f x) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Ico a (a + ((k + 1 : ℕ) : ℤ)) = insert (a + (k : ℤ)) (Ico a (a + k)) := by
      ext x; simp only [mem_Ico, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp)]
    have h1 : |f (a + k + 1) - f (a + k)| ≤ (f (a + k + 1) - f (a + k)) ^ 2 := by
      rw [← sq_abs]
      exact Int.le_self_sq _
    have h2 := abs_sub_le (f (a + k + 1)) (f (a + k)) (f a)
    have h3 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
    rw [h3]
    linarith

lemma row (f : ℤ → ℤ) (a b m : ℤ) (h1 : a ≤ m) (h2 : m ≤ b) (fa : f a = -1) (fb : f b = -1) :
    2 * (f m + 1) ≤ ∑ x ∈ Ico a b, (f (x + 1) - f x) ^ 2 := by
  have h : Ico a b = Ico a m ∪ Ico m b := by
    ext x; simp only [mem_Ico, mem_union]; omega
  have hd : Disjoint (Ico a m) (Ico m b) := by
    rw [disjoint_left]; intro x; simp only [mem_Ico]; omega
  rw [h, sum_union hd]
  obtain ⟨k, rfl⟩ := Int.le.dest h1
  obtain ⟨l, rfl⟩ := Int.le.dest h2
  have e1 := tele f a k
  have e2 := tele f (a + k) l
  have e3 := le_abs_self (f (a + k) - f a)
  have e4 := neg_abs_le (f (a + k + l) - f (a + k))
  linarith

lemma sum_ind (A R : Finset ℤ) (h : A ⊆ R) : (∑ y ∈ R, if y ∈ A then (1 : ℤ) else 0) = A.card := by
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 h]

lemma half (g : ℤ → ℤ → SignType) (a b : ℤ) (A B : Finset ℤ)
    (hA : ∀ y ∈ A, ∃ x, g y x ≠ -1) (hB : ∀ y ∈ B, ∃ x, g y x = 1)
    (hs : ∀ y x, g y x ≠ -1 → a < x ∧ x < b ∧ a < y ∧ y < b) :
    2 * ((A.card : ℤ) + B.card) ≤
      ∑ y ∈ Ico a b, ∑ x ∈ Ico a b, ((g y (x + 1) : ℤ) - (g y x : ℤ)) ^ 2 := by
  have pm : (1 : SignType) ≠ -1 := by decide
  have sA : A ⊆ Ico a b := by
    intro y hy
    obtain ⟨x, hx⟩ := hA y hy
    have := hs y x hx
    simp only [mem_Ico]; omega
  have sB : B ⊆ Ico a b := by
    intro y hy
    obtain ⟨x, hx⟩ := hB y hy
    have := hs y x (by rw [hx]; exact pm)
    simp only [mem_Ico]; omega
  rw [← sum_ind A _ sA, ← sum_ind B _ sB, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have ga : g y a = -1 := by
    by_contra h; have := hs y a h; omega
  have gb : g y b = -1 := by
    by_contra h; have := hs y b h; omega
  have key : ∀ m, g y m ≠ -1 → 2 * ((g y m : ℤ) + 1) ≤
      ∑ x ∈ Ico a b, ((g y (x + 1) : ℤ) - (g y x : ℤ)) ^ 2 := by
    intro m hm
    have := hs y m hm
    exact row (fun x => (g y x : ℤ)) a b m (by omega) (by omega) (by simp [ga]) (by simp [gb])
  have c0 : ∀ t : SignType, t ≠ -1 → (0 : ℤ) ≤ t := by decide
  by_cases h2 : y ∈ B
  · obtain ⟨x, hx⟩ := hB y h2
    have := key x (by rw [hx]; exact pm)
    rw [hx] at this
    simp only [SignType.coe_one] at this
    split_ifs <;> linarith
  · by_cases h1 : y ∈ A
    · obtain ⟨x, hx⟩ := hA y h1
      have := key x hx
      have := c0 _ hx
      simp only [h1, h2, if_true, if_false]
      linarith
    · simp only [h1, h2, if_false]
      simpa using sum_nonneg fun x _ => sq_nonneg _

lemma energy_box (J lam h : ℝ) (s : Config) (a b : ℤ)
    (hs : ∀ x, s x ≠ -1 → a < x.1 ∧ x.1 < b ∧ a < x.2 ∧ x.2 < b) :
    energy J lam h s =
      J * (((∑ y ∈ Ico a b, ∑ x ∈ Ico a b, ((s (x + 1, y) : ℤ) - (s (x, y) : ℤ)) ^ 2) +
        (∑ x ∈ Ico a b, ∑ y ∈ Ico a b, ((s (x, y + 1) : ℤ) - (s (x, y) : ℤ)) ^ 2) : ℤ) : ℝ)
      + lam * ((count s : ℝ) - ((Ico a b ×ˢ Ico a b).filter (fun x => s x = 1)).card)
      - h * ((count s : ℝ) + ((Ico a b ×ˢ Ico a b).filter (fun x => s x = 1)).card) := by
  have hc : count s = ((Ico a b ×ˢ Ico a b).filter (fun x => s x ≠ -1)).card := by
    unfold count
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, coe_filter, mem_product, mem_Ico]
    refine ⟨fun hx => ⟨?_, hx⟩, fun hx => hx.2⟩
    have := hs x hx
    omega
  have out : ∀ x, x ∉ Ico a b ×ˢ Ico a b → s x = -1 := by
    intro x hx
    by_contra h
    have := hs x h
    simp only [mem_product, mem_Ico] at hx
    omega
  have t1 : ∀ t : SignType, (t : ℤ) ^ 2 - 1 = (if t = 1 then 1 else 0) - (if t ≠ -1 then 1 else 0) := by
    decide
  have t2 : ∀ t : SignType, (t : ℤ) + 1 = (if t = 1 then 1 else 0) + (if t ≠ -1 then 1 else 0) := by
    decide
  unfold energy
  rw [finsum_eq_sum_of_support_subset (s := Ico a b ×ˢ Ico a b),
    finsum_eq_sum_of_support_subset (s := Ico a b ×ˢ Ico a b),
    finsum_eq_sum_of_support_subset (s := Ico a b ×ˢ Ico a b)]
  · rw [sum_congr rfl (fun x _ => t1 (s x)), sum_congr rfl (fun x _ => t2 (s x)),
      sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, ← hc,
      sum_product_right, sum_product]
    push_cast
    ring
  · intro x hx
    by_contra h
    exact hx (by simp [out x h])
  · intro x hx
    by_contra h
    exact hx (by simp [out x h])
  · intro x hx
    by_contra h
    apply hx
    have h0 := out x h
    have h1 : s (x.1 + 1, x.2) = -1 := by
      by_contra h'
      have := hs _ h'
      simp only [coe_product, Set.mem_prod, mem_coe, mem_Ico] at h this
      omega
    have h2 : s (x.1, x.2 + 1) = -1 := by
      by_contra h'
      have := hs _ h'
      simp only [coe_product, Set.mem_prod, mem_coe, mem_Ico] at h this
      omega
    simp [h0, h1, h2]

lemma exists_box (s : Config) (hf : {x | s x ≠ -1}.Finite) :
    ∃ a b : ℤ, ∀ x, s x ≠ -1 → a < x.1 ∧ x.1 < b ∧ a < x.2 ∧ x.2 < b := by
  obtain ⟨M, hM⟩ := (hf.image (fun x : ℤ × ℤ => |x.1| + |x.2|)).bddAbove
  refine ⟨-M - 1, M + 1, fun x hx => ?_⟩
  have : |x.1| + |x.2| ≤ M := hM ⟨x, hx, rfl⟩
  have h1 := abs_nonneg x.1
  have h2 := abs_nonneg x.2
  have h3 := abs_le.1 (show |x.1| ≤ M by linarith)
  have h4 := abs_le.1 (show |x.2| ≤ M by linarith)
  omega

lemma iso (A : Finset (ℤ × ℤ)) :
    2 * √(A.card : ℝ) ≤ ((A.image Prod.fst).card : ℝ) + (A.image Prod.snd).card := by
  have h : A.card ≤ (A.image Prod.fst).card * (A.image Prod.snd).card := by
    rw [← card_product]
    exact card_le_card subset_product
  have h' : (A.card : ℝ) ≤ ((A.image Prod.fst).card : ℝ) * (A.image Prod.snd).card := by
    exact_mod_cast h
  have : √(A.card : ℝ) ≤ (((A.image Prod.fst).card : ℝ) + (A.image Prod.snd).card) / 2 := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · nlinarith [sq_nonneg (((A.image Prod.fst).card : ℝ) - (A.image Prod.snd).card)]
  linarith

lemma lower (J lam h : ℝ) (hJ : 0 < J) (hl : 0 ≤ lam) (hh : lam ≤ h) (s : Config)
    (hf : {x | s x ≠ -1}.Finite) : barrier J lam h (count s) ≤ energy J lam h s := by
  obtain ⟨a, b, hs⟩ := exists_box s hf
  rw [energy_box J lam h s a b hs]
  have hc : count s = hf.toFinset.card := by
    unfold count
    rw [Set.ncard_eq_toFinset_card _ hf]
  set A := hf.toFinset with hA
  set B := (Ico a b ×ˢ Ico a b).filter (fun x => s x = 1) with hB
  have memA : ∀ x ∈ A, s x ≠ -1 := by intro x hx; simpa [hA] using hx
  have memB : ∀ x ∈ B, s x = 1 := by intro x hx; exact (mem_filter.1 hx).2
  have hBA : B ⊆ A := by
    intro x hx
    have := memB x hx
    simp only [hA, Set.Finite.mem_toFinset, Set.mem_setOf_eq, this]
    decide
  have p1 := half (fun y x => s (x, y)) a b (A.image Prod.snd) (B.image Prod.snd)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact ⟨x.1, memA x hx⟩)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact ⟨x.1, memB x hx⟩)
    (fun y x hx => hs (x, y) hx)
  have p2 := half (fun x y => s (x, y)) a b (A.image Prod.fst) (B.image Prod.fst)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact ⟨x.2, memA x hx⟩)
    (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact ⟨x.2, memB x hx⟩)
    (fun x y hx => by have := hs (x, y) hx; simp only at this; omega)
  have p := add_le_add p1 p2
  have q : (4 * √(A.card : ℝ) + 4 * √(B.card : ℝ)) ≤
      (((∑ y ∈ Ico a b, ∑ x ∈ Ico a b, ((s (x + 1, y) : ℤ) - (s (x, y) : ℤ)) ^ 2) +
        (∑ x ∈ Ico a b, ∑ y ∈ Ico a b, ((s (x, y + 1) : ℤ) - (s (x, y) : ℤ)) ^ 2) : ℤ) : ℝ) := by
    refine le_trans ?_ (Int.cast_le.2 p)
    have := iso A
    have := iso B
    push_cast
    linarith
  have q' := mul_le_mul_of_nonneg_left q hJ.le
  rw [hc]
  have hvu : √(B.card : ℝ) ≤ √(A.card : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast card_le_card hBA)
  have hv0 := Real.sqrt_nonneg (B.card : ℝ)
  have hu2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) A.card)
  have hv2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) B.card)
  unfold barrier
  set u := √(A.card : ℝ)
  set v := √(B.card : ℝ)
  rw [← hu2, ← hv2]
  by_cases hcase : (h + lam) * v ≤ 4 * J
  · refine (min_le_left _ _).trans ?_
    have := mul_nonneg hv0 (sub_nonneg.2 hcase)
    nlinarith
  · refine (min_le_right _ _).trans ?_
    push Not at hcase
    have h1 : 0 ≤ (h + lam) * u := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg (sub_nonneg.2 hvu) (show 0 ≤ (h + lam) * u + (h + lam) * v - 4 * J by linarith)
    nlinarith

lemma square (J lam h : ℝ) (L : ℕ) :
    energy J lam h (plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L)) = 16 * J * L - 2 * h * L ^ 2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [energy, plusState]
  have val : ∀ x y : ℤ, ((plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) (x, y) : SignType) : ℤ) =
      if (0 ≤ x ∧ x < L) ∧ (0 ≤ y ∧ y < L) then 1 else -1 := by
    intro x y
    simp only [plusState, mem_product, mem_Ico]
    split_ifs <;> simp
  have pm : (1 : SignType) ≠ -1 := by decide
  have ne : ∀ x, plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) x ≠ -1 ↔ x ∈ Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L := by
    intro x
    unfold plusState
    split_ifs with hx <;> simp [hx, pm]
  have eq1 : ∀ x, plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) x = 1 ↔ x ∈ Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L := by
    intro x
    unfold plusState
    split_ifs with hx <;> simp [hx, pm.symm]
  have hc : count (plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L)) = L * L := by
    unfold count
    simp only [ne]
    rw [show {x | x ∈ Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L} = ((Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) from rfl,
      Set.ncard_coe_finset, card_product]
    simp
  have hB : ((Ico (-1 : ℤ) (L + 1) ×ˢ Ico (-1 : ℤ) (L + 1)).filter
      (fun x => plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) x = 1)).card = L * L := by
    simp only [eq1]
    rw [show (Ico (-1 : ℤ) (L + 1) ×ˢ Ico (-1 : ℤ) (L + 1)).filter
      (fun x => x ∈ Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) = Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L by
        ext x; simp only [mem_filter, mem_product, mem_Ico]; omega, card_product]
    simp
  rw [energy_box J lam h _ (-1) (L + 1) (by
    intro x hx
    rw [ne] at hx
    simp only [mem_product, mem_Ico] at hx
    omega), hc, hB]
  have S : (∑ y ∈ Ico (-1 : ℤ) (L + 1), ∑ x ∈ Ico (-1 : ℤ) (L + 1),
      (if y ∈ Ico (0 : ℤ) L then (if x = -1 then (4 : ℤ) else 0) + (if x = L - 1 then 4 else 0) else 0)) = 8 * L := by
    have inner : ∀ y ∈ Ico (-1 : ℤ) (L + 1), (∑ x ∈ Ico (-1 : ℤ) (L + 1),
      (if y ∈ Ico (0 : ℤ) L then (if x = -1 then (4 : ℤ) else 0) + (if x = L - 1 then 4 else 0) else 0))
        = 8 * (if y ∈ Ico (0 : ℤ) L then 1 else 0) := by
      intro y _
      by_cases hy : y ∈ Ico (0 : ℤ) L
      · simp only [hy, if_true]
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (by simp only [mem_Ico]; omega),
          if_pos (by simp only [mem_Ico]; omega)]
        norm_num
      · simp only [hy, if_false]; simp
    rw [sum_congr rfl inner, ← mul_sum, sum_ind _ _ (by intro y; simp only [mem_Ico]; omega)]
    simp
  have S1 : (∑ y ∈ Ico (-1 : ℤ) (L + 1), ∑ x ∈ Ico (-1 : ℤ) (L + 1),
      ((plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) (x + 1, y) : ℤ) -
        (plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) (x, y) : ℤ)) ^ 2) = 8 * L := by
    rw [← S]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [val, val]
    simp only [mem_Ico]
    split_ifs <;> first | omega | norm_num
  have S2 : (∑ x ∈ Ico (-1 : ℤ) (L + 1), ∑ y ∈ Ico (-1 : ℤ) (L + 1),
      ((plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) (x, y + 1) : ℤ) -
        (plusState (Ico (0 : ℤ) L ×ˢ Ico (0 : ℤ) L) (x, y) : ℤ)) ^ 2) = 8 * L := by
    rw [← S]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [val, val]
    simp only [mem_Ico]
    split_ifs <;> first | omega | norm_num
  rw [S1, S2]
  push_cast
  ring

lemma step (B : Finset (ℤ × ℤ)) (s s' : Config) (hf : {x | s x ≠ -1}.Finite) (h : Step B s s') :
    {x | s' x ≠ -1}.Finite ∧ count s' ≤ count s + 1 := by
  rcases h with ⟨x, _, y, _, _, rfl⟩ | ⟨x, _, _, a, rfl⟩
  · have e : {z | (s ∘ Equiv.swap x y) z ≠ -1} = (Equiv.swap x y) '' {z | s z ≠ -1} := by
      ext z
      rw [Equiv.image_eq_preimage_symm]
      simp
    unfold count
    rw [e]
    refine ⟨hf.image _, ?_⟩
    rw [Set.ncard_image_of_injective _ (Equiv.injective _)]
    omega
  · have e : {z | Function.update s x a z ≠ -1} ⊆ insert x {z | s z ≠ -1} := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · right
        simpa [Function.update_of_ne hzx] using hz
    refine ⟨(hf.insert x).subset e, ?_⟩
    exact (Set.ncard_le_ncard e (hf.insert x)).trans (Set.ncard_insert_le _ _)

end OMA_Helpers

open OMA.S_arxiv_2405_09198 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09198.main := by
  intro J lam h hJ hl hh
  refine ⟨lower J lam h hJ hl hh, ?_, ?_, square J lam h, ?_⟩
  · simp [energy, minusState]
  · intro s hf hn hlt
    refine lt_of_lt_of_le ?_ (lower J lam h hJ hl hh s hf)
    have hn' : (0 : ℝ) < count s := by exact_mod_cast hn
    have hu := Real.sqrt_pos.2 hn'
    have hu2 := Real.sq_sqrt hn'.le
    unfold barrier
    set u := √(count s : ℝ)
    rw [← hu2] at hlt ⊢
    have h1 : h * u < 4 * J := by
      apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
      nlinarith
    have h2 := mul_pos hu (sub_pos.2 h1)
    have h3 := mul_nonneg hl (sq_nonneg u)
    apply lt_min <;> nlinarith
  · intro B T w h0 hT hstep n hn
    have fin : ∀ i ≤ T, {x | w i x ≠ -1}.Finite := by
      intro i
      induction i with
      | zero => intro _; rw [h0]; simp [minusState]
      | succ i ih => intro hi; exact (step B _ _ (ih (by omega)) (hstep i (by omega))).1
    have c0 : count (w 0) = 0 := by rw [h0]; simp [count, minusState]
    have cT : count (w T) = B.card := by
      rw [hT, ← Set.ncard_coe_finset]
      unfold count
      congr 1
      ext x
      have pm : (1 : SignType) ≠ -1 := by decide
      by_cases hx : x ∈ B <;> simp [plusState, hx, pm]
    have hex : ∃ i, n ≤ count (w i) := ⟨T, by omega⟩
    classical
    have hle : Nat.find hex ≤ T := Nat.find_min' hex (by omega)
    have hsp := Nat.find_spec hex
    have heq : count (w (Nat.find hex)) = n := by
      rcases hk : Nat.find hex with _ | k
      · rw [hk] at hsp; omega
      · have h1 := Nat.find_min hex (m := k) (by omega)
        have h2 := (step B _ _ (fin k (by omega)) (hstep k (by omega))).2
        rw [hk] at hsp
        omega
    refine ⟨Nat.find hex, hle, heq, ?_⟩
    have := lower J lam h hJ hl hh _ (fin _ hle)
    rwa [heq] at this
