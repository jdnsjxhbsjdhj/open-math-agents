import OMAReductions.R_oeis_a000009_R3_H4_R1

-- Credit: @survexman
-- Port of the kernel-checked packed p/q tables from the merged reduction oeis-a000009.R8 (credit @Jwolf52),
-- restricted to n ≤ 307.

namespace A000009Leaf

open OMA.S_oeis_a000009
/-! ## `q(n)` as a subset count -/

/-- Distinct-part partitions of `n` are the subsets of `{1, …, n}` summing to `n`. -/
theorem strictPartitionCount_eq_subsetCount (n : ℕ) :
    strictPartitionCount n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  unfold strictPartitionCount
  refine Finset.card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => by
        have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hi
        exact (Finset.mem_Icc.1 this).1,
      by simpa [Finset.sum_val] using (Finset.mem_filter.1 hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.2 ⟨p.parts_pos hi, by
        have := Multiset.le_sum_of_mem hi; rw [p.parts_sum] at this; exact this⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
      simpa using p.parts_sum
  · intro s hs
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.nodup
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    ext1
    simp [Multiset.dedup_eq_self.2 hnd]
  · intro s hs
    ext1
    simp

theorem subsetCount_zero (n : ℕ) :
    ((Finset.Icc 1 0).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0 <;> simp [h, Finset.filter_singleton, eq_comm]

theorem subsetCount_succ (K n : ℕ) :
    ((Finset.Icc 1 (K + 1)).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card +
        if K + 1 ≤ n then
          ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n - (K + 1))).card
        else 0 := by
  simp only [Finset.card_filter]
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
  rw [hIcc, Finset.sum_powerset_insert hnot]
  congr 1
  have key : ∀ t ∈ (Finset.Icc 1 K).powerset,
      (if ∑ x ∈ insert (K + 1) t, x = n then 1 else 0) =
        if K + 1 ≤ n then (if ∑ x ∈ t, x = n - (K + 1) then 1 else 0) else 0 := by
    intro t ht
    have hKt : K + 1 ∉ t := fun h => hnot (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hKt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

/-- For `n ≤ K` the bound `K` on the parts is irrelevant. -/
theorem subsetCount_of_le (n : ℕ) : ∀ K, n ≤ K →
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [subsetCount_succ, if_neg (by omega), add_zero, ih]

/-! ## The coefficient table of `∏ (1 + x^k)` -/

section Table

variable (N : ℕ) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
include h0 hs

theorem tbl_length (K : ℕ) : (t K).length = N + 1 := by
  induction K with
  | zero => simp [h0]
  | succ K ih => simp [hs, ih]

theorem tbl_getD (K : ℕ) : ∀ i ≤ N, (t K).getD i 0 =
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = i)).card := by
  induction K with
  | zero =>
    intro i hi
    rw [subsetCount_zero]
    rcases i with _ | i
    · simp [h0]
    · simp [h0, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    intro i hi
    have hlen := tbl_length N t h0 hs K
    rw [subsetCount_succ, ← ih i hi]
    simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    have h1 : i < (t K).length := by omega
    rw [List.getElem?_eq_getElem h1]
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, ← ih (i - (K + 1)) (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    · rw [if_neg hk, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show i < K + 1 by omega]

end Table

/-- One table gives every value `q(n)` with `n ≤ N`. -/
theorem strictPartitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    strictPartitionCount n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) N).getD n 0 := by
  rw [strictPartitionCount_eq_subsetCount,
    tbl_getD N (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) rfl (fun _ => rfl)
      N n hn,
    subsetCount_of_le n N hn]

/-- Partitions of `n` with every part at most `K`. -/
theorem pc_le_card (n : ℕ) : ∀ p : n.Partition, ∀ i ∈ p.parts, i ≤ n := by
  intro p i hi
  have := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at this
  exact this

theorem partitionCount_eq_bounded (n : ℕ) :
    partitionCount n = (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  unfold partitionCount
  rw [Finset.filter_true_of_mem (fun p _ => pc_le_card n p), Finset.card_univ]

theorem bounded_zero (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 0)).card =
      if n = 0 then 1 else 0 := by
  have key : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 0) ↔ p.parts = 0 := by
    intro p
    constructor
    · intro h
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have := p.parts_pos hi
      have := h i hi
      omega
    · intro h i hi
      rw [h] at hi
      simp at hi
  simp only [key]
  split_ifs with hn
  · subst hn
    rw [Finset.card_eq_one]
    refine ⟨Nat.Partition.indiscrete 0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _
      have := p.parts_sum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have h1 := p.parts_pos hi
      have h2 := Multiset.le_sum_of_mem hi
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.parts_sum
    rw [hp] at this
    simp at this
    omega

theorem bounded_succ (K n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card +
        if K + 1 ≤ n then
          (Finset.univ.filter (fun p : (n - (K + 1)).Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card
        else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => K + 1 ∈ p.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hK⟩ i hi
      have := h i hi
      have : i ≠ K + 1 := fun e => hK (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · refine Finset.card_bij'
        (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hn
          ⟨p, (Finset.mem_filter.1 hp).2.2⟩)
        (fun q _ => ((Nat.Partition.partitionWithPartEquiv (n := n) (a := K + 1)
          (by omega) hn).symm q).1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hq i h
      · intro p hp
        simp
      · intro q hq
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p _ ⟨_, hm⟩
      have := pc_le_card n p _ hm
      omega


theorem bounded_of_le (n : ℕ) : ∀ K, n ≤ K →
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [bounded_succ, if_neg (by omega), add_zero, ih]

/-- The reversed scan computing `new i = old i + new (i - (k+1))`. -/
theorem scan_spec (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ m ≤ N + 1, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).length = m ∧
      ∀ j < m, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).getD j 0 =
        f (m - 1 - j) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    intro j hj
    rcases j with _ | j
    · show List.getD (_ :: _) 0 0 = _
      rw [List.getD_cons_zero, show m + 1 - 1 - 0 = m by omega, hf m (by omega)]
      congr 1
      split_ifs with h
      · rw [hget k (by omega)]; congr 1; omega
      · rfl
    · show List.getD (_ :: _) (j + 1) 0 = _
      rw [List.getD_cons_succ, hget j (by omega)]
      congr 1; omega

theorem getD_reverse_of_lt (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem scan_rev (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse.getD
        i 0 = f i := by
  intro i hi
  obtain ⟨hlen, hget⟩ := scan_spec N k old f hf (N + 1) le_rfl
  rw [getD_reverse_of_lt _ i (by omega), hlen, hget _ (by omega)]
  congr 1; omega

/-- Row `K` of the table holds the number of partitions of `i` with parts `≤ K`. -/
theorem prow_spec (N : ℕ) (K : ℕ) :
    (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).length = N + 1 ∧
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).getD i 0 =
      (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  induction K with
  | zero =>
    refine ⟨by simp, fun i hi => ?_⟩
    rw [bounded_zero]
    rcases i with _ | i
    · simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    obtain ⟨_, hrow⟩ := ih
    have hf : ∀ i ≤ N,
        (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card =
          (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
            (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
              (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r)
                (N + 1)).reverse) K).getD i 0 +
          if K + 1 ≤ i then
            (Finset.univ.filter (fun p : (i - (K + 1)).Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card
          else 0 := by
      intro i hi
      rw [hrow i hi, bounded_succ]
    obtain ⟨hlen, _⟩ := scan_spec N K _ _ hf (N + 1) le_rfl
    exact ⟨by simp only [List.length_reverse]; exact hlen, scan_rev N K _ _ hf⟩

/-- One table gives every value `p(n)` with `n ≤ N`. -/
theorem partitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    partitionCount n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      N).getD n 0 := by
  rw [(prow_spec N N).2 n hn, bounded_of_le n N hn, ← partitionCount_eq_bounded]
/-! ## Packed tables: one natural number per row, with `w`-bit slots -/

/-- A packed list with slot width `w` is less than `2 ^ (w * length)`. -/
theorem pack_lt (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    l.foldr (fun a acc => a + 2 ^ w * acc) 0 < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hP := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.foldr_cons, List.length_cons]
    calc a + 2 ^ w * l.foldr (fun a acc => a + 2 ^ w * acc) 0
        < 2 ^ w * (l.foldr (fun a acc => a + 2 ^ w * acc) 0 + 1) := by rw [mul_add]; omega
      _ ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ hP
      _ = 2 ^ (w * (l.length + 1)) := by rw [← pow_add]; ring_nf

/-- Slot `i` of a packed list is entry `i`. -/
theorem pack_digit (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    (l.foldr (fun a acc => a + 2 ^ w * acc) 0 / 2 ^ (w * i)) % 2 ^ w = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hl' : ∀ x ∈ l, x < 2 ^ w := fun x hx => hl x (by simp [hx])
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    simp only [List.foldr_cons]
    rcases i with _ | i
    · rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp
    · rw [show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add, ih hl' i]
      simp

theorem pack_append (w : ℕ) (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 +
        2 ^ (w * l₁.length) * l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.foldr_cons, List.length_cons, ih]
    rw [show w * (l₁.length + 1) = w + w * l₁.length by ring, pow_add]
    ring

theorem pack_replicate_zero (w k : ℕ) :
    (List.replicate k 0).foldr (fun a acc => a + 2 ^ w * acc) 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- A shift by `k` slots is a multiplication by `2 ^ (w * k)`. -/
theorem pack_shift (w k : ℕ) (l : List ℕ) :
    (List.replicate k 0 ++ l).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      2 ^ (w * k) * l.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  rw [pack_append, pack_replicate_zero, List.length_replicate, zero_add]

/-- Entrywise addition (equal lengths) is addition of the packed numbers. -/
theorem pack_add (w : ℕ) (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) :
    (List.zipWith (· + ·) l₁ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 + l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.zipWith_cons_cons, List.foldr_cons, List.length_cons] at h ⊢
      rw [ih l₂ (by omega)]
      ring

/-- Truncation to `m` entries is reduction modulo `2 ^ (w * m)`. -/
theorem pack_take (w m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    (l.take m).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l.foldr (fun a acc => a + 2 ^ w * acc) 0 % 2 ^ (w * m) := by
  have hsplit := pack_append w (l.take m) (l.drop m)
  rw [List.take_append_drop] at hsplit
  have hlt := pack_lt w (l.take m) (fun x hx => hl x (List.mem_of_mem_take hx))
  rw [List.length_take] at hsplit hlt
  rcases le_total m l.length with hm | hm
  · rw [min_eq_left hm] at hsplit hlt
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [min_eq_right hm] at hsplit hlt
    rw [List.take_of_length_le hm]
    have hfull := pack_lt w l hl
    refine (Nat.mod_eq_of_lt (lt_of_lt_of_le hfull ?_)).symm
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)

/-! ### The packed q-table -/

section PackQ

variable (w N : ℕ) (hw : N < w) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
  (Q : ℕ → ℕ) (hQ0 : Q 0 = 1)
  (hQs : ∀ K, Q (K + 1) = Q K + (2 ^ (w * (K + 1)) * Q K) % 2 ^ (w * (N + 1)))
include h0 hs

theorem tbl_entry_le (K x : ℕ) (hx : x ∈ t K) : x ≤ 2 ^ K := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := tbl_length N t h0 hs K
  have h := tbl_getD N t h0 hs K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ ((Finset.Icc 1 K).powerset).card := Finset.card_filter_le _ _
    _ = 2 ^ K := by rw [Finset.card_powerset, Nat.card_Icc]; congr 1

include hw hQ0 hQs in
theorem Q_eq_pack : ∀ K ≤ N, Q K = (t K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K hK
  induction K with
  | zero =>
    rw [hQ0, h0]
    simp only [List.foldr_cons, pack_replicate_zero]
    ring
  | succ K ih =>
    have hl := tbl_length N t h0 hs K
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ t K, x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact lt_of_le_of_lt (tbl_entry_le N t h0 hs K x h)
          (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [hQs, ih (by omega), hs, List.zipWith_eq_zipWith_take_min]
    have hmin : min (t K).length (List.replicate (K + 1) 0 ++ t K).length = N + 1 := by
      simp [hl]
    rw [hmin, List.take_of_length_le (by omega),
      pack_add w _ _ (by simp [hl]), pack_take w (N + 1) _ hbound, pack_shift]

end PackQ

/-- `q(n)` is slot `n` of the packed q-table. -/
theorem strictPartitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    strictPartitionCount n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have ht0 : (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) 0 =
      1 :: List.replicate N 0 := rfl
  have hts : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) (K + 1) =
      List.zipWith (· + ·) ((fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
        (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K)
        (List.replicate (K + 1) 0 ++ (fun K => Nat.rec (motive := fun _ => List ℕ)
          (1 :: List.replicate N 0)
          (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K) :=
    fun _ => rfl
  rw [Q_eq_pack w N hw _ ht0 hts (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N le_rfl,
    pack_digit w _ (fun x hx => lt_of_le_of_lt (tbl_entry_le N _ ht0 hts N x hx)
      (Nat.pow_lt_pow_right (by norm_num) hw)) n]
  exact strictPartitionCount_eq_rec N n hn

theorem partitionCount_le_two_pow (n : ℕ) : partitionCount n ≤ 2 ^ n := by
  unfold partitionCount
  calc Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
        Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Horner iteration: if `P ≡ A + X P`, then `P ≡ A (1 + X + ⋯ + X^j) + X^(j+1) P`. -/
theorem geo_iter (A P X M : ℕ) (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (hGs : ∀ j, G (j + 1) = (1 + X * G j) % M) (h : P ≡ A + X * P [MOD M]) :
    ∀ j, P ≡ A * G j + X ^ (j + 1) * P [MOD M] := by
  intro j
  induction j with
  | zero => simpa [hG0] using h
  | succ j ih =>
    have step : P ≡ A + X * (A * G j + X ^ (j + 1) * P) [MOD M] :=
      h.trans (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ ih))
    refine step.trans ?_
    have e : A + X * (A * G j + X ^ (j + 1) * P) =
        A * (1 + X * G j) + X ^ (j + 1 + 1) * P := by ring
    rw [e, hGs]
    exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)

section PackP

variable (w N : ℕ) (hw : N < w) (pr : ℕ → List ℕ)
  (hpr : ∀ K, pr K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
    (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K)
include hpr

theorem pr_length (K : ℕ) : (pr K).length = N + 1 := by rw [hpr]; exact (prow_spec N K).1

theorem pr_getD (K i : ℕ) (hi : i ≤ N) : (pr K).getD i 0 =
    (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  rw [hpr]; exact (prow_spec N K).2 i hi

include hw in
theorem pr_entry_lt (K x : ℕ) (hx : x ∈ pr K) : x < 2 ^ w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := pr_length N pr hpr K
  have h := pr_getD N pr hpr K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ (Finset.univ : Finset i.Partition).card := Finset.card_filter_le _ _
    _ = partitionCount i := by rw [Finset.card_univ]; rfl
    _ ≤ 2 ^ i := partitionCount_le_two_pow i
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The list identity behind the packed step: `new = old + shift (K+1) new`, truncated. -/
theorem pr_succ_eq (K : ℕ) : pr (K + 1) =
    List.zipWith (· + ·) (pr K) ((List.replicate (K + 1) 0 ++ pr (K + 1)).take (N + 1)) := by
  apply List.ext_getElem
  · simp [pr_length N pr hpr]
  · intro i h1 h2
    have hi : i ≤ N := by rw [pr_length N pr hpr] at h1; omega
    have e1 := pr_getD N pr hpr (K + 1) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e1
    rw [e1, List.getElem_zipWith, List.getElem_take, bounded_succ]
    have e0 := pr_getD N pr hpr K i hi
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e0
    rw [e0]
    congr 1
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, List.getElem_append_right (by simp; omega)]
      have e2 := pr_getD N pr hpr (K + 1) (i - (K + 1)) (by omega)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e2
      simp only [List.length_replicate]
      rw [e2]
    · rw [if_neg hk, List.getElem_append_left (by simp; omega)]
      simp

include hw in
theorem P_eq_pack (P : ℕ → ℕ) (hP0 : P 0 = 1)
    (hPs : ∀ K, P (K + 1) = (P K * Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
        % 2 ^ (w * (N + 1))) :
    ∀ K, P K = (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K
  induction K with
  | zero =>
    rw [hP0, hpr]
    show 1 = (1 :: List.replicate N 0).foldr (fun a acc => a + 2 ^ w * acc) 0
    simp only [List.foldr_cons, pack_replicate_zero]; ring
  | succ K ih =>
    set M := 2 ^ (w * (N + 1)) with hM
    set X := 2 ^ (w * (K + 1)) with hX
    set A := (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0
    set Pk := (pr (K + 1)).foldr (fun a acc => a + 2 ^ w * acc) 0 with hPk
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ pr (K + 1), x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact pr_entry_lt w N hw pr hpr (K + 1) x h
    have hP : Pk = A + (X * Pk) % M := by
      rw [hPk]
      conv_lhs => rw [pr_succ_eq N pr hpr K]
      rw [pack_add w _ _ (by simp [pr_length N pr hpr]), pack_take w (N + 1) _ hbound,
        pack_shift]
    have hPlt : Pk < M := by
      have := pack_lt w (pr (K + 1)) (fun x hx => pr_entry_lt w N hw pr hpr (K + 1) x hx)
      rwa [pr_length N pr hpr] at this
    have hmod : Pk ≡ A + X * Pk [MOD M] := by
      conv_lhs => rw [hP]
      exact Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have hit := geo_iter A Pk X M (fun j => Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + X * g) % M) j) rfl (fun _ => rfl) hmod (N / (K + 1))
    have hdvd : M ∣ X ^ (N / (K + 1) + 1) := by
      rw [hM, hX, ← pow_mul]
      apply Nat.pow_dvd_pow
      have : N + 1 ≤ (K + 1) * (N / (K + 1) + 1) := Nat.lt_mul_div_succ N (by omega)
      calc w * (N + 1) ≤ w * ((K + 1) * (N / (K + 1) + 1)) := Nat.mul_le_mul_left _ this
        _ = w * (K + 1) * (N / (K + 1) + 1) := by ring
    have hzero : X ^ (N / (K + 1) + 1) * Pk ≡ 0 [MOD M] :=
      (Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hdvd Pk))
    have hfin := hit.trans (Nat.ModEq.add_left _ hzero)
    rw [add_zero] at hfin
    rw [hPs, ih]
    exact Eq.trans (hfin.symm : _ % M = Pk % M) (Nat.mod_eq_of_lt hPlt)

end PackP

/-- `p(n)` is slot `n` of the packed p-table. -/
theorem partitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    partitionCount n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have hpr : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K) K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K :=
    fun _ => rfl
  rw [P_eq_pack w N hw _ hpr (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N,
    pack_digit w _ (fun x hx => pr_entry_lt w N hw _ hpr N x hx) n]
  exact partitionCount_eq_rec N n hn


theorem nondiv_of_check (w N : ℕ) (hw : N < w)
    (h : (List.range (N + 1)).all (fun n => n ≤ 7 ||
      (((Nat.rec (motive := fun _ => ℕ) 1
        (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
          (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
            % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w + 1) %
        (((Nat.rec (motive := fun _ => ℕ) 1
          (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w) != 0) = true)
    (n : ℕ) (h7 : 7 < n) (hn : n ≤ N) :
    ¬ strictPartitionCount n ∣ partitionCount n + 1 := by
  rw [List.all_eq_true] at h
  have hb := h n (List.mem_range.2 (by omega))
  rw [← strictPartitionCount_eq_packed w N n hw hn, ← partitionCount_eq_packed w N n hw hn] at hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hb
  rcases hb with hb | hb
  · omega
  · rw [Nat.dvd_iff_mod_eq_zero]
    exact hb

end A000009Leaf

theorem OMA.solution : OMA.R_oeis_a000009_R3_H4_R1.H1 := by
  intro n h7 hn
  exact A000009Leaf.nondiv_of_check (307 + 1) 307 (by norm_num) (by decide +kernel) n h7 hn
