import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-
The 191 graphs in Brendan D. McKay's Ramsey graph collection, ordered by
the sum of cubes of the length-five closed-walk counts at their vertices.
Source: https://users.cecs.anu.edu.au/~bdm/data/ramsey.html (r37_22.g6).
Every graph and each cover, six-set, elimination step and score are checked
below. This construction needs no assumption that the catalogue is exhaustive.
-/

/- Sound Boolean checks for a graph encoded by lists of adjacency masks. -/

namespace RamseyMask

open Finset SimpleGraph

def graph (n : Nat) (adj : List Nat) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : Nat) (adj : List Nat) : DecidableRel (graph n adj).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (adj[i.val]?.getD 0).testBit j.val = true ∧
    (adj[j.val]?.getD 0).testBit i.val = true))

-- A directed edge requires its reverse, and the two rows must have no common bit.
def graphOK (n : Nat) (adj : List Nat) : Bool :=
  adj.length == n && (List.range n).all fun i =>
    let a := adj[i]?.getD 0
    decide (a < 1 <<< n) && !a.testBit i && (List.range n).all fun j =>
      let b := adj[j]?.getD 0
      !a.testBit j || (b.testBit i && (a &&& b == 0))

def maskSet (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Peel one set bit per step. The zero case also rules out surplus bits.
def independentOK (n : Nat) (adj : List Nat) : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask =>
    let i := mask.log2
    let rest := mask % (1 <<< i)
    mask != 0 && decide (i < n) && ((adj[i]?.getD 0) &&& rest == 0) &&
      independentOK n adj k rest

variable {n k mask : Nat} {adj : List Nat}

private theorem edge_check (h : graphOK n adj = true) (i j : Fin n)
    (hit : (adj[i.val]?.getD 0).testBit j.val = true) :
    i ≠ j ∧ (adj[j.val]?.getD 0).testBit i.val = true ∧
      ((adj[i.val]?.getD 0) &&& (adj[j.val]?.getD 0)) = 0 := by
  simp only [graphOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, noLoop⟩, row⟩ := h.2 i.val i.isLt
  constructor
  · rintro rfl
    simp [hit] at noLoop
  · exact (row j.val j.isLt).resolve_left (by simp [hit])

theorem adj_iff (h : graphOK n adj = true) (i j : Fin n) :
    (graph n adj).Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true := by
  refine ⟨fun e => e.2.1, fun hit => ?_⟩
  obtain ⟨hne, reverse, _⟩ := edge_check h i j hit
  exact ⟨hne, hit, reverse⟩

private theorem no_common {a b : Nat} (zero : a &&& b = 0) {i : Nat}
    (ha : a.testBit i = true) (hb : b.testBit i = true) : False := by
  have heq := congrArg (fun x : Nat => x.testBit i) zero
  simp [ha, hb] at heq

theorem triangleFree (h : graphOK n adj = true) : (graph n adj).CliqueFree 3 := by
  intro s hs
  obtain ⟨i, j, v, ij, iv, jv, _⟩ := is3Clique_iff.mp hs
  exact no_common (edge_check h i j ij.2.1).2.2 iv.2.1 jv.2.1

@[simp] theorem mem_maskSet {i : Fin n} :
    i ∈ maskSet n mask ↔ mask.testBit i.val = true := by
  simp [maskSet]

theorem maskSet_insert (h : mask ≠ 0) (hi : mask.log2 < n) :
    maskSet n mask =
      insert (⟨mask.log2, hi⟩ : Fin n) (maskSet n (mask % (1 <<< mask.log2))) := by
  ext x
  rw [mem_maskSet, mem_insert, mem_maskSet, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hit
    have le := (Nat.le_log2 h).mpr (Nat.ge_two_pow_of_testBit hit)
    rcases le.eq_or_lt with e | lt
    · exact Or.inl (Fin.ext e)
    · exact Or.inr ⟨lt, hit⟩
  · rintro (rfl | ⟨_, hit⟩)
    · exact Nat.testBit_log2 h
    · exact hit

theorem independent (h : independentOK n adj k mask = true) :
    (graph n adj)ᶜ.IsNClique k (maskSet n mask) := by
  induction k generalizing mask with
  | zero =>
    simp only [independentOK, beq_iff_eq] at h
    subst mask
    simp [maskSet]
  | succ k ih =>
    simp only [independentOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hi⟩, zero⟩, rest⟩ := h
    rw [maskSet_insert hne hi]
    apply (ih rest).insert
    intro x hx
    have hit := mem_maskSet.mp hx
    refine ⟨?_, fun adjx => no_common zero adjx.2.1 hit⟩
    rintro rfl
    simp [Nat.one_shiftLeft] at hit

end RamseyMask

namespace RamseyMask

open SimpleGraph Finset

def setOfMask (n mask : Nat) : Finset (Fin n) :=
  univ.filter fun i => mask.testBit i.val

-- Bit t of a column records membership in row t.
def column (i : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => Nat.bit (r.testBit i) (column i rs)

theorem column_bit (i : Nat) (rows : List Nat) (t : Nat) (ht : t < rows.length) :
    (column i rows).testBit t = rows[t].testBit i := by
  induction rows generalizing t with
  | nil => simp at ht
  | cons r rs ih =>
    cases t with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ t =>
      rw [column, Nat.testBit_bit_succ]
      exact ih t (Nat.lt_of_succ_lt_succ ht)

-- Process vertices k-1 down to 0. The two masks record forbidden vertices
-- and the rows still containing every selected vertex, respectively.
def coverDFS (adj columns : List Nat) : Nat → Nat → Nat → Bool
  | 0, _, possible => possible != 0
  | k + 1, blocked, possible =>
    coverDFS adj columns k blocked possible &&
      (blocked.testBit k || coverDFS adj columns k (blocked ||| adj[k]?.getD 0)
        (possible &&& columns[k]?.getD 0))

def checkCover (n : Nat) (adj rows columns : List Nat) : Bool :=
  (List.range n).all (fun i => columns[i]?.getD 0 == column i rows) &&
    coverDFS adj columns n 0 (2 ^ rows.length - 1)

private theorem dfs_sound {n : Nat} (G : SimpleGraph (Fin n)) (adj columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (S : Finset (Fin n)) (hS : Gᶜ.IsClique S)
    (k blocked possible : Nat) (hk : k ≤ n)
    (free : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false)
    (ok : coverDFS adj columns k blocked possible = true) :
    ∃ t, possible.testBit t = true ∧
      ∀ i ∈ S, i.val < k → (columns[i.val]?.getD 0).testBit t = true := by
  induction k generalizing blocked possible with
  | zero =>
    have h : possible ≠ 0 := by simpa [coverDFS] using ok
    have hex : ∃ t, possible.testBit t = true := by
      by_contra hnone
      apply h
      apply Nat.eq_of_testBit_eq
      intro t
      cases he : possible.testBit t with
      | false => exact (Nat.zero_testBit t).symm
      | true => exact (hnone ⟨t, he⟩).elim
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun i _ hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ k ih =>
    rw [coverDFS, Bool.and_eq_true] at ok
    let v : Fin n := ⟨k, hk⟩
    have lower : k ≤ n := Nat.le_of_succ_le hk
    by_cases hv : v ∈ S
    · have hz : blocked.testBit k = false := free v hv (Nat.lt_succ_self _)
      have take := ok.2
      rw [hz, Bool.false_or] at take
      have next : ∀ i ∈ S, i.val < k → (blocked ||| adj[k]?.getD 0).testBit i.val = false := by
        intro i hi hik
        have hne : v ≠ i := fun h => (Nat.ne_of_lt hik) (congrArg Fin.val h.symm)
        have hn : ¬ (adj[k]?.getD 0).testBit i.val = true :=
          fun h => (hS hv hi hne).2 ((hAdj v i).mpr h)
        rw [Nat.testBit_or, free i hi (Nat.lt_succ_of_lt hik), Bool.false_or]
        exact Bool.eq_false_iff.mpr hn
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower next take
      rw [Nat.testBit_and, Bool.and_eq_true] at ht
      refine ⟨t, ht.1, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · rw [h]
        exact ht.2
    · have rest : ∀ i ∈ S, i.val < k → blocked.testBit i.val = false :=
        fun i hi hik => free i hi (Nat.lt_succ_of_lt hik)
      obtain ⟨t, ht, hrest⟩ := ih _ _ lower rest ok.1
      refine ⟨t, ht, ?_⟩
      intro i hi hik
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with h | h
      · exact hrest i hi h
      · have he : i = v := Fin.ext h
        exact (hv (he ▸ hi)).elim

theorem cover_of_check {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : checkCover n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S → ∃ r ∈ rows, S ⊆ setOfMask n r := by
  intro S hS
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨t, ht, hcol⟩ := dfs_sound G adj columns hAdj S hS n 0 _ le_rfl
    (fun i _ _ => Nat.zero_testBit i.val) ok.2
  have hlt : t < rows.length := by simpa using ht
  refine ⟨rows[t], List.getElem_mem hlt, ?_⟩
  intro i hi
  have hc : columns[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have h := hcol i hi i.isLt
  rw [hc, column_bit _ _ _ hlt] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

-- Remove the highest bit six times. Zero remains zero, so rows may be shorter.
def smallOK : Nat → Nat → Bool
  | 0, mask => mask == 0
  | k + 1, mask => smallOK k (mask % (1 <<< mask.log2))

theorem small_of_check (n k mask : Nat) (ok : smallOK k mask = true) :
    (setOfMask n mask).card ≤ k := by
  induction k generalizing mask with
  | zero =>
    have hz : mask = 0 := eq_of_beq ok
    simp [hz, setOfMask]
  | succ k ih =>
    let rest := mask % (1 <<< mask.log2)
    have top (x : Fin n) (hx : x ∈ setOfMask n mask \ setOfMask n rest) :
        x.val = mask.log2 := by
      obtain ⟨hmem, hout⟩ := Finset.mem_sdiff.mp hx
      have hit := (Finset.mem_filter.mp hmem).2
      have hne : mask ≠ 0 := by
        intro hz
        simp [hz] at hit
      apply le_antisymm ((Nat.le_log2 hne).mpr (Nat.ge_two_pow_of_testBit hit))
      by_contra! lt
      apply hout
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [rest, Nat.one_shiftLeft, Nat.testBit_mod_two_pow, hit, lt,
        decide_true, Bool.and_self]
    have hone : (setOfMask n mask \ setOfMask n rest).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => Fin.ext ((top x hx).trans (top y hy).symm)
    exact Finset.card_le_card_sdiff_add_card.trans
      ((Nat.add_le_add hone (ih rest ok)).trans_eq (Nat.add_comm 1 k))

def coverOK (n : Nat) (adj rows columns : List Nat) : Bool :=
  checkCover n adj rows columns && rows.all (smallOK 6)

theorem coverIndex {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) :
    ∀ S : Finset (Fin n), Gᶜ.IsClique S →
      ∃ a : Fin rows.length, S ⊆ setOfMask n (rows.get a) := by
  intro S hS
  rw [coverOK, Bool.and_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS
  obtain ⟨a, rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨a, hsub⟩

theorem noSeven {n : Nat} (G : SimpleGraph (Fin n)) (adj rows columns : List Nat)
    (hAdj : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)
    (ok : coverOK n adj rows columns = true) : Gᶜ.CliqueFree 7 := by
  intro S hS
  rw [coverOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨r, hr, hsub⟩ := cover_of_check G adj rows columns hAdj ok.1 S hS.isClique
  have hle := (Finset.card_le_card hsub).trans (small_of_check n 6 r (ok.2 r hr))
  rw [hS.card_eq] at hle
  exact (by decide : ¬ (7 : ℕ) ≤ 6) hle

end RamseyMask

namespace RamseyMask

-- A row is marked if it contains at least one selected vertex below n.
def combined (cols : List Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let rest := combined cols s k
    if s.testBit k then cols[k]?.getD 0 ||| rest else rest

def avoid (n m : Nat) (cols : List Nat) (s : Nat) : Nat :=
  (2 ^ m - 1) ^^^ combined cols s n

private theorem combined_hit (cols : List Nat) (s t i n : Nat) (hi : i < n)
    (hs : s.testBit i = true) (hc : (cols[i]?.getD 0).testBit t = true) :
    (combined cols s n).testBit t = true := by
  induction n with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [combined]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · by_cases hb : s.testBit n = true <;> simp [hb, ih h]
    · subst n
      simp [hs, hc]

theorem avoid_sound {n : Nat} {adj rows cols : List Nat}
    (ok : checkCover n adj rows cols = true) (s : Nat) (t : Fin rows.length)
    (hit : (avoid n rows.length cols s).testBit t.val = true) :
    Disjoint (setOfMask n s) (setOfMask n (rows.get t)) := by
  rw [checkCover, Bool.and_eq_true, List.all_eq_true] at ok
  apply Finset.disjoint_left.mpr
  intro i hi hr
  have hc : cols[i.val]?.getD 0 = column i.val rows :=
    eq_of_beq (ok.1 i.val (List.mem_range.mpr i.isLt))
  have hcol : (cols[i.val]?.getD 0).testBit t.val = true := by
    rw [hc, column_bit _ _ _ t.isLt]
    exact (Finset.mem_filter.mp hr).2
  have h := combined_hit cols s t.val i.val n i.isLt (Finset.mem_filter.mp hi).2 hcol
  simp [avoid, t.isLt, h] at hit

-- Out-of-range reads return zero, so a set bit certifies a valid index as well.
theorem avoid_get_sound {n : Nat} {adj rows cols : List Nat}
    (ok : checkCover n adj rows cols = true) (six : List Nat) (idx : Nat)
    (t : Fin rows.length)
    (hit : ((six.map (avoid n rows.length cols))[idx]?.getD 0).testBit t.val = true) :
    ∃ s, six[idx]? = some s ∧ Disjoint (setOfMask n s) (setOfMask n (rows.get t)) := by
  rw [List.getElem?_map] at hit
  cases hs : six[idx]? with
  | none => simp [hs] at hit
  | some s =>
    rw [hs] at hit
    exact ⟨s, rfl, avoid_sound ok s t hit⟩

end RamseyMask

/- Eliminate many candidates using three side witnesses and a common core. -/
namespace RamseyCuts

abbrev Step := List Nat × List Nat

def joined : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| joined xs

def meet (active : Nat) : List Nat → Nat
  | [] => active
  | x :: xs => x &&& meet active xs

def run : List Step → Nat → Bool
  | [], a => a == 0
  | (core, side) :: tail, a =>
    decide (side.length ≤ 3) &&
      ((joined core ||| joined side) &&& a == a) &&
      run tail (a ^^^ meet a core)

def lookup (table : List Nat) (i : Nat) : Nat := table[i]?.getD 0

def decode (table : List Nat) (step : Step) : Step :=
  (step.1.map (lookup table), step.2.map (lookup table))

def valid (n : Nat) (table : List Nat) (steps : List Step) : Bool :=
  run (steps.map (decode table)) (2 ^ n - 1)

private theorem joined_hit (xs : List Nat) (t : Nat) (h : (joined xs).testBit t = true) :
    ∃ x ∈ xs, x.testBit t = true := by
  induction xs with
  | nil => simp [joined] at h
  | cons x xs ih =>
    rw [joined, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨z, hz, hit⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hit⟩

private theorem all_hit (a : Nat) (xs : List Nat) (t : Nat)
    (h : (meet a xs).testBit t = true) : ∀ x ∈ xs, x.testBit t = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [meet, Nat.testBit_and, Bool.and_eq_true] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact h.1
    · exact ih h.2 y hmem

def Separated (f : Fin 5 → Nat) (x : Nat) : Prop :=
  ∀ i j, i ≠ j → x.testBit (f i) = true → x.testBit (f j) = true → False

private theorem keep (a : Nat) (core side : List Nat) (f : Fin 5 → Nat)
    (uniq : ∀ x ∈ core ++ side, Separated f x)
    (small : side.length ≤ 3)
    (covers : (joined core ||| joined side) &&& a = a)
    (alive : ∀ i, a.testBit (f i) = true) (i : Fin 5) :
    (a ^^^ meet a core).testBit (f i) = true := by
  rw [Nat.testBit_xor, alive]
  suffices hz : (meet a core).testBit (f i) = false by simp [hz]
  by_contra! bad
  have hits := all_hit a core (f i) (by simpa using bad)
  have hs (j : Fin 4) : ∃ x ∈ side, x.testBit (f (i.succAbove j)) = true := by
    have h := congrArg (fun t : Nat => t.testBit (f (i.succAbove j))) covers
    simp only [Nat.testBit_and, Nat.testBit_or, alive, Bool.and_true, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx, hother⟩ := joined_hit core _ h
      exact (uniq x (List.mem_append_left _ hx) _ _ (Fin.succAbove_ne i j) hother (hits x hx)).elim
    · exact joined_hit side _ h
  choose g mem hb using hs
  have inj : Function.Injective g := by
    intro j k heq
    by_contra neq
    have hj := hb j
    rw [heq] at hj
    exact uniq (g k) (List.mem_append_right _ (mem k)) _ _
      (fun h => neq (i.succAboveEmb.injective h)) hj (hb k)
  let e : Fin 4 ↪ Nat := ⟨g, inj⟩
  have sub : Finset.univ.map e ⊆ side.toFinset := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
    exact List.mem_toFinset.mpr (mem j)
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le side)
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem valid_sound (n : Nat) (table : List Nat) (steps : List Step)
    (checked : valid n table steps = true) (f : Fin 5 → Fin n) :
    ∃ x ∈ table, ∃ i j, i ≠ j ∧ x.testBit (f i).val = true ∧ x.testBit (f j).val = true := by
  by_contra bad
  let g := fun i => (f i).val
  have sep (i : Nat) : Separated g (lookup table i) := by
    unfold lookup
    cases h : table[i]? with
    | none => simp [Separated]
    | some x =>
      have hx : x ∈ table := List.mem_of_getElem? h
      exact fun j k hjk h1 h2 => bad ⟨x, hx, j, k, hjk, h1, h2⟩
  unfold valid at checked
  have start (i) : (2 ^ n - 1 : Nat).testBit (g i) = true := by simp [g]
  generalize (2 ^ n - 1 : Nat) = a at checked start
  induction steps generalizing a with
  | nil =>
    have hz : a = 0 := by simpa [run] using checked
    have := start 0
    simp [hz] at this
  | cons st tail ih =>
    rw [List.map_cons, decode, run, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at checked
    apply ih _ checked.2
    apply keep _ _ _ g _ checked.1.1 checked.1.2 start
    intro x hx
    rw [← List.map_append] at hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact sep j

end RamseyCuts

/- The cut certificate rules out every five independent sets, allowing repetitions. -/
namespace RamseyCuts
open SimpleGraph Finset RamseyMask

def passed (rows cols six : List Nat) (steps : List Step) : Bool :=
  valid rows.length (six.map (avoid 22 rows.length cols)) steps

theorem certify (adj rows cols six : List Nat) (steps : List Step)
    (gr : graphOK 22 adj = true)
    (co : coverOK 22 adj rows cols = true)
    (sx : ∀ m ∈ six, (graph 22 adj)ᶜ.IsNClique 6 (maskSet 22 m))
    (cut : passed rows cols six steps = true) :
    ∀ R : Fin 5 → Finset (Fin 22), (∀ i, (graph 22 adj)ᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, (graph 22 adj)ᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j) := by
  intro R hR
  choose f hf using fun i => coverIndex _ adj rows cols (adj_iff gr) co (R i) (hR i)
  obtain ⟨x, hx, i, j, hij, hi, hj⟩ :=
    valid_sound rows.length (six.map (avoid 22 rows.length cols)) steps cut f
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  rw [coverOK, Bool.and_eq_true] at co
  have hw := co.1
  have di := avoid_sound hw s (f i) hi
  have dj := avoid_sound hw s (f j) hj
  exact ⟨i, j, hij, maskSet 22 s, sx s hs,
    Finset.disjoint_of_subset_right (hf i) di,
    Finset.disjoint_of_subset_right (hf j) dj⟩

end RamseyCuts

namespace RamseyWalks

open SimpleGraph Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

-- Count walks with fixed endpoints by choosing the first step.
def walks (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → V → ℕ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z ∈ G.neighborFinset x, walks G k z y

-- Keep multiplicities, since different vertices can have equal diagonal counts.
def closed5 (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  (univ : Finset V).val.map fun x => walks G 5 x x

variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem walks_iso (e : G ≃g H) (k : ℕ) (x y : V) :
    walks G k x y = walks H k (e x) (e y) := by
  induction k generalizing x with
  | zero =>
    have he : e x = e y ↔ x = y := e.injective.eq_iff
    simp only [walks, he]
  | succ k ih =>
    simp only [walks]
    refine Finset.sum_equiv e.toEquiv ?_ ?_
    · intro z
      rw [G.mem_neighborFinset, H.mem_neighborFinset]
      exact e.map_adj_iff.symm
    · intro z _
      exact ih z

theorem closed5_iso (e : G ≃g H) : closed5 G = closed5 H := by
  have diag : (fun x => walks G 5 x x) = (fun y => walks H 5 y y) ∘ e.toEquiv :=
    funext fun x => walks_iso e 5 x x
  unfold closed5
  rw [diag, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem not_iso_of_closed5_ne (h : closed5 G ≠ closed5 H) : ¬Nonempty (G ≃g H) := by
  rintro ⟨e⟩
  exact h (closed5_iso e)

theorem census_nonisomorphic (A : Fin 191 → SimpleGraph V) [∀ i, DecidableRel (A i).Adj]
    (h : Function.Injective (fun i => closed5 (A i))) :
    ∀ i j, i ≠ j → ¬Nonempty (A i ≃g A j) := by
  intro i j hij
  exact not_iso_of_closed5_ne (fun eq => hij (h eq))


end RamseyWalks

namespace RamseyWalks

-- Sum over natural indices below n without constructing Finset or Fintype values.
def total (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i s => s + f i) n

def common (n : ℕ) (adj : List ℕ) (v i : ℕ) : ℕ :=
  let both := adj[v]?.getD 0 &&& adj[i]?.getD 0
  total n fun z => if both.testBit z then 1 else 0

def diagonal5 (n : ℕ) (adj : List ℕ) (v : ℕ) : ℕ :=
  total n fun i => common n adj v i *
    total n fun j => if (adj[i]?.getD 0).testBit j then common n adj v j else 0

def score (n : ℕ) (adj : List ℕ) : ℕ :=
  total n fun v => diagonal5 n adj v ^ 3

open SimpleGraph Finset

theorem total_eq_sum (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← show total k f = ∑ i : Fin k, f i.castSucc.val from ih]
    rfl

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (adj : List ℕ)
    (edge : ∀ i j : Fin n, G.Adj i j ↔ (adj[i.val]?.getD 0).testBit j.val = true)

private theorem step_sum (x : Fin n) (g : Fin n → ℕ) :
    (∑ y ∈ G.neighborFinset x, g y) = ∑ y : Fin n, if G.Adj x y then g y else 0 := by
  rw [G.neighborFinset_eq_filter, Finset.sum_filter]

-- Group the first two steps by their endpoint i, with arbitrary suffix weight g.
include edge in
private theorem two_steps (x : Fin n) (g : Fin n → ℕ) :
    (∑ y ∈ G.neighborFinset x, ∑ i ∈ G.neighborFinset y, g i) =
      ∑ i : Fin n, common n adj x.val i.val * g i := by
  calc
    _ = ∑ y ∈ G.neighborFinset x, ∑ i : Fin n, if G.Adj y i then g i else 0 :=
      Finset.sum_congr rfl (fun y _ => step_sum G y g)
    _ = ∑ i : Fin n, ∑ y ∈ G.neighborFinset x, if G.Adj y i then g i else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [step_sum, common, total_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro y _
      simp only [Nat.testBit_and, Bool.and_eq_true, ← edge, G.adj_comm i y]
      by_cases h : G.Adj x y <;> by_cases k : G.Adj y i <;> simp [h, k]

private theorem split_two (k : ℕ) (x y : Fin n) :
    walks G (k + 2) x y =
      ∑ a ∈ G.neighborFinset x, ∑ i ∈ G.neighborFinset a, walks G k i y := by
  simp only [walks]

include edge in
private theorem walks_two (x y : Fin n) : walks G 2 x y = common n adj y.val x.val := by
  rw [split_two G 0, two_steps G adj edge]
  simp [walks, mul_ite, common, Nat.and_comm]

include edge in
theorem walks_five (x : Fin n) : walks G 5 x x = diagonal5 n adj x.val := by
  rw [split_two G 3, two_steps G adj edge, diagonal5, total_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [walks, step_sum, total_eq_sum]
  simp only [walks_two G adj edge, ← edge]

include edge in
theorem score_eq :
    ((closed5 G).map (fun v => v ^ 3)).sum = score n adj := by
  rw [closed5, Multiset.map_map, score, total_eq_sum]
  change (∑ x : Fin n, walks G 5 x x ^ 3) = _
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun a : ℕ => a ^ 3) (walks_five G adj edge x))


end RamseyWalks

namespace RamseyWalks

-- Primitive arithmetic only. There is no dependency on a graph representation.
def fastTotal (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun i s => s + f i) n

-- Discard one maximal set bit per iteration, stopping on the empty mask.
def pop (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ go m => if m = 0 then 0 else go (m % (1 <<< m.log2)) + 1) fuel

def fastCommon (n : Nat) (adj : List Nat) (v i : Nat) : Nat :=
  pop n ((adj[v]?.getD 0 &&& adj[i]?.getD 0) % (1 <<< n))

def fastDiagonal (n : Nat) (adj : List Nat) (v : Nat) : Nat :=
  fastTotal n fun i =>
    let w := fastCommon n adj v i
    if w = 0 then 0 else w *
      fastTotal n fun j => if (adj[i]?.getD 0).testBit j then fastCommon n adj v j else 0

def fastScore (n : Nat) (adj : List Nat) : Nat :=
  fastTotal n fun v => fastDiagonal n adj v ^ 3

end RamseyWalks

namespace RamseyWalks

open RamseyMask Finset

private theorem pop_card (n k m : ℕ) (hk : k ≤ n) (bound : m < 2 ^ k) :
    pop k m = (maskSet n m).card := by
  induction k generalizing m with
  | zero =>
    have hz : m = 0 := by simpa using bound
    subst m
    simp [pop, maskSet]
  | succ k ih =>
    change (if m = 0 then 0 else pop k (m % (1 <<< m.log2)) + 1) = _
    by_cases h : m = 0
    · subst m
      simp [maskSet]
    rw [if_neg h]
    have log : m.log2 < k + 1 := (Nat.log2_lt h).mpr bound
    have lt : m.log2 < n := lt_of_lt_of_le log hk
    have smaller : m % (1 <<< m.log2) < 2 ^ k := by
      rw [Nat.one_shiftLeft]
      exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ log))
    rw [maskSet_insert h lt, Finset.card_insert_of_notMem, ih _ (by omega) smaller]
    simp [Nat.one_shiftLeft]

theorem fastCommon_eq (n : ℕ) (adj : List ℕ) (v i : ℕ) :
    fastCommon n adj v i = common n adj v i := by
  let m := adj[v]?.getD 0 &&& adj[i]?.getD 0
  change pop n (m % (1 <<< n)) = total n (fun z => if m.testBit z then 1 else 0)
  rw [Nat.one_shiftLeft, pop_card n n _ le_rfl (Nat.mod_lt _ (Nat.pow_pos (by decide))),
    total_eq_sum, Finset.sum_boole, Nat.cast_id, maskSet]
  apply congrArg Finset.card
  ext j
  simp [Nat.testBit_mod_two_pow]

theorem fastScore_eq (n : ℕ) (adj : List ℕ) : fastScore n adj = score n adj := by
  have sums (k : ℕ) (f : ℕ → ℕ) : fastTotal k f = total k f := rfl
  have hz (x y : ℕ) : (if x = 0 then 0 else x * y) = x * y := by
    by_cases h : x = 0 <;> simp [h]
  simp only [fastScore, score, fastDiagonal, diagonal5, fastCommon_eq, sums, hz]

end RamseyWalks

/- Numeric separation certificate. Its connection to each graph is a separate obligation. -/
namespace RamseyScores

def values : List ℕ :=
  [53969280, 66832424, 68271256, 69216944, 69221936, 70180488, 70591072, 81830608,
   82951680, 83144352, 83690488, 84041224, 84601424, 84955944, 84956088, 85195896,
   85214088, 85390448, 85627800, 85648152, 86373808, 86455360, 86847328, 87279608,
   87289352, 87493408, 87522016, 88430976, 88507680, 88722184, 88912840, 89045712,
   89662896, 89973824, 89994368, 90563264, 90868752, 100094264, 100764096, 101790704,
   101954240, 102240232, 102751896, 102905592, 103488456, 103490280, 103622224, 103803616,
   104070168, 104747000, 104824096, 104880776, 105128072, 105380264, 105488072, 105586992,
   105755088, 105788832, 105896352, 106555336, 106565328, 106655232, 106701112, 106744312,
   106749784, 107051472, 107512304, 107516008, 108503496, 108805712, 108871760, 109027648,
   109063896, 109086120, 109128168, 109163160, 109203096, 109212816, 109567040, 109988616,
   110092440, 110190920, 110213392, 110403512, 110411000, 110524688, 110620728, 110629552,
   111567264, 111612936, 111639264, 111784272, 112925272, 112987200, 113053248, 113510824,
   113512272, 120914632, 121493952, 122326688, 123010544, 123142736, 123801616, 124203472,
   124601488, 125151992, 125185736, 125309768, 125538824, 125976960, 126002704, 126322464,
   127432648, 128369264, 128423360, 128637488, 128845664, 128861600, 128891256, 129076160,
   129469376, 129828984, 130311808, 131213600, 131412880, 131514440, 132018248, 132295920,
   132422704, 132529400, 132772616, 132975360, 133000320, 133823328, 133879288, 134008800,
   134129168, 134255368, 134350400, 134446696, 134601216, 134813648, 135148008, 135410576,
   135461832, 135756664, 135833160, 136995904, 137179936, 138378152, 138433400, 138488216,
   138906912, 140485104, 140493552, 140515432, 145020080, 145837512, 146693824, 147431872,
   148864272, 150202840, 152137416, 153381904, 153485296, 157541224, 158622224, 158986776,
   160339080, 160604992, 161860904, 161923056, 163695072, 163757880, 163890864, 164860640,
   165196352, 166001600, 167948080, 170217120, 170222832, 173908272, 173966832, 174189648,
   174276440, 181101504, 186456160, 193685776, 204533328, 223976240, 225195960]

theorem size : values.length = 191 := by decide +kernel

theorem separated : values.Nodup := by
  have c : List.IsChain (· < ·) values := by decide +kernel
  have p : values.Pairwise (· < ·) := List.isChain_iff_pairwise.mp c
  exact p.imp (fun {x y} h => ne_of_lt h)

def expected (i : Fin 191) : ℕ := values.get (i.cast size.symm)

theorem distinct : Function.Injective expected := by
  intro i j h
  have eq : i.cast size.symm = j.cast size.symm := separated.get_inj_iff.mp h
  exact Fin.ext (congrArg Fin.val eq)

end RamseyScores

/- Transfer the finite checks to the exact sum type of the second hypothesis. -/
namespace RamseyAssembly
open SimpleGraph Finset
open scoped Classical

def CensusExamples : Prop :=
  ∃ A : Fin 191 → SimpleGraph (Fin 16 ⊕ Fin 6),
    (∀ i, (A i).CliqueFree 3 ∧ (A i)ᶜ.CliqueFree 7) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (A i ≃g A j)) ∧
    ∀ k, ∀ R : Fin 5 → Finset (Fin 16 ⊕ Fin 6), (∀ i, (A k)ᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, (A k)ᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j)

private theorem transfer {V W : Type} [Fintype V] [Fintype W] {A : SimpleGraph V} {G : SimpleGraph W} (e : A ≃g G)
    (good : ∀ R : Fin 5 → Finset V, (∀ i, Aᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, Aᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j)) :
    ∀ R : Fin 5 → Finset W, (∀ i, Gᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, Gᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j) := by
  intro R hR
  let f : V ↪ W := e.toEquiv.toEmbedding
  have adj {x y : V} : G.Adj (f x) (f y) ↔ A.Adj x y := e.map_adj_iff
  let P : Fin 5 → Finset V := fun i => univ.filter fun x => f x ∈ R i
  have memP (i : Fin 5) (x : V) : x ∈ P i ↔ f x ∈ R i := by simp [P]
  have hP (i : Fin 5) : Aᶜ.IsClique (P i) := by
    intro x hx y hy hxy
    have h := hR i ((memP i x).mp hx) ((memP i y).mp hy)
      (fun eq => hxy (f.injective eq))
    exact ⟨hxy, fun a => h.2 (adj.mpr a)⟩
  obtain ⟨i, j, hij, s, hs, hi, hj⟩ := good P hP
  have avoid (k : Fin 5) (hk : Disjoint s (P k)) : Disjoint (s.map f) (R k) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp hk ha ((memP k a).mpr h)
  refine ⟨i, j, hij, s.map f, ⟨?_, (Finset.card_map f).trans hs.card_eq⟩,
    avoid i hi, avoid j hj⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  have h := hs.isClique ha hb (fun eq => hxy (congrArg f eq))
  exact ⟨hxy, fun g => h.2 (adj.mp g)⟩

theorem assemble (A : Fin 191 → SimpleGraph (Fin 22)) [∀ i, DecidableRel (A i).Adj]
    (tri : ∀ i, (A i).CliqueFree 3)
    (small : ∀ i, (A i)ᶜ.CliqueFree 7)
    (scores : ∀ i, ((RamseyWalks.closed5 (A i)).map (fun v => v ^ 3)).sum =
      RamseyScores.expected i)
    (good : ∀ k, ∀ R : Fin 5 → Finset (Fin 22), (∀ i, (A k)ᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, (A k)ᶜ.IsNClique 6 s ∧ Disjoint s (R i) ∧ Disjoint s (R j)) :
    CensusExamples := by
  let e : (Fin 16 ⊕ Fin 6) ≃ Fin 22 := Fintype.equivOfCardEq (by simp)
  let B := fun i => (A i).comap e
  let iso : ∀ i, B i ≃g A i := fun i => SimpleGraph.Iso.comap e (A i)
  have separate : Function.Injective (fun i => RamseyWalks.closed5 (A i)) := by
    intro i j h
    apply RamseyScores.distinct
    rw [← scores i, ← scores j]
    exact congrArg (fun s : Multiset ℕ => (s.map (fun v => v ^ 3)).sum) h
  refine ⟨B, ?_, ?_, fun i => transfer (iso i).symm (good i)⟩
  · intro i
    let emb : B i ↪g A i := (iso i).toEmbedding
    let embc : (B i)ᶜ ↪g (A i)ᶜ := SimpleGraph.Embedding.complEquiv emb
    exact ⟨CliqueFree.comap emb.isContained (tri i), CliqueFree.comap embc.isContained (small i)⟩
  · intro i j ne
    rintro ⟨f⟩
    exact RamseyWalks.census_nonisomorphic A separate i j ne
      ⟨((iso i).symm.trans f).trans (iso j)⟩

end RamseyAssembly

namespace RamseyCompact

open RamseyMask RamseyWalks

def takeDigits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => if n == 0 then [] else (n % 512 - 1) :: takeDigits k (n / 512)

def unpack (v : Nat) : RamseyCuts.Step :=
  (takeDigits 12 (v / 134217728), takeDigits 3 (v % 134217728))

-- Each natural number stores up to 20 increasing masks, reset at block
-- boundaries. Every base-64 digit carries five data bits. The high bit
-- tells the decoder to continue the current gap. An empty block is harmless.
private def readBlock : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | fuel + 1, code, last, shift =>
    if code == 0 then [] else
    let value := last + ((code % 32) <<< shift)
    if code.testBit 5 then readBlock fuel (code >>> 6) value (shift + 5)
    else value :: readBlock fuel (code >>> 6) value 0

private def expand (xs : List Nat) : List Nat :=
  xs.flatMap fun code => readBlock 100 code 0 0

private structure Entry where
  adj : List Nat
  six : List Nat
  extra : List Nat
  steps : List Nat

-- The decoder carries no mathematical assumptions. The five checks apply to
-- the actual lists it produces. Each column is derived from those same rows.
private def verify (e : Entry) (want : Nat) : Bool :=
  let six := expand e.six
  let rows := six ++ expand e.extra
  let cols := (List.range 22).map fun i => RamseyMask.column i rows
  graphOK 22 e.adj &&
    (coverOK 22 e.adj rows cols &&
    (six.all (independentOK 22 e.adj 6) &&
    (RamseyCuts.passed rows cols six (e.steps.map unpack) &&
    (fastScore 22 e.adj == want))))

private theorem sound (e : Entry) (want : Nat) (verified : verify e want = true) :
    (graph 22 e.adj).CliqueFree 3 ∧
    (graph 22 e.adj)ᶜ.CliqueFree 7 ∧
    ((closed5 (graph 22 e.adj)).map (fun v => v ^ 3)).sum = want ∧
    ∀ R : Fin 5 → Finset (Fin 22), (∀ i, (graph 22 e.adj)ᶜ.IsClique (R i)) →
      ∃ i j, i ≠ j ∧ ∃ s, (graph 22 e.adj)ᶜ.IsNClique 6 s ∧
        Disjoint s (R i) ∧ Disjoint s (R j) := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at verified
  obtain ⟨gr, co, sx, cuts, value⟩ := verified
  have valid : ∀ m ∈ expand e.six, (graph 22 e.adj)ᶜ.IsNClique 6 (maskSet 22 m) :=
    fun m hm => RamseyMask.independent (List.all_eq_true.mp sx m hm)
  refine ⟨RamseyMask.triangleFree gr, RamseyMask.noSeven _ _ _ _ (adj_iff gr) co, ?_, ?_⟩
  · exact (score_eq _ _ (adj_iff gr)).trans ((fastScore_eq _ _).symm.trans value)
  · exact RamseyCuts.certify _ _ _ _ _ gr co valid cuts

-- Induct along the strictly separated score table. Keeping the witnesses
-- existential avoids re-evaluating earlier graphs at every later index.
private def Ready (k : Nat) : Prop :=
  ∀ i : Fin 191, i.val < k → ∃ e : Entry, verify e (RamseyScores.expected i) = true

private theorem c0 : Ready 0 := fun i hi => (Nat.not_lt_zero i.val hi).elim

private theorem advance {k : Nat} (prev : Ready k) (hk : k < 191) (e : Entry)
    (ok : verify e (RamseyScores.expected ⟨k, hk⟩) = true) : Ready (k + 1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
  · exact prev i lt
  · have h : i = ⟨k, hk⟩ := Fin.ext eq
    rw [h]
    exact ⟨e, ok⟩

private def e0 : Entry := ⟨[1081366,2105481,2113609,1052710,69921,295960,534660,148034,664080,360832,608288,398400,575512,115010,275588,143905,3155472,3180928,3164704,3151168,983049,983046],
  [654857006887401097852780561001880474203980032406944790785863330406,23861551153979089292391980543474607221574059857840640027112065935906,1799985477687504302203440308525343123607428665472193194784565522271410,12054681765673487494358950513577563669956855672598687432365002377582881,1819930984251323454135028736055918317647283708456673841034934768790014626,6225106903431009830058694640192904704700360629235625014,954678675398739271344486105488058241331674518957136844006879602738,7177168736579152897929187435914885364054354207190852961626245170004659300,1172614587852547590383158226881749722586694815213929659016830843837587855116342,899056270888510953706633852381149818601025554156252205804768655084665652272166,4743759499481746467661229702529280510531611457015721098437788422073039098908907828,10372273748128521658633061899018069386077602641919335138019473419816161,12393230113369242069988068728361797484312446501074616162683753232692002892745897,857613644440792653210459315977337132992853767711472506279238590775994435652320,2899788736829679781778796036022840427283829802347568],
  [],
  [120196370709676434707,277297829048553194787,1498513768318379298,113799570648761703472928,1750856084948661536,1054533880092520400509,1008417086764905419854,141493934661216047781,213205026873493556001,9571961860497163536,615913588185511200,73975619131196394248,143141572984924127544538302,1119127778542561544,333990900376485632290,536134589442537638668,293609263114765459146019,469654293600591038,65419257226538344062992648,253304416412964566,129777152416218955033,951885647013491254963,148711160801545177201,249591397175515473616,220544543300808903,170568940731660888225537,1598821127283479235872,351535057825075333876,148451685575790295,426081030848659200286,1859332467164488793,176399288555323385597,35987493072894175911202626852,74834004277634060497,18444531850327257,123423625153695258325,74436871104651652353,2130319206227714824,145173354222773999,234935980126927940,573528601788626362101,489904211733425021722,629066498651954413782,92667338912384260896,46694920488193966344,182436895403058936,1642662903653734688,90316432885450825331901,249717779699801326336,3845564771297196197,55885811975658261249,545677391235077967650,597510853563262015,91940626790682353,37241200080116073758,37113222481507799136,729742331832781576,147292041988930319,2131304356417431816,749260327407250168083,631809368384096390,378936294348908999966,417788529972093491,970638144371498807581,259338393351527960321,1273734574441159,4512554386047756,1895284699812370631,3666477091687598,241361812271336662308,1913734214249617,3639489540195015,258924406659930521376,2574175789717274,796970517379445884,355860186706575,250716181024535,523863433222328014,217028348407066,2187562946958452,4200092410074879,2785762390633218,2311173409012592414,2257541671742076,5436228560824496,96584674148377493669,776326646077388954,813180800534671,74067399321656989,885678630002382,8469701837580,5242567329548,2718082554976440,3061546038536,13839676022,16561270]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c1 : Ready 1 := advance c0 (by decide) e0 (by decide +kernel)

private def e1 : Entry := ⟨[3195008,2891840,2752896,657952,1376832,1115400,167954,331781,18980,9496,2396704,2396424,1068224,1278466,725249,535617,2121904,286796,134290,1097742,536625,68615],
  [3364125256364151823163638358648756644936358235927127533753686103932382746687,198651251462485763847743213828901581207154581638992785514626319339980109989,674990042440188016302536077489866255992934966624848271760898934632484022640,874953882011038288153479168254782899916166451680559981023207651763274647937358505,240891401033702472426118935701432436974779500118595108826217318819958818561734407695256115,215722208385939832817472138909813705342447129155168814774115321890496394939133300150814765,484407897132326511035081848985590280351122933922732004121079853690732828869531966113,70925153838330970651440067647291154936865777581600475636609163094917517791026752894901175856225,92769916910983936983945810114932171911814037806978643940501877760655106854767704033825,137674365534150633324543979570808056078645013631665539008673636159727603473458266547673455070498,776011681963938230439626234442271566751900043027599262495756293980454566941686690396113442,231007857783715368389520845497691030926853660611526187858528752433700278605721836892059789412404024,542808725250830769740078434896319029559231235649354197163524627122712545326402271868484973104367984,26128765545683701310589464226280639110199930762144614561433718176],
  [],
  [1045165613926674112635,2039654368469911215,124147938199942393621720315,2040809677090282256,582468651965530139322018,925100917247158295816,1860917758253375152,157953706047293156574,592067109322285774588,619734863818320059663,683957679404102297300,139037701273068027061,1246773924838834864,268163817955637412105,56496965003767537922,138642056429218670864,563784820461032810241,815772377258821975681,252773084714083034,249574268637515179266,2039650306753371355,249577294496354878216,350324680071861373325535,731029262289307280655,2097884575274409648,1552309099647038161,3339366863634504338,2545286578318658283,2130353153808367879,2256771221151319304,523485344317129460,1680559019286097664,2130001173285494946,570732972436237,542760198269101312,158657462693503281377,171068104308142799425761,481168391824579563273,310514831154785481,112464268280558282,7300861227698830,1059049949440265,81667596304648,1058172724395704,28560401702371823315,56865055241232609,1175943996067600109,407723831007660591881,106662697428229,9201299322378952,35392305306847,2400260467048188,3031853668582660,1697375573151408399,1786995048231803656,220814758170335,493771318968545,952063269917449,107432181355242,903472031450910444,7229049381667524,1694787257830665,2790939415626474,2789893592964878,3490211224952010,2506028595876092,3377874720014,4028509291858703,3567814040395361,4422751089920,4480347479261,6961078279364,23661755623,6736387287,37307607]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c2 : Ready 2 := advance c1 (by decide) e1 (by decide +kernel)

private def e2 : Entry := ⟨[919680,2624064,2637872,3212032,1314948,303620,1245442,41233,5320,147498,1859840,1077251,690448,199840,101892,3166368,811080,2110017,2163761,70663,35928,425998],
  [103460467218481214902737017274437204140224193143681482830518348018096251,1774246491234238507475733876995885614995090698300982405029671207648820267257,1719913349234608411342435952069613755955288684775034193111420707945648,25296258978424365601618001290242142050273689207491415880915594644007,42078232969554739128287246233617658616919141938015168215837320780673387122,4958408189369100371365776841426134626801939968218509308144400941909349865495109786548272,6344750089330736406734725713202932733078881453386110052550742101407461224456079645295795195194281508,9582768266845911365249982881815356453794062869594186894049326421096356208120104778800395499743592,5467059280614216671540147437868902195473114636890806451011628147781976989577762339242256928,153857810008652640636304925711112764379090388347338215891869879830796765585504461634862846093494882,2083852157539161634858453477600021222901298287587759742915412617685430312512210615378903910485536,119465971119257042776513146825093525070587042112396143795465290199767896240906198136867296,529737906477558280546323333426337118095216262642004471190215589304327438942405354483433402311780976,43513701170457839695152735823279042480225],
  [33919968108219680],
  [212932896950022061807881,147761111297980825387155,563773036006521537,373807078223186689635053,408121524915094538988,980728427458403315456,214521241390232465659,397599315378476815114,2726767499494592592,18610249660863714507,417417024849858365665,48569975337991948603591433,740596319409300919547,637696103621908865274,971360764103431659232,1282303819283268835,1090614320607719724300,440493538825120295261954,2707486525202665187,93643253480979025147,369676680498497279232,83714638816055236323,66973757050723386600151,795737581182187817722,823788574176910846116,996574829929902859,130556518897037138586,434383131175246993123,706721630996230896,1769079942797433611,922899101584297172,2440459877173495,3231067098041592987,870017882605011193,861114478255968958141,702639947730872791285,101691779056013538055,3989749019608386152,203762599416861601951,207390640280704454852,674966938519756982523,3032415239356597947,823914146376143661811,637696029129602875631,1859750489757899980,992775120002287754,326712522483816382966508,3637012426748655,8426830393805508,705421605733498631,290249039390511248,1916577100837185120,1643230120244233484,2513723725787846,3249702585001207,1340313939046649,200918741812345061,6487007743783651,923354020225016518,2754516504902867,7473755161417996,1626263352829689,198728987476014315,610424239429596559039,567567047038201,13774098056301,2644129801155323,8813377181998173,1517337233681651,7087830718504067,7511655147738,3175729367801,6490370402016,3517464783550,709627262100,13154722521,1320697]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c3 : Ready 3 := advance c2 (by decide) e2 (by decide +kernel)

private def e3 : Entry := ⟨[919680,2361872,3212032,2629728,1245442,1069192,299528,41249,17556,655430,1847552,1077251,2165856,199816,428320,3686592,798740,2122257,83011,99849,35892,167950],
  [1158336456620654607476957363166921322502875636045978182919134945745127,39892387770316803813046537569051088000284045156356618207403264061,869989394750020398659668882546569446601356913970595134336353101366294319876143,53906610863481970719310224207603161677261787625043213879034812830521642,10945118505349986121632943742363397039523629888599290821930680560849788236609836,115346227848391714063647843090008754343149301397178437371812432639876560459874,1972078554234666507332228254438776357183143626148020023947255160985015821956947286330976,41204147126868525988850027488936150854166804042005959691294173070413276978777855975198992582964,244527384740294084601674340036393267644922742431124485564880258681027617232354682703971502372,8388758431968118249519377616318542193270444323111246464105603049424867441403515407805187856115478276990503977,33265849822790268859211905279019170232248148564623570391497837267073105561781855544899097725602,2927611033609467668571706515690266176951759202256721260587731200341463513638513590634673,2192726594759651463946565208538744411614631533762280033843274809498842937003577439320835196261564059232,708773477530860443138260643695576539012298115488],
  [4502534536432928],
  [38159076283570877486339,65420366969251486671897866,124140198321586472876807,392770421836546320211179,233562601698542041866,213282032126742987382573830,425178973091165177093,295833968563248304394,214845711128469215396,208218528365168482416906,1312553929551178938621,255378230791223024,27745560907251547877,2470149025449864318008549,536691555570885679308,38251327736525640305931,814601604811821810,85104672951377203466,1282416381240905445,870756888099734170,236774880578458209065226,120590122943183165133,205170993681815152385,1155791436345301354736,186742263113261885185,1543335542228445365514,351535546556925892363,1606670187688227070,557157004990344398582,1681407712599048913,180161534471537162288897,443607073653015288549,1765347388462143166673,1118248375563912246982,86260768827651720323,352095226841174492933,6205050388535029,481835806852340872960,2653584210378184934,2437409226025124031,1245674120090851595,609989804220660,740109339330716918,609702176944884,108970891791400182,3848186700060387,1345353142325448,4278050726839109237,12947988212946,2750999436323592,1732090284314834,14391097259198,1345960384752907,5007759267130614,3393468466813119,2891751315306230,675118345,4029705]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c4 : Ready 4 := advance c3 (by decide) e3 (by decide +kernel)

private def e4 : Entry := ⟨[919680,297248,3212032,2375776,1118592,1703946,172552,2105873,525334,20676,1466624,1077251,2886160,593088,101896,3686466,417812,2163809,70667,45345,35892,168076],
  [398370516408461180483652328234794052936796160370335283292559540103621384255,161942263591553746886362341086478033601187451543738978572399535278564,12953440955984197865972001766248410150728347866259581195971214931548460,7892676335000624359909240652527722274030779698814078247655722,246796177658112828147326979004553032623297389134213546332802774961263582406094892999530593,7644110697677473989610609846858547917877465789242974167753182441707699720805662341482334252,932695402231699720653863015921657959689070369514612063954229118786386643338465562209056,114799603337921467128186876071295140764074871961275228127724030017851585385253668848343733378090,83067555448338197066249993813832584095316044412700862131548897237355592629127214911392036,4690492844421282062383696806860070100585733528714352219161231716798781687617326749702373048002545111613983648,3327342055072836853931599899510760118367238205747804458259195808528499936062520619061873706,59361023784703685119917049781376317229475147519347560006433121203640419866843816791649,914543154853754282407886222404986791097371578640449762270645269498312375429899178916886628820049861682,2524193484250126778115612374480023279344774795628065],
  [35045868016110624],
  [397527117743592434424,421723759890144116117619,184847576689371588364,887935202311600987915,1090849319172359103177,462215976085128613132,4164838798991071,3773364581645205088,100057125388411388169482,500933183574310407932,2058688153306848958,400481952285103247,614535356515981535,1733895847308748037,2131166033919679662,80484085020310652687622,182548987629618412,1678867627198729442,213430814535812284240628,2040321911076518590,796729751415610189473,2347371530250391241,415990609304984062729,938803945845618380,131836915306522516684,92612847337848006867,1768937626224368868,921842255601675490,1571493492614961896609,897212161320302210260,615031568710599941,480933006024731345164,1051183658824188608,1312301977357035564227,206182688424617621746,1321813579220420431521,480666527235195354794,615944504933181193,6348821343032447,2167373571798949126,3520423578914864312,684082684037637709064,1931854648637150268610,732040890035329373368,1246522273424559786,3038734867817602,4477926198011064,5958555260216060,1943966380248301,3267236422513914073,6735025057336465,2018805894106241,220123211055332612,7437977208556,11714129333376,1664272578865608943,10674354323175,741199363786519259,7521046939913,7643206611151,4301660764072634,13703636093591,782181464073402,24183910114,24719074]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c5 : Ready 5 := advance c4 (by decide) e4 (by decide +kernel)

private def e5 : Entry := ⟨[919680,297248,3212032,2244704,1122688,1576970,299528,2114065,525334,139460,1462528,1077251,2165856,2886160,593032,3801154,413716,99849,74819,57633,35892,45196],
  [1802293372263523155143601670187793371297733086394402902695010732566128891967,24366750624963856218843791075646686336380117381501024866744432953511,1982198640614987270396385089821503727369538014691426338726831760313162684110367636232548,619020445961854550820694224661423403790670503474758074717870123,27771521497309542033391658610514526126191181996920337408074352412011451550504,440010742512871235514543189902662440558924007251103625318707204903544892,3972495222219276896831719046959629495125090728577388217299276372644549137498797067620273696,16263814623440677029977051285873181582041781636631312536777649580059903650490726914339862354338,5316323548693680967324496859517053756833426158252730639730413947907730659273167898091342116,16802317225279818504859183204778244214862105953697558182611162054829505424660877768567990826052107274913,1890424981351477557198019696754987995748364196155185214576131892872489757983450340958189259818,6906202616427516339909667651018113154156362380155704924760277299453822154973625665067171,239742001050844955019747385046692177873378191530858429632567341065157283059267256478274115064964329577319008,747056019699028433315058482797992068578589291449889],
  [1124834820099104],
  [397399504094853198590,258796611857243802380,444791431544913165346959,1164654485847162341644,170347288683296549323532,9638761767500648716,922673378590481653714181,4445076958027491,398175740738378535692,777796063802280175,85493204558888068782347,93286038457343115,1246873638819429603,1709699220278273673860,542628260246554830,367202216313111125,453520062956215284918,165755060191562812726540,851132705568510475384,277947963619826040035,3574116170094643383,434455688767197519075,1155469011923927363740,933637944922193106640,1211854076853550363754,65438546361389733431350028,1122816293752851661,74745798979372532396,111224071735606608133,217592688532330216,1016846345939149160183,650387754353006860,351265189908551695116,4079363408887569035,777512390848273676,777475277668853999,580339582007600381,1119333039315698414,4055781247056104,1164455585219386843403,416297698568741440780,1445100454923586828,3737127037501579,1084042416291683048,1049347734247407333,543790103820065486,1876478628305637,1949892359009959640,702386445707853255872,13912494364358,544099810029198082,7452857038022,1119396113981176447,11159011907304,397199684058324236,3701658256802570,472619830535409,2489359636199,10744673984256,11365304555240,3655428315352,20141171467,7928064]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c6 : Ready 6 := advance c5 (by decide) e5 (by decide +kernel)

private def e6 : Entry := ⟨[2719746,1458177,2121800,1085572,330272,656656,1376516,2753032,6752,9616,3195424,3195152,2433288,1708548,592902,396297,151633,106658,561234,286881,11338,7301],
  [6465629197315453263208949522943700766590024268036043971381,5023256497436370965107085085625607179059612357667149236705465,105145108821692455675129949054373652551533545261887199246055683334965433,11275767512430468374613442734317378178437532329188657331179734963983561807272315360,3268090672933025623835520117637445708807412267223693499514974907849778571005670561290809,52410223148329745991847441035075123269984991335005346090489311196693191543274773281,235676748101366005684259991519717554595920907699203889930887080939515732984303630624,3676620948047132917663111146319728170646768536770103615989020962703786954574924342,1518186154865836044788564448486405196256160225200355323626026092900593307527802940452,4539232921933140313764457994911902070177534070054675906091400728746892782381335432548127561615716,264730023122045108085348144512047671729724150228960520773987734098333642132387876133790196614498849,16968294656407892060970354700569601392927993045396858928710235540973702061716076786316593682608195810,244690145554637676242833005195640212223581832245433418192805310462372557746942503004662557431481141800,186410156216162900630917291679511451621724768111712],
  [2958270455745056],
  [2583465400552711800,1954052168251423907,990276551323846776979,1313293788657748817574,118724690488756085531316,539477323164933908702432,3375817459973506198,1636670257952878534271,81426599763555133539042,189283721325633676610312,1124719478303948553,617642923986352324,2871695363980712061,1074102827462161129125121,1175027422533610698,288830863765766922,487591436368611081,4152055076997091538,270816458825134343,307239784106559749,610133655272877292799,3281994323126447,231071679547072379597,138642092930679016194,3628019040318426774,176886130269432,1211025625557357347995,46279346438668133594,3419645579635965,72186055892681,18901386301405448,54577172974968061,37186765725556905208,2294421380442734346,54544537145116349,12056779372248,577753656927432,9847852850393,487378887069768430,1841276768816571647,8743145202520658,13429426960557,1538345162786310357,1282724106518741769,106189449931963,11990476038854,309527870404951814,2573784420021435,142968478023315,4935869996295898,370578568258,1535883422954,3761545877,3449493]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c7 : Ready 7 := advance c6 (by decide) e6 (by decide +kernel)

private def e7 : Entry := ⟨[71170,788737,42248,150020,1314912,2687120,2236560,1097824,3215366,3932169,3293189,3186698,57617,596036,791688,399492,401697,623688,115218,156194,3984,3936],
  [236393306070868203332637927000422826734202701609015715478572437083687682584887008,52050799920426713071961313701680124246370036428736138001753487842530,3320907850008675854512167983411770349552128880358398656496511683104321191012699744,125280508014758683580228128790502646117152091919468607804012407635928983941572283209786,813063525307204814892811685717932449948711909650260008063757196666933,921365115205359672975972120814791143762573671623805628973069513250493655323924782437787876,304192784097276711561890642865184760148612801889211862974903571926261232802516568745,524893190201572983136585638728078367216896335785093771419656733837733788789409,521387713059117972095057176083581776388141757071725509298730349187067564750648783678801938529,8210227073257776367793203566802039469150130016537162370903326860957669662697223247759529,2133387826037335814622702465926290103988436507689898900894993725989652890435982425945648577579058,35806668190321787994600819625410100676444552148043228629675048802945183944155161325881640,6684831278590043844842904831441298884098219784898314639308392489],
  [],
  [18988447487491624695,4741084148198532307195,19241038229320312037,18091520881184496,2637788283262488688,933889722911508183802,1662934677914451075,91910807935604429,655782026859039894,18086700132722423,19387794034285464820,1264040089022217463,598466686455930093,1173661005801909988,2022026999646661863,1806170255857585914,1825663019023889121,473419658631935781268178,794436831487250593,21540551905074889,523691980949843165,83841303378570311355,532253834794207,2437430735880382,402727142460039,2184044421566513358,253474072857490653,318608879698583,1264110250804914407,650810649479554732,215169411932386,3525399357983985,635178572398804,424420224360177,3385144918693055,248149789412601,359361663233184,1093056707222773,4413128557996106,179505366908609,11018616229595,7311922070636,720625994075722,6886715323070,14118106482413,2857026205521472,3123383376916,2610461930534110,1622277197149938,1863748953133,1954747608308,3867353335524,2609980391127258,4894924264164,2014319664,1073274]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c8 : Ready 8 := advance c7 (by decide) e7 (by decide +kernel)

private def e8 : Entry := ⟨[471040,2441248,3702912,1708096,590624,1181714,2138248,279620,308240,3426320,2296192,562720,2115849,1589569,144002,198980,1082387,50217,525187,272412,74284,5702],
  [6327598494062569749835515840053519268325916501814722798675503,24593523035637920919898266318457255102127725374073497153790847384581332196,6851538808112888624722116087996618389478845191211692135220668342340907,32857280917771157072664472218592350321302986817880190784975011716221512136399871431414748155620,228542204682474388200809426162626097454150100829115565865297239827641453157144513574,85706721260809402745084892149818831215643692055347053319167979232951713910385982606578548805638200,53765669333782067051812829687815019339475139495000361686496242047345403940,97579890113068107400510516147865763995734546781448504465047454286650673226878472411157321455442017,24852643039516965875296343963882763952247764518765449570667558604055145148653853709543169188769705433265,1103984766260473631043327706955457785688049479149352809493244923373964415806778100199676929070519699632,76221381582765546099876800317112379775339457159442815783258328841718003639051879941139063698398076144233,2378490945831727861674162715712571741917475954080266244933819083098306274909443527823131877942979758694303434808,81835974163297134501711302084985884133839402720679790303437749568987513466595873],
  [],
  [1519170578570334344,778012402063862176870,1191841224401184448,591506020433862397692,1517270620464552093,481475696870821284567,3072686738177228,213098412255335056771317,265211113909670769978621,364695662435354854,831872948921756619946,303017030143481950357245,3052964767137318033,591920744398917826241,1338217352526632662,2256736998051051238,1064964785068436216,3665102748139695208,831858037480221123734,2636663138870666337,361033521669971181,175605982244188838125,709333766494455,2637718257726991562,2367209100366540,1664305559408042180,363252067660580599,4867771814989003,3672951626202272,1048297577442790575,7297904281453807,1913010495635573256952,707893309013238,12121755950758,3424943319882959,7086242790191845,2220921231819978855,710026022465768,3042353458392,3671913325993159,3455999965215462,3031846975549672,6764203679413,3722397462760,1836684275173063,4238374840404196,1967841414711691962,1974604141008600,20843966700,13984012478055,31680666802,32048344]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c9 : Ready 9 := advance c8 (by decide) e8 (by decide +kernel)

private def e9 : Entry := ⟨[2753600,3416192,610336,2121776,1314952,165900,100481,850,2720896,1722496,1075457,2360928,2269204,594954,296460,1069408,1188164,332321,673810,271109,99858,6411],
  [671499563618328862890429874587684070734109769003468335,12705662199645945408000907896740108613325420822285526784543189514879896203679534772,251899376657223058892070977811703451767856030589081255097987507582067702204114997,250357405810431484371318363797291034734426987338234195860409746825733125035665451,90497884445443608278067355729813367516887511782551541273793504816304687032620,3230483949507987077965256959472544624939590349080286376969495353672755298550843685,61398875797478187179676996832403415731642889563679343253072870263121347500074,975228321895884046337350156870244962442508414666185163835929862911389052155163405650098,3136283481170225858661497429268647597810519606221770178225150552245295788931741436494217448033,309119387407236913838818414967423597426154109304631204134895856715237300739013464358537896,6678196216321859546442944965883553881993599610861121242523613230460004023583858731794592122178612,22432372966669270976986560458540796264889953033767848655714943395938015997272985415090423276599235189024,3324367865654914864979812153112561828],
  [1110541133301928],
  [351249466629980473023,326167470412508378,799873511483600831061214,151587203576638242128631,279482747641154034302,721607768708652515036,329794412168709342,902837873993150200,18772731417730867447,924252972710517076651,2346877982671156321,860608878346270963346,326660044622507225,2833936819613143270,1202467939982288123635,1931566808121297064,1264540723731854016,90289503957253866,1065072126553868023,2202340513564404898,213608622535888,1410979528273345665,1407911132367767796,1516949838907908772,1766527725542136,2930088047588482,8886826343668,2124906386504370,325917872251274457,32616521346,1613442]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c10 : Ready 10 := advance c9 (by decide) e9 (by decide +kernel)

private def e10 : Entry := ⟨[407552,1392672,2754688,3702848,672032,2101778,328840,1089604,3477520,306208,1200704,1131013,558369,2687617,2133010,152200,141634,99349,525123,274460,3466,24876],
  [5205654029765491681127499502788667804099478548717401451279671644383577151,217986740781685701103131071931574474365646256147651354989478667523821298817582,24880351925992758767240138096071908435748439261776001982603490367543,57698767974023291745824746935631495507690327599451005222855955505698489058592430441,515977722021189258883063810088370261623932968718279349932643281554436109991943876434389034,127066400880820704617310593547285191845740115967709457578941715633926219402762324585920560,220450337139264764578029029724835507720032055136700134261883807586157631604840,8147767036132723101856139645205714110116522665627385098239129606525821926592113455946930529,1751443149710669890175647176104870685003783288509749039658288920131747527995408300472987727374795901156,73385306555016534735724615681422610513100668923899546599279702682780962863936370038043070427929936828729444,4279371499748171070942966239953430728950384670173614709546334927652787002378423575574670413477850533042,35834138055580131393733391358196118575391642586825758592848179697316722507256875592784528380786062805296,700405555921748003949323917742787776872483049424826280579927024426018912209073],
  [62015520],
  [1537361929594236006,1011807731777605832,269229349529782653178,1498194220706782427,1535387609907920103,55912795897684220,2148268182858463432,943076294292320113860,1535387611652755664,130519112397723621107,151449306026895042531068,481042820456165204190,255738278411751980339443,250874368575505511675,113101727616227380412,980872368171614537424,651727147834922229,2221201399392292010,147499911450286332,333088700718030367455,167338537311312899807,480879848436845849280,1915416564996058861,1608044354657914248848,2220570418479664316,2221132472412590777,2118369706346214,1264220484801780982,1824992796773527727,1714792731938242281,2223915584554733,330147156196929776,13431467756232,254986658201595643,1642558312625852654,254987977699448571,15012024372425,499893424972019,5185873842623675,3069570485231078645,15356673994918,3045955547353,6611342024422,11159572921561,501050663597814,853789475161334,3561477232733413,1694847142531319,1269188378345193,5921595306729,8001977157328,23653851344,31531216]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c11 : Ready 11 := advance c10 (by decide) e10 (by decide +kernel)

private def e11 : Entry := ⟨[1192064,3672080,2441248,155840,360578,558148,3149864,793,3015808,1673344,92448,398850,608321,2884617,1086476,2245168,136724,100617,1059092,13090,279107,41286],
  [1365976458768174056397818239826472705910013240600111,809426957647179831598735548519933203406871887243681939951136656101044,3056540600317558338711831152405574011278041133680732861424810957879327572811836081928804399,29356727859700324462929086927256780520424770093261118971171298534315649029593012865378,12689309849964682862361924471730842857176726448974051598524866518054,5713346476210642813674336001475321876930805744828452878568532900565985031976871070296853610,1981734629548564660022931112853098089557286797583367282275999568143750539389789218688098,3072742446852085806068278282437025809472321415089250196419883054918610612363067938208578676777,7652256795447530265024521074725432849886077469543906701540597608684368770206679294124665396,1501088379764426251528380642849148905674302478857195079170150267815935688344351196097369262132,6213079265849855154572953728961421823991412694717988416075926961712542649506290334317326405390962836842609,147781865295436203444096185983818780506980529420852864889337070302678176504131988095453373885185121422701066548612192,5352870025018000519866890765029847204596176944],
  [562948348250288],
  [2167616011385209478,75249780338948136690,28122134641373729527,1045706962117397328939,4061524379803635846,1230102627425322856115,276668974897101454,213022413239512039159,379008745648093444814,3646488838100247713,1184075487388800693355,28879586062989124855,609955196416849421519,629322391365746166153960,462848843239939483377,38003747701729512,2600599157339350246,1209472368343859931,33796403049310514667255,1811517480122910308075,324137552777468019429,610060216259230401269,2510771527105428135,146389029453004,55703416808800269031,184846628372687211239,4658109870789815,9481970105856109134551,1483633672348040847,1282512711694749368,453256650855629541,453074822207726824,2892281891873487,2042819380082721447,2509180044424925,3014786560444916379,2148618027825724627,1311749587135190,2514891001602686,388575335322908392180,5641067776513746,1700625996874967,141214150791,2116102622322393,3592444955783095526,4341931556539561,578795186100433653,6028792714070237,4622446888251513,3519718030287369905,2301996850567364,1762875920989425,325957179498207,161471300205,416655956695,28865007270,8162984]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c12 : Ready 12 := advance c11 (by decide) e11 (by decide +kernel)

private def e12 : Entry := ⟨[3424320,1769488,664096,426256,2109450,2392196,592001,1066080,3739656,1152004,2892416,1224768,281360,85012,176257,543272,271170,2115598,70697,34118,2947,132401],
  [2748613230964868841565126434455130922792461637830741862703,3397120972973321465692390596044698214916546643136986000035304947092587,56290501319074941651121900061795716498510539495948249213540425608816,54873603942419506651211962899345888405021135938237803896131630656010285,1244032389183162533273779398567122119516872011093591847903913577511350103943281892298337,18134442069250481079296936488759834264653928089374352647313895009086481828518,243604737845175528365320598818431239581586494931913047085829392391012676240050848,10747335738520129089026586967933671389552509288253361723376651313527384529898771920466395708656753,14949831466956491673698939463354487063282818192807276232050493888000313735211416040488113824536816,24057828060730436762487931806591800767296594568739692758007128405720367252432807545712356782956515107764959074336,544691108733730363245410247257317167365919584317608923785113483815958218601131656444648562964498606,14763145344949263387308166469053888538510985760162523990607000739487457183991001898561054636235870750286714272876710,4679730930148215456724695246800869957823472218081324],
  [176700506600371356056279287320479792],
  [1174042803163433164,94780220309956042498235,416410213690368844682998,307767790212456556825312,417010201742598297670901,42658637691146689702648,241396430786325987576,1498299364984293067,55774421626139803370,147605893936414923,998488826266312859343,37862249233774337190648,415992051439277014256,619610105259327013619,1790583579309824181,940245958026931392,1787730135908419719,1951197070767231176,563871863359308677365,582320931678070572768,1209401442322150124,2111879844844605115,2364645460057616607,2780461255269572208,327285003322822934464224,1516700924622513384,272443334975929577,1390600139070050033,5676672778317482,3142151003526850,6839474501468331,9368827431649,3808105910843126,19849702890598135,5358839054560964,4867427274911903,2221849246920,319766252064486,3280417243571431,1664890013033675,177794909034169,6134268815289547,11229757251781,14495787158,8989899]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c13 : Ready 13 := advance c12 (by decide) e12 (by decide +kernel)

private def e13 : Entry := ⟨[1577280,2916384,1851408,2371712,2230404,1245250,25633,98840,483329,1722496,2588736,340496,182281,559432,2102084,1062018,527776,5936,3342,74247,2130469,1066010],
  [11241365430018321227079824454950405931493010085037742,27876579748062639456587372453616760108938395956591741862,158173733923637917159833074394797027035822561586884569446036069488,533499355514145831365289290598003907075615577911062215519251377552090916335323257,136698056582690424537348160897210272453830223078735521955686443565757772503403572841389199075715246,6780835410174404573308008856126776481867685790417982643984915136042262556801587061179720522233998060259441,14284903170117697588050308214021795500213793434341690398962978583955690571797361258367853632108648,586275811139599992152941217288529039129797376927673480095577962667847436972288563177182413743490089764412194,33453181686032052029601352662662865008572014447994998468994098141588354771639477398139722674498654930978,273043457295832549493556141984588353646046270128797296547439214462614372920768720641447980315060640,2185878225825512230562381779434405691749938678053920210988192900490485653104394780713794664920218417368740,34052711495568256301248558533456396001584527999500804831807169415887591885699631165042022746427772007289700142176,2357149126709850818976],
  [2316893715475323400479818178543810953409208352466159728],
  [444762527391141695692,684534598239466082933,1246771587597035207,462325225422358122188,24693243384549114988738,169755952782490134367525067,1164564413171972203220,389007293646349632225,382076610548367596,529258472949509319,296358855767382087404,1931420504460419701,434384366879458257613,524852660726734575,1625671609701175503,147881187287627541235,157502221696597821115,1409113998366433490,251613311786090589899,767092720048518764714,426205488378825590007503,288831897082622687,1191611522258,925460216956501384818,323740951586645294834,1285008891399407973062,1931531830043957451,1081264775147515124959,526544047272479463,924232458430735524517,2060270622867272367,426048042606427616066242,2112727908823123161,11092034351801,268434500688586033846,4751857900270,702384573363435424975,4621065912346315,28408347360378502342375,6965497732306,3374119982270,3776020259626197,6201692458693,9849717168338,14460919031531,1537334078136,13702194619063,10469165073604,24562371784,527560]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c14 : Ready 14 := advance c13 (by decide) e13 (by decide +kernel)

private def e14 : Entry := ⟨[2916384,2703376,1843264,1315088,172042,1183873,2163844,19040,745480,2789504,677952,1385600,75304,2103572,296322,1131025,39234,263984,149517,1799,2132012,1057347],
  [1573166440582344055589421525683386037961633044783,52485413262031398241689000120298968820244352397921809608432,248493787437827039793066601779896831869765140554748632201027482874053019862919221,18163241327567423903793482246641078668696093958254960106459339720724883053613,479336518622820912011792719504832048587647033636757589290359164900379424453943200109544697400297771,848430709927402352436864954992584635926213340593669959369436315099861554624576272631916011106,14890821403473908813999199070150227608172231440808301851662541867104597288150566439298177665128,1008235248155602449598677188941720017012371168424284494315391178255200543743768620780346324456373521369905,1989262789114725723997843821209452327327621194360560098631833126309730462462473272002593,3027274659056369801684479699006262661663230319282780849330738555729006786898608902164404838367495424160,7672494639592979325925527562932176352108447379013975484372706827848743841976059618143292959071021668,66839617345059155727761595896749708926242946897115329447318746443079257909930147087841582856036836641741408,63173385515321632],
  [2319692482279629529155474380071187652818245005160351984],
  [601289109723701333695,312877970630704474449617,786207788584116517569,2220777667480369886,255998084358719414026933,343485900861020075175,1842263502796720361,1481522131160884416,943528024935618362072,997563567110972616,681388630925468114717900,462162709768012116173,175914944067100039901,55575055477706422001,251305831229473732337,536742776175614817987,758863306524409263790,4341109748434599,1484093064589670055,619825395128373699309,308611563255875825,2095592976935873742,351321595415112517363,4517027708688553,131462036058062008,3050814258097492168,1416328836339934,360436562825299690637,794997791918439594,2084838871186091,80696114208959692630771,2328443495688204003,2024101570720608978,379687780220484278,509218502928707728102,2964448441842347,758843811010587719392,1661276950968701635,6946953239263400,1481482131021584045,325957735058048218,761015527615788099,4164088369554087,270921130632086699,1976800719229647,2184258561369450738,5817058762797282,852458334973658259,351229621812920650973,21968820825841843,3998218997967,3881787700584150,5651523522262,2762623506126,229929973466,1803223616726,2978616200764627170,12626720996,10254564]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c15 : Ready 15 := advance c14 (by decide) e14 (by decide +kernel)

private def e15 : Entry := ⟨[1134720,2785408,3163200,3014688,1321024,43144,593940,262691,3738112,160128,800772,148784,2131521,2164272,559621,1331234,401729,1116682,99480,17738,164117,12558],
  [744231845183905083615443908049821161799195662775263319654975,1845883132562645402286205266845972854297786230054251010586241727261843846375595,14621505196737937492084053431460201365985227670528036366294339421078408359447613,886339198097313653468158790316790986986633064331411694108000198610975747979484274,220104598049652367540789804379359645502911803299420161098799448465096404350806055065885297,2123480701318135856647913656025352572415979774500965912274268395401922088667922365450201207311009,17883081572454697796513532946085483368866970397334126802805902376578648199914471473544316587490424261221,35833865069157154430019736559907689042505964823004358567751112359824136118859220902550349074037201570100,5443608600633387368348650436416512508655573444522702931055631033615053153512332485336234,4128277354911307883182449907448408671027939187530948174961072043132770952283287381522634108559540411771328610,546804854442031421340829589371862018474803283318320715997452378131543652363252018397371082576637089,8228934173849279643982091308319038409967449839450909161299834826775206195683902158789326678907243316337839217,181976163475960952567648104568912143605613858016],
  [2496315803022487022848130566240],
  [980493536181894300872,52380905132924528614135,14399057534768394343666,325250812019836662,2509502351240638073,990397737830648,933979863690373595888,411705971771927059576039,3483690200044977290,75466483431278187159,3195601041749235346,3014645549561855101,500462871869025484530,859939841594153603300,1770139534161936568,794908745611797155523,1266110912779714362034,397417413344497332452,86205843201986980067,398997189077578994,104579790809591023820,1679745932208988918,3610636238489979018,58285683042743670352630,1554103426090644717,2076521474522173129,158295551968294057205,1372556126217405124,1916154406281193708,397307782786828010,3743314483432146,1895958019967129321,554956144711791404277,785666546908728235222,3339787148338234100,1374350668384536776,2418794700980683500,2418759513655767772,1433233794945996878040,400198412379724022,1010827183206741161,1553821263919094002,2688750087911626,3934729089775,2572185055914,10062599358634,7308057618673,9572952680682,1247703338658471,353799442080980,2162520819946,10887220200048,31144351444,2979343088,13702868]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c16 : Ready 16 := advance c15 (by decide) e15 (by decide +kernel)

private def e16 : Entry := ⟨[2441344,2756672,1708064,1351696,132744,2392132,1130530,534545,942592,1151248,2705424,1475712,287238,2167176,38209,543272,140865,67862,6441,34182,2099788,1057827],
  [43051350889545565118838046806368496714070777293538597423,2959507849129610920979639854928813608894602329631601883983253613741,171272908470403191362597770967798338242675040708518818454087360490702707436590,169699717928228760265008038626508867547783534119167424753574034935160376170,57725588228634708129054431317912347085384293465057276548888508567890203612544701745478656743529,30047027120510818660050010808426634241437095335627899119214997732249744882548696990660069556,69447145441917163270000482303703906656732266877088137576700149150676128978516077224753842466320460961,1541592497906963315068673788395118635851528781200983693233967579860647856459888417748428135266,1442391367753354106461873149731624262828212922560723038776115184401708035348808591523096828907795195300194,77249438014258994269621326786117684957291629058854873728107190887358373235289868004772686597627470633956671920160,3737198993524177766045494196846020856569734648524317179983745652275587667611527089940311772460,294604895088988332724334086563446491565224013777682734694235871725952307037542906473661675014335556247243176,1459361379810231976462843730309120342399268890664],
  [133387662033967953770870638768],
  [933477049673386630836,906526238253262690034,17199404318140163450305270,1017423087892897816266,2130005087760495279,1426170023670032603,340907203701819863507689,1426559736367607523,1515882762665927924873,1391621793794256082,2436812054566038721,804636696594532060350,194356592340515396090104,768788994016651542154,1127690279386316097708,583203286796112083170,920638631453518584,943276174856589011190,194575422615601119465,1478754064999841338599,470173595023539398,199962840032472311,1100614214976731701983,2204313794548950721,1426174839653781229,1142312211999717573,795214740998115927780,2221378553508063938,1839242026319252361358,1735168812950280380,3564990256182449,1191421061972711671,1588722100815874293,1138328406491223237,3176102284020946,2148053976345852643,2258324279739607725,5290124526808704,242696498711627632335,2075961891571982516,1986554890395692789,5390494691048,3032538199699163,2575694317599990,5887496215431917,11026000580830,957870915193765621,1905480108696254,12118391311080,10627412205,32221268191,23426244]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c17 : Ready 17 := advance c16 (by decide) e16 (by decide +kernel)

private def e17 : Entry := ⟨[2629638,1314825,344081,688162,1054852,2106440,98976,147792,3997824,4063296,1656864,2524176,614418,430113,2135172,1075272,136516,76424,11014,5897,34578,19233],
  [326494724972486339696561808771701795024321895311976962745,33009484247744707776649572550380720662670064962017958,471224630908450919809024981925503263568202231375482557901481,9866608225802773034397431174624603565037160179355831293199142241,207677773916348276918306334298973387868007681960382428938240671845432,3061022585014495187895664348397614255596301113273882421932356737126812243016814966944963121,860306842037428815348320804464786549765187022208077187016825202679243550788724136277292918925967152777329,11948450506229226565615226206330881610686504587728177728972500664397715627971940357376102,8526744360304673819710412580180967651864897896145237284358444320262412212657886694835713372498216,100507308355038940360828033695018942165881408855783381180982752396546294361472216521102817110368,33648554110028168692773980089275573085235983046545638405331856807815084850157051832401470872700436240548,5873977037111514934913022787870016247383865206519117669821160668308001678162622773637412697435059297790855334,158427341543367863969044400416],
  [624550490290429393147303970916],
  [1136966883241359071977,1109242158307805526762,1091048357368598134515,1164997886836748107376,241478404107622860020458,317211854738066758284009,163928122566473926,2220743999983227527,397815172676850139885,2202518151249091282,7440634095093291,323594510225645596370,525292101513385794694893,2221203044902702756,556813883963878495407,163435544430322358,46249624178329217723,1072799632315389868140,777970466456176335,779907395736151777,1663143719046808198,83245700132727779539,90813278573635233,554973488127517484243,5571735044533861,6981171801538205,3034464055270565,511023617171452730604260,815371937810805918,1985605736717669511,2119543143360694,3350711896412326,1657250596059324,182090556246136014,92293018419315443,2725745089373564050,1302609187401156219,6266379905751,2542570323659477,503215626385,3034263305435360,9231769840835,318122465501843,8882398513875,12947872592599,4290543926900,22571194583,11840727]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c18 : Ready 18 := advance c17 (by decide) e17 (by decide +kernel)

private def e18 : Entry := ⟨[3245056,2646144,1087616,1443904,802976,2236496,70184,1302,1770112,2147648,14977,2688012,918596,1344546,1245714,664069,280897,53544,2175000,39186,24845,264739],
  [2980895009053537263951861033543304707050536883806043063787258431,60984808297780165796731866561086635040798809461364890901563985112960933979425773598050997,481581127161310067934149900959522893375413324783230645246340353881059430290803241,7115090554685454180294061351417070370887691714613653053610910870744820079085112378,11707147838217807914402015885007763868745814996631251398001055957297746051051449134129,30835483372796806909505973859511416594236947254397534561060589677113068556172195474017,260630727152643048495794285895046045820704235011167411466704798963940176979322543322173672809,8100412592156278085383331122276523819154413882672064747504402118030992797564183933110357280,1002615358849669470522377312310548927173165495952677357796598643306018999665378416438700130,2865202161321811994022590594671618793702730965089898209797669166641086012234061143028491873507297838114978,990397602921426660050123222861195607176489722651171363837294139634773467017162591809501458119989924,300558504194415262759227225056901259618562294027730611439853406831728436386226794266266880337470814772534610100,40677253631416847448024416530128038862865188912],
  [2516122847266614945693588658272],
  [112144603704447785151,269858810471313779292375,650284602794228472,157322569541086112486,593078136866744070263,547266253926522725478,694298855636539880653,1275929917614210733774,462147091494683875557,860788349972903451853,102359724405514951406,56798626108551400891621,652047396953475314,1174021623500535000749,265950013350703717481624,283926022047694822661859,425909563985271066304759,841113917328238161634,332907858271224823490,545370867197766368978,942679271771399623921,74761879337870653655,655921870051826364,506309519003474679,565749907162473745645,524321306153703668,2292412092977548534,327081920210511591,978773324629367532,902870524349723889,1986097703074432174,1238622839508949296198,47362430775634623556849,896436418558537577147,2780422145700282584,649901145995167986,509021817679488240,1229636525757326420,231109549409358670052,2924361343219117799,2336696980297920,8037875211330166,1765631266770166,1175911431748269236,109789700493236417,778610237337295,650281494452180726,5751715656705196,572986378048400899826,2615489339142867,939893352609402100,2502103484092,1869594615208691,214298213019365,7790282713300,7040154553514,7756949845470389,12814319654008,1862705695982,1026821052747992,14046449429741,2001336586389,9503153610482,4489056381677,48956863467711,10262032196739,14642906762,7627907]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c19 : Ready 19 := advance c18 (by decide) e18 (by decide +kernel)

private def e19 : Entry := ⟨[3424320,598560,274704,1609744,2293772,2490498,559233,1066080,3768324,1217538,2892416,1257536,2116108,52230,209025,271176,280850,543280,99365,132426,2953,5425],
  [188462433149607199640981509636154928295668125991532118419759,204091129821640899158741705908181783404622241394746295459024489,1204834069249033276284828753309772187801665617965608414832,27514245497343154163189049084120941665421927564249027358833923604951317744216837852269,1243517787833741505076874900385927109201195190758287332026879291161763462364877926091553,18099542526123062440333373201189623862398571103127432203311147666961156181672,5658976254463215339874948166760204532763816714202001838284303221088518638062240,2371268445770589400804940113126275575812092635371573792100340023144082669337346303517675621477,11201953164471362511973916513348021268864745227800642739290991519671402707242199851847772801276144,37504279650748774964085825650215739902913930661955298135565432796732690975241819481227964876652755206922983456,34931786236547947056876689688210186695424556305892828597080845340372804659016282419303777648903596326,19686580130846681578604918211706356135220889563642688424398181649998492868028436579951272484332473467321466646374442,42094178186172722201434226620694357280710454603810980],
  [674060318293457467782862145584],
  [842558802815440700010,157140484762458493168,111005819568726331640,831747766910901871258,1626515479493928146,33223181998388318170360,3178712159040734,621034686269630786719,711662374810402515656,1823404001645390536,147682585122794177,27815927871940421311,2764487893947291783,64708354424939080952,1414371310682424806565,1824888824868940431,702729244363980876991,3454958573010123,822705876341488944260,1840604237082835,1032461311159895272,4759398779542731,146479500909446384,166959917381164844278,6312053748064388,146803040225690872,2220426370539426530,3599275776884947,2365529066727069432,2365212196405841645,1245924956389327586,1246241272127103193,144545112335680760,2680967066619639,1768173902840552,9372161884336,7311803105956,9297706966219,2680968785786616,6886079947976,847532646819016,14390590522088,2016528491887300,6911080634605758,3071027386598635,10331584287944,213664050808056,13359095307493,288774437294840,180488530658524,4620179047664,1950192535754,13772888817840,30740855456,2441378]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c20 : Ready 20 := advance c19 (by decide) e19 (by decide +kernel)

private def e20 : Entry := ⟨[1134720,3219520,3801096,299140,42144,2361424,671778,793,3047552,609408,1446416,1192480,2624521,804882,2138689,1130776,426499,68932,75048,13124,35847,20774],
  [390427828803102063232023787334415360889793190169593005623,6451335656656299186276689106735361398401594874780305935339113,41522127739615443746508644643098463063214325683683748696447956866353365963115990119,124097063164812005046593703442812473458397177422812072422185340844518072,62676148197324797792074424248801706975956724073456050891262811710347315458794670351137060,7646721645153669862947133303965576686145015417350795983080522496106334452909951046385814582,123582934463445049555750359802735544402294938924226484234956748658993576182674610453875747,2126608518334581629653653453686089988125291783952433140317271611695272992394460053808837523802171,65250734282145963671947562219678385921747989532509944878616972128902557813890829055670190509736,12457643687635946632737132403126382805557004453959534650513677327587817635308812735545079654722456752,1174204064169196817544175551987731790271930623770854342177594923236050723202633229219250558400994489026386081,157593604460406079387597063405463846261667268717334512011221544838154276056734136719711691733395797444531681019443488,72573327965331440456566840],
  [13291793487695276676171959642687162784],
  [4916563118020560009967,19168872466958376180,370471570769526755547,114396927470400139,462183718626964351709,55703557891132075741,2432074314260695184690924,875504801439823126112349,3230994664106816139,303507386406561130014860,4982319367696605300978,1697482356656218847,1294304992839418250987,4935696419065464459157231,1164836004983740087978,1848627352296928899759,37399301715249192692,879271018670679462037,567877384995933827694755,2816522550303827639,4023000056543429,94854638523906755227887,644219596583202957367539,524638936419650803,1118627206796768999588,722797307559268083,1211763405071371807411,1028685893561567,4937729971123944,2224469498483409,268164916652534249715,408175247602948587251,58319061247053082298,1478772008608704301299,2527269634112028360,2185279940984609872,2437373972508797,258779168394767051491,796899522094125292,3631845149805290,1201785677837032,1245503432838929133,2263438639815313,2013301369274044,3176027255504553,1341291615060716,582842436773717042871,2726590407663979090,2115899555936448,11644875899537,1715531802100671195,1798689891355320,4865703355642437,3387826062063816,3929762507487,9915072281839,3926413355729,444404956895,11297509362804,275008748,24701593221,6571702]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c21 : Ready 21 := advance c20 (by decide) e20 (by decide +kernel)

private def e21 : Entry := ⟨[3227712,2760768,2379904,690304,1051296,98640,266275,9244,3540000,2524176,545664,2125848,1117252,362626,166917,1073704,667681,82698,533316,1377290,561425,2823],
  [224596675220747604452470709507993254294204700228159365340937979713911194175,7470730143495766267263064361122698967949906944941855716604470294525535879069472829,1902533487164246111906131192879585561466140006309642922125453449089284873910055483431,12126979134989943885273877169866647887975818396462663696939011309626490318962817895092,49984446574207069777486303535500838140332186733962113520946379009471432995116616255682659,4352031172176884391320253245582469407164422270597737282667004157214024005177879563737137,326946232772075153172902851828174883785774347070853506335576768669343253394682780777330167329,11666939585816647861334212120941534353348687780427958917881455147602989626291987318837,979336630926318123228507314492718216572637040333773903792585363534431187048872406063212,2248442610781255108490803254171906289727049854089843758738170557930243701015891214425774496260379785316,546201426295588436691254136993640063137481648649187689128732813384415576356624633591906239818855204338851780792,15808630090969017741868480433668187805688362203495169669897179541617883420777161670793477849249930709168,134589471804096019892264],
  [26262800225975286645129058340366854560],
  [1340693265544730689739,92921229616667547889,768066975102953096880,575026158698685849224,564758410386762692803,74080953086663564515,804168076286269604505,1332028411331670470717,113679071912991149380844,75716791156494570718443,99525279423638998620650220,346304030218161372057212,273147645147781859,1173823146395090378944,1209646295228723418,1035165790965140865208,1734918323477479135,222357119228691696303,119242372796946074602149,741979609015069402,595757282439238754,313262370333707886,1339024733906221804,4377187198447254,1372056396580367092,1932759916460708034,1373255270513353970,146096875299521763,3520316924141288044,83210485579651323636,214829247036246226016,822738167063220,83265939799846009058,832575937068976850,1281600531648861427,3465640132372917489,715057589445333,703684533937784027854,198624603249913066,1246381599323671239,797080471788947168,4795066321296578,560323321348804241,7158058532749910,6698668588336343,361715761306280961780,953786476604134,5816861178509463,3314235431251168,3389682426903185,2221730906065602,1448911933098695,1168744219985099,705488555977441,2844339914,25767626]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c22 : Ready 22 := advance c21 (by decide) e21 (by decide +kernel)

private def e22 : Entry := ⟨[3704832,2506880,569472,1118752,458944,533576,3162160,2326,1836672,2263304,233760,29313,2362380,1378340,624706,280069,2122776,1574418,45330,147749,139593,70211],
  [26752210856420696403717374442055444433654292225358769726010997965375,5847925226176839798204997735607323024706823970508919792455689097003388461161523,182184009486146568404541849090474560341378037758738225784926861370680837605475589409,143259643723189922740836960165755572594788545323635878391527049612124818258794657281100899,111412064630039164029969687818832175529353282917075054402756571163012961237462914987968801,28471273083424338744241159852771955722667347463715153270206181947872418615455644609324927648,30843190006610022252182426104463698489133582974868518416616273326699310632798419880037,9349050137622101574826861034334495615845582819602128863950265056351804632893098703076271954733114,242701559865977397434567644652365882969822005636993111897713149492280512570902572046310538469204703286,13549365636380817021688518388559683406038858846527868800790171216335153447078216039998677461067903198170464,490816289809159383860493892145252830559367849356434571904966295606032182291209419682193050168,68902135784090777584707530965688601467617296035094767687769029755278293691037261684861819019624327268,43382513301588933198100176268974422493431908],
  [332304498936142963711432382330054816],
  [85364691919721884860596,2382627910699498710,1626617764879413070529,3285072563642347225,138473481865971668954872,48122912103954720961,463716923983396421575858,920920716316894964,780724564288813162361024,426695481991845670622966,138729879929613022421,1460397674523990240980,10108616090296080577,168125596626393254,2690103380975853287,2005910148707323031,1257050051987498724599,132706995980203462857968,2564425492547790548,99541609708093923474133,185713123188880013541,704622834421609304768,2455284326404801748,1183877188061276170396,920920307989564640,6419048745949867,290420896223052527,366580581063340,869278940460781237,314263870126314321143,1120385876710448878,56135056415858207990,3392228546895543,7122049810620070,778533761838532334,779405023366,2293881925328611,14805183581354,1801160455673577,2540313315731648,7443986018950,1559544388695177,1763234969114823,2019767304110838,1553897963988185,5246439197858,7159227982047844,327410087970017,700084938487,18003346112,18956966]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c23 : Ready 23 := advance c22 (by decide) e22 (by decide +kernel)

private def e23 : Entry := ⟨[2433152,1705088,602120,3409924,2119744,1606720,131760,49219,3752448,15680,2179618,623128,1344020,1196549,271760,2234528,134405,368706,675849,264486,12586,34073],
  [814426080726145436151663662898853754180549945292816897006813306749469303,464130375146140752206779489051607991285628828505212931510444759231024913192,2174951578387313018122684703888754216681719305316526982738795916353439485270581,792434125519661200675597681219948595060457227164356185716723327708121194,482007295428162708838509093715571094603846894225988826906339189115881653816444201828,206906188004551060673134028776074349683099849724164673744991910634420195905641268,14617729896624113874523135380157501944717682180169810959281416032201733248260920235234070792866,31354430002437424829836612804289612800582967382566683060101770538729491818737195966620640938153,1014994665619964073762299669011693207443622317192387852390234726819104145472429324076680945219025061,51363523016412638687348783644081329513955121796684828386481020294350865043041628223176118301497396,2276094135485535436466775274005858376471690298338498747230837063601200031372974763386073526054331317676384,2139586217065091747002123389981968739082915041271263086389960455764287635201524898346114970830029705062502,1456506883297811412056375995293971744333173500068],
  [1718928176880174121319891077280],
  [232542904874471141475488,37404765895974505602,64817290607473317112,614575413102462704,1156172099854154094164,46424024780173076213,232556084911501029535,1469404630999943927930,1356721377981298386,3285391903568729702,217673673899953247071987,3736386078901838957,2851916447415338215,138095358726811584632512,1139985843322469098,454207249659806429,5219277279126738,307127762234762998,591923113022777885506236,2437090981550804210,297765210790436654833,760449887136765678,232985048097059071203,2617235726199777521,365013702720185060,5151034678274235,1202198003149042,757889401182325645018,3141908865963286262,364133268414384886,2924466973087639763,1845612419479574683,5041696754393801,1462876543684469438,1312018024172723,288830243808838359,307131420356477638,108795738608739572,2899097461030634,777409103882970834,4133247847091,248496209617129,8179024478629094,9857499734707,4133165558439046,4796918522255561,5109415742705,6592209581,15540909]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c24 : Ready 24 := advance c23 (by decide) e23 (by decide +kernel)

private def e24 : Entry := ⟨[680064,3215488,821312,3412000,2245696,622728,1057300,264227,3803648,315712,1875984,29060,657930,2165825,1116689,2229796,417826,102673,67212,5413,17738,41242],
  [18630594869860671643147457960908509577938069397660386820671,6359978922396789408847498614662506957220254502216541205554290756985326198,629144863912457763370658485302189804407818718111647161135199215652214247113063624716962404,810747398724048589870066759970207344496144970924729012978972399748056848407209,53499736822978066554484144597133347906350376435661130762317493953251889,1391054693255023489590861560089160168673169708371328520958695014707351857556444227933119597217838,4538011500649787115043925432704506355122025433259992869094145643628698861334438324600122852044588401969825,17446813259184925645285814383387066131066984656788535652832674355575985545051962842452340328421099816,14096422939685910762148368735017272933170109987360241859146650443556260448791394920831731606657940203682,4435327811303839486552413861512289636172308437231094892871557333654899750794120920104730755320533582586278567463783716,203765372630279280607841239682828571065266643247017496334022486700683493408507752888454502625,4922821822444892250947499620935679403955413042226725986266021827614338182473702142940115465734057213571663066144381344,191471332283175135942938484169819101134825480205248609],
  [2408283578831135582163470432],
  [1201565636556211201748,43102569829689667193079,1201873499809156505814,277477614237822584056,21822843060133699265050870,388646969737074806519,767579916812017535695,601327955331297127159,2691478947073676969,1035095811313719646928,2599187109669823125,166526760512643516661,537645507254422648445,435521633539238502101,169162499491310159547,3231312971898098868,175404134528066375981782,130665378790896909558,108846675773216563504882,3122627757872584355,2256385421041818843,1933677048075463382,980060766408593754868,240656292405280094965,837513443260846728871158,542094228166662389,94150579835312617134,277369174831625528567,435734836222168824,12398930499251,1061111845452509,1933359561549615836,1552667390294726358263,1657464565099739,12119089685211,436931172532330717,9984366701771,2933593683087053,7308191813851,5888873987909856,3036124761379044,27548274347,24056244933,28116132]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c25 : Ready 25 := advance c24 (by decide) e24 (by decide +kernel)

private def e25 : Entry := ⟨[1581062,2363401,344081,688162,1053828,2107464,98976,147792,3997824,4063296,2787344,1393696,614418,430113,2136196,1074248,137540,75400,11014,5897,35601,18210],
  [300298470905201300556922936127422201553589054008260042086,33009484243563504097174938912599518019754000880540326,471224034819489054930639383379549723320822700224488304351913,11512112827378662155446142454644783035714948985479243219591384417,13354945217624431749757323278720639255743047049553204795869271657528,1738635386544058157039423095408244599650644670208379228398760423278458088860209,6541305530625345507715723153182105566597921082657815094160962846961143952563014121393548608866417,16280386160683428546588138473915980485967939628241692509943242179321258222552269531232217126,17480984325900225463021507984829934413782840399646687492425471909955856369312368426814474367863003432,33342298347340239752573746240494547841394011718673715002423154892786473835954479984634051561574,53604745800985332255537139762289234017964723406087167471617221794996364997053640177820341807684413604,5873977037111514934913022787870016247383865206519117669821160668308001678162622773637405653084666149955840164,158427341543367863969044400416],
  [1267648288924842078592193153124],
  [2238548940588605108,2040282250262380248,2094324213267640555,2202128707246930149,101781802519051590745290441,307767121280708340713677,595956958725765318,406876307298741724913,842281746248258348666602,705129916182314016337641,1949931535275460771,1155304976392971386584,2383084970633362012,127654896549859033,2619526425111451885,199329797048971492,199324511006717628,488471184489139424,328600760068124334,4620308670103247,668622808952908984,722269818462515444,1829927913582645262460,596557437014199002,199713107842521307,1950878347663318218,2328796856339672235,282257100991177,1985676103970206431,11980699647678,391300266919630,1937044188366,1551706108312817,1065151575899564706,27790192223,15972767387,12769914572,18659508]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c26 : Ready 26 := advance c25 (by decide) e25 (by decide +kernel)

private def e26 : Entry := ⟨[1581062,2363401,344081,688162,1053828,2107464,98976,147792,3997824,4063296,2721808,1459232,614418,430113,2136196,1074248,136516,76424,11014,5897,35601,18210],
  [300298470905201300556922936127422201553589054008260042086,33009484243563504097174938912599518019754000880540326,471224034819489054930639383379549723320822700224488304351913,3672565625872276110640612876465106121941833713999134255308946385816929,797635929537408941177620520669821045440331388309936855831153778,747319965888618526300487095457208364113396458239321342124975365551664399753747834804898,3281793600890207162623070221453387201029139709163342985085948649461355207762529081026365523506698337,47771197440748209537253384700406880124863861465608458673503881595184687438217591857219686,71602111798887323496536096705863411358643863839828018632576402133006188577212659986731052762976369137764,7652785320783557799620990885713476896712184823738844424856660814143672740993146093242026086,53604745800985332255537139762289234017964723406087167471617221794996364999596025394733682559099250744,24059809944008765173403741339115586549284311885902305975587474097389574873754102880821278629693685246995462793264,158427341543367863969044400416],
  [1263327608115668970765128796200],
  [596558051989335795,102252370000891969268,686148018372084627165417,1359048739704217576682,2076032327130094238,3986714692489926,508333899583585857267,19277642658501483373290,1127670856375547766509,2022727934707818139,918005937092496003725556,194160738567366753009,614569645782953695,5359936382234311,796053993385974468,709750680153570738468595,308329200447219911,2743688216133558921,1065462393943183018,4974006054581,253119271522084595,8264592702126,6172828471416417,389305806696692,361383782406768372,2057804969775801069,200247688455088314,4520331210948179,7227053578170977,391232619371764,903825382670446811,6403952041678,7510849294018,15216802325683,3278765302548116,5040683413698,6613049088714,26050078321,21815942]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c27 : Ready 27 := advance c26 (by decide) e26 (by decide +kernel)

private def e27 : Entry := ⟨[3440768,2818112,2132040,1066020,197024,533016,1318918,544785,3719184,2445344,2437128,1777668,1214080,52320,140168,78085,36370,284690,656961,264610,6473,1799],
  [4445574494540454363687131333452758125334789126133320325601931559331175015,1693036203594834581145032445710482341074287425681102106526813536160,13272280597105142018845742081838112365537251309150117954412882245683,18435175977772048246698880520878615947765180177256972626763803375040287160370,14424591422163948896076884717422250796293459231194639054085414532516672577440,1837403779836533843303188107378156748194604961348691440693371467173806091106,406119052590897020941423729087505927907420865937560125058797762903118830232819074981301092,7644729661265655340385510874083781610827290838431986818506008603362574738478035461843852464,4244864691755330833107416207900800026598296841557292947089933114433407125255709551708812611849270,1803396453068427624133420739851957623812881928790455518585439818944438818547616977493711979626441755984176285798,717950230059364227455834457245134582509940420644326358636494213953397491200840164784351656,41785983880291001796041715468985456429757211027219918692899625667073376738092010276998739713111350380323577190152849448,6034882650156868402684791072],
  [234619139159779109974842969557213841444],
  [118299459700923135787763,37074588445281192139,37057627379966528756,1303600635158437055042,1617628332492388068511,231812523937184207091,816925967974965378,67271124043159394526,37399974139488485620,1266511874514564263,1746737035062249575085,92721240209330923252,805503923745883728580,796315383206867927148,92504888742975235828,628597421077765666548,619212382289630415091,494215458150737089,222211665521037106372,1105929097478220974,517559698580857254109,536114106424856480944,250258778813829050095,3069146140699321575,3141239055879613661,526890909548049665253,3321171005215923,3610389192925053619,2059353700499241099,1047096284465675485,2870353061221049054,307647993049700746765554,527519197155822709478,2262134603451571,4870110279185075,149901083719885,147086006105301,1265736101025327800,72377775288326380,1661630518459735278,2075822732592351937,2999830125299908,993051567330527448,955831836307699,2013367279097064,8608481371848,4684352941795,12877808839357,4820879131882,15424310566128,32355736264,9263816]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c28 : Ready 28 := advance c27 (by decide) e27 (by decide +kernel)

private def e28 : Entry := ⟨[2384000,3182600,1450016,592002,656576,2146372,1114672,4377,3768448,2496576,2430992,1091080,26242,595973,1708065,395554,140616,115220,558597,287000,18758,1827],
  [65740210531250184152145989430360472157754624969303607,639284007304996490032771266179232666374310802165003718768995110520,13019018004409406384737502842006231782335341205751563377032198202741947606605090,44478590381879195666780032106003392248270837012361283730946409279494428509743159,49139578999301801105411175623745191033252835270680050074525403922661687000459873,49792376949395567910422472906186823414916000033029224852195539033520067334970429115048,3169160036901605686555148781563694005415439429418464733898487957795100563623,21461361663157607842140062219193042890103580529064035522344254787844060752413782059302,17357750752702637292691712672110383832047757256417030562046512102342967644562413900112613558545446767736,1677075430057934573658212891475307838089945231803870649950397078173501399712467224168208705593464211560,272587060568305966990571689851715389032555053322722095413097837001576313640968309699847815382505556140,322776328147831978144861903067011593689085524841808611635174317511044924113550754622289770125886312274525726754060003488,1192405472408132681631784],
  [5244273108681121469498194038748744032],
  [66437663541964886079172,55503279012100038900,1479278597673124129463,166151740554619237266653,42593804292300127195380,961794203497607761651,380884353467661441742,629105946864369344674,323522066640464633587,417706699158454845679,177031519218872709364,139796673118752559335,631914153531240692,1681957925425705422475,72734286112959116165089501,686231117241265473774835,55502891364736951539,139759088375344697019,527017539418125317828,212879250930581471980,639229473885910546140,425214092048087706857,633607005494673601,2366446404790703727,1879950302235923144,369821077977857362122,1949686277353557124,167483536165797446887,164178205108975845,249771654757155696838,3014367235123988197,1842511721803912909,397770895398908125,77170898124255984,1968540281596915933,3105321780865223,628832451728886550746,55490786795833072,938630088090819803,3898865858325009028,1128675835207385,5677288862354653,2503067503243439,83245311847408197364,3106556032617140,5045688388578407,131708384109330284269,2509595164096242,9710116363980,13703633976503,9788767883439,14901872823,3705015]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c29 : Ready 29 := advance c28 (by decide) e28 (by decide +kernel)

private def e29 : Entry := ⟨[2760832,3179528,3674176,854018,1134624,297104,155780,865,1508480,1104000,538882,2229800,394772,1377345,2884176,721442,2138392,39233,28968,50189,8982,83975],
  [990057518855760242615742012512320542603373245442644534839,235319595597305296677502582506180049992830648686039911610264468515861883719206342252,16149764464609211769548673517233582242758757448248057056965507079702382083524699547009542395965,1629682250365237485704128853505398013447797630927976623228754805717312414089253037940991830564,808373266438304342640255435958931543130335525278171099025445158191584634870892,3750158682178618079128315242683836328191459276843008844942222777294996453801987251,14950827786495822129936672208922106618762818347901886993454185934065299935073819618129784998966,476188141184068032009528218867707091490653177966950342089280977616703596269378480584142878711990710967093474,1146311977481383876218525998131189818536962241926608002973924709727550726429904761603119559779244115708009,2154669599120542042310093243323390147262362813761766338778343886272326110679527347499821047640296552864032,2133184472303321979993979353042833180104955447522112012314144022701506535153052947793852282309304,2866575923528927807286246677326796784839142406016991654360263206968792005589226012260171580267817697677024,946434195724778599702050773280],
  [100535749975083890198734921221526633434196256],
  [489814105805012451059,2654675404661228216,1072836047589535663748,46225583151529158842,175300548495619098748635,2004503049225721525,703630772423363465424,1281777420162928335,960475177359576815,168043215485817415886,166707855024736558324,2924643232771777674,490174923329080507636,1182974813576681767604,3827125817661518525,1212359685069383369,282739622636222,305023077280910003952,127372530863956210,19259261879886922484,1123205310129696445,1312291423266027,1665372506634966,194666481761844033732,167609215085152661182,848546609903552743,2654391870112430823,2924819432999794867,326306207090165435,27851004494599246045,5288202114985089,85261393409270785100532,2828453275318954,1087916966012334777,1719427980428312633994,722240967159129792,650182893007615680,8469821854899,1272983614206145,9577131734178,13019528096962,4941581348582082,705975738001089,4270708590809,16249749035652,3283234339500261,1532365735147,8891285705935,4000786221218,6281398387896,13305714369,6325313693,4754109]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c30 : Ready 30 := advance c29 (by decide) e29 (by decide +kernel)

private def e30 : Entry := ⟨[1839360,3801120,2400320,2121920,1051808,86034,655884,360472,2328577,3217472,2834448,795408,172577,1120268,1344552,545156,10144,267586,149637,35907,25107,1806],
  [778741434352490977014548911086305775262577980825933923218495,3203246331141281518140396977349170340519227787176400908201585444497946670,1639772019884387033049858866122756272701965484622039857373735012549883153314,59694071765252401658616274982154928543800177062009162540797048391859203928639906779666595,4066227531626840724220386721697339126142825163668703236370477171368789009490193767424199741,6716707393191581251395340866570433825133410863904707320962443136280517993695289,53500622741115568663367583403241288776026996553814395062325333657441371110065569123440802,66247942095591629249664379132249748638789735686989994393020364812823749055080277165224464187344948,135435173448009465632244170711822142762753536984060413500329899541058330017358800210709232939579500,2309004320246548395298134767209856377043398933894803669804507196105162295498813591140777210111882410281580804332192,532521989322342532784919073314792551618650142065690898978597991495009546456981258779904324863286296325794017,1307183384272084860139562345755929309882594500186971571259342932739525119762085131539002736252926583446199598467868142741537,8122622167879152923000326304],
  [229106738119284687324263838938917446676254689320],
  [1969633688033763988,1608113576971663595,537790256584496060047,128117387067509478,2547328848826764930,648554111903086185840788,823428249919238766764,850283914677705314466,6066930552955035,50945232235724029865849578,868077654236025019,65430305652348151540,850284475566468714216,1386412434915186018510,868535660393104623,64726196062699513588,1029396687077884643,76350486993593011415,1096844465764593,3465570383288406749,7755918928052898,1932405668249163995,2887980296743490781,869275494304535278,536367120064340126398,615630392634469601,4800704797532381,1904039817759890689753,126595509685439732,5328470123272847,253806986770661,5539371129046237,5009199694370997,1320060430202191585,487803646428106479,10818627063439,1339704617792731,2609786179381463,8413588561086,1100150954106589,3308370347762,3946978049255,1876776787165,6616148156067,11713469040858,573922103005,8996295903,9933174473,1062621]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c31 : Ready 31 := advance c30 (by decide) e30 (by decide +kernel)

private def e31 : Entry := ⟨[2760768,1839232,278928,3178656,3211332,148040,33841,67598,1578500,2369824,2441536,1229440,2269442,1135105,535588,792648,664720,333857,165382,114947,10522,5657],
  [153014604679074725062877686870323674557596512242207739092015,5310062903854538511809999989039949990434726061752933173207845808683054,58899046638136359791848207321400669183251638246936571234582106163879703380138352,12806490140668053425483854931510116848968566095532127741062093087548401466649283627,326289152736110142560746916290693099212138315174134305873427875016089969480904674474,1328576241526417898208290240364717091085707583495368757219298318760607910888606968376,84092037618454622126999646975519165931671048867272742386141296221240,120506296522988047063448718189226279247844395787324711856422016776473799568088815016240,35288582313444739191683118528561597193278630862580526731522971487988522766885289927973468560468019398757,14132686205874675231390186109064142123740739859021686041092787976088551627065232011701672036,3508528637000921912964432179394648422299378784046598965260827688137713418341851182889129480956578,924085728816494102695954760701356532706896970154277312884502913239297776165260291316454626125473577680307810347616],
  [2267689659766528208074239562207794127309152],
  [85668539232918097446577,52206109804670169222870,757978806868136749744,1036214007765744553613,167827354068433068734,1227875510274566888,103370395425842505952,1101739261043476716,1099982020247088826590,203478041265755139418851,3087301477754559214,1414100602877180132559,536814872189087564474,748576346375605790910,326026117624451772,101745922237432439536,1045653552516799202445,175987635665937433764,1859290617537144043,102234180579903525104,630223015152257947878,102577300226452345072,2942445908052690656,369676370497943455923,1824427785091320034,510188543509098181,628672404414521485484,94274459673676267734,37195535224473836,1007333298771226055349,1982651127076548,109262073155373795,1515773689391913910404,885105581420002030,179382399371984,6946126458021017,776488180182248174,149090782337597603,4656869573436104,730144723817240027373,760310664437500053,12602374372579,5749239330913432,1801220302139097,5656070962414,3671527602857,5781943900191952,112787589979875,2981916126377,20816380628,12632788]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c32 : Ready 32 := advance c31 (by decide) e31 (by decide +kernel)

private def e32 : Entry := ⟨[2629638,1314825,344081,688162,1054852,2106440,98976,147792,3997824,4063296,1722400,2458640,614418,430113,2135172,1075272,137540,75400,11014,5897,34578,19233],
  [326494724972486339696561808771701795024321895311976962745,33009484247744707776649572550380720662670064962017958,471224630908450919809024981925503263568202231375482557901481,57383837904254314602903995351478430215484468956605376720483291385185,51037147812506007443499416797273796158006409743040806739698912370,29192680690258240232996873921355951491592009326327208183505985231842241675909521418914,13442800247319730476453704664511234765931145376893922823160259581011137507886327401698110995071388289137,1520621974457923308470339726066408128598669480781406172688666051419078412326174203447398,133230380629760528432975196565327619560389029627269332568100692504100154546069183350351462557857,12271922691706482420374169729430970256467417173216122315175234680258461190147522054340094052,2005610114933739226625798945980024437806171276852260265717911273091545661224559034997020618823970,5873977037111514934913022787870016247383865206519117669821160668308001678162622773637412697435059297790855334,158427341543367863969044400416],
  [633824179475065244830495639592],
  [28754688014176053434,10000746435228573924,586913594453701118200041,624711695046801934317802,4376496929052318,2075748098009794758,619846405774993603743,137346028102279200580330,1072059171013179016428,7722109071803947,307710805388319446708090567,128217571068570351,998850665378576692945,554742755695005615279,850285709006585304288,185117263881396131536,92776021228699609844,561833073522876119,779907395736150756,2202940641276368017,1087527115049757370,632164307726846682,5358906812238547,85289153491548469044979,3051202382330615947,776209048820877549,64727814267987673332,2383472617341617872,164247329483863280,632022528304677070,4059561517985952,2257229365207443693,1173864400167463615,5325168095851149,1318050862269290167,1661700125391122143,324154158291928557243,3278836972688043,1335999565361379550,2892916030223584,3384382172215942,146733706718583515,5249563178208,2328028677494978,307584742507538164,4408653337866383,633671064768,1107733589230,1606217977006,356081768665,15602099867,34679982]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c33 : Ready 33 := advance c32 (by decide) e32 (by decide +kernel)

private def e33 : Entry := ⟨[1839360,2818064,2384000,2138272,1083458,1327176,70704,655884,2312193,3217536,3833920,795408,156225,1120268,561444,345112,41794,267650,165925,19587,9777,1806],
  [336626042522663351413251833652821252651448365238711471,84258947911797359721010393351914410522956452336629820250678213244974,695542357489235560646022417665132256355599660695127470462895560247957431884067,1794996253031113507293098890177378166542157912588338026385430114051867585973347,186736924273208729829471421655031725852890741789890170866251266719434284635964379892797,90474652183923643666695899753142736032859043647644637747203882334315523803193,214535951733349777059647183765165481638600803672277215113200187715396051668159070181666,88910705836000967793166523542345190379435086135830420336992932652901891672532227348297102219954292,35083634071143117279870085466380839940202935228583209279516104201913618348189694135523914109172014278702,924986414213922293210829439912633705923165907000334239617024558071330995430166332354979310352905040219364248406818,8025009777380790148599082160034785171631257433816799892575040057978462345483521686476839689663490440980832,83690722960900398103087256847527640037263664736705350348707931257888688834995369799193542438468218717031138014354515483633697,6885588914525600874934978848],
  [14664258141940344105438759407933050468917215692840],
  [1950035305580536469,1681406955104565385,868750436563356542150,998994216241651324139,65252033594801374437,684840663519405871835,18954716834008772233972,1589795454853752586461,860896298038770067109,1410803948817817243,591850442523604197611,269103603889619416746,526226904334500079,351823989908458780367,686805140411005684,887955544386788453542,688362342848735895,500535250387463924950,129909452221041382,440797693085198312870583,1680169651384152287,1571736233666234042,331258778588716019803891,832612953573766786732,2996454471786869403,500535914700636783324,75412891092447236830,126736116593319667,3466591556591732866,2835207312296980133,2546588670006718079,2617590732065431769,2473754341613563002,5008100329612998,3882817689814741,2264267840126685,3989059328827613,546780705377331437,249555578042043168981,130931999813515489,525599367111734978,3458199933256398,4548150700121821,5081768423141095,688813128095444723,38249829069601514,5750271062326978,1210252064118107836,4563146977512,1907407632302295,3808596744778990,1539014905752545977,6805870564915877,1702144670757602,5029285141727,2091941189305,11437097409264,11505815325415,1693266456460010,9789073610451,1198587971243,152360525041,8676514558687,4144919576306,9021051933407,22147865815,29831288028,16597209]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c34 : Ready 34 := advance c33 (by decide) e33 (by decide +kernel)

private def e34 : Entry := ⟨[2949248,1101952,1214528,3163152,667656,328384,2629668,2339,1451136,3704864,626952,29316,2362386,100688,919562,271878,1188897,2179348,53537,18001,66318,135753],
  [25506774378983732858297993160915557968355886959373057366423536239,5143513466253804178515833728571187645596873354356116875218705564372074930773203047,219162327492909108725071469087644509751477232117672222390901487489999817765,247714255069667840927923978154756303830688876229422131760212406191521882022482245471788,963923595879609245328257374532925163765813554159083592488359977273065968267570548189291,12925740794943816573810884977849256178684775208466402986721361825493154617498932,1025240989172894286673728292069755851131867280341095851041632376678840342438593192030589373553712544,125355764835170983278101098901991044011814209695114282554056594820674545558811751264506483255061030783272,801254861306041610812018132872284335499157630550558677143214096182116770386249925005557700434097,8233947787684998104187847952677027939766789841697103430710417602462968834575789967216224898543241871482046880,3428043131140246242002762987038359400888455153608474309411563483847370952035717586631216547676139045492836,15907993578274114274330550413152828994818183906727296674663575678382481022017173288721283414481916653029436002,9411337045939765266524289072],
  [2623960376606475769357576900433061695703328],
  [559929963587683559,178042860463093011670,762247050180743302,18880006570008476400,3122660739179158726,923744831105181311,19139057291456347760372,190410650024342802998427,652989635470607304442543,5148969216840400,3495303728404179,758483832612942527,196705457772137057983,2707592769136580793,469855637387687609,560252600030973159,2653582900406814950,2636588914342976208,1663724167685865,765607879402,2086137961661161,760385302906324201,393295006337770,7403799113922705,3033783035830983,6592629858169502,5149729141330078,3596670843829438,4973997669098,1155466141231823049,5922614700489456,7334462111947420,4894386627306,9229216548586,11850901935261,14253890723,13701814928,21830864]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c35 : Ready 35 := advance c34 (by decide) e34 (by decide +kernel)

private def e35 : Entry := ⟨[71170,272641,148232,560132,2363552,1122384,2146464,1704016,3215366,3702789,3416073,3293194,57617,660514,792644,397896,917793,108676,115730,90760,4000,3920],
  [377509361497389773352664587868416301631624603634452368622094965327082397345267376,1935132464582264314107858345537042768789829705381256811317170664108904006697143078696,1056173805385858521320011143682580090062590190903606116881889824317673819578936478890,30584513134230936088582325082048056840823673774785417670365526208199972877415356710,4743581814917873031186228344150493155484467158113063034774033843456261476796534328,826939934875527268228514944111653309878393059374403167714606876453367433796469906909342369,695189913541155346776155732118350815211380914646250598403980745453677444470886,71265958246988965266754531564468486476644058114371657569271657582542202266668532324992101255777,35833863190920384144114557882653262921994781721744795248386691685171691805486890545032533997324275419322,1559673305113585261530927105920357135165136781420935658071134789687648553102047391532584159590,9173445053727470979716470166816808776768718299164294250966500703732758579913594885591950030701628774090857,31916226640481842374812281000480689663123306394577568986259257316904964397536193941133417857602730559521,77366820624245724708735013],
  [230562466821437109192563248],
  [39908717600508645,37229541294634740,18087384825845486,46587916201247689450,21893838054998755,18086430136455408,163329918565442765,563423324585873646,617501704486408430,1175842643142545630,941690646891368670,581155561462085352,1193574742040295144,850538862218394534034,241340739664108140167902,314786323968953736332,4691576536990346,1798477861690053,199956854739393205,2080220973457622,3808933239660221,36844447026160364,36495351948363496,19214532387120364,36135799444823790,3878476003748542,615352498431750834,4442389266903747,179033056290493,940628368600353981,581149988204392654,1941486957513902,1046915398308795110,1354958296838651086,888286363333303,4126086767582799,3173548930448574,1173266757046587610,2573563479285439,1340175964527833,3561472382547125,3351948587774158,71416737544414,2468558631935669,2690146449101,1060024111139502,2860818420266648,1560442423228591,1012688653198138584,6451548492944020,5257550803776627,198588101292296432,1872223088266482,177716113292522,1734917528729,3210397470806258,2086693365388941,424216235449566,511648577772,1375312688985324,529837644900505,1615182047,637158]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c36 : Ready 36 := advance c35 (by decide) e35 (by decide +kernel)

private def e36 : Entry := ⟨[245792,2113952,1081952,136272,75912,786439,2621580,1310802,761858,479236,1394696,2786320,3703304,3424528,534019,268549,2098961,1051401,42656,22880,144516,79938],
  [13389618477453392343298360589669575771734339602838130540349769834306739,1838370240920405797304468852235944081439145187618986502559105896488437602637863,11360880168647472390487327214800706778848509221947090013721360055165468191080,3694495777421096670578875599561186787170033482777631387541707206944471295121760,1561707326780887253942185182209145084162661243112749040008757408914700553739512577427094047072,8090439350791034869492767029517791760909095970918411585931339757890319341240125254642919460,3122237041668839613963934729281703539514635763052305729677035101651208666599097211946600373298,199562012170372574076741734872483671903745831808810681922588790595868481894879590161724868663,70921162116990281569081727232115729578553644761718839437690081425277932425719836788980187867360,1872323467906982976497317792216615118938904396627616218563651935693509044535413705672746,266566647243983214717201384576012761497519779746303099552655683315444769181180100834313681377632,986055739443992348557684704700830379136730250659951500460533527936762288722297624864,9349401985293880360],
  [1890923052875429900034530144],
  [167410701286176554692,57361670393960504293527,42687661955826857296557,52104616575572890109146,397597763961690374893,369674988875014325490,940456508725452445,1121407186388967106,129813730194605037294,137226901987701709171395,2545038428536600261,323508142233686688976,2060658887902654605,120625858017055846632,2527062307179622555,688748887880851646,542901060210351832,1590556430186908875,277405242677117948143,287551472901135063677,20595996591378965093,351463034670515568876,47744326677022941318,670729197952221425,1624786632609168114,83647375849005071051,704750072399984844,157320803579147142893,632870046682640110,4936008090818722,975461041929780375,7237434928831,1444821455589374182,722022648978381540,46442177863580991708,1516243533927588515,723114590053396197,4481566849930421,38012342843547808,1447522380889295,3070749961133258,1939009972789989,1026287540144802,5747378148699877,13089052072043,2698316114158,10872951430,1315462]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c37 : Ready 37 := advance c36 (by decide) e36 (by decide +kernel)

private def e37 : Entry := ⟨[2902016,1277984,1605920,2240528,329224,16582,3417120,2628128,2299908,1204368,575568,1058177,1327496,100936,71201,2368518,549138,787210,168017,197765,6726,33225],
  [10272575642606370385135394747257820452695675302238166467426612795179439,133906695616480667929534624381859019158592153551487047524042981715294511209251,5172674521469144011251367417312851999722740165506795688484541876961788620333763393294572589,906371959775675343841681381687615881492766968532478230491527920668822831554842087581194533,3338360895096750637064229572441131225945677415585068424579382716452698325286128667575609508,114620312081873224011338361241379133113901206647325483845993580380949407376493567941676,16197441021371083658631854952745263349491036272029463327644520265179023178831958457000029344,63068570778063572943405723881508622548715638735571289258491365758649266310656791589962517105,283037400467087959917553763439190435622899214387255916852630728014176258745862217341894650949366776686577953,13938284580032137895809071955326060946153181192113232160463261294321511525072171056654390,999667498784643733942376210277420392100975115902176659860872494376595328311464932374323292196,30339436198269004343868991137502605374758665163806890906939249983248145421099478112],
  [],
  [139181472102909026536,1606884391400802935,2042855526781723763,1391939557639146701,308079268082522803,758439219845492964,578082817171558121,406713120748360256222,37110542754678935773,855030021812406,3987684686353097,417054202785490609,6098950602951873,3881986336804545,423947264413890,184023771613014750,6804426499096204,1823056896889536744,849324709843668,9509333683884,600894796028130,5429823832092374,1804115914067127,1747802175123,1194282790563,2899654804138,6196971212951,8125008916137,9267386028,6338187]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c38 : Ready 38 := advance c37 (by decide) e37 (by decide +kernel)

private def e38 : Entry := ⟨[2902016,1277984,1605920,2240528,329224,16582,3417120,2628128,2296324,1073552,575568,1058177,1392776,100936,136737,2368518,536850,803082,168017,197765,6726,33225],
  [319471461321421382469729796872438223563866472869471205557716400058804502959,28047458318565030297772925100069831022579546634516227988355652488032471603,8854257013533661387855011690735665649341764182782138544658439439337000664159591280020653,23722789904596424892076626803387686603913287516387459359759602113135179121443368100,104299580349220784367581483476132602977061119167036132279071120522895990207316801878419482221665,47757555225270200117803649523365558644720227231873641841177245177039406186755077530328168,493710298081322079070260639561352230010456926804043479782627990765746056920933067917781104,15397600280464315974358552659469378438313879058230495252266597604754086134872137917663849,4585894844865663683370130058518216724259707740515604442021444579777480600952543793143451323614845130901793,935802923461188884417805975787617430725212692961126106271586597254446009001597990,4094638075021900734227972957296312711575808202875416581034878729271987781593261846676028859755616,115735764306140916228748287725458547114405619852658562180986200229393232702560],
  [61540384],
  [4939861352052906,9494329238629239016,1987614412932689539,3321524049588845229,941264307509873354,272050402213273268,545983957419723430115,794467948547642595,5995392517599356,614323201727302888,1265524785007381215,617004855021344957,9839212915383701216,1065952702309925091,832614624649057963,599096009237545700,3039217649780877,1464068204779860152,494375324698798,1805007246786624649,2003899478545309388,2022553318513486987,2080709670955211,3877932032901259,959548857562815,12670567240365,111756789446887645,8199096290479,9507192212685,648144504032,9643681929829,11301146365025,6998770330,19448458]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c39 : Ready 39 := advance c38 (by decide) e38 (by decide +kernel)

private def e39 : Entry := ⟨[3235840,954368,2360608,2211856,1191944,1575428,3935232,2818816,1071236,315552,233540,205152,2098962,821265,656137,1058314,265353,19602,74310,24802,33137,4301],
  [3062588365268416255663707307455363415693471163384239,13159409292699266229436601058997153607139405409571390753630018988947755,58159747474825252388468167322830295510869981887382467763272485929261223906453814,235344277509224141107590633844863606849257366583031325876557022112031245156879090,16052788805400822895087856502382306203761167046832681733073352573427887201951303853,4006771994876600293486017514033475756409725465684068098183472355282897003165109309815725649699409107561,6107191735940019606517343261607798129162238204494849465651704796668300826826803827952732257,7673799915663403481622829167242271351899774690246067240022504737212181732427558546458633983985322545,314580728370150184955789156786968754680274970447785758906719263509451168328611323351820060160592896627127238219440294182,2387298487202747864202010501769121712213754389734033383655465892967148816597539384992661221132638757173314865188,303886515420105815100866306462578175857605715601616367848818463300176854122313838228672879304608037073908485365830421088,75384279128562931544850344119831270590367257586890403042499702194473363586812448],
  [268630624794850233396],
  [1220301771603138082524,62610813988754207394024,1174148428357503185,1174146779074614993,904282637127758049,194759693274943393500,922826737410943701,591868564465823578331,2095314876068569181,2400679696353745046,407236419979651407574,508928093876012789480,4658934513199264,277351761940072724200,796728761984008934,882648541678823,528856065175767269548,473064134266706507978,2331268396673184,758371049689672423,1248187817026732996238,451418181761088232,407132457581570252470,2166381668530481855,651939224989045972,1718923400796946325223,2297450509428445,3177092340672403572,3917246153455832,704219704756348086,3639345926680161,1763697609758437,495482996860644,650987587341196520,1986594408913517283,28122732351447742696,1489730379556068,6030988251780324,7102837657313,2012686795749556,6686205128929,15492893140084,3208257234091237,5643767497,6622921]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c40 : Ready 40 := advance c39 (by decide) e39 (by decide +kernel)

private def e40 : Entry := ⟨[3313664,876544,2326544,2376224,1585156,1575944,3411456,2671872,469120,630856,143584,53600,330769,2098962,1181834,264837,1053446,541957,37194,131762,82033,8397],
  [71585307044955862738315254493862154678007193715119,3245249069283811196679683641405381484169663651937839560497405376559,976236815347292880499788508039212780908775648016514102508687810183974764958563376635441,45768258919067123788435350962772782404375893664095440855861116056924930712437197041,5606587430506604967141820360365268618641410885223218208922503767659812600023480,69095915383450229583683765052975186936782450192624062977471235733298536093716648114054982363619361753865253,10971284351290501288581544810607271370995661055792737238148391902852512822986063477160386805430784723427412652,11514049483454737442025001721716061143771484780831928648012146059322677662454104239510951265740837,208015205668899424032047701201801326877957194643709557563112925909739686108788953693903107214577020271359739447850,578844040732047996175442134144368991536379926387777586316669139320105250685613296603214634144235308099979816,149851455745228004709798011962867472273729783921581606605355075350000164170020715786896105450850561663791457806575343905842,13246846989586762697601813878478329629033476346989463463116010892430801926218718754],
  [70368476665912],
  [103732936712912693975,48321033926115416809,777902507176847558,1715004450840330967,2148655208928675402,1101139621181475501,887147506324319451,749584027617529772758,4127735370549437,1913969122893971658,1101488702872974567,48537208013880355045,870896663649883365,1679469886449198824,2112444227051945192,1987930523328643747,489976454062980022455,639336926887796605161,1209579155184445659,564521297470679248104,2827281419526846,1840673875390670,185570126957374696680,1094092738902237,3212981364431033573,888878010252221625,1916753911117854901,903338924081215708,1552481640536442599,6735776434161322,1094926109885157,1099530332653797,3590885568727,1739045281512052,3280834673077448,5457709152952,6414547114728,2327284947447013,2634201530071,3467121281766,11919215061174,3599732356792,21753009372,24704285893,9800425]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c41 : Ready 41 := advance c40 (by decide) e40 (by decide +kernel)

private def e41 : Entry := ⟨[2457632,166432,328848,1704208,2117644,1581059,627072,3293252,2369608,3481602,2664452,87298,1443920,149280,567440,1066051,133701,77962,529157,279656,37544,1937],
  [28220806003852564674665305272428003351882643690348364598770319372557228851,108729046846060600874860814064202309079562849964411190848696566536805608,224971735100626119880878253287763936185890845737694891529288337073010762993504,871359129302306101613627801795000734146066054016250647943668968613,473379622610449291252492584316956948055929889694998831651581421003959457278241064,8740631133618490595557986114650227295857849837219957482151715715231262128467636558674361322699894065,12343408499849551830400958726603276311513909034106863116867256175014779355053066544,8598383363199246027910337794382781269128355761034661971618407970671421011988567013552222021948746574207538,61237169922931014631297797900397757567310255989611286141019081598918272741521125568021662247,17492703885569317077814866000128540678215928214565216618087469783353556814184653424993520138670677158144108,78785355569494629101697164301483297525062730301829352125443686140351165953571950898882963672502221194937938131748906,768997114575274813651589321551110550168239257661304217995426],
  [8329899305],
  [1733407667504093379,2057737138964831363,1054497283321767684255,489002122008896146,1103567060330410685,314317378602306715340,360975127257663228584,813715986700577320099,482162110643200894609,794432901327444143,2057772323336920236,922403079966466642,2542855947602104,38180012895869140,2059565143873587286,451735200962002602,70584993685725,1353900301040274586,922402935664062159,651557629891265728,1102685946993264842,704113514088585433,74502392105189,5609325939922040,1696012801490145,2969467106636928,5095342302942,3455932288006798,74775525690084,11981368125571,4545717536464,11275131060,841908]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c42 : Ready 42 := advance c41 (by decide) e41 (by decide +kernel)

private def e42 : Entry := ⟨[3457024,2394144,721440,2691088,1188872,1065222,3683328,2327808,795296,2104580,279248,1720834,180808,115024,15393,536707,1319052,268436,197891,35148,67697,715],
  [44023235811237025124476040973297636620261754084467442095,1672361806765083486981036417760234830432757200212664712932194258020721,69064492134339690398393166551196306247839066130022860995877457953327584185014,123350241046801035828808140842456684737818447715507659341859200546583214250731502242994,1845033629212751608187364328880941036645813732870814397219299856601011227069603,130610627156540361740862300997195143624279925190881642102759394537302368,7196979195970128588835088911149002830572770902320972102874611973129149731736929,1585735432954412041749875534790178296560190317552583360051687151281784776626933166620223340244515174357089,2309869167371922267306001502715138949468121167121722337315468222833324568200071124527376003735189883946,7215229310831855102632279487978604964713098478992463845987089751654436184698797969388902106205218,757142334075931737005964007124420015972993621921181478500116861347459934644807871191484914224293737450575968,446734445848858377747996922595193418345246435004970895908],
  [1686619185825536321411299373682201792281387083380840],
  [669465856682581176,168259176611245248677,1500099613822078636,23695113613630381862625,723361236619938480,111684883304547768798635748,180181587067396418249409,657675550554036723919,1085169696917506777,268272860586249646296,730526375916158169306,1895813496054565573,2924892206388509907,1524871913230076262522,2726063806008840922,1591578983249256031,1717291782797832332,1191883069870361274,878803383661068332713,2933111845101225,92364416759471840,2787017329572052,2299792048050915,1317663284826317025,1662614030686425289,1084568057900780742,669883663316504287,14529204629613,2185926693694158,199709808605342423,7051473281373294,3708405646161077,4693294643969751,8408508746448,1304941807085223,4834099653851322,4337669622803109,324930008351460,12947736556769,29260809430,1344726]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c43 : Ready 43 := advance c42 (by decide) e42 (by decide +kernel)

private def e43 : Entry := ⟨[2642432,3022848,1167360,1581440,2262048,1378320,1064064,2555976,2104840,1278209,803152,573792,393541,114762,142341,272916,533156,21138,38050,68619,2097772,1048979],
  [6381396161063771173719046376521530242967107466639518054731546815,7005383637403629056468453822472225188370490419675169172607777144928492650,426366736397010393156681464745003046210762824846994235338218218371104507715580415082,65750542131315645104598796924649098391075648392300742568231051720649110393849693545831932262442,3823392790328986986140175210602508010995357006143853402238830283165055137092974490487682853567338601,66554125258061034767374462057338101883747559355155233002348522470365934403442369194476111530661,229199819861075387659842629361674284146411399849129177868442353011711521412260711464608394710804204256,1079627743788286414631506034769069941195039981864598038848379281046852270362088752844190896814223375157554,40024247916152724514569159769267550225025321622585711970335938909944220253835387425479926829155926883519050540386329954849,1119339810669332717930035933041417144007118241131257586435920856556973942878544829541288661418516533305543916,314292862836512347671757383061804891417342470953793788702438680250594274509611957669419680173475740188720602161494060,3694497966246404298237068011886740787026329634683542683922536680211911855492192],
  [30804512],
  [2435710064595645,38168010649603270590687,46625178520403674841,617392917409491070,760694806871119566,52093912144820357652713,878315690673411754729,869273591615422273181,203455886319659860697,672949043637859496,1823896435500088033,1408932571031323876,1825130298524400359,283980170792274250004713,832787859597789912,305780318297056688820,2093971410302867141,1067433054060453095,902805377064173287,332800083516174208233,859473336337990499489,1265944794033391325,1245533741767530163,1969916534205009092,830922118439724238,473491587594020058,760448520971968720,1767079215458537,631985142763442393,2780104869494457015,1753073600524018406,5888188401944289,596243596513967322,4515998273957039,2085311077008105,1409465704790158474,1877203099434937063,11506367136441,2148159122768991902,632589262143719654,4699123967713,2757123267422894,2574736833480417,6346822566341253,5538888752885930,4023418947974879,3569320637016203,8895832321199,1978181023231207,3671644232311503,7308463933153,18671795937,15531744]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c44 : Ready 44 := advance c43 (by decide) e43 (by decide +kernel)

private def e44 : Entry := ⟨[2770944,1212704,1409056,2174992,787976,16582,3679264,2365984,2443266,1138832,182352,1058177,1720456,297544,5921,2630662,656140,332803,139668,102481,6726,33225],
  [1035745478330801104449102082819793247546830905317437687160014143919,169917599015981528088154410189630907769851817317209129312855228075485719718,4041757605770909007744091532445477216044546378952369241286498897184280010011069810978736753,6873165387265839370649564915705044147975903502345077211577329676402340712658407277881520,47758448777012480180794908667924731299268547306874354546916205859263954863366867430869424,219149560136257154069203090399501424880982023726299050511320479090450329170594201889876136,456517678791338379639576011242396591975354470220775434652719538724723330450503509312979281966,1430791909417236473941815779505711673262650574082862304716244473249994925784581194029665,39343004356936640456560972298704985113686958872752667703747990076742368859962936232352376708853528158245620528,16523496144184674910980917669412139425441027440278147721661894165099770374112354389486769171494,1085163616232524211682422277616656701363922786556384643456605356079422708870870737943769459678926944,5591776877296031049926339539877962550899920941439748144],
  [347396018480978842736288836336415226365374109593249904],
  [1229989534640961712,379608255523770083,3393371021247815776,333270360377850416839,343895308010341575,653843308949326049,380384857592532684,2094328819361545299,2058334653865284259,381236374154297515,344356059996250801,1176400362113150662,506594987191597188,554810337654889620700,577732079294177483,5888738796257407,579387668937665756,1498583726036446945,111005467932733324000,434997600323032639126,111023484874287297739,1733019815053690510,1230690817164496039,1984373963688075,1805359021769159849,234928484364402352,1137802623004547809,748244411691689,1308433904383676,1308372809081021,6558565342416,1166817666079443,9781535678675,8745396027066,1192969525461327072,5241613418717,2218087455451,6824580671696,12947993960091,837527352999,10328197107940,3387274668772,8212507803,31012580]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c45 : Ready 45 := advance c44 (by decide) e44 (by decide +kernel)

private def e45 : Entry := ⟨[3342352,2916384,2472,5204,786953,1073158,2770952,2772996,3448836,2141200,1507848,332356,1091720,201504,360672,152322,551937,42177,19730,1114322,529697,963],
  [2883462235260397029321048504115120173904198317500203,1592365982098987086581874042959429205078927346272486465507092617906,21249481219219170492286350559245159848437560811387665988372502567,107328188053830173222143548892772843151359371822190585227159053729856665732910952,3570004949995567915519208872412221123507223229709299842483725996252339371597515314,4155792918896292888343745185537387504778215117774513823256847261992759848385457956123330612328,638193644715903744601374778269249937521226864667020722277618790170773403043429557401430973524199512101,32995068802134254738379969057962740337234681240774016980518409292771765458530216348082,71117063632628469334476347527507707039895945807216888760348002229309809896526275024965837465642,37558359026097226696999999006478988752666974854800502987038559001396827172201982076514987717162437536723146804,567864836147710167237685469551463697464097742597695971099947717646209658051215499104525318708958283812,4665728943434631204],
  [16677576501922230847960196320775514736],
  [702819385069937649334,28988415113242447055,1299718152180518567,55175577217113812,2112447327066683489,408048794969126775395,139271191564394763994,704431008838950617,958182891571987659,233291821258704214658,730920756853974839493,1820614715291386797233,1330783373494262219377,314551603721282595535,616297594878791881,3419852020685525,1806694374356346515,1836273558942845,1208803672244845,1949715824045800137,19405032932183195353,180533498532950229,111407737956032,850068683868904140,305093334412440477408,54925157144558304,1201574572256477,55916096154860255,2680701693527750,18370442466255569,5429134906677441,603442543693021,1714896770389303001,1626262936338144,5858640890053,671533597815488,2614800811875531,13435443904,20275904]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c46 : Ready 46 := advance c45 (by decide) e45 (by decide +kernel)

private def e46 : Entry := ⟨[2627840,1578496,706560,3481600,2441248,1220624,1447040,2720320,246785,411778,2107714,1115653,106563,545832,1057556,266660,6552,2098020,557656,270471,18538,132249],
  [383780136141998822437902842645362534061061991689158847,1079014751922467959305394144286445814125574525942431669813216463047484,15817986958076454847643502232721250900410084400704307627497295147478994170398406779745933673,279937120050684769794600073361348713709406838175837418893861676310812366206045140481340681037512870051,102510886947185473667060290093371963907027990681625640570239801208134546814701483230032703088166955,2243564020725205201281253448077617483446624362301601768777205780862276798516038639399400676131279694176,1955046028179054745706895326520760298279586041040446089801982836899855825366592260235619094072,8748676028430108010914614838825822301624502365653072656470047959649224975214189194691094011744561192,17551073239953570849670378057845252103634342513148626465126041065260841037837032383645717303053094075631388488534321,56346743565886438636477037557903683558311756132449255322292260847350130754833961369515879766337843897872292896,1123881258828389194405488647902823607048137230788047736498249220841170002594119123637679363656831561745407713618070688,356439589189286284543821534263352059519254885639234112444024837689113934247357975776],
  [1082873486432],
  [102506511959680671966,251377717505860616414,1201783287144368365782,1553824639647793307,157738659576465121502,1146171114566830338278,524253626206087902,526331841536112329,390739144243501685937,767544025726280123108,2293261019746537,1404751444992137457371,2005732987613021370,6381320564956811,669850543609683166,1336098234868793060,1552977602823925951,1679327364808757442,555101669826893016767,1606499150578402498,758756699398825180,214485742149005008606,785683928199655176414,654476212519399615,6734196268903576,6734814754177189,2159403127572152,361316030758631655,1248458100154677479,2348959012985550510,1449865848389337,1484022743357109,1914536814747918049,1065041478041797352,3209434318004457,4583546038606569,5007550562275547,689134403762349282,1552869705994822866,4586776260598965,2997006468737727,4696191629520,6805938875482300,3038530455817941,6310809678734044,2912301444814,2258282040881884,15286739691702,6474150250217,6274447404764,24574791896,17404110]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c47 : Ready 47 := advance c46 (by decide) e46 (by decide +kernel)

private def e47 : Entry := ⟨[2981888,3543040,2624520,1204228,606752,1089808,1600512,1316608,2246816,2263184,229572,328516,630914,2363496,295256,22049,1055761,526090,26755,135253,65770,8967],
  [852163919383322697233380522118707327830119902970775617975,3223295204635105060679952829762265819538960170949180456221012339171475344617,1939072871635294873195745347801454962720136808052753731566162827778907563969637,790751587651029870470786259410450146629240607155208831791234163630304771053573508774,1923092727090379029274334259156510608680771847161244998250836540392578690526561958723948063073,218266196158541130300256673910384540126709403827304690410699292040827970525394454045678696,9170608433900486160110533858307594897048198981348915179688137574119099452309461233605745762,266480481010427565399386487776535040726027585655412673990271483836518181313824876090635766078568,35152267805066535425001574404627231339735771040528354069998011377047214837041995303484915683360191702410308335649,69878329823563802406705177041802659750620605128588430017035279250525457792208240811798590405836285650449701920,19696197962012354756633262795290621163004729686414937033898933834296798132710693641516516386773860586925393203845224,23832998193705734308829126684786931652808801649739637618736],
  [10978879580710943847547190467559139119106592],
  [47510384004876652890341,702999177902161987783,463445149629929051312,1048085434089957557,23668292677366256860879,2436777213384248494,436206322999989483745,10270887304364912356,362221927539905971402,851335526631432386,1367893033526024057059,250822781571964491851938,943888772637769674943,3447518876269336181,560110832698368228,850802877940717774,3279729139481317,1660674762741428405,2274822860806339220,1101066498287697602,21680944862800608,499075306889812698843,1048501656971203808,563982419298190019,1049738686973173982,1429519695898810052,2960919834932079243,3666551482460389,4269434407270504,6169665245329115,3281311969140953,1659519172180187,5469070305580756,1101528137824472,1661032724531066592,3385217562799315,848657254957542107,2050273645744350,10336534315153,1643084565971562682,3528218999369956,14666804047010,3281724694421693,2909864798425,3243587785010358,780608195375331,1662834215839446,3873533646560,11293108319968,1263687527140,29261931232,30746390635,11066084]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c48 : Ready 48 := advance c47 (by decide) e47 (by decide +kernel)

private def e48 : Entry := ⟨[2916384,1245456,721952,295568,2107402,1069061,104832,3285064,2900034,2707464,3444740,1458256,140896,610448,43808,148553,270918,39046,68873,1057541,527522,1937],
  [3289196190782803431255451087047691475187613057254647055499734796085,801051695582990026949066837715607387118482119239836780715287514753071,78787351302712466330095032018895279601263236095977284992873173134837341891938,814827686102341705544546817039409911948367140085423191350332272277738366912817,1800279565686467894165960249845876487612649960251879527878178835901491898358321,4286573258157492740878857800606882355309712567953647288292130967464523676858425235226969975699562,63096190693059719761596766562527303022324746777621490662573709662944341739681087166504,3992256431370922954820799748202654033884768220259045711035238021237135737136556827428909,10319632597377881811699831918994591286035736480759629646418109072418540639673431329637551237053276795635753,146501217129750509391960530633519610831614694959858282897536863450753654582734776698755082919295092506667046,87877262911663285413543784321726360363175180544046587814534023583190706699520072995925291431754819937901500111596429199400,49736805832804802024649110304939008747861945550888],
  [206137628547513915683],
  [1988670631008292940,905268693947423953,3123577393500689028,1120489099673024683,794852902922793854166,536743868953541801170,36209884403439332,1985641885567331440,1841205777542763179,1174044046413045341,902589880581552266,957728120959205588,2644211123647179,1626067256520329,957160553526940384,333146828876379344605,19777896255386326,333684022627388179157,1679221739872359078,904530305849273565,199927109270170849,2147944441497337016,635441607736848603,74849768008927,201195051541408980,1409001630897623756,254074409842453716,1413298339005658,2472622482838695,3279376681092279,1413297267360969,7544397147724001,2785700369709743,918450314445484,4447621574060708,2261508609328852,710794153340066,5933513627268,14371543684,269290209,6082353354,57056]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c49 : Ready 49 := advance c48 (by decide) e48 (by decide +kernel)

private def e49 : Entry := ⟨[3809280,791584,3213344,1196560,2457608,49414,2904320,508416,198240,2630024,3164418,697348,237634,285185,9448,1054896,528788,6537,1056978,68163,295949,1621],
  [45250840287259068788354701993203235507202749133521327,12742013433081756037660575894106573665174966781570206517,123391356448544004115835358975263662737054351415795464442482209879515061287044989913655,14631694647338709206704304709442612662361418625349336437372878416484048934969944235,68978981909305392174593035542828992376205261335349870170992733957054311570044311964838,146137454535763509981735975442685008630212319634924478655254436971593700919802977414001744628261,56506511866819709741846616159395636023201529368496635450813360492462873632,43038517805574271288475461477962003895585462274045429021285624596756531944556738005548,32527629261492803632044778885172812567612952643895366071967371456688522407336903678975738587698,4618008566817571988350582089990901055791065088688797516357813203985731650775268971305219266951108507782676320783152,37501803269557333115355453145113096486687131766569654623877514989521787426307507120891151729885840264506737330728,281195806069862075168],
  [9309208816982399701393477252854027315371666890707882462039636053170489993708549296031796],
  [55521435044385758943,709120225771565263,786171304248100073123,84148291828980738765,65487520877202474717,260516346050819869467834,1914465825682705062,1128211637489385630389,1109007336775833431240,1445312185276652744,471530441770507005651,181202217137421519,14592605324656127065295,462632317786403735244,1110270495661432029303,544105176830383316,305871023131156614849,669462695331841752,73968142701359627999,3411843159794423896,1591154843839194825,128262035899021790381785,47390606238483207521999,2203295230823290075,921876614567003341,325345117403070656665,6418222390243503,658451507039682730180,1859502474853947604,2820881129221851,325038873179496950898,2529314173287671871,6557996459029630,3137612679271637,4341429246646,2222951614954677,8340584077463,6624607032533,674426922783965,9650663116953,2227770304305352,2690551172822,11544350378,5296298]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c50 : Ready 50 := advance c49 (by decide) e49 (by decide +kernel)

private def e50 : Entry := ⟨[2508800,1212704,1671200,2633744,329224,16582,3417120,2628128,2705410,1204368,182352,1058177,1392776,100936,5921,2368518,143636,591363,561233,393612,6726,33225],
  [1035745478330801104449102082819793247546830905317437687160014143919,169917599015981528088154410189630907769851817317209129312855228075485719718,467763822745711045688022528899182318286581342026079393532266599697143937580473062007392881,962607926242652190099089082713552199427937739017838377470231319293761622436823564422068,3523302245896295409633942409940655879228631822020203286926899000101884650775347706052683952,13566475477459769714452811895635102065160733042284721494747024608998629983042594310948,7143924385382702637470844949153111061275875827817869035722830885449322564814637648201541808,27202628342573561766127916059705758613806481592063973836613196475349499701375682349673,211434108982873213106327921327095378001410273823070450171579731549117502482253378547257501226470920113265248,351072028570603113080662484487742572619287140426274078965285250295268230564080954383943737312949753894,1941728591904356866913267183859579619565909243427438362733917363975771500997485234212,616822533269657678926873129010503038077731080411232],
  [3183196923081200405793832096150326998906107222960232],
  [177521180399181070557,1806378886874607781,333522105665979746992,1482928954250426000,380315935042805466,344287481597613769,1463297104999117474,184847295695304084196,916055999244540352105,2238232901598875848,305274006784966764253,6453131734972569,671891304179137750,3313873704793300,1806798410283305678,528511993962995999941,4938209650067097,2336421409734805,577626323774406276,2298224879755,200451439939889892,3423145311883981,2014049775697633,12328572315361,3321585176223457,2087315858801245,423669030525147,14321715013785,2203735627484,3520143103708,3866177385663,10535572133055,850623674259667,9096102482120,4436572840,18256833689,3160232]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c51 : Ready 51 := advance c50 (by decide) e50 (by decide +kernel)

private def e51 : Entry := ⟨[3833856,2753568,336160,2361872,1134600,1097734,2713600,3478016,2117124,565640,1351938,1184072,567440,136772,393584,71201,164052,92163,541836,266819,3249,459],
  [406485584182241992390070648404998779417733445314445743,1754429371078300852221566600379045134080690858391173783572295731883,235992820998983268260841275913781851579567857948121599914055495947100987981546917547047,3186622695822516836544314767292290943263417325076569527498910857380053538921,1656611906907656676172288812713495792217194150329883681787901826452200,1032157599916568740972908425547520519196978090397305669281943718466830369936652798577,12249597459125376982736713498796380166318369252889244862922650481231099891389354843344862086302384,5909607322182634500311578456294338005189752493855576397474072908121858808685751507753268,293533090538017688585862229044618628573034084401951866666292667678496527351089606541381103663999283886771234,908659961322568105023952139631750235865599731844212211021111797762733736868643770165558668257529067893066280,1777250703187697130544256840307063092718198757091845176304379736449288084194016155934967855466292846952465452128,258238976650390075493459268667256612620816347925471513632],
  [1004556113765086626648658548911024863058024],
  [1304651665283259556,314896163460859626720,139200923763904179418,1266455295761090125399,1228933316009332924,106731328880354,383778463856486393640604,1377333109690263212260,308439085282819761,2113467949263923336,1580752577268766519424,157970800291197046500,994113689326300,5782906658199762,54858230572356835,379644341079870692,1520648044487181509,2744781275252196551,5360422523038404,1409248607894319316,7755916640540746,3004237441754327,489702851720078551,5959039506252931,59790022718066879,3073303056532690,1302678728172677753,309212999998067382,4126009475006162,6874932694814884,9376321866460,12532200554703,114509477675226,12053039326418,14322258457252,4479165186240210,9993602030770,4136334101730,14248391370,21312202]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c52 : Ready 52 := advance c51 (by decide) e51 (by decide +kernel)

private def e52 : Entry := ⟨[2031616,3424272,2662432,752,70666,133388,3167240,2787336,3183136,795912,166480,1377440,794960,1249796,753730,279940,2123793,25761,39427,21125,10563,65990],
  [99691431518264983917947711969416034115171264977170145534887,2952954397763869952433547098789930886939956837929437886916725344739,13060971775490373656362566020057817023565263127764943266746022584259704870957,56337737471945457485608836529170340057692407835899305430084456979143321880817,56786345270101133860351305942068658319314672225179313402328034049176739017016283252290366644,244506437697171666413654593283823309624856765828884438989584405116891824337924623491930463012,64096294148635064781052139884530046669733939049499524941037388535756119967064352284998523484022960,51117124739035819748942955032438090106143528450916441087722916343875289587256593716,204274024279268835763945009944839529849565422279961534568602164902037244897413249290005412780324,132430169624063299617886448284354362394231557989538766328688072949553987470518121814489665720526889,491089118673688621994788256500403968250088913902512376836086580674715871012653871484137533695256307760,9295146532483504168],
  [43891705065157187563006819248807353588757643790816],
  [175181310802443917139100,249735446114541050078,278597399980229339303,325670606794053708930,525522939350951631,322110024088652348744910,519054716979734973124,665762464960389651632,361138031448335919813,683903314797490392766,19314960873062738625,534967907072744685885144,1877516530168412384,702458849366041220236,684227540165782448740,1823757422168968914,305079585178194361030,656539444011207805127,305075255912896465608,2148331882566480591,137522697462620249202344,83714995942696259276,804583003243011425479,9747169366664105689,1805319014820392158,3465745273955320968,970784902517974378115,1537992838682839716,2293947011476160,253724356186002632,524604853463100638,471495013247075301032,1047060758108883618,355634737398991,445592704509752709344,1914428238520426673,175181961752984049786582,650355510966309074,614189559543286405,2715052717724370,1770856377532070,290316859345799824,1234769699477198,1191629901021670602,2998805362197215,6945300218175698,6480313521362,2006446315218,7719001890513,5888943086156388,7944347304,25501352]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c53 : Ready 53 := advance c52 (by decide) e52 (by decide +kernel)

private def e53 : Entry := ⟨[1442050,622721,3670560,491536,2115624,13332,1892352,2373634,2699265,321540,2557984,1574544,1098144,132064,201296,2101834,1066250,549897,1737,133446,71749,34196],
  [688159173462432046551602986353204855589372793367167112681,444845824266815597886404277361959675122390945661726038448310,260235297400495247696330955996571951781403138162868359534855081183633353683247359125436606509,13106446620374447481346694132610200044971144638922284834270353679447868009016647092918,816616022532868103081175551010149138067773840996502854710648758315958475653977134997766041430054,249035575341255868425626999392206644594607190309065193494578336080343021977818620818516004,17715709100412823896568333415119651446245274253011476984612178776731133495922630577147743585,252892690781395238495450970527163170384701947585654515888457677945638898096225241482595168,2180754757515510724375479011695007214532615897618738493004555104354306993606388634070948144,4591276718090887361529827132296512264494042449845149470299690676104202860318295004181290140340252008614449929932482601,12216707391586295412445621712490951136064505297483627274838892387850664157170813486821767295814253653704960868350760518654519330,154591970847917528641112168],
  [665760696349585545693575753548638323912275059484769],
  [268275252642921939155,18991464555781761878704,1573175973946098884,797463503262020308,218032880408369604403421,259050154573065976026,83574331718705951930,181063254570281183,1589643634486613645,2111916879140705478,184094070436368074,2274331034297897156,794573982942213342,137752741540146980125919,110934962239495253203,469752216568765056,994247148382534340,3664290960397047976,379043962037556545181,38748397437774987,1155284176078194884,2021633363486479551,940521509431358132,2238196202055213238,1191666178039040727,2863842855003809,12327111946392,2504095888379059,323689144185011,2112126673675652790,671892343947301989,2330706552856728,1660004888817843,4794509454564039,2146812881560,3595982176002158,711237378214,2619818694311,6486750977185,10397728182947,2084133188233,2722279670499022,12515384543,2943707]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c54 : Ready 54 := advance c53 (by decide) e53 (by decide +kernel)

private def e54 : Entry := ⟨[2949152,459280,1213456,35232,2629638,1069065,1675392,402504,3489800,3181570,594564,668168,2362464,1132688,696608,279116,9539,2115718,37251,19537,9060,135953],
  [12503213692151126189580129123196503105128027996894982947220135,93494587952573050074200793716748816313229823651890005136179965511727,13425261480597354173716663436202223551690653678478031790741764249627441,730351704251020268048830631864622921836225710969655701542726416963274331894454457,3792352853826920624630683261073289882633892574058896845199666004517481857723545840,949180265876636469086771483937791122217925692949086223192326108477104719089454878398809301693108068,416693946606297492158961431033876934974249545367891546675570478821095341425084960,17569365920114182255537338905039710687632013857139278170039692941140307238480850915827983826863939528995,268214918061289425859079066138796573266853390442759595849112021757632692738120073846067889738533038663728,195755967323535331171979298294282859998644508028910107285607907696224880533552746213323004658985314,71964122808821252715723374101879290616616387884125831892418350798545434550255210351349338450474976350996526,554531865050290003792114690080],
  [182609828457349798569966876488589936370835916656],
  [334135896142778284764,1174426662525561052,113707157168612480221408,305403527486642377431,167753819966207981717,92541129191837777120,1916084858937169985,407482548147712742694098,1032007278902939839,307418804379273894,4089518207812284,65413669849083727515,1733049701035176152,23918622911019027070674,309417978547232982,344567168777890009,1174500610684059872,346262697446550691,651976743535881436,389204746354172396256,1519522350367061692,198830193013269724,379999343594258122,617357322325125852,866947897177766098,2962317085587126,2967126114121380,2962788710954717,1480705014580431,2999565712698552,779803706225380479,3602852380722320,1135332998301366,4135276064427,11435753616939,18399184553,11355850]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c55 : Ready 55 := advance c54 (by decide) e54 (by decide +kernel)

private def e55 : Entry := ⟨[3540992,3739648,2393120,106768,672264,1597444,844800,754432,3150984,1321104,198980,562689,411906,2228840,2166896,1050828,279690,13457,70213,2290,33571,24839],
  [45993096238861280091651133602155507567629401230180783,22091008088665604726134567726909467385289437269542217931668458847295523253,244079894535010252877192878011818746589009087514253727869833045438668329498246356886956334,3439094090533519033655305764926481290345749280844359666830002098872899380232231455473,60474976964573988481061498476443798387295932212598837280946007890294081170151968422,4207293345549498537041994420722708901894023019385088117174985614845959363747276447051611310795122,543542951777350424438483441739426950844422352487360186687620432834684525682732484012425896393623079522,931559106028226653723152165857397891582815019566520450011641979354144026096896557882150306275774585276961,5327603890380670533190212137910828662123315970108998462284244683039988697047260935340477121307269558140866154458897598531764,1046044149213796555348743644886194865951696122564466115028802584190015078911934822175752735208,294710460191712143376974621617351636544011467008250277622231810161225236979771856540518957435802586324281704,339628177804904060312033405458580646184],
  [1701899844107355609580534192179479410112768315567027651719837157312556],
  [341267581145725467685055,686130147561200979588225,52094241091410226112720,2329039842109647057,2725533017047889043,369801585687013204182,227348648968709578251489,360579939001723079894,778357564172775129,158713690614187236526,1523327217270992,1680631040115012265,635758057985999526,108940279857120029516000,1695397972097749,5570704264969361,518008083952782107830,444455897722052755111,632025829389995226,602174173909279915727,1155221849510836885,3375390911333984415,706336532389777599,1072151183509138226892,481853716936563434173,272720612550866656,1229422184356204729,2240801084267634865,1283254334159155936,72834082153517231,2581313443284157137,493775515888346,2617306989349339777,1693533158073566,1451192141242821819102,2708012231207733377,3739811248936599,2397848457536734,312625888806119086,1913759248126922943,629716426156534240482,1698215464095458,6700179061812375,1521196522110157,1159057976725664917,3525675317538511,941687825125420712,7241354534087,8270096138963,10265916899983,27258084546,19331630816,420515554,17862313]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c56 : Ready 56 := advance c55 (by decide) e55 (by decide +kernel)

private def e56 : Entry := ⟨[1254400,2932736,2112000,1579264,2523168,1654800,3413120,239680,2123272,1507588,559425,279692,114764,786821,137506,1053842,2101921,541329,10834,140330,33385,65878],
  [386024996858766775616681392453467468561014518685171903,6627074748058509284464532950399888700237688325561554313431859,3917363071386845200136832144092315401512848817236505040916708024589570212893580484217021,101726581975798117760725897328053969418373999003977395452888052434626499991299380729384901118924862,269322582602735971258957903668946689972805493202959719840540554853437431336102108801933513810176098,17148336192954288283547378783138216138108450000170475931058237212327804831547084303900477972087067253100,8746906631280844767217529428732871238134829748946199586688018952867323982459056791043776075607985457,18786114430334997312909703347504409049343754762369187143601089462845981665051894880818638656913571876027173157,929720021265567986421496552099033171120086199623087563955956853121671220303247259115374838934398066522400586656398862882,219970090316929006200237591256405192234974563313526142383110824814815431995664831143203344099095557836000032,101682571049420738747906617191472802641385016276430322606316517236453407089497381631617897766469906507360293588008,90519439921207470664893408337186932648110301461580667621942499293047711738913],
  [1244758389528265906137995561568],
  [5255352599757449,878549208871282760899,2509255639194957028,359750443805317576113378,445015225337624187070,33270995912727055676135,158513241600352945880,252910106774171366,1488050516555405524186,632975598741968600,636144951194885342,383557721175677663,632303586657764069,2510136008976942272,74203424999840007400,360582089787259818709,379386654382493385446,1408584578818149557,3375568416570375305,1083544680878408933,941300387262053606,42713869482466713912034,1029332373402372322,473724571575250440486083,4902477544336099,2331063591710438,618130550678689425,1085342382922239203,921907527587837666,5007959524728521,1267036959371277539,615173823253822694,1353830742052907751,3669435406423758,512018063090850462,3813343107288251,6065761249161439,6067273346082433,1235744115503839,6768895991289519,3631166435968231,4903644710898848,4836572356288,9644233294019,3457574193968359,15080057786014,7507641729763,917562882899683,7720916844251,21496408256,21571776]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c57 : Ready 57 := advance c56 (by decide) e56 (by decide +kernel)

private def e57 : Entry := ⟨[3018752,1933312,2172960,2122768,1180040,1098244,3301632,2628112,361552,459936,1575688,410756,1155201,790604,591976,2232610,21254,35409,11011,25731,5234,32973],
  [36890278510489869792674339262195313749852100305591823614383,103585182839761977956246820866900677879203028274996317505082472189155510,228197684363295567188003267156897538719936273824485725892109350008004616967506998,13132899051800061562200180142936528854458718932863489780681438544771108655568945,2027998496084349000956952023069267654535990632540523451219210507761406471933815900526368410158,65311928537479676340741765960216825835362496573543183245394673020140416479153755920624,202812783989661858100466459673154152947261381681143442027264516547019855506600,918372936862141863397424044640000193912178266527604320450727372949576319164708874172413691115666540648,346581083116840977191126477730878668613042297091470149743370569298661993550279555250280146770568643021620700285507502187450640417,204424537181271308361851976967582092923232308842632164066578111738849550790566014476097541003378,157538288432580190698990615893203272794957312517487479133967387540221336521350343184952265527777757356244794231392866,1369488368539429691935053454235381842187810840284876114032],
  [2824006577825194340793813344243109926729845024],
  [1913372364024899701,307726315723778788,205206565910501185177,157177037744761315044,3666473600491737,3106091654341499595,204611281517662253742,853692812715938425,332799727608874503396,398044591356221156,1498193046823326936,994459082586683618,2220319312959026340,1444290726222189272,221833287144858538724,887044222947794132,499057221638446175929,1877237592446055135,2132469297325591697,1696851174425118341,471387314014747989216,830362412936664267,490013144621467671768,739785002829821827812,3846259741893311,3105000938811732659,794825845477322971,4972846830666958,958218362627381455,3668615715640548,2563826606488211651,2928021490946776,884926557138026724,10743198832849,3357835148108052146,745149712032153762,3455236140267733,796482334217030830,13635456653481,2156447811040961,3777195187945113,1246205466714371812,4902478082767963,2432751897237732,11227074216148,23228896877,26318272228,9229933]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c58 : Ready 58 := advance c57 (by decide) e57 (by decide +kernel)

private def e58 : Entry := ⟨[2187296,3411984,3186696,673796,623618,1442305,2954240,3835904,483840,2627872,157776,329352,172610,529669,1082633,282772,1050961,5544,35170,8920,82086,711],
  [319854885396031339035073038524237119480152999,1395773487723650043995498974257735703383944513718190615270,427947937550301513478731107582324909527696000958638693870667176783456486,1746373159884258395824355423846068446765802662349259885806330587810346522644276750562,15759462343141280163571212842660929875885078167723076194304178029674213400485330825652391,4271485182722797984235330119525759927672798666919021310997810653244854171943442336493776729677097,485613267794573625038518788672959984820673707103602911717873541323544753786526043172,1278432900734255559106654088719344046374089620354520487486011347125723332405065617877735914212216516371582687330,16935362893920034643012132865365575812532691412768611079300735225878478768406291932748747905630476675191100500486817,492158732102183492918035011659773236763137273683940115935148416575870105643858956162898343719762803639324001344356517016906273,284128241309683268731025737494899352152321440355323558914054926896531762843472621317920675115763391554785710529010406402656,16787114693212569479712],
  [3503697983334748086472225543041827532176409535420887405691107866496135216939467317186882570274],
  [46279801086567096030,360231303731813123931244,462215799557036794041,563237631979820442236599,2203821687922305176,18954192019441072061663,1118393088744445006515,83227156376139694302,425900219739843933856,974826965329076422,563181769294237163383455,527430918602597411020,3421293940388038,542483115569072335,1949474002078339254,649895358934916315,2347021397687059134,1050442171509450904,1395581234477644707533,795558953494240895125,1229164046775266105557,537375112942240986333,651692377909860572,1264816493792154807,1949474481909593249,166749207134044383,3422945732528305,832306743432925219532,163081645169935070,1048155665267480246,3429540966595108530,163368683880671954,2051168767632533,6487146290299044,5607058218753753,3682234921584205401,2583357231244265652,1766663421237942,4165048705529548,1913831955591143122,3813202312643767,37301845741873375,2130179838685779142,5642101252207759,322857014984915,4797816967051993,5535101684359877,3530560578847966,6197243082935,4302761730028159,992944787907270,6275109816000,3386207454376,20811686562,7935657]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c59 : Ready 59 := advance c58 (by decide) e58 (by decide +kernel)

private def e59 : Entry := ⟨[3743744,2508800,1475072,2691104,50464,1056920,2786432,344416,2234512,2124804,1376848,1606402,1106184,397857,529042,71764,165001,74054,533638,280649,7205,843],
  [45096065895040878998634187920731230666226650247876348840902847,11056154386281110465038447411066219734307439794251173189650105669539943,115353109753836011053976664258846237005902798014637800584721796127885046655205,7143924173646276673974038157681591521841236085936556942313017119425997305685945568534874294,11223423127365285808725931207567611792766148607840258131822233644379555688036393,122343327163717788376994556462711742203239863029965715550144671227231910643500663114281,1863535954206203688707851718301881040096699821105928832070931137402980130220579677997153,3577179624678709206616050931786517209385718229445783762961800969224558953149073107458996995317467686,284614548381763444842755044078193279054235272288392097435644482661297627883370219684660355796188142924860712,107157907363728144087698014800135909058540813077820358080675328300365471028001057101798788648271340013618,119855159332774356852728079531930080031031636689326973428967138497380194880694299387037420489218144,187049415627936895656966660982177301112584171559008],
  [2694121887390172910733871692610986974838442243820506208],
  [1519837291983458987,130952094312080695493,128181149766613727,776570511447249703041,1084674702868313822,472363762847923894,248086053109476,980241369850235388639,998490272477115907781,525381869948194509,85862410818525826993877,977400445964436135,600711799664868150469,418049042615178173596,2996597887722356297,527934476924956019401,869066109943646415,277298245140147700452,4621206570227906,164528812407751901,4583686431665871,128081720862149323,3339680425346632927,475003758467695308,647549379689420204260,1499288244428322531,1622069065118948,9874293457036087003,2293751710061205583,248094938986719,4515724325349580,928498287464118,1229354493798602955,3811411293176028,4376427147100895,2239816060121726655,1068067406386924238,6542863725284,144758013728753872,3352639842648781,848917374003404,7314615627997,4621551937106655,12949596730575,1467984473294,15354644156486,4698582601376,17608014028,25491660]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c60 : Ready 60 := advance c59 (by decide) e59 (by decide +kernel)

private def e60 : Entry := ⟨[2818080,917776,1344016,99488,2109446,1067017,1284096,3817480,3187202,203012,1454088,2630240,542288,85264,307360,541004,270921,1731,2180102,39043,1508,264593],
  [798598173024459323687853932352027685450513562777521806294915495,39034182075161917260683945847669931846843056714169151332399746219,10717855661052856048231908152803860225896132178223128993780591429237285,225176617778680356877938250766089005680490994026505429353595887212157793134090898310047615844,14385303921089357310230331411047940928191855138222949381989414113584346317327281,93461555272193377245529594258756652911549760897390214634353958133264487726400509454904,1868852706415613093281939207080584611753131070175131289877520463508649039426409203436068,157457494071762982949138090818971006533640204355158480664026009145672787193017430448574030799782203041634388777265186,2231540548959759100503457292315602979591113516712682760876981682259295579987816554441518078430641834016,16940715460328430902818147723304376964736287935061853384647840225844442379926849389975112474203397218,24143964365075494685219664346534665900406515687371026081649072018688244306050023069189129284925060325787008565910899880,2475842927405746501510695976],
  [11689883413720217743159517460342462337120267536496],
  [831782312520567321824,342117682121936545463,66261445602899697664152,757832784147775059168,600913025344710684250,323485971266602841188,1136767136882591827661,993189758406071003,741309667234594006,885879015771007133,1192764193812564123,92328342231794379,3529321612346458,309313873650222806,2166276590677039786,2257617837469009618,1228932417668809886,1191347742988107421,253658644685505,1192969252738245307,953166047339219054225,2907898154535111831,508350532846789176544,2539762751472863,573149632852119565428,886233949733229782,3864164130997,885670034897211089,1209369633660108957,1300565117867211949,887324113770731715,2085245564841671,2202869437824816830,496108403393,17465951919,17647279]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c61 : Ready 61 := advance c60 (by decide) e60 (by decide +kernel)

private def e61 : Entry := ⟨[2818080,917776,1344528,98976,2117638,1058825,1284096,3809288,3180034,413960,203012,2638944,534096,315552,1124880,532812,279625,1731,2171398,39043,16868,264593],
  [359240068218142559572400520856058816115438484992000259509319079,1496766165180382137566130769417321546085243520672530319192653605421,26618648947138482913717535542230173398528366883040069271333666474932212190895545698,125263760706064906543979904263296740435616931731455603791980530240573539723679075262155106,118455615711773594860662527480561655517075354220136364556948907273846580679174945,2917576509895363948233522381144523172592627992080158671829606255289784660663026797096,40631539470824644908784606598445248762258140068435936862302084520250316984,1688887970961795137262309892860400032668511748705340845326408702438691378086614469599936935258964474862641,14043812194713564450629141422402056033996175533355851996832707850770369275237366952883314941855688373200936,2319028365257363103406535629010941861981237304186377518967361459644756143914074935785736303264584124462,22513341333652439312416398716456878508018292705201004426132429981299441092502403169020838462531210040691563680,158453916603896804320051633184],
  [23383982546189980737835591184583506041482152381296],
  [1082401764389852071065,400935978253995133,102883685805746118879,1284810416019314355900,1949609240791164572,102702875934283371226,75726140668084949402838,213674527759681235168,523900740784994015,305960675866826533484,1535736640151256721,37690916199874742900,526119365104191164,489886341448923720415,1588739164446429,3812861537735327,812694068552373984,3455025408462010,2636730272978092652,1246699774783077052,215114141468342,55633255660317908,974719899852162253,1407948370405018798,3525539743454873,3032377163517314207,107641159079065,525979922910226135,2050747167995563,291533257491585,1376132760128679,3528974110600896,571420727911616,1343768300691679,106942028924097,144752350148831,3102988879071,8683109561045,8757313295496,4027096795,2698340811969,564955]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c62 : Ready 62 := advance c61 (by decide) e61 (by decide +kernel)

private def e62 : Entry := ⟨[2884624,2752772,1376770,1261600,1105921,2136072,3973120,3348480,316418,185348,1059585,804000,533408,201808,2099992,66416,565388,270986,133445,71747,1244,16611],
  [1381201889020882723739683186965034569603622433709,52579852263427442165209198034186490100940528001463736909044657833,6522541511559660483021476334849123502155790518270759474681585979955684,2061284448868395024870178835832431506856875338943006064159290506664840929734122166450,7225454822382971951757286769195272214803261253313357308229568377403087779473606693,201251777948950663903777032443173202417356638952574279164272117903242422662775142012759585230178,767734050192237630326643942965615460489527483988716475965469693783089416857152902389730092,32550937640151442296532141122178952579400803343414831156622249177834205548151362910663225636067127531872,80675759271743659384681475809174497131596275042578793646334559460714600898756852095519957032744770194378273280538380387,4809229216232477063145240724158120975469880478998679744497892210058291386207956386113163631650324004584005184060,275437204626604385087228115247425655068774293054343157664387109482967888708442231984819186145515372972490275575856,39314305424155660600114571296],
  [52463375709733485331722244727854649176427306750895197955623619168],
  [66289227957291580738271,14213342903614519218912,1101452417764501690,1480988373146746550,90567192516866779,326067242900648656010,3808727224893118,740180896148422496480,252980531063775456,2892566688250554,998092336746791202522,408536277262170886801,408951208623798783576,166435912328125439200,129417697715848574172,18991987989347131773664,462974381495360513755,2829141807777966,758124554549269725,508874224330334617821,1119219983431338712,2310781358323842198,326204509120704731,1941217469596854,508350820997894349528,434422120742177286877,1945471746942679,2131835703340606622,545510830765315291,925605037210577451158,8331725984453,2823911633140935,2826324329174227,6206016652404406,1416122811096265,3490139316243139,13427016276640,3811480460960474,4587671073676497,3708201485494483,5218580422475474,13567298443934,10881039169745,5856488944834,8407843179216,3529940738720,3047311897298,18684598]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c63 : Ready 63 := advance c62 (by decide) e62 (by decide +kernel)

private def e63 : Entry := ⟨[1724416,2957312,3309824,2425376,1084448,548888,3426432,726080,793604,568328,2114448,197456,2138497,1184290,99425,283156,1067146,272517,164170,931,73813,5198],
  [408171861846379734883188136065696614655772708219178262016426175,3316400326664258359742657433860231025835267632701203086061635243807394438959877350,28871167247771501410423927963608529369808198243214709581870695553986300220,7238842878986609781122865493656206882154997570775807499946967097395629836078769,844831804829745147143143469048515943498541250754228292447683110933817445284206818,823944338283425105880199314381323817471831683298134218057350733316167949801186907468356647024740,255401977725850109179724207196164244871847379159000864367892489721206607162658737333347030240133858367660,4088480829890327382662660338708136414190760550590362164565326151512690675535939749037831841955084324,29529898748711327378090451061662119950549988661730904820850011533641841728465355276713160223074,264229403215923547758137394496724996846213746093335484678977140690151571326661486938010213443317400047092713512,18112539222303666609747839692832657399201051162166582007590403392321929386876579311972826004663980610156513332832,93531110034781172100398706159357537987168056774240],
  [7120802045740209839441522150488353322466833887002110841444867483257952],
  [436084472467519195,158657779413625192163,64962530866113657060,222121094542156463327,430965236536034016423101,481098943163721395427,77700043337706686,398926614208297187,1284839562171193042,1859999870735137436,1915344613131487900,591921724949192587491,28538107368355730926814,742399066098400478,2815995475529086091,797146155131443426,1209471604534629090,2978865033457761980,1733862866141923516,3038323912547014,897268564275688701603,3285164652833974,960122926524079320,1209401236712921818,435158741510336,834164038552348874,1913582162718294238,1914250528755636928,1282233653977699436,1859220580324715743,219209388321753816,3394251386875844270,1843220943525045,357022692370136,978982158942145212,2456446444144250560,3564160379565263,1209469141101917411,1175630847976981167,652008908832446689,2686614951259325,13703632742103,2506904251750098,1209469470190448350,6206910129331890,2785831397456608,13016203344062,10334934479552,834186350295,12120846014,41250494]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c64 : Ready 64 := advance c63 (by decide) e63 (by decide +kernel)

private def e64 : Entry := ⟨[2531328,3737600,1622528,3412000,197920,540824,2311296,1082208,2379920,2238596,1583184,312834,696584,87553,10596,71813,303186,1053265,592137,267302,132238,843],
  [358358193362538098658532995547946377069774430364930738053841087,319142145145168284782714781960123013443679603148022072903014581453863275747,124310247728786269858115951023961162795633397766612844771187638392671283,841569526453040231181144895597482967198307211375217551486467395873713914561667148389,1463046092263099558993792455882598150902834444280632040342464857639734352426,124027533844457936752078468340544765225794098002272367927897201361216439738610940545206,37550100657510156460552295070357838949752140257647998736709895878787184126702287418734056736866,3844982977945279806353364864858812885746902745349723309548686843119276178558096143846720933303355689,4140630037616227260721855618467445044003585020615627236304855441613926124810212873762307966651489,134376055389189393799486408871679075505502817547257472820939329879107020909035078253665396646385092561072,64631311532846790956584810077585727951503666395044036753470703018515214791885299092875977381157490041769517271348,2760980774172339713197173155203120],
  [97782719117743680673713138858034589780655187756398356061577538897960],
  [3358222589168725027,1229308092900396534343,55666395344989433058,635828907492813526,185623852395917026013,3087513754499040954,634842438211020494,1265026913228633776,250173003092509921443,1191418113624206541,112001290418618587,220751563957470,112107118401533661,46949400443999322331,2996773465338476712,711809804130282453149,444727241388711291065,1048856529707018456,2003620896382219455,1266544653317526216,1395708217007604835009,1629775301808338,633959665269550810,480897824140132985570,111999710671747801,2057912923941069010,2512549869604538,6207116139071602,2725994675438152849,2864669807950015,221917118828770,435159583112342124257,1031267718975286996,398361730806276308,1195791011343830239,2790239625344712,762422760364647122,201543460516898004,6242506675908791,257520363185874,6074186659508,2017903441976020,13773827012308,574182100,23637368021,15047893]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c65 : Ready 65 := advance c64 (by decide) e64 (by decide +kernel)

private def e65 : Entry := ⟨[2392224,1769488,591392,426256,2117642,1058821,1153152,672321,3739656,3416196,1232900,2900064,271696,184864,76944,533577,278854,2106506,72201,35206,1890,133905],
  [420168589491837650788406408627992513626004185937053514691596000427,1466054270355014402044639359378999492401152458195727041275543202343,124179964404565436377690931800149945752761111140929383910694417027926702381918996278068,1756222335725074262535256509510117802229228349839495659361504367719042242986873596468,14211407790930771408759331062198442291243816229959067349273914895549766434,55213441583138774220598430861096062404336555894466603386010860419637452008,266552395803483512553535665068902392599674265026799070735608064352039214229438048152664644209697,2293009509401837378676906468278727204212233603511476950859429690341824799879649852324347100050107251976488,959037898620394453040598286511555231500384937832555036183768669807748746479716286271201158473648164,14048843479152225439649371826477054486073478082087177289353270228211850970897296220637478,61802100304729417795348296950003928895424599040588487449944852521811678372307691290198478612510050183278243670967589096,5580409884954553084295972900],
  [53404450958203449899634629939064036656781457778980090687010],
  [83191278424140369586,71362891325472226463432,90427830491789022,1211162175981790905,1157117880002192553,848656076774638801,99391544516194296505568,592462934198789409971,1193154743410127071921,1083121984403719856,92046449146181344,903540747417239211,1716766077704767079,121186494405409577628,730145222308753384658,314317482709601775838,1174567537966411478,859472348287055991962,181088716672735,415975094373558308552,181947620122490009,952317851556376553138,58239026942515931,592354847808147989671,92681144551952600,1657935115939035,7263060160733367,73613611968195,3143533154836606,199536702249849050,7233413627564,6064042180934804,180053643943559,1658367407332560,6617743018637,3524447760560,577134357675139,3244316745947,2750784849135797,4967400742508,785179517136,15038172803,5787267]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c66 : Ready 66 := advance c65 (by decide) e65 (by decide +kernel)

private def e66 : Entry := ⟨[987136,3317760,608264,3408900,2146592,1835536,3230720,836352,1190032,2298016,696392,299332,1075713,333058,135380,68754,41541,18179,10409,2098341,4458,524890],
  [24995909068720246451699218791049015202598974626112487863,2365112251055537656618453349735198116346617336214212999658547,13900145675589619885650298827148934828250193112228759221908618621036334635,21313358317032320608903856000246299528707924966604477693295660180521291305,19308318831382384573747269755803679653803787545293520440105701960060977170920,1079571448806290682049974944777136912680265510313630632581296700442280558887339794486656857683287112567462,18202322916053852530872135619711141301569689636431115690371429561902159574209595686872536866432996223469464616,1749862491705436047512658535753154931603251629430054048623914056628519210858860107678732885418196486322,106130782528855925863393784442102411832590738062354677772228300044892016737582525954096333408177391859151923689806645833186337,3899902888806604979942665542343284118676752111549625113610655764465655655087913002087808874948993021525033638500,322624757729011797803500372530397124358953401495719967341011208973357083472237123606923883815993731844927933815786473572,3394834055943544349769762852],
  [10406796063495369850463306669347982611525050635409779378670616908538895532237521084969412026427448352],
  [776952466315760328,249717356872886997727,778358250967448286,305058081530379591391,1580320301866726485646,249717075323405295328,509451565380747480233,19043159735719780063,2744078343709981347,90011574158561195410655,286974692113776694991,2996421828554315892,509235212615755335383,1506606016828624626299,1194803100034867874,1914323372192116928,175079455911753613388465,1841283571065861749,241414834416240406746,2473120807483382987,2635673436670442181,5852796379001490,2636130972161851046,690258379649134257,961252292349564646602,961288532183962449098,632021435109420762,690259198915456730,1985534886030449878,1986697623716843198,1663000852197347532,182191982560763097,99781200467754047332568,506736761533703358,993895442241920216,1266617177682826016361,536851214955092745945,656792314712025837791,650566687940991194,776600756264447694,5324896034391217,1931806974655961820,2051093337042638,1304194130874237072,889807051511473,270964904408985803,452302277452849351,1661594021437142219,1823301537024254637,149758013971672,5148699423444567,2750923766332098,1520310267210464,780332090166678679,5994835663072,1340864928485583,12672054125704,9366262351569,2896486759463648,3310510251232,1520296323026656,361414953113307,13977717867646,13358839952024,19470283412,8706169]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c67 : Ready 67 := advance c66 (by decide) e66 (by decide +kernel)

private def e67 : Entry := ⟨[3080192,3686416,3186720,3632,135434,327820,951040,2758688,2171984,2175048,1593608,1351816,296592,543492,435202,88132,1082145,1065169,22625,9411,199686,903],
  [11953620962052024547232925404700074490863361554180868800943,45962582176567846778420643532271325704041511972083178788385801136355,649608133886109908172366360034149738750275940000722222411863813335887457,44951585950102633629243390270484179656895519427344421731016183100183824588434184614,112659818695306330797560572851360044846316383243378559177065008946023789543783109126694,217900978424305719286128465593802413432312167250060158857716514912236250258528075909422,542805693417183037033443750331241093422486727037998168974995804277234902993904809503301986821549604,40730342198478413376304305070731921366130273578343364935867089668740742776876,246739362505553177535488845882266714193530882782526078344260142097136661788913074132356401,6679722241078951870353258335461887836438864948871986630259819150614365199725999114086182119936984393511613765502777584,2451821229899615056427282530768505495159055948971681970809439638315600383001399371798831941214906803784189112182880,38369207462144728320096],
  [490392674230258055711887328741902570638773964609879722082],
  [133603522924014743651038,37761461684130388698,223448624613954314876001,1554212144085021869,543643994795114181,370054354141276324564,28249086452014095060,1303564497366427661434,671897654154815101278405,711697985235045391030,1986520458853187290,962853853272217,383389729176315868310751,1553116277417260716,111890430147613514464,29223797046660926167,120377677298122153100,2527729777180969596,813292698267383484,758374309166449760989,1985885973535081659,55914648355795164,724845231318058179,1872277322110688,7191728535942241,730147017053826783968,1543444792314562675893,54998347559574224,2203927794678555771,1426171600830813395,2529137289369551010,6417121251736238,1355527236157798087,1095897829152965,4020668281951841,1597343996897454,2647510896694471,1453164634144473,1408155357128501935,2599327569187806429,6133089864361,1882148893358,6059246276,19484868]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c68 : Ready 68 := advance c67 (by decide) e67 (by decide +kernel)

private def e68 : Entry := ⟨[2220032,3293216,2490888,1607684,332064,533522,2954240,2918912,3802128,1119364,35680,91272,57936,1185825,792579,136329,133713,106758,1065172,16872,271114,455],
  [39941329146613994221355554573857840725095112315908407735,433900638121548796818445592039664097015686425384084791373799639913,876596032063068518657957399041613798241306445869565479265630747000414768312,220351225776290884633748390057965960359473799238140307770329137916037926,2661700641728914053804659074661700261175021913273231184833999302306894580201,2077824688029666266782645862443988169101343125621081152166605147650915130415191410417456015907,981612859258275636541974401574522610823175549334654329139674488134458053528342035281644406740483000720578599,21861774449970475267408636658877881198276647185372213365078694965495220842603370529,1038882286055770726416442076237987814539070888541604621101273409064299875832416419216717660231972,47609068970315440668911585177314593832246775315583765089357469266778245620096012105012122757266904446784205105201,59411287801905843295553445166569199061418508528297281559381249707215683904786833559260213722807124226977227780557872],
  [123068548019179789515527506592745724681339313517992279929016112613152204938742126963853414500960],
  [2454827687471815831,712059470920662740687,633610572056041171,1303564182289775662732,2419924172830187096,28339542101366767316,271626521568717015,1590274205342004875,55279881582096082,669529477357589711,1469729944050957305910,1746646819991993799883,1109188540140231891123,631809628261412558,1538239886000165967,1588443921798731983,633500893199570637,296539880258223569616,998688676875896649293,546955042898069197,1235792585895627,259211264984689249479,1859291919619550925,55456638015217364,6312531409005656,2222048018909934732,3429645486897535642,2997706656661698,597578330069886163,103046977854195712718,903258227270814426,848686321396157110,2082970193981121,27798015991079540948,1771889191105715,2080026242895027,1765080043708622,1517954480556748,2539335814296780,3667988286112979,6733987553558209,959421229271388339,106873294251736,5250195678361,5864395954353,2150589742265531,13427690739383,3517269186,6751352525,15558342]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c69 : Ready 69 := advance c68 (by decide) e68 (by decide +kernel)

private def e69 : Entry := ⟨[688642,328065,2884640,1277968,2103336,1073172,1872000,2245698,3690498,3489793,1087620,812048,197968,2328608,35744,25673,537098,274569,133702,67909,1896,9108],
  [47237942212962652677966303396158869128633199438628214070844137,30422077727040735364357541735600375694388969824563565491686069,3324342609100909567208352986492085848153385119973550961421787170997,56434554392878113392599782711346758459712328422151885241125239196725422817,136866582541476409068654296158096787471551389306838938051496807066623100394540086,23297089031695423126280010382225143009399895647206066923598860296618867660857482054449,136569998566471798817488212844348521574529627000727015597279097265729783121259035073434689716014376,438488826034830502777061673284797160162098267539630387619914951147774037194024841247547592710183888972122165,38971421810198747735435147827462791415042655894745196580538414495724507608033114817580528618620795524204577,2403734314599821307177164502715409228208995201134753058943918395757309049371424725703058374656446528513722489001,698406691434023775968535695763600280635102499061254397748145225388627447136323151267181680444803094488320825179950765010196586,319307813418070707077842978],
  [27814918303543207281105239950824237292761846549808],
  [748664406594850471614,111204790293585297114,73575686779002065,6313012851131990,555009307962571553981,1395563573573320224888,28139518874783690970,2023536965876509842,20137855724356777,1877869614202137757,5359045052237949,524216094751041759,417273190028533101272,292602191434029781,235954663168728282,1083508811828586156,3954352770837660,921698770837117619,1192616917623200957,1083970743480177858,5007205364449920,1026136678880876,56687888776124120,1068667950700719828,5727892327039,127863796099017944,1801298302543030,8754502093469,2188872941376189,920850550505687252,2116647538962645,8820144267928,3667719020952277,14521532568,25493656]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c70 : Ready 70 := advance c69 (by decide) e69 (by decide +kernel)

private def e70 : Entry := ⟨[623106,393601,2294816,1867792,2103336,1073172,1280128,2638914,3168258,3555329,1087620,787792,206096,2920480,99232,25673,282693,528966,76298,141449,1896,9108],
  [3088584169483579961319247316452904270311730870498365407316155113,38485019571731347255500712015189779152242028313750498373308212,54746150307968579606378899237077037689322686321504211453335843477681,845025340569733219428692936162869114496362897166901967796583633528468967680289834,7611548968332904307124721374752369429812073772392226760487063482653136991718184,487714520194782843949845156027075932784909518383105670314089526025314355782031409,8075611343347595080609425692215958258032316787187522942590798701704226933666229132848,2396689394586795265051209299761147256447894138205625516069063785635253456562566705649303779187535832322664540197,2289769912635412129105717338980390426855266378034152963078140644881644827760113702614402299197786416,36157033198595479173346275962102424008842154131927548399525065322339842782812076429630354362736184731634594179113,47208058279012678499142689025128583884239084296337509773811020584176488157501004539615510017504675911466024864268178049250,20435709503485392043240736802],
  [2922992133379152350542856813863100064430102301025],
  [47418348587694130568923,27977735970144207584,2743864689343352415,896438386130702086251,2744570168327596751,380453030123900618,1517726985162088497,37872158525905142633179,57392943612113111,56208378926209247946,436155124269236931,37002104645787666625,1716237212491808979,76007612670469256902,1155955840761249426,38179451700553951,3483619071882459765,380453719447019219,878206760954934952160,1373079768205131920,2275984699788428942,308400593371487955,1662965599233957016,1715354989709542012,1101135214540007634,3419635388848311,4935668389965999,3068959754821332,144470690587561691,1377786195146379,3349814402422976,3350368721628864,1011309503466012384,537681881263792,1379776768818839,12053045898380,16669022396,16527955042,19176034]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c71 : Ready 71 := advance c70 (by decide) e70 (by decide +kernel)

private def e71 : Entry := ⟨[3948544,2327552,2125832,1837060,1212960,79888,2397312,1777728,1096192,2688272,1073730,2244904,655716,263588,101381,541010,279202,268434,204873,37513,1433,2631],
  [936617081731475798737536545756061146075406584005303,3012406670461602862823129866453306412116193785191892226574458841339071206799669,8911511666473540551988984519861422162692256282479810598063934797940839228284467322883434,8400817460283877033893398010808228688997951011965462073405940380886842500442067711195482809,46856481164974505735347296564275344416388432534743245643459048536615932911202474597,7112532702983226071080824005029665187953979180686334839811699261656820607065656166,547876605686621275162467298336379549071034764383285767252415587979568335959522369731875757839776032,31427584658969840174488589394379839443985444351918455112612176027673712458853739839942487214006399539764,302591477471001419803244380091382124562110806396120935534668257439341745621409920240871167384375989614095325896665869350,55397883380099079558880304000863760190803807743449419824312516203707350377427456339386585705758026687981606,144781603542375566114262047870076619697900479851726312374030000188561492473330543718611717591747536028047400,3259717486576107358549903456],
  [28891828938013690382323448554625437916125948704646824160196226447924651763748],
  [333777756617647386803,345661878244056271,306664501363234114239,813392220380697522322,37146255178901309109,75909851641586012211423,3388581450143954,83301293280870599392,170430660836853576985297,515782354794598471139027,888855417890315759795,1100072727417539329175,1300851064300949662,332709587186220624604,343091626071394016,786784990684529364662,1879105394804591267,1173986648102094058679,2040917155693822172,988940878121410070752,980078710849331089093,2041515839782178477,4764419583714466,343300538923328224,998507126408208762524,524957445439709906,3628438635533883505,1174328921536335029459,2635500608128848083,5253076524567763,37673468185552702675,527555539106032081608,252877244227718363,2743794112969901275,1907406016941210,252910229155023584,851931184886247136,74563509020723095263,2780351712667947120,1877446431205821140,8683230138011,3457232746385050,2457044991600810137,3731554373331,7051609516073626,4654667331603651,7170048995547,4201263865349832,11983521112181,957566744089798,9305463533735,968684820699,8676658749147,14461034887855,10817035360430,6416583172765,15192120530,17652946]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c72 : Ready 72 := advance c71 (by decide) e71 (by decide +kernel)

private def e72 : Entry := ⟨[3212032,3932176,2326560,533552,151562,1312780,3821568,1187072,835713,691201,2376328,2122400,360656,493576,68944,1061636,552965,8916,13602,66378,32995,3143],
  [1498777544206292377341035180248953470180193112536992621042585301423,10520202949150830548357907694769493881574773443038690,1526834958647342676256235023639624349541077617015315965569788610863,12808319161997574408671082479719801421294156997478901826914603,3871098352861449072250869188389961074857282542378498604017573520985640259109891487920,926098411235597407462015302911001069531895823714107590951623232847635644811693,259723493050368504988080905454737827926573738490329583607383021030730263993272552020889765929,38753100567066574550368181833999269002597264159736643125296705111247001897240983171021067978837847790949976161,123383284442127496016920910037262983788130694639121813356007307406653820084074308226828925571313170489536779623279454538796,2314085812121930338924697628868009082548726284811336621331055428079224640996882877906045869995735979532563905760352,336152134421304395883099975642172364061026649376664887660873634136340995161668871020019379809077763231562262754930546132322592],
  [217624062206297132635065557694470994945701834732121082983600616946928692],
  [2400960827470440101,975112082450636488,1589569417440734386,2401521715844008121,1717114277283534025,189772614857469951291612,3014576414127058037,109958943815604434,365893442092211927,1319176065709334709,3068617135763260616,1195544100942711439,397418929649814399687,361486734106621130,1085166252730144948,361486994868646620,1182993353396679947453,1229615321942245808780,1904988319753946,1561908880702225804450,2040879839801561803,203889289870279008476,2401520616330534004,5466453470686371,363995069752089817,3279936467828944,6699352400624256,722485055222558425,1607970837893057742,2418971993485682356,1967520424130564823,596168563444505815,1608781591458973902,2613496862317777,423744596170,1693410209373911,4621549249546403,220953272739543,2686408784662693,1420665257517248,11087879929023,5044453335260,422137113779,9507594605155,12739558330028,4562770282177,7258851010,20537563]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c73 : Ready 73 := advance c72 (by decide) e72 (by decide +kernel)

private def e73 : Entry := ⟨[3212032,2457632,3801104,542768,274444,1180682,3944448,1121536,950401,793601,2122400,2237064,164560,101456,492552,1077506,548995,22820,17234,66380,32997,3143],
  [1363947754344670939219690610140104149745397448175326949176437360763823190447,11246699247240671820770115306681022967338248122206693,38919105335181198738536208549613482982994018877088813802940966,331936785438990423241610381315174366533770680421986592661033402749036785,55591932454495440326206404078449553890078243791232681642101402646692,3195091718161006742209660476952322509192627637837447924134750857170030718092010530480230389805,985430327623687443261453832859557588214816612378146124061439093585608239283642733881506273321,146640813828113442434526779353515728315287653207440176738473139172151148063108130452557231057363577282627889,46500504217519234491598848485510697127099990132066813124464303568828649360645672245695440710323135927748540307313805987362,51872779110134785843147704922967324093341476679611267431631859298400758244050250348153389220322347088878793381164337760,2608153377854660800894400332863472285480526480656876553854960223024126929165874834109667653470270388366219059810457542101280],
  [1621019490384729159784337856016088137012837917245605630003550287432754],
  [499074567809059345593,1525033408328782343261,499218225667943783621,507302392214400165,591777083652985133256,2599785377673287262,2599998063782160990,1155395777318432433,1164529017206430059199,563274056353424710609055,2690350982221019200,506660896043536603,129316134298637519,3068653760828440782,110343082978939099,109073826876849372,1915838979841756772,1044300605997672610947,175695417546996536028,2184433173562720465,74292861688099214041,2364858292587811002,1136713975566408181444,1714894697649222836,1904366763204827,2347619324893127355,1904571305270492,5854928687380586,130138207693860857544,3739459752649936,2310427314917246127,4514000312272593,597162177935257761,109040788777570515,4304267925038286,1345819829162702,8406070012594,2679452124945624,12807209036450,2913736667324,1318683899512308444,13977723643501,9031794068117,3592607556309,8407404075185,16376176820,1614004]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c74 : Ready 74 := advance c73 (by decide) e73 (by decide +kernel)

private def e74 : Entry := ⟨[2588672,3735584,2622984,1187972,278880,38930,3676176,2378248,2238992,1118596,1333252,67040,140896,364808,230544,1597473,27139,545033,533649,426054,34378,455],
  [49410317578509416890978048568882843267549632752323023293342409639,3184011964317329613974652128814310890049108952156101004242479782963,14704139344938423619895161489870170174937473129384456052021891456724910805672372263,52751017489725870121281443776428713790412545660243672328476079779015199030,14304628523903669961385595600559407757626631974871933223137728244635980667360,1950022095337087993565255722037282301787834551133898290715415067769827825016654678566,974142689124989932178207870581593696357644490458281558180743457402907471772275670758633072897081,61149515069154725512251499193671043530847185635157674639847419846718723252916857894217182808598028331682101,564825355731303297574846786060577639708053876180200978511293205663601831064125714440958380366032451400599489060,563358806746769000015340344006236652860923692558309241073224269124068443506534399618368715686310497975207335992,250147324896857275898258235708626797436586960300489589406914837741566878945815674909918720291405884979320888416],
  [204266279885553429356534551847708030221444771299792332239003046673820977803587870986056302893075680],
  [9840268446646742723,776668305775463107,1173698206068478874289,19955326320958682,1016935923083948885203,995411470655747779,129741501494157718210,508422807324706801345,848619169618950360,56586187063202963156,46965481083418536659,922652665609804975,1136839408334055698627,849110582562479830,9837378514683012825,2220496261195027655,1404714359012267160184,37652655456998101,2870635566554715259,162729651377384150,2833867894655344763,18651714223450329,490302222378918524609,10472350866589,425123730737852144828,866498616869028952,1210987517023888441559,1727622442726072,4336637768426649,3102355547827383,812136066002617,2086827850036428,4761939779062965,4268742912553074,1734436117311166,831096331710586033,2855723096161981,1137340487609146539,14528398253253,12052361411158,26453520536,5649230486,12083861]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c75 : Ready 75 := advance c74 (by decide) e74 (by decide +kernel)

private def e75 : Entry := ⟨[3751936,2531328,2887712,114832,1051176,132372,443136,3539976,2173024,2171984,51872,791824,1263620,1590018,13385,1573962,267017,528610,67782,174085,45201,903],
  [2311548269999235333245671537200441135785391143885076994589111,13874403863345484016875477901391380887515347687943490959212301419,830869782654985990025468486780288972441962780465612116985768193356989050443074358,15666313670800808613377809955657471968718968398422001334564173096582365873921722806,8811924898015358929747194824434694147614769074120566672453199589000702819318222213117952962735149,1396251996196382779520123354600428167040285285334808919111485085903240940814490050648625,42143892261018869630956821142340200202253883047119792225041913247640276060594,31303572600961743250057733397668265944010091885350835173932549113732374864687418920,147839560440987973694402495753722447504817737289624149533338489677464744648355121906488711750676873620524,36072817168154064419940184263478187635348163518921797985247357626155792827388774837931586004906609760,73980233750756868729363596278777248824381722432858820757043118339667246619840141709774349510431633842971514920,4688755940327317259880544],
  [186134845048590455591423254951027843525468364251096943707493397514620000],
  [166367275537158457567,4824816588506557410527,1386520347033125028456,1100451344247483888828,1127706216666676371039,306485554265787793063,175984812658022777567,1127581452058744370783,1373257335976325832,1183948927961553480868,3087091680559264955,157505915644703469243,272331862313893599,2582124059438643376,1805641664709560007,1303907089456098503866,974999026018623191,307236759519709377,129455773884583069919,1085062831943770811,389733282569404,184543052211814906546376,938653378773057240,2635778163687617745,758830515373308618,1736045327043061931,1407945971413878924,148726977755328,709189976721001663,37922531332111044831,323811529921755171022,1754094977980112555,453850110492764876,1835730778284217,199674834332789976,6839473035593392,1375978983631584,1138187997275590871,399511027318746353884,4656320360802505,5045274744500890,1375501032728279,3339327343332192942,15585075391,4339418374368,15818954]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c76 : Ready 76 := advance c75 (by decide) e75 (by decide +kernel)

private def e76 : Entry := ⟨[3186696,3227652,798722,673793,2393120,1245712,1746944,2969600,493056,2640160,1585424,332360,167044,83013,41610,20817,10658,2101608,1051028,1740,263267,131731],
  [724310770163036523651109447582403370689459,3115014702496302602267672503858604076071347273370460381260595,55907318025756161690156236504727255447176151839699130589645380633269177013,28100190836721483334528769708096702001621144124263338039993418505784604256643980460,29409218595037552787347028483090897836204820529442755781910533486717735226949639460,3311207618023297713695888421753374971259344580284010712670465968916547408570944177882555870909503713,273398234238087275906587402526103043979673382045062192110508676913547778364289144456698951029107299,14515477053475773434737229136757188694114867568953366058388793310987913618252900599467664649643083860785823434849,4039170984169697780074812173093759536415386447593944002307151760056375693027019559529327611901805851593368549905803572,476259813017428643978373086599991023236528996674940043625313867784008772619395781472526812722996318809754348,25903732556194338232535827863257619218231365471406234823731233571675451603365263273840228488382277716517234800059188938856,32190036359657078667815456],
  [112894678645123973616886198508014844548104723672193955163349477099555],
  [373899168359165214138551,189819036202593268311688,33241412145812832317152,28399087470603093239520,702475455834568356055,332980122427047912151,703106170130016806616,480752620846507434167,33685397444572865213663,222029964954706727136,1628030816833280110,1460542636340178363009,204145016427720841422,563800191358163046624,7087207022376610,690971984655444939162765,278347628188780023467,4902540234243265,668195154915813594,518982201024924932303,564613694932850116746,831799951894863539,1209895744366517935,595787030752202967,2275032179117452503,3244537363650767,6453132540027508,1663040199094481,3884122139856548,707618693258922,2291673106013403,6275148025219173,6900685803706,10605093510289,1389183701201,2788455863135961,9442636375690,21228228747,21828747]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c77 : Ready 77 := advance c76 (by decide) e76 (by decide +kernel)

private def e77 : Entry := ⟨[2686980,1441800,21761,43522,3207168,838656,2789504,1400896,428548,607496,3154468,3150120,329812,656536,131764,65912,168577,90434,2101666,1057377,527506,265297],
  [37823140256861434105349720964002116813417442995339665105651,92029386020721469628406499856882946015420169157281235839590702833908580830170467,963909310950641092790144867722294712083221879091633473737386504937751128753920424227,30266877908776220952403763298530545427455084861969608666335917844163647996779210918,14253532192060091963311277812428885509870468505836373688290817242919938886152263336136690977,248200494318295684784720279298836219450488346797879028118233726141756975067539312416936,112762313670396600952427488786952316361828429623173000595118649005077708221127661069948458260770,33179366127881154933184957556419363990762769005995429410048438595526875372206748160243526146104,2204647944755492135668115524809116734184039747105483917446508434216632492273582371587714556814822705825,112206500717621299137545830731403105397018007886271173559347011638463196777793088389012877664234473392300,3919418731109976245391486193436038151761556969007448561660649089907965989399643554165659325811703581282,9102848811190487124707715919221490629630089937654842699551007410317125379237423368035878236527965481879840,17587951242276],
  [444559326007929210921],
  [499182932237500376761,647044163846454225112,1464635212292782302,602336058854954317534,324515324971531992267,416587267596406573773,1770064825762756320,1138961311239034079,1463009227585427178,993826657515707617,749928728361655913637,1176929302096186589,1680453466311400637,250784751101112209994476,1265278153636802745,5077711828092572,255654960832381433786598,2079446998869650097,1591756486073967748,1551225578655455,2192863890296456,613725287667011773,2330346618800633529,1463010467086184682,1769043928548998384,3252180121862879,1907807449596658,794232186227984611,2094535597351582918,1302325235583339231,2132115803789106780,1910562410272477,2473265262137521833,224055314180816,1239179296589494,1840263594045663,1263868502297914607,3455027139153135,2893383387934412,1376751271897820,6205433015515,8890081942768,9920319123662,969089596645,32100654278,22617286]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c78 : Ready 78 := advance c77 (by decide) e77 (by decide +kernel)

private def e78 : Entry := ⟨[2752672,1409040,330272,165136,2637834,1060869,1675392,280129,3489800,3285124,80008,1623044,2491488,575008,141712,2107466,132422,86537,528774,272465,2914,37649],
  [3163842939931424284369972270588581420746529911432598768851623,1170808166983738663837387585052448620216977441601950911312688716491441,102926265465319252392654808858866336831240960803704935700160602272071596723243,893341473367790102410822910143963092961451995790746738420878551778,209650242213525574267535537831335673732916485313743734959670397381864,136440279863876143770968768515803203422012221857573235850157455213861829770053488609887458006273073,6654896555014007373208904666194154557689559226467389346750979382801377028001959008,7777095654217679152799964548802558575074147424922155596987868390102466030749412686055083803509704745,973446379368469647909853777309200966660430097582264597105510483416504329865708761349004938866542636,293281346590372590637089002902892359905090627823455197563336595303757396882021084090359424635562240749742440,69727131609385573276259280063350057153182949941356213502715081196347409952020305307540628190011722030,8613726239425323560732968],
  [3016153142871449869658944179610175185445941291996269651831152],
  [795105315063490701444,1500589238057237157,897357332314010216616,64763455226634917077,74003891185604473568,2003761214160399560,1787586507365977292,924468085767833716393,1090507362460001151188,19241038917317538016,1157967330842816092,452016944386510034,1033061982750939815,939291019556206804,600746702420369816783,286772902314685336787,1506893718888774922848,704572289634091702,20096075505946287,2010486969280687,2080849271003305,1321866424422723530399,2293575580434612428,1552039479689924,93986277706510553,2964507250983083,9020122120396,12904083146,21897209027,19719363]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c79 : Ready 79 := advance c78 (by decide) e78 (by decide +kernel)

private def e79 : Entry := ⟨[1343746,721025,3670560,491536,2107432,21524,1761280,3428354,2772993,190468,2557984,1578512,43424,332368,66528,2101833,1074186,1866,533641,264518,67781,34196],
  [347015800339301256637953525808076583722874950455022196201,469564967989572029244837693927699399654136097607864364051432,57570920000980020088234495043850440050235780794302682004964308430651256035381,798257662423779974825046690459856710311841374697176068341894425003177573078258028001,7294482643660963886434922382130909272514330083823740379259254236770138811543699475540261,125264321279271271111385703385579708331737049027174031539683227853004456859675283086249648,1107133784102380272913899474498624536469425504624910024593135139404405139342632550307058572337,1902359884953151891591402635143163061356355341670129672654418490542080063584963666223321856498730,9091260252262991910794916564293594710770588092198423050607879016575663588217688228405857159216,727526025485436393037739225426548826049174782058999944364334762869324497065569757436549411455588662817804021264235604009,123867447521089207868514621376635294258200560479769445098223432925562203138884939149206399531777129570583469237276359920737,87194659608017705359345704],
  [2735353663930018573164949457576581197986049431856],
  [1915695696373427372,46315479279768536792,1914288736769174650,151494754735576453578967,20074526602773205164,1429201592614944460,975562600474826930,120463728294918684885,1426452395335169224,129401761260210849495,2437411217679365267,490761745545619139,921097877257012957,1833945275102341,1914744408632234682,390336301603031,1914677070530112587,277802299350018207905,1840399398761678,632409361245360330,4620520601990245,1102616873045663968,2788801188514476,1209433805606964428,4336839761140931,2497936948893,2824896330955,6065345856850579,6068395641542,5039623025881,11228258803380,1868768759855284,5538134710,27255690396,13662360]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c80 : Ready 80 := advance c79 (by decide) e79 (by decide +kernel)

private def e80 : Entry := ⟨[2949152,459280,1213456,35232,2629638,1069065,1675392,402504,3489800,3187714,594564,1716232,2362464,84624,696608,279116,9539,2115718,37251,19537,2916,135953],
  [86042643311061879240984851480582421962216069878524583,23391469144538868799373354426727506429801478767748862181216389799,37371371676340135595650955919049276753552524664962964219739850799,173436333939701424101139585771229831268088243841910262484724769524633349795184,15503770575991615056768458809368313068315531885943989516425472259047250698043854822000,520464661827291789820855602302554958035575283981808810257351925666543059928842395662234102832,29027655580086658143349542438475054942682685550988277480888767227009408736584513578565504356,4709002684596937912352829237683219968138363224468927381814337654466894135799102214078974301592659842292673480170575907,286197249868657045797404694261828385345474275352482873688814404839901601145595604987096939556662948317226,116762957363032918017663263838856562241056003756516779235379117260178371779969168205871520622886,236263599707368668049951440322637027382702372837929311271490572578842163921469520155686767100241825912234483329060,149181472699866126459846690850],
  [11691969393507811714352177468560356118712154982512],
  [2401451415680360061,610549779531033776764,9262505046739067098,1949398678962793142,199922843730162908,132616097936821190719618,251526336327385,1914113295544292513,231921034128604825287,778958387809939646,2229082947123861,995163873300761292,166508817316651281631,726148157146982525,129279846797619878,1767690588982988,2851954453158569660,126668083500233437,36288171594296484,83789304509772678846,604348109126864,2075851381496905406,830462319096604889,582717391584039040722,1913902190239450777,200309251035464407,7156475570971784,424968389986974,993475227200355540,247264797607614,9099828795500,7305740432434,2984465980054,3373973681281,8473568882285,14630791302,3232792784,1063575]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c81 : Ready 81 := advance c80 (by decide) e80 (by decide +kernel)

private def e81 : Entry := ⟨[3571712,2693120,2768912,549408,1351684,1115400,1663232,1609216,2136160,2429064,290976,409986,1181442,2229336,35916,82321,164450,79877,527889,262350,4337,8967],
  [4577075476991028973389446492645712238230191060599215,151888973764490737385806117703387227714263950129398194550016403322191013,6113049813838957426264141617545524157349709303520329038333095399330508570650754642677299,7771510476357018810186926622343754595431600090369598512541918322986971051194085980903981,58302831519669076700979198756911506242193269249857766460380091094730816383293928380986,3161181499639486338096068830191363821269878776804004985226514569943769099308965599965469722976,543533213124133663500371672340282659560553699788523912672394286152102272864320852280867032014990220849,8891821350107655563427360397365312138237172815153916875364553493824944399688864933744538019455740446214689,42574016874689731435659193425538963917623075131478280181517852609604875194957344639881586527598538466141717261719050282,200712353663016019778792605020498098788558591657970636423239691465679816979428300526562601744568,28634606305081861468830880279790752243912845478955380382922139550160067796371677748800977901079264691702133377376,235837256011442812428878219304],
  [283592801253017505782674446990246815202103800563973268675971314582031830112],
  [1589606798830133437,616829276772998351,185406869535716627678,113532381095145296061,2221131092633897590,434885119901764271,75376584059514868418,721231263358276155069,148045331324727806175,1136984966567671951518,1201228698200798,1136769499947305853077,203816881057597843660,481333765728513370837,905912797625581628603,185588670975668735710,1825695931085384282,934593236354226274005,314878819000348146380,702510641932815633033,1588411493990043825,6136747929423006,223418731375024234692,139184496854584101080,296070310177024821974,289823933482498776,3214793235302067,1626509641857504686251,2131587007683530941,2401732616440594108,1589957540214037708,2852482424770185877,614428546149757661,1331324686022935386813,21118748150010079,1645135824854763227790,919755072559326,1202330357311195,927257280469169,1913302606259521746,3948779797576410,3989882772987039,1068476486214347,2059072768048194258,14116114739372,12124032658578,3385346945528514,10471693425365,3102433138223820,4967841494740,10466705900235,17210904277,31001799]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c82 : Ready 82 := advance c81 (by decide) e81 (by decide +kernel)

private def e82 : Entry := ⟨[3276866,852097,2752800,1376784,42024,22548,835841,3195394,71236,141704,1444112,2688544,1351968,2642448,205024,200912,51466,50693,2102346,1058886,529545,272517],
  [3276386216212034516801883734357047061317104485022797591270673590,146425691992717988230589740682601891164609131511593347500,12103596034203962667843156696334999318138237745342938582131892382247465,59462000089012388981977540193334915467574731125109083717802918334129425168300896418437540,3429673555168004271481707121989969043057598235090384833747066053319033260437980110598589554231422921505,2089891746643294304828560809943629128727437257424298833404031113774447189401112287688496666921,16169847275925168020038626701459481915968874386834401419098314907458160315209125485997132337,71115981895176266345900272091121982483079187865622101834126208293882837662776540500277558456986888473186,2081450951364601891586108976768409558448940259616084721365910618588141404302765230817377965943822945316,8823494422344702145314603329761821881075478987083586719947840047633337071885856347104930429343786,2089995789861188884046750698183021847551846124912077267556753660693819718899719868334566165552],
  [839220587850584158480895928253087679836809250109601068712073662449960],
  [1353765747098700451,1353763337223577799,776297513428718006444,477901658396196520408255,1016899756230042763913,832325390461179052716,4768683547372205479644,906538500758994045,147972879964206876884,1119716893170437324,610565786561589891244,694118888880050579085,905128783237968587,815056863976001748,416083113141691035844,1371950695657597647,989122713163571230921,3105527396705285287,55809371596728022,235493212697755354,289748822948933820,1013497134869418196,2683448074534592,2645794250374316,2761773469646506625,1137745028244126,1230619962938287812,2153398206679,495702055108228,4795541059069610,29401874610,4011374180430,8192178]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c83 : Ready 83 := advance c82 (by decide) e82 (by decide +kernel)

private def e83 : Entry := ⟨[3481600,2801664,1836288,2263072,1118752,540824,3282048,99168,2125956,2369680,122948,1655304,819536,657153,265506,1053834,134289,335946,152069,14374,34901,843],
  [11124600456404667650024818981103123837200458848965215107285183,1554894447828387617340278714402008866519114032621124948836304830343503957039,11170813067311984277554650659250274491420643842909975420357320475561860677060909,7992200417920723090270875402326150652821859426770694827077132506622069939591715819768878,547161179364506475133888661618029955248042972569725318883642436151419835808901909605,57048637838640102630218237983934139828794993316445485595142449980006237088434,29942959814445541639996633458917121388768640616428998457590890779768510587787213672827456185,32283710824886268666245306277817291319056827452868876807078065691808695899174802762760717732401,146610335089005549274177102900225668392861311234747047967400470994700853766057704512820565774571342473612386,490933153557983711343569633901517950061152746828933863488283922468079679963314637407316063224447769128,9547491411743231256905368724487652688737062145541276660236812059510635492569688039911983932727138733887297393199412,4671441626995758685051586656],
  [3593230101552183314159038630267653260388897097295942955607989621197348216720416],
  [1608182638567548082,652226959771771033,55740105451458267,47787518607843631406289,2762584841710243915,333903892317118210201,1269951653308126,56063488311733362912,55990268728508261600,1788823190574764107,56315446345295052512,2708014086502814370,480971537874353469143,777157589103844574,180783369782406365,1302254242988392644,1357639398375335027,2544710827429563,388991499647531428021,1607762762561806485,2438501453512102568,637237798632213205,1408332092224927451,5888666332090581,2113467742856462004,2651637789562549,867196449353198807,1788821540652016328,651056787039562976,2636449967695519880,2645100750801117,2751899264181964,1025834155584839561926,126704504433126109,9579164966610,3917521276702395,1693816364573399,2221573323450568,3949681757475001,12330065500789,8063956121297,26326386328,22836462777,1610959]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c84 : Ready 84 := advance c83 (by decide) e83 (by decide +kernel)

private def e84 : Entry := ⟨[4063232,3211456,1597472,2396176,68648,131860,691202,805378,2431008,2139296,283216,1057232,1705224,461316,2262148,1131080,565522,28769,9609,69829,38919,17163],
  [1713947882579685966251664957372314054822347896125530388885908205634477,907886809599182869162120469809521449071232349853952104721895991287316257323,7013697943818396194749050281212751720536753642624233302170875706969540659,1752760386437604086258626285680078981167996833892014918962794733922851145779,4011671565350686366514242498053465718597417219118090011276881971357651682580909612870617313,22505922194659152057543949870436526889267608666441003411665101746651209585623470549207383405927864626214,246775170659920998625998652308948576496321689137538897722803538407897878082822936369258,867337584507951605540491347596919748005424475525281055186246549576139939207867698237006983608354,2154704596138253806361806349560022701548760539387827034607807431398591550848286042556072378285024814438760,237603073088930044021580003847442962555707193884153954221715973585730103535831130003535307098548,122494852247766198120943892999962069245997805694328581175078111407537202840686829390501264994639846891314184355940154370084],
  [1985589848390457553653875257421757073119971666681590173145276147690514154071575313386288],
  [222317597005286823644,2365246487024166073,29851700093589271581999560412,406717456051704506021,452759731581069531,3339398123459235491,490247790776892351193,452864460066236635,1698714226147008717,1099838255456544651484,19405773386001508570,601099321707917222137563,9657411493406257884,1859679908680512726,254070149763648220,401676016938485958,1861123775745266384,785286076111551,2653863551287474363,897320951533408917177,2743689940416370896,1661523176348467413,2150447960613476511,2744041437187873463,36918872513018576,1950808874283223197,1319251183771400879,1128946808488668,166437180617190103772,1469531081980467281087,1860843190917077723,4196649056647381,401676911903845031,3339785909074409594,544665304466814654,218045128155161820,3317805473648269,5327231149982411,4199338921237151,711473309223583,9021195899065,7094097218267,5289019101202577,3037516366555,11023710472341,4422505409177,9168834842253,9985952370316,20421865171,2944723]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c85 : Ready 85 := advance c84 (by decide) e84 (by decide +kernel)

private def e85 : Entry := ⟨[3170336,2100752,3670040,98596,397318,524489,2459680,2270240,2496520,1998850,1392770,1073474,1671440,854145,691201,21192,144456,82832,10064,29220,7685,455],
  [169916881313598753044152156165340760358691970313730539070375,45088111024010569459904209513116660631655222852798526873754366155960,5594557881921771706345595666013431437408629514723325621494459401342576,13520197795928704750729008573049434243924773506751091527816392307576432,3285887693265714475250486287324921986954221021816446956647971734258551562182535317606,13626323865869713403286583135342118219176512109813856059375040885571301042213,68622931652980684766239708891931285938161233647246691847581353524415362525970504403281946178969913920035,425018083114845502139934453745195936277402399204552390000724604126486434114758183856,52630122954874038319514401297325778977975788596069647086624564033498210671715269543054060838238160994,768997045980600408232550496091349932227349697779788707505197965018300034648846968068317027384,25904465116910353317865021936635688576470056866494754245484390845045621239947297474371079122656606297905915854556406900776,39611670526658979713386416176],
  [11072581722054876040129363701998895339460237861],
  [170432357535439484933333,4787111008612582794964,9704925301716239035758304,9351589884928305376,1016881917479036176577,2834466443691837503,18989402146518667993,325925025909133996,11172981271072445658,167339209525229853384,650745020066092243,18086007572117215,2963759657199297,1299963885134906060,19678118532718288,1173511123525506753,1839061107108127497429,10143939597743255250,2889354478084199555,21928889691225783,3807424095025877,848484216488676044,6277553344787570,2112448218002637018,5711576500820609,1272022752124125,36088200904401,1944164211137681,4621411673496208,3245915379688129,1841845859048096,10055867214935,7444934715569,19612348029,16559741]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c86 : Ready 86 := advance c85 (by decide) e85 (by decide +kernel)

private def e86 : Entry := ⟨[2957312,3411984,2768928,101408,164130,1049116,1673728,1478912,2640016,2364512,1720840,401736,598658,1103873,337156,2105560,151625,68756,19075,5445,9442,33543],
  [48685279054291916155875771959847626678626705281604980892079,1632385780160148612067648929977782181687451187680119608180825152225,1608266597394905281664507682391622961874806497977063947939925885155190844721,1723053993307174236598909611665812725102451382036391114325269674626342,60228188280408800127201439144420931629598565454218507086998327004880498263845825055458,3339546075927544209903027699253635425319985953342604092163939345931328756738332852,3584720534173746773222968249570051381007858031890638977726539721113516909440541324919123234,1934907675044864985326802064792539284480952641835686494061614594210141505397636072296671306377192423490488257069,4308430720391293452207185430603332879150333125747065053899046430312072443092011724435524799746034069876961447397921,143492369370617429302797425863136956713135564039918442612999036491291835175667026284988600,264229406451604562625825140470814935139875100643739406439544064113596020194173236521348143123053490507163568440,158453916621479354261742749736],
  [8590165815024161045693401432609263241287906153044117970927969979500642],
  [314372162393008602328,205296916966269576398,545879002986867349154,42787838407251759812270,370127042436636954838,786063039801381448898,80465384282604172545747,723466992685224671,668054555962472638,185011649608809535678,1416672436607697,269409845638197227691,370470653438315288765,342242373610856356064,711475453555915,277261687899090687200,2636060253102072499,364060282679004384,777654357111173855,994078937839589074,794822955347576537,7121633991219901,505921743304355529,1410350258954964,1769225220178865354,382004655640890070,1520504504153305,1555408004568646823,5961513393208958,3425143551744224,2752170085648092,7651632116434,1411453902738144,7244009786079,1093475885190879,7297626046245998,1094863138149085,4073117293267,10475308887727,5935260822227,5800266448,29677632129,28895396]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c87 : Ready 87 := advance c86 (by decide) e86 (by decide +kernel)

private def e87 : Entry := ⟨[672258,360705,2506784,1671184,2102312,1058836,2711680,1478720,3682306,3420161,1460240,2720800,82832,164704,37957,26762,137290,74885,525958,264521,1960,2900],
  [12304908963529750945909236478366229027648590721804409517,147096017984542215058566288624202427719862520866303651500,12184342522648305372122279208461791271724572889130230184750146895023466,14417517301717505427068419058120620844338243771903255403484226117525318541092,48011999332014538124887642035656932626867597048469879143531375705238811056991539221957738,3334320120373950985129943422934764931040688762672029270472598440723456926129912195293784744,31493527819672705567572114438373665063506599193347468555220649159559458882985252,644932985254758233056310957467462925723258141549322743105424821087645743864135197369957077673901590341876768125109905458,71601962278891254961115911516491147514416294292998656253419484757331093678142866640998019595779964086320,2090438957192893802181386193289078968169544424850733277009402689940725738082885931067223633330727336271547313180467681377,13220828135892480857749982557622352835844417691387540464963426660532173648211533351990311723822455263210653828820855096482144],
  [48907210837115938784419535610994717641097545568466539409274053079164457822248],
  [1446830955904665672,1160148692126966870,2040742882300188275,1644987758436212866,1460722321759006154913,519289046205941439042,111529786207831151324,1506821238669409016894,203907060321369293012,1395726759720780328014,2653690102914515619,218113431953793236,397974839470634204,2366444475527256713,119288289352290398675157,36386632122075852,635864026640877732,573024132737216878240,223531525891006201376475,426531603016567539380,601288087650473953995,325041837020375762,1247664410937995068118,2076522020231753947,3494342588948617,813606456098457439912,1156876270644811456,1444329566146200745,9261234553681429199,4622580565455970,1234420073054408,4410580979701408,1444435802569659088,3103049855071943,4421422466697,8136313085121,10060697748653,2644897103954634,4130067934896803,17589932734,6206646952139,26022574]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c88 : Ready 88 := advance c87 (by decide) e87 (by decide +kernel)

private def e88 : Entry := ⟨[2705408,3317760,1331456,2262048,852512,1060888,3018880,1163584,2631812,2120720,1647112,1442561,98916,279842,139909,790666,136337,84042,43092,34129,3238,843],
  [11010163344359137610540822701357628292993331255947737825471,14766191575534409311337997961685249611643080377037282117080733350239829230893414,116003676126455615344462890563655844492307965373385855598621508685818056751330,7355555081997850816868068514368815187760576539787258747952335508470489328824193183780014,5792324754149976394515231177233248708272482491013146405208897973261138796878133,765844358537293014077358484801792814564062440460878505880612205465946837945260332885875299,1999407971369088708025776161368343691142177344096728705537880626838662432215517274207999200733486,36632243468918112611210513513792081787223849326899275581232739899801484757285715718111245041406265386,263351827602488546435844892582654407466698300418980716393309959189554446171680045665949196695701299318951787268574376,7674634754637543809677725800517468721789848431221974702071022891584823689748171027556874151243942952,4600898769088231499887495153477986759531189948162308750259336476541226603034862357989557444823964703681794140454901696816,144229695170360032574020175904],
  [1682935690036695675200794420783569845733536189249073607650136655527000852520],
  [1554176276530231475,194165638823829129393,186996085720152357035,123816768128577497556163,80522476277022255565489,24249694038769747808578272,145247018711101662,472523490517483364572,453264373646741042905,1275425726795912681184,719333925902289131047052,1554178406833484979,2636342078246784703,436476890344619599031,1975363535444186,38519021804333135400672,1555480916059528831,408357015085149103779,482377367257411838685,903228277278736090,1501824060767149728,1746700968328986434225,2826942795262164,2962801336327376,1011774752595451097,3738299271258331,293455972369106,2685375039198417,286983708032708,3393582607839599812,221851130848456828636,384930320108026031,3231453433711340689,46263478489249853148,6594419522578574,9444377792190,5935928245984,286377428750553,1975369281660126,5935398449887,1554600482670452944,5035729708255,5786954212063,8687109357227,2928230723046105,284921857943262,10056817266399,29416033476,18655940]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c89 : Ready 89 := advance c88 (by decide) e88 (by decide +kernel)

private def e89 : Entry := ⟨[3158048,2639888,1082408,590356,425994,458757,2795520,3493888,1672704,2377992,2240772,1118786,560257,345153,172674,20820,10664,1066096,533168,266570,133509,1731],
  [116371378961219542777703124561586821982307061985298871115858855,20774782538459483754510728447606913990660574452682065149782904465583319605,790188263906233252400436323114145634482773796840294938420700764262165375186285303985,15537937840765548889918654395121366270975633201647445269568836998034494050441371225378,266479980086878288830157445870149853204640216162891867080908114588176883026697354986381973784743,437495073222549848616161599993692669235970970125383213081704325330977977113124208,542605098284620053959655116747538431027908730509429661388136974748541309188903181152712178430318641,29268546665791147595484620988491249684815844245215535058655184312465822132949942496803177024624,1163685504630267005814639011689307832290258971911165239185369967716801230592500612451470323380662966314,2002725629271021187723555179947982677664471099054524163114199688662134328157380689472052,73390848962749018560745092749251446994598550224900947502074206777063545043369048004082791665842797973490212,31430918384009569886177392],
  [834455806314730639903712581281319467431274112954315195376],
  [592661199854701416615,120156637584970858208,307022067938184416,157200939225818362051,579108807286261456,166418673913552257760,398793102304805596,307912762294094015,2635461843904681159,2057804754225274570,3001146524614763,1102263871279486094,1357040988897709187,222339631839713756321,157846179711918085340,1266053996398048968,848829932654402267,741059112295814368,850167295114297030,868428531039291098,314912666298085645524,352907989688451924155,231505154158352772316,157646019741611281069,5252938568655072,324997541103321,1660610167230021344,199498088628455120,543430485374751932,885878745984471264,312520126827935916,3282205852679904,627077657312,884847298050265,3704900544945365,14252863693970,621993885393,8216441051,28933847]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c90 : Ready 90 := advance c89 (by decide) e89 (by decide +kernel)

private def e90 : Entry := ⟨[3425280,2850816,2238496,114832,1311016,528916,2405376,3801608,2117136,360864,721217,823556,1132640,1654852,143625,1051210,13834,279686,133713,11426,45201,455],
  [210460627239134114712425009249049968009861127961121910955147703,13469480143304583341601726191471779752134406331900269946009061995,3591311925314657654684247527898148967508204153064342923985459319503003353942454,1032098372233720500890299288182079300215854739981216678284708244050305625779310562273,123496440166291201651586090979607614653406601419243920833072823883634042053940250370296881,15429092110023842697502775577467057423729209573208001263032820192241538847163488550,1013918690038264127543785585896985695232528948842460955485592924247731755538538529881787572,258288921890198102789525793463969202049138132075882196543035115987076571354396933164275468833,1146565647217963890661514043997145372998557180301679416233070962356585200436075151286380708647845055564520,154592582201648339827086849640340895386170613190730389875623858387642898019972557305283115425073700,69680089847759665202211697773071109584908615179146202514324867593560026834569027079836226534997831775758484381321086830688],
  [4757955492577912426250657185788487200616284259602518786340760936672716292700637792],
  [1823405917871375042,804024278853848713392,684624841610070120135,73435574575928540,37437132210257892555,5641618197343943,1478682009257747223210,72692988717938396,705352612828187762,508550705749641740988,18520180822317565655,1303853045160787083951,993581200552842440,974822346770452683,52371407635933171650267,31588233000080874412814043,1680662925965091003,543998522850894515,994358485583743151,1137523697369793205,185135355526759923911,564018360395590854,722853017376235001514,76008094245945024,164250427645856970,1193850645775188670,656450817745863622788,1427091836092056697,561055505787723475,351752851433376259793,1062486863355099,12123761350333,6522744700475031,74529040514261719,6980758944652970,1059335327540935,8891539195031,1174676471212187260,703980625810246348,2220533921363612878,20164925820870363,1192972409413653711,5103922508489,2679400755441353,7715275231932,1738274606282,10401910975686,16925950681,19703513]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c91 : Ready 91 := advance c90 (by decide) e90 (by decide +kernel)

private def e91 : Entry := ⟨[2155008,2167840,2301960,1867780,1589536,395282,4128768,3165696,2396688,721281,696450,569504,1198338,1313797,331921,68873,49734,5732,24936,3672,12504,455],
  [1547279395122642461461358610671136808741587049791927,24801379141370013359711593329213973121580465682247600565,412907575153422292705821915858120674446103989961970679272250084,29035757748662227990532739835862585317724671027342242504749429351390792884,66482840706160415544063055616082756378493698058876209609317611290669635328382890862013477460544360,250569042809118502271499725291957630433784466491065363728584078588372410464706560391599802690614,1197725011863470445626102245513650280642295640189589105356594880827985739440607160293243051844401333964331607542117,546295356749563500196114858392000098442759848648795763645704829942309281165109349616206406856608034,450918742453822025058794070470578231326439847507433127136714233411905115236372111437126840397752216430405892133,3475158612785671079535773623124659583811134952439087986690239137152814700534122695999474720180258,16724023063719357843477362240481545212889299236985377211036636632602498916977901399410082323072413743259651391733509496653664631856],
  [1092321465877037028278337557995524474524358839917653968497062963806798507988981353056],
  [28356571679845358807,19389063866411222143697,2220394149004469360,9472674004477283508955,160911925669056432392398,28356320640204905691,14454162873160758557912,1405616735077521964158,9472619783778803229404,757978172240157820081,345601970401929256068791,1374771026080337619,28518631038470954194,1099982158372322769601,1374879121817243817,84257082464600128718,674840486501583773885,952662170983236923521,1136769358521676664989,1017531351238207366325,28917412639242291399,362201011473422990,2220389268303419553,2077157194775196882,1305549164857556,638217674826097163988,767581993511148665516,2383614312348424334,934468156460949350017,116364920585924,27743624939875702487,2023045280841944772,74005055241601259219,2419466431578521270,1877802473390672072,1101352307424300213,253262348008832730,1220752202485458859220,1484231530442939057,379607988311255763,362163559358602449,4689103030882003,705844086906002,10811804319428,110791508197082,9236760294583,12465479664851,1516940851241682,1786986868321316010,2227502114954,9512020110465,1314835526399669,9158647181017,2551889816792,2158394948293,28478323834,9261847246,26545352]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c92 : Ready 92 := advance c91 (by decide) e91 (by decide +kernel)

private def e92 : Entry := ⟨[3286016,2638368,1445920,2689040,1343752,98438,4030464,1052448,2252944,462978,807041,319624,2139652,596225,1117442,137328,25192,557829,3668,140362,16597,4427],
  [176427690376223461860226979863641427572817665979281091625391,51381704598844814148229048225003439617257677670077396175275,107676061655107830438753054327261962536085253783325725347861206469865,967464331242773944900193839141774018494217544585402966504582441663649938024913676208429,32570019060108201966520883392406135713866866309790255020901076996104798759152,17735972743069392139899636378686697453971683508053323666375232173541047545607316372904238406532646193769,825837257798635683548935754186801964152288235610697669139967749101437898267888596929358961,930702370505620482098369813620636656810809454166132576083875311169639112747084966722093314183197740632613,17551020396340752230019029287099178189623115285695601721954299897217769269384580189996373835806745362443340619094120,513348201513037704650206169105096663817460003221641538479579969701979533224434951860000153139075497012,27650050609061876081372018625703124883409629021103715300630672540142622152640117617623256492661308997986753659525016688],
  [2972465575592343240072633529842245146317078161925783898700815332301187988828703861925984],
  [417191497574951122,415919182745803792604,2365209863436940988,777489206875494365885,95150077055237708901005,417192943099893971,157212572722836383450,212806874943010748124,998760313219400623227,742964205095688739530958,998237223720509056716,1734706254097733775,101872340987154379484,2726802678105296503,1275444303389661079630,4618725854097091,2780846218164871799,351951679281067799711,46261786548351902428,417081131151489244,55848134643386064,3808111314696411,527556279840394768076,691069197511903921,1805003801559399106,3808933774443732,1046988454379760347,304985179168233055452,4900483502783161,1084674844062228187,3422386751371477,4901445824764606,1199800761277654,382500120103590094,10749244154064,6417603235203703,370110439130573399770,13497908666521,5038269865626,4336707412225724,4336846193618094,7370722875601,11304502481,10084229302,21307587]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c93 : Ready 93 := advance c92 (by decide) e92 (by decide +kernel)

private def e93 : Entry := ⟨[672258,360705,2506784,1671184,2102312,1058836,2449536,1740864,3682306,3420161,1460240,2720800,82832,164704,37957,26762,137290,74885,525894,264585,1960,2900],
  [12304908963529750945909236478366229027648590721804409517,147096017984542215058566288624202427719862520866303651500,12184342522648305372122279208461791271724572889130230184750146895023466,14417517301717505427068419058120620844338243771903255403484226117525318541092,194709088522434822976417747188033437944607402429217190287073761677344579956367363178,1861616527129166511742877427652718237568428264591227981746996120824497924488990877682529,2015585780459053156324610245408992158368607378571835793750182751039228041018890464,129223607408503468723737308644781940366457427822756867604858440375921588059158490336797070921731140157961340503620338296882,1118780660607675858767436117445174174434510875245464170898575951015921796655075401732959547211592894644,492833141679302826630501432994564435235387813664087079902479744604365047734543216173278468883470439955091665755461729,54152512044615601593343928556021157215618734863923365744490195601539783263074440609752316820774500087827217301409331377268476000],
  [2915097558014596596907686224393069758973623298313625490717030386657320],
  [852144698864734288,998019105543988310,453102101739834281677,379602584312015304355,445520999516413921968,519469155693861578375,227945303289744073789317285,111603151260243801814,281223319533873395889380552,203691836005337373401,436585155130467856597,509686633890788713088,1691415026486806589570,573709067046399314057,94600516481646401686,400865744389983917,1358633811642869112370,145773191621030620,488329065998680281,601089643805246852812,2473614218846067825,316049897569226621660,1101170252765307607,994746684061834440,46514411578756987100,849854003025082533,971343277608071913662,283942808716879599848154,72484213950592730,1659878323324613,1872491159848648,3046349002414,3775056003998852,3740087054006458,144539336531053267,7027909788330,3118845463207,17207988910,28119726]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c94 : Ready 94 := advance c93 (by decide) e93 (by decide +kernel)

private def e94 : Entry := ⟨[3276866,852097,2752800,1376784,37928,26644,835841,3195394,71236,141704,1444112,2688544,2646288,1348128,200928,205008,51466,50693,2106442,1054790,533641,268421],
  [206435832262022541973375605301413262345791815855788232258115758,532099237547997090969733794405534287784776455727913,3266414394113386304944054865326450045898385710935942048866789421,5320977441713860239797217951129597202292285449944768308797364238279984637276220727925029,16538735863195127896006658786702749688633526689625329936202572023410170096794197201791428661,32652569247289100445769273168109961313730803005623371263537684494628224416756214009958668585,341536944266821955575135611549587561547432776278560418105391037240180977675127255919168049,2606796993258895694128441111064343181179041603136257592615048977537037782530813341231437515464917592118,32522671115070287299353739327094540597727761000119480494943453936629173591503421027073344284869938272,33658960046175774174936688384956519239722496251103308161521542433510404559819072010992425002,510252878384079317394226244673589318249962432839862614149598056741064267347386951445645928],
  [26067263958414275927718159026121021764257969236916624952895370062112],
  [1353765815829482151,462576514201887267511,1353759352047898314,416965220393134374608,562750901418200651,1029464994370912453,2257477857637334092,702637584191282767015,1931419814313923259,1317737019213169315,815024567165969048,721464253376229343368,2257018811136920214,290878783743387770,2680978757993645,2789139031097537,37123709817050,2683249551231021,1276210092751040,635249570414806,489816326336876441775,8753144469146,2259582298645710,5045379151444,1241033497970347,6099775525799585,16130070221,23942861]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c95 : Ready 95 := advance c94 (by decide) e94 (by decide +kernel)

private def e95 : Entry := ⟨[2902016,1277984,1605920,2240528,329224,16582,3417120,2628128,2312196,1204368,575568,1058177,1392776,100936,5921,2368518,536850,787210,168017,197765,6726,33225],
  [1035796887797078164340094465405558344510312251900574216459511693743,169917599015981528088154410189630918656229112934399059584727188737926392998,463855172934552878797332571542653398198526333813847464608727225231855227255767744081447537,3976757645820018029414331345276638146208692117252086782260586091144529481347421629860786882741,64307970190248890904470838611923091944312237605637196554289755115000838329483397423630584228,1923009719214980072161642144808513624081807284654038845321835636047402421513612965607484566632,64953487006361757954070883691506384808921175247414896688905644086965910669844256542368,133497264350073005949766321435159730438140867617520676353211162579753910335538710067196666972969,2132232842462188737922962958239129026442976478221775782894220029780793849456411590606042212530014300281448,16068467179031743115219347469219510482307213869302466829210419823611049650032180377922468276496496,2403737781707610855199155015256145999685648165133020916587820794091974004733919752241061318103254452609505979426],
  [7964831122920591000531436590965976993382045790170126642476847826737178720],
  [346157005164052695,1446511407136078039,19065146399933813047516,1016881390125385295579,1524871524070196802124,18789761077007681171,831873411123023485655,4868597640112759,2010611505790679,1305749534376667,415936212060263996629,177229566820382774487,1446512853466293951,2454825764528353465,671268531687087,669073667937630915,57709947645416636,10467779816138,6060878662327,720960130243389386959,3871116167862,36737586756110007,3459432420544695,1463645164460099261,12534333599877,1309472333073618,37157256746866390,7852416601301,4903647862328,9439138833976,2860056718407889,3942799460524,2277683271258,4411085337810,28600987744,9728096]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c96 : Ready 96 := advance c95 (by decide) e95 (by decide +kernel)

private def e96 : Entry := ⟨[2199560,3932192,3276824,786693,3620,155666,2644480,2404864,2231816,1114576,610576,303440,1180865,1640608,1344608,673921,402945,102692,84106,42058,29190,455],
  [12632642937448852800078956915849427075430127661629184776796522464167,133825700621593483933240436870470121821624013298975616603497415412275,5228129728598826641986105743445359114970596639551883473658530457324454,80154223770014357403498152302711854656698616689024549647441546070628,705955860889617033003697500571346188582119024412788422967267666986646161765641258,64346944550471892802140686411929582863543607761255122974946894900675132995812950272234894339251236,954115482701616903572170052537954504690630085500451429636936484865037109998618997577943844,29142511950113934117974382962654277089959124811555212211243532448206293432,12972169288561058617385681023088894739277475007859305459738287101847362447942511710356026558478515825753331936,1697797044885744809912957581364397255568312777053759039943374561259377407826666900177874787164741930732648,1395457497925138282019581587717245142630457764453224651271900442378603185678922817444014800851007859808],
  [1977819132525913518285758058480299957730256769193875038533065558408782581848181993261616],
  [4768898520849374617304,4768881176059079401176,72517210572913366,369747538990513051351,866845715067651782,19853904172384968,580201385112435328,20170562430665422,470075262388440237,1321650216456110788736,579815663896448704,417223663928549545,667911752972305623,9350394024034344664,3494343528743117,867517173072729287,866881378594935495,712648125672124,1102370169303414462,989806873691683130573,9729471619027989208,6804217392321751,1932972116427196119,459012318429855902146199,1103920692091464392,1521468952326862,379433992749648569,2154794912395452,66206161057143388861,3495716297416875,2311202670861143181,988480570699465,922782313850582,12807192503966,6733987821400675,6137642757838,5042457501280897,11778687269566,13958923945,280279]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c97 : Ready 97 := advance c96 (by decide) e96 (by decide +kernel)

private def e97 : Entry := ⟨[2279424,3159040,983552,1900800,450624,2917504,3676176,1142816,2234888,1106180,215074,271681,295362,526994,525969,70193,2131084,1049877,6204,24684,131786,65891],
  [96704173142230954281304134913637240045650841963840817981858804568359039,61198887084967277873700362657922953435446803756629909332267454986784875397065373396090,63649846389769721124595109342811359614150703433195478392932199630252790223995463268943980,72533120576775268993896585422427373051027764383461616512544602555595719185048833821848645620035049656847073,1190996400417980129014173324554622560719690366398705347454043646737100646125418766733259805056575368288,4570817595897635412476665239382900563619448377899394589119333307053558503340199776382544522598612310243904160,1503012020828408162596247428483311415344033664965482015303257120041991925420410505099911942842233963030818,2481280826535028629154092425984323886337609157229267895438406789495705978012674383870605023291255812916710119973,238811874335635172762219141363840597619695683959635217975141679644305067749817881129948657699298597107632672,70155309985273318562211288081857635607232560584453393115214797342436701713231506568574454007145682685797510495496182060,79930344478969850957159708842523632457030311026077579324783533430440885368380579843020556662676746542368],
  [63318048],
  [3267199516393660059,3249427584950939,740072845973207466680,2455494609065517716,1007387977963631856309,187536269732458346153,415707422246932697,704500894122741451,6267572382424,2081524258508478,5221059837880511,1606598310485355163,4336908869882507,3953529098144913,992982991448932546,1011633943037420247,1500696785258855031,4301593367073442,1065252798602727129,3211152173348987,2927395092621015,989232068105921,11085586156735,9166831564982,15177408193,10804929]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c98 : Ready 98 := advance c97 (by decide) e97 (by decide +kernel)

private def e98 : Entry := ⟨[336002,659521,2116104,1082628,1396768,2793488,3260418,3325953,2953224,1974276,2500616,1643524,43282,22049,532692,266472,133457,67234,34577,19234,2776,1508],
  [24607197996977199347710645125764948282008825043796105909,2446245268335111248307990178399267770643437941491712954606583993509883698,396829684420244027552672807297691492381495676992330899023146039409780272737,4307618048165831104908943511991644452257726642119966855525901963375139548388839287607767899851872612,8259917786607739680786606488398353458962881520522824193849881847697312362329829055551130084,128278061989710781152889019157111115741364613781100407401193524782668755434578536714082357,1173209141452507575809816713504943374994017529140351522585858584448131507447478398852277635236,727519840129533616786045381344275136370172550892222485876791125064781347532203207367272937954547439763801929970781391397,4271873258473408698479926435351707284245221369855697022203638956639508973946549603028331504217145,5624157886515022666133622610796607185121488763103197005337358336087328146713134484391885280416121426758752645715475599665185,2241843592386053435568919177123719031054871697532113176382116733547731572479161862932513],
  [],
  [5642377191242952,5326267333232842,848376665808886989,406640680653137175754,108652440914530516,214692937437900,685957552908363983,7099200111780,1480251777779789440,762388883149203554,668019370759610554,309418195838141635,604951650313922,1480920411701592232,72274347492986578,5642857555710086,4408932377838739,8884694856866,6205033450682,7309363534912,11292153528971,2433385828013,11554563690,11839082]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c99 : Ready 99 := advance c98 (by decide) e98 (by decide +kernel)

private def e99 : Entry := ⟨[2626816,1575552,2269192,1392644,2128896,2198080,1970208,2457858,1075329,290850,1474577,393522,98897,590612,656152,529572,143528,85060,3784,57411,2098506,1048757],
  [948131177105547477552764097506628784265535882705591328425870473538604980805584309,248586718310865066430427094382119513583437833245817650618989891105671031042639868319842,126350761806351698931817687401465410842821316699338813255919888998102820101093862058690727,36149577021851528236956142814354290761229407466809237934844832483613619382595182788207338808931649595,586728447428698042124205124261895251488105155763179290762679809952300502775878078764699224690,299440621563651087212557269731308713229742885665557724213772990546192947018326186480773335004095702572440096056,2404325350139667657798965257308489950678048954586865620499528096336009238261952132780202145337148594725757364257,76338991482941148709774299243572652819012814091039559396310364660010675260265836407724146810073088233439578242811953,32876173824689910794606681689031164812079160406223480935481937854639153683323174185603739439387941730945992816,37301476137402224661524497040207948935138807247583166935976547987671769081349990008448003363267277679044831392,237141300771819618193056598685379507930825932565219734996895294019797884224031266],
  [48892448],
  [3390714416778357,92523049037124444885,1624680588924490950,831872879847382280908,1302783730338038425,90295770959089826,3384735821737106,176342234897095,109680914469556889,1643471319154646220,1786986654274509004,1102698106661063,2858541258462407,798662045969228955,3174168489720003,1624716327921476274,108792087213838037,2856552956182739,2116029723745490,3174721216153286,3257077393080,3389270042781,8885493082282,1764193142650026,2120568967583444,4151635642484,608122036390097,3033872818901,8125546830545,11225740424369,2859787736366205,573111346336,20941939889,2981720268,28930252]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c100 : Ready 100 := advance c99 (by decide) e99 (by decide +kernel)

private def e100 : Entry := ⟨[336002,659521,2116104,1082628,1396768,2793488,3260418,3325953,3022856,1904644,2693128,1451012,42514,22817,532692,266472,132689,68002,35601,18210,2776,1508],
  [24607197996977199347710645125764948282008825043796105909,2446245360483367249063298457237068250834610512157959718143700636715200306,283637565019376772349274677585183392448623276535803827738060105419709558369,256753980937914193207406787967697025443010963494594051923693668170169559240355188785600424296,256594949859652655589713507741040743534263136199072831184584309866682694052918921520201484772,7707092967348682159208124174066927331210206787693247274379149976568361332386171061,273398226846426581242914162561994399711637870213343329048559001455217150786658300134138921240107621,171271180952145562315160266322235099128201650298200280245280627578229652276545790256180594652521420204056145472874027041,681897374037516112910512868684813282752392109727166687615519420684290712152889908331636820559920270394,1206096867230114411634413291840623118262498059619153533267390787511042035330167458919777273283181823116188643907946717054175274,509736217369675940874212569070486786371218772167620312844091298199519266850],
  [28928185315039264],
  [2817155937711499963,1558788998974541,1606454821254920384,1480811836146789030,524499984566267084,109217112342943949,2184046903237863075,601508829014720,888454212926613601,179296098651859,1340040803869901,1606455853382380619,3455171423700676,13220984661190,2891316578812072,686106483719703667,4076348424331,9640725980846,1345750704108643,3385972924927616,2433512904141478,249045829880512,10265912681157,430348529344,426145765577,13221658950799,1058500]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c101 : Ready 101 := advance c100 (by decide) e100 (by decide +kernel)

private def e101 : Entry := ⟨[21764,43528,2686985,1441798,3207168,838656,2789504,1400896,428545,607490,3154465,3150114,329809,656530,131761,65906,168580,90440,2101672,1057380,527512,265300],
  [743473372709923202631140137400139722870605721338288273381238226188593276841890546422,31304172397484276696539806298105789186480057232866655091434372987517412215796406962,4355469843352134659425535483971455215271172345783445260196654258565666113949159841220966,1018211179370228329252222022250996547790655480508496504920654788715043283223372968162207780,248600894973580437833087994475884951718206679474274247018868961123676032303084861545250,9909945032491377768643724569717943423528677547958266853957330220208972933354722779043697025602443554,31990643657055575646395524139655378780822870580553000723199053497564085591741645794653318043824497528033,34705588288980546825174216475254233735911951629320026119455938130087860206532899355660046452257885348,559908388653136066246961386350771289523817508704692948325306794870035844399921100716174156447680433449,4579140597465150067375432677882926648699730152582859890439235246831745400055223378657510023977965413943336,89199917614157847064134718155568991448009250],
  [32802688465008093018946959906395817231224],
  [343300398917653638,323612524835126994125,130210929109297597119,148530973571913176766,1029432699939763899,671955177269947,1234706355793052,850909463716084423,560774996089151694,1859186226743014020,231922655015446289613,2455528760770873496,1835098064650946,722270309983030479,73432829430906061,291052011858766505,939040397609747663,129994756751970304719,920994527727404216,304988069248623481940,668227662849846476,397446252375921856,2610879217292443,4375876450707081,1242955228693697,776474537045188,1239862184038583,178679265179323,2258479717609631,2897718872172672,3317384161841308,424369094696653,1314287321780,5535239522274940,1316420648656,2900184301700,2341708311707,2961941022908,12360698044,17072731853,306360]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c102 : Ready 102 := advance c101 (by decide) e101 (by decide +kernel)

private def e102 : Entry := ⟨[3539200,3473920,641024,668672,1579584,438400,2220048,3687456,602625,180498,362632,2237460,2113848,1050984,266948,1050212,132422,68137,541731,262556,41107,6339],
  [137627165945690098709876199386363320552902535929258978573937600713130111,13032225884662396981152770453628825989476309526913944031139021246713917048043875753,4366078974015214481225689427304976050185521446132321164778698336170879805317850128908643579520747835,269402368149663443495828143864528437861499161227295165174190684349645676219821651470648185428273441,92170535293946150578517906134567535461517491400281339095800136462726048239500859861688567076287600735471906,2015296668083219158901781348138194187190036038648916123316212561121214711348656152701464621271328,1598611077127371488583211953734939343848870483743842326046574103681115098716666787299577986075469423367426353251,4473792133395321730581387384452668945053653531352862738320067345911978745620853485142577896690513330865048812,5309453277616922095086894029574544391293869086611765926391025478694770304498006026822625518863421833668955735214244,306660674895561517298617547705801723355947420358937000427700087031128853066210444217589693329652102141605343107120,305424444652337136240573440925550661398469842823322004327953439811204979196544289896],
  [2648234173979238556780284290139331620],
  [1481414646221029074,1481837204033293986,940983038700500147,469752338203116243,1265239875411583141,959311754061213906,490824358253512704192,470245262187907764,1083652772461896381,1769960786492181677,4232048466249831,1483244716613248158,650956398642645202,920580106846401,574179163790728282256,5887360121772183,489528923780596949,2468565080423591,1426105294747143331,1050619603693393540,1624611817866421,3490771860004524,3846046740455056,2961837263243477,6241612120764531,6311637270461074,3141255335338178,9849043232447,2645654512667848,4005495914163,6954906374339,22158057150,4821659225299,12132030]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c103 : Ready 103 := advance c102 (by decide) e102 (by decide +kernel)

private def e103 : Entry := ⟨[1507584,2648064,3244544,922624,2918528,2172480,1626144,1208336,538113,395556,1098024,1118738,2099656,295330,328898,140372,542757,2130569,25113,65882,3269,135222],
  [767117587752125472769161843148178957409079199398366666394534315097981055,7926393808815594516600047550969791566604571915087117928740164476868544618339445253363767,1013390374895933189570937244336682266573600562275773257691225637139624742104356882951309675,14414819595757361218307853435487094470351419913038415733655682819458325791797676863124796441411120663222,262830527069888236026059570648361808163665119003993243625663661137858813919130063569848830667684,18061805950201659423496543160402013358907642712480933417207041518570365985300514671325883552559956465203237,15998505438177942463906906891193865734896861011045351117068208595656398394701983822495722928832378476833120,1289865919635331611312853266670707109159394777615888386027195210688495788262588304890894456340589586725506185850143262834,499021012248357158132171844845914396494848145285063961663189245256582731625767116558859066298222688,1007900051728137863309795862805609256998702935860136233189086839608214560033244839396697551505673167703464,177363338214735102897238885655821031659641964917306585935395896539595823057953],
  [4466374372185491555],
  [5535931006228072,1769818329794502332,1306169101598908,328384225680369832,4057019143196835,2509502963136363643,2293261853866183,3037840574055054,1282232614763710671,499271721879197,4372433747130534,1692516715917013,671433433821521052,668127953443420885,2297110655444601,1308987936788160,1499780273736306892,9573221055654,4338086936778,5524957495972,2539196884269236,9434728319189,6954648682706,31785654]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c104 : Ready 104 := advance c103 (by decide) e103 (by decide +kernel)

private def e104 : Entry := ⟨[2203652,2376200,1575937,1708034,3543552,2707584,3220736,436256,837696,624658,430148,2102148,11320,544961,1188130,1050497,393825,83096,66962,9004,49244,2163],
  [5080140627755399864571983871084932171728513092007187316980849267,704363775923323494274319134708928686213835799333472190173887919797444611497,801637221744449871812758014179389355505521408876853962898300697264037534607340084018,14270546066428431950602727809783388570362877893467466001464511835458210694106292620773876352240750180,1042466063525653700704344467989690309491161277908536737655692144443456454920770612409551512098252968,409839624526080527088272441960610651573639742596865731849150639582775775024283709709876008989827428852428908721,14633253108823922715451523056792059321026158585524977999865155082976086731037789819545643378069027834017,98814041419988462753194211481780107800642612573769416369852250086883653498284655806594602054766625585879193295669795,2363326543089448760457540981751282689974121779305451957043258262322248022860884289081207060759438298924,1237624144237602175104647904013105665206607137259206980029636348260851629122729823856552299955651156814662910101037891358244,62765654931910650724662638600399474947347784241038987250464],
  [1188266493413478666027707335094],
  [1860702386299676351,345272992705886404,241486927401860533409,167340824638796913843,675165874054426623680,740391421503154881,24343042069049681672814,2292556606946720355,130211351944407371454,426207272855657036455,240427898724735119,669741616683616449,2419678017779967610,743069569564063931,3213553054570655,1307537997106343,3209912666356891,983706163360,1083792958423359181,600622495780542,1801495445864142,112652047923887,3585771650723,284653131742910,5167799675559,903973509312,8129973876928,910825168576,6869302984,27134047359,9749654]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c105 : Ready 105 := advance c104 (by decide) e104 (by decide +kernel)

private def e105 : Entry := ⟨[3281920,920064,3170312,884740,3776512,2382080,446592,2166080,1704608,2199810,319617,1089698,533089,138260,590948,3672,148120,74051,1049706,20762,264469,693],
  [98751140767820770017615529223562469075340564857110775,508902215631950204927501401403527992435718518578841574976480923394193242804,3732822272790136320381947853544561862018236892976176348728287172312139407077270923078200,21769360137088259355697361089738451174857294874665866732271616096275209472783272687170374182,8348092845183584500410716433951862554841285130299456247262090215649501758396957381498222434629374418561585,16623120877349142399803740464536590013436332878706808415608496085808284332362682570918820530464,2584691116670187194454662380304733264981015544308424869960918295610119664677841647919082695149367906928996,58291847301611175417778231885013368080043727292886145157422371013444549724415651014650972628998790557464759592,297095499228559402523226032801737259807411076373393367771162784842565602559327650692214115525303444731189343165536,641785749721831142764638679249194025704530788484229382147027350150696954311553386828533138586007424279716875220003547176,765687239601155036301203069470437068984708834102249634],
  [11788505780659779216423223399584398561944837092821302],
  [46496009732219802833,723297393546939033,165481125697112243,741305321569202895,9946103932593172688,73949635100474705617,1102830188088836716,1535737945960821421,831659962661690064,326437409742006,2997635007450257,2149318760561416906,426387805246974886054,222105265844565115548,2383544355773502094,434813442514289311,3772441582933710,1824463926706350753,814279087956518076,2467864055480011,3775263917520024,3670124719537760,434888000185601211,1806448289489104457,321968359433420,1662483061878991,5041777075392,3104494445189329,12944775633029,9367335553209,9096208100013,7812735181,21476762828,4285649]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c106 : Ready 106 := advance c105 (by decide) e105 (by decide +kernel)

private def e106 : Entry := ⟨[2626688,1575680,2301960,1359876,2128896,3541504,1675520,1075457,2490562,61474,1277969,98482,393809,787092,590488,2100808,281668,529700,78120,155715,1258,33077],
  [3617480912275181526439553949229606738635609679830669630341468041490559942903,1839858265222062608746935347153569339397503007732576717588227142280476516674409269418082,1824994257087481686133318883545195652190943553787663243062411137700466532561622687836782889067,15908122006132256930542835214833254552304489463617223489962403705749357933227342166206625,513461227310453053009679430073394393188934216459735271664320919993356994481457418005018519717,3962918276049902555827412929103049296097585828446384350500878556094265536452094774405651048,305498740691328063348983817327199083681992332078720255453895496792548592544249072676316123719373358874282749724980,194940016146455732452241669170018044488192784209052382267680116330027203917232258841490375819537236920774554929760289,55392796744683485709577978359556234351628440688974634071897552936070942306013157259500730469052299613113973615652,18713254097961408586635849068574670939695774294534805019744191516737211825251692710624465612030331682990811424936,4725137748494975951445713394656121989004059411072214582824232],
  [1405967312703875021308695168392080464684598803050025],
  [109003529258032337,1319216067279641732,57073144280705733824,469718809496355023,139380609725640041169,109712447159978190,108862728156294863,1016574685204167868076,536042259317104112254,469573672360803531,327150970911919290,1589182182516337355,1590096906137160889,1551294829747391,633960764230431419,1408227988625743022,416169639234552003,216764072401105,6073095357649,5148830156775115,127726163986563765,2646958688492682,1419356924869784,923542800082121,5663060943018,2342374708943,3458609257413765,704577179854124224,4148698873499,2353508204745,3138995379305628,1805500118732,9648781404322,348186016970,21348244648,22550228642,12103842]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c107 : Ready 107 := advance c106 (by decide) e106 (by decide +kernel)

private def e107 : Entry := ⟨[885248,3287040,708608,3474432,2263424,1249472,2376992,811056,1585232,160769,559688,332818,2100004,99202,1114820,1057813,26665,262710,133321,2098565,49450,528474],
  [2836209985100858425204888533428096026703514131198018793473489521367974015,1910796744495035739830451594872923883914830220454086777306400068222961162538599720700331,20924622780631697370793961224785644655915156756417203529532182875223718493894814344921332715114,8502329706239178948480585494525091211417402231859658096704944688640411268396535997095292346169502249,3281935479310436629232565207254622421531260234598105812317754769773571588488997272987052399732918882,38403946565880341250644049288072176112822768703125705281291252124897210416072350255785018658755941378046602660010,92026985752835655336659629549152255637960064586350283905496259566329834173797763357102240895857232252733552,38814515362688315234602765666026130097083081633230574444094340498405558469967298592762834693204483615589500891331734690081,3297976597854786864051644525145153379504475240642207783970563976605960762173477307287990287890258533,226646693034047221122736097897868339191342845023982757107271397196161956054026046140754815820391929670798613025,7642489483420055612389186480885307941991122163772575556097238622132247069863204],
  [126780261501499103523],
  [2041093417271888522,3210937428964035,2491134109432438372,1517334792233639626,453570053130669026497,56927175830678475715281,904247185360629939,2185559486579913933,1805284935754665665,102794353995356883118,1156094363957019822,974754592317604565,1155710229310654637,277858631796819567270,1409919244888506578,1769540433870652563,1263620974063979193,2491100160531917945,1308984873672891,3529111970056890,1552309571664525010,4865496817423554,2152868752733350,12258265872548,2568418572465,12741179162789,3254661234901,9640198861477,8410375718572,11019836558540,20810891941,15008421]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c108 : Ready 108 := advance c107 (by decide) e107 (by decide +kernel)

private def e108 : Entry := ⟨[2362376,2211844,1188098,1577473,3938304,2819584,3235968,950592,2100868,311592,1069345,229649,205848,823364,656962,1059458,268386,22692,74385,24760,33884,371],
  [795984027322641696229409467898522204214478018535450975288587032313700053747,50654176872992360157387654018117790575400504397592791927002886238997715978865,12557088851511809548528746232585035404017618049928267702803289276253116728,758759192160065901301081789537559107526993599018719411919134055869109696105523,48858056922464460861863792793831340104870598163270052451536461159769435947573825783564757218,24575888141790776972878645900151283068092361458545065723242784848356903824114287127568635284643,924001617562156312434009789298620802011271252355558884154337023983419479766099596259307759474850,2410995096226959261191764329152672324866942764601434707487797655621800786189598577455354743458256235407601960716577,56482494813122457104235616388896822735078051801125578732645384158756055916115843525503909869145208503023916,7772583500554926055516911426231444382201242085985873758855257698755629868868950148677055092064089148741038382583798403639340,254023143094298529591971054155441818448922245474382227744],
  [1181450272296874789001716196963509],
  [1007749072699391532725,1680240709994841762,259303416295891997388,417543965689824870,164985997419962574,2131093462246262342,324964796466280639,213872888869562,3211081030366380,741066397485933148,990126090032831,2470422115297429,642485651014864,361487340906793168,4054614220492969,35808248155344,2365245045510781133,642752087941828,989569893870799,5584157757107,8125278918820,1396431713437,5582394326216,12395141729440,15843539620,18134730]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c109 : Ready 109 := advance c108 (by decide) e108 (by decide +kernel)

private def e109 : Entry := ⟨[3802112,1769728,366592,2384384,2285632,578688,1839632,3418144,2137090,231496,336161,541572,139620,529560,1116216,1049396,2115078,266771,132300,10339,49347,65945],
  [29353073559168000000868702406678923050010043386138585669128239403739054207,15120841140322639636535839660541525616428001735494605180730703946699942485471550770,870535258203919113498906555643479866987520187822410341173430001515874888284676978772395,139652081894429135475121716201669458606972559654063838928362556725491186671936212012342822638020203268409,40385863312292172965246288531440144966360043942278936963300212355572697451648390879600394495213065341864,2239479751509118717082622053713515344973471235145021721247028557305874384196917237886478386979544713251,18783770832281646810078015513926181423653290904435747088353004803260628194544617630147210012269747822001785656,18731537514780297142983996319546314269869796111547352938352174632509004684790914048316918252128601556690543446632,34044619204789904702900079512305219955411020095934700663786386433358784213605528539040624606154848819840795416620,116056707002039644866567681029923878050158974420449112921340414180123408055830503866473468357148475912777671732529380,135128922777401048680505742413518675711334210512012163208697041428219722177386528],
  [101575652899750055695545320066920188263730720],
  [2057731086553757348,37399585127663225546,979627996981273337459,291511965272043702,1681122932252254928,76066737665191833073363,3209771352419513,308150665892137636,1643329555044059307,1764182543373008,903258295855587540,2690352080262590603,5009127770742392,4653985772925065,2437196811428207296,2057731978028702379,666176969373160105616,2149953313272017620,960897323507693218,3737946578815684,1463364380446511814,1029046764799613127,7987572839119,3739810439663745,2538307575136980,989097835666122,3072195086061232,3443256790731,18016702159,26021579]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c110 : Ready 110 := advance c109 (by decide) e109 (by decide +kernel)

private def e110 : Entry := ⟨[120,3670084,491522,2499585,1396737,576001,1923,2373696,3047488,1380448,575560,1246368,688784,1654920,2237488,1053988,2107924,22796,924,13602,43538,82314],
  [933811347584309430495336184534852694942953263080314,493603889736179705992370652672822059056282842571813203506,12938986901370598826310551424781502619819856405321041550813745828826120996874796,1033000916374803127802286423141731370114176618981986685331257433631339284727208020266,54955987063140165030887150352320619681474182404781673771960748163032061862670278786177059,16495690578858514913834375964550191393603220883996017467555559187209213877432598722606319104568376,114171811951488035273302448651999999255442662900384288543095433651194182991223652,619147565540557117844282596511490672739004517212885994550779713893851483912039879959613491745,3703300487357429610637437841656747905466525408892643112311988785863572697218946893984,1847368720893319560774437512707264607913550552685033388562977253367231539754277444641,2083872631244602611478243913189842946243027010228671155442556674472284645049375328672720234672,66193568],
  [9375119131205187551484],
  [1877204888943374996,103244078647457949380,260294066861274866799,670305266690451639,217054527257943260,563943637828817224908,253685600393964240,204792020469668958906,1156414674261605596,2369059294613140,473489455926531193,453045270537387202,1101489120649688261,2094782022283170494,781217127790284,5076535123191978,247748615542981,380741387762061958,231504975634830774485,111059860280809199836,106037549025477,204773334686833118428,471408415011558064,1807433522652959366,3667577153088204,2897513009174143,248032753935516,7375012549257,1098909955993807,1838747334565573,3931022404314,5006926594525916,8754777350827,1736948140242,3212321603990224,7174222052058,14116261028,16321700]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c111 : Ready 111 := advance c110 (by decide) e110 (by decide +kernel)

private def e111 : Entry := ⟨[2886144,1836288,1138696,2265092,697472,1671744,2508832,3231760,239618,156705,2165266,1054017,796808,2102036,557764,278840,263588,1049432,102467,20531,133286,9417],
  [56100832326477996441662269958112346807173932576546420416625353223218142053,3625004429890851325675290673740363927120172638705330834105042836688043628299351655646046330,69928982505991474543549698047223091608899159203410938772021809773787682156907123030774085293374590130,17241723820017768444763771635784196250508474304457893222194680359264545303033180425097692209281730659,59008793733207343991951866276950097159291332455954646118014819506559560385423579301398206285523304,2237689179150484743476684640839544451175770572233003615640953411233934605919775041919106340042685454752,8744764283815362628978592196660136642938674965808956239924963403280195844357685308820725175066696361,36406939037730081794703113210491279080302821025641411643931168312614991190418053409767383595285523319934044321,125364548249967985951148487364843309999693333870233896132344731629362940846923026157079141409302853601398,644951756538776742457499263734559746097852196610180105749855856948154647659182880623150050780930910031429102546607032358,34586129639715588176131478912998727000756477333014640217648],
  [9603753934397464058527352234],
  [543889048036255402,554630545582208367739,1391201780076968094,544029303134792892,722944586142764695,960545066245989527,398116555840109763,957513162964154020,3455093021694154,3842958373977724,2167157924817849970,785593642003379582607,1949577418977103050,1408825027868260488,1697048170951871,2189979683708574,2716153026519204,5006996778831032,2790381340103783,1931878928342351006,2021847634982511801,7106032871078,344463132867264198,2716151010830014,782319188759752,5113443257731784,2893656509435600,566258575181519,1701312667925200,21092724938,20541642]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c112 : Ready 112 := advance c111 (by decide) e111 (by decide +kernel)

private def e112 : Entry := ⟨[2627840,1574528,2301960,1359876,2496000,2128896,3770368,2523394,1074305,59410,98610,393825,1146929,787236,590632,5832,283716,1575060,75928,155715,135498,245],
  [214001119613973047594701481464633767268513561060041450523924428767479,766976773376441959953816268052402873701338659484620481795863792979184684359082793221239167396,65123238567175521585586330523577501293031439268028667616277060470305284432946732055839541561,508286751605729190571004504245020369488119465841249094134949760785783773547030077062219939,65123238567179226932441924641831055564551717252839531637238805147064862937286694633811893412,204428766565383269744757084153480844944771077241705244520603995611767629175225203445850262866019,264730946806341696127849361698230705111252571899515586252230380522335440859186903428090249217444452,268419468621563344894296912332987413912431304952669327468958235714281904360489283716038842668394241239344,134372653640078437931271886622921489063020978757146469201374283254338402538845188044118426303271397107760,15748270303514455819058398983250815658886337857616800733581212339816465779202060252298263925555499096096,119635623697514919505253060181645573384295170823825952],
  [2810621388928287444833469655314573529479041282963497000397350],
  [27960498517809143504,317064678936161119962243,423663513705679,779204745677551766,218077976754196685,57921257636981430,3985620001652342,2347231472312175773,297404288878369145552,975781273761299113,101677430026310062735,428491447752348,1593838622780042,832574921935,814949172246801589,1200760258643152,5863844384926,1523533213906626,129097732130705609,1452345350727352,9305057958073,2111849327893699202,7714309751988,614393859743237799,212084286153,7230720651458,25911176889,20546634944,7155897]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c113 : Ready 113 := advance c112 (by decide) e112 (by decide +kernel)

private def e113 : Entry := ⟨[2822144,3294208,886784,1352192,811104,3179792,1245840,2634048,411808,2116680,594466,1061636,298113,198808,99090,151596,25669,41283,2101532,1049749,526442,262819],
  [24724082008247228810458151040214240895930746050110098214928112877807,104209205382073920821953791857699801454350740196815826014665485978213434056018599,64167386584165364987343255128293850531502823814802301889737154030338087452909485131928309043,648860862783669312808884233833982738975408958124606966975399695267257490171223682024098449516,71654419451111944249315717605580935397636330857394263268257878529403527878499493942477514315494548999203,58303696828279162778075849774754107493901992118006413329231472675303973205336205942316130225496357505698,2581281076328875933977091231487977745282489262517700035157814128664191874967924278003675917904976298806306,1073396044402773267226161589726156678627936271459904937447889341586544325521460108810585589247578810489137,19230343572331816371041883931367474245001452907276789090901985661351652503593103939892676816333010823718672472352,566135956423314668927113533974579967667818692533616480139089891185830971777630198389783190599311531730580101647528314924,2694097362638125992636303133747657699571633889980324400],
  [704446612503916479473994640324927479939508443680100],
  [668791157594873545,416333380403385938086,47685935235285470480076,1119150502410538158,957020369267030216,651309621037032070,309984308753117372,1913512060786613418,740460566440881764,564629807787738997945,921382519249926847,370742173500629100753,2191903436106883,1376119224850636,4125256255083210,1944164338299577,433937881505791180,6522811140579927,2696323620554,11366793542815,9436740780233,8686721878667,11159683500652,7299446644425,25380040847,12890255]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c114 : Ready 114 := advance c113 (by decide) e113 (by decide +kernel)

private def e114 : Entry := ⟨[2362880,1839360,2326536,1597444,3850240,473088,1186944,2949696,223234,1216641,614465,557409,2114146,2131240,267544,272916,1050020,884,49315,3226,66138,12437],
  [98739421659311262124648168091740845255151085568409847,24709330528022543424915272024680118877207938493334872587337768651396757814,124220356895501447641559054299706869032213321547717572501398429597519898949954396326055,6879664691681121100299505948875834486173948219817297287413768912465098730492137431204406417429874462075954,246477403751381915524768407110096625696942405061001913265232424894201532202061738173586869940,4697050433108814735087165823468484512007225320563325241282512027295849461541314551022490382789141933854451752,6025057714518089905870663987016039297651748909713469435090521120815059658781657744329089928906002824611872,492834785638362050936566424922184814567395167534689991534144199759544082382415926734159143776769620997552461705357600,7907423135617726617232097107848235260381387908148614198873498466385351994305677923811442819508150738552865,5125413896651666373120454406839962551475741798679385773241544041205002812589118539695526512915554025529589663064040343714,6129796542052986156302108539094417116573434981950359584],
  [6127177541119063066630954591579435564299307116854396985],
  [1138509889623079048,370813072005924418207,1426734148263671466,55520764063807771344,1823055177304045185,2220602435728130734,1353797831434520771,2716225802162371,444691069651547621523,995130687566975662,271488680781767880,1942653728246419,398328612309211854,182154525756462285,397017801875598,352611202047184,9433641447103,1912696195823772,3209432973981327,1763901892282058,3210527123753147,6698939292123268,7367651841218,4337526411401900,3940402938564,7025496491726,2983269060,21633506986,36527300]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c115 : Ready 115 := advance c114 (by decide) e114 (by decide +kernel)

private def e115 : Entry := ⟨[2163464,2132996,1449986,1593345,3082240,3752192,3449856,2789888,428065,1328257,660034,1061138,330888,608324,172584,82370,45105,17812,4948,9400,2668,243],
  [59343477427859811882961786532444288685156633312240115,151758507799291410810352733702796318693171842316229381856679388794098,28243239403248092770504555972098272939253561384408593464532726522698865460,30326294763002874900861535038853726159698042603280449543326662280283762293167754154,3722738340616213949086213332227886219604677348021252497492502904589979414920392099243633768,124212771565990754757966236011488793997131827550990479504829579342898131223023224785002,4197510722887835622958955556740014489889970000888759837541993879209603543920352981571009459554749602,15575514544122761789255878886616863106275933267319598065745196647453295181824585621083098902239475450481154726857566242849,24481076297845068862011221625912040101778494522909806598088638270657679466734015502673405738860464351492079758380,21576192344181990950927676346912889433777225420819777798586117116154742396610772618882491711527362398227594448013683361861783996964,119470898221575493474787412000],
  [1624764201710537562429868948760720071606040268841323996991167072444459147995361],
  [3455095574382273,323812234708014920863,499903614069058348232,436579396564338305,2112446980918387814,291862430445549216,1209539221122775756,743139319685609082,1072078243829877915323,805050674398250443896,397375270395134117,1974390301977802,1284684104943974232224,1769748721930093768,27761041281628852396,939324761609411756,407994928376198508738,1462621514166502079,433403437387690163,524850455932647073,4904123581603517,126665267723208904,2084830954972876,291827316647853756,1462416737910422686,1269464161112779,6663204747091652,565085775629003,2821648025661642,847264332970700,288835258697715399,1835387175129267,2855732489245286,5396223628180635,5306181829828,2141052504758,1912421048986288,3665515845279,5788820879997,6957985513160,9276812486,15508086]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c116 : Ready 116 := advance c115 (by decide) e115 (by decide +kernel)

private def e116 : Entry := ⟨[3346432,2908160,3702792,265732,3182080,2312448,2239616,856640,799776,155800,82264,528504,51585,1114946,1054242,462868,42145,557665,1081738,133510,286741,119],
  [784284244234460790804262445147355493886866340123384655903736055,90482891693815915469802809363470321385992099260740498789808836682786169457013,378325015593091459849221087522427731315346487864561826495815348495032419598628826105916195,63502470364909914091120922669874466715207509097108282845754363837151703582230004252740280,51664436915238952684133605880340005042719627101048134697984504900036691402640311916335125114259701,460268661113052366134835561612873995788601236521013943713029329241162315786326993752557228409920162918225956,915608169666024055100700402698607054598838688793465728743314484179490058955920025118956730591152312,3996803329582770666245281425491589128388362033422775626051891778254815699228243309449578858,4692550889875442052637239542083474503521407867802299891687060439204880419254820821949940556992781081187592738,4947802870839633809383383931614878958476235727528302866798969706742329324393996615847023299529712680251193016842914344,21101995205141653270627082226391198240],
  [7413642922792658720761131286315876746120369925266044773610465222561256781098786830098506293330466460293158],
  [398080202824029878,10126066430229442765,415886467821652228291,10685503376082427086,361770051272524224697,1085591149685005443,222877458290824267455,9657057776932054734,1878080439781498049,650183993468473031,42345739155649,2365915678347917964,2154100734873804,1104978357445234364,1308503278456525,1658562441988292,545695651922451700396,2112303083004121289,19040126665848509,1285191678747278489,452852471718139476144,1101135000604592822,4759332187866310,4620380192705225,1282693587942816935,3208952342981798,743151647421635,6522054276077729,203438048645904693961,2437938087474786375,2153688962229391,1982446467602546,2439841160684697,3315181778664135,9854411894370,78221423737526,9810022545,12128401]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c117 : Ready 117 := advance c116 (by decide) e116 (by decide +kernel)

private def e117 : Entry := ⟨[279618,2138625,1184008,592004,3981312,4128768,559873,395016,2171076,1069250,3215489,2498632,820740,1591554,205329,200786,50472,51364,6321,12408,9780,3378],
  [108496847670888781511547421779045712704692561090791039464075047414,12296678009518642440237299266531355725835333273568958274089666876828273,202197771071169719304533665174113629533100350601355116270469047253628409166434,2976492271531427569031095030258743592332709562432671770395004783871264008178910978586724,133251691240907375729500346481475351703496892515462537966486376119338707170512599604319638145594,3949522754930014407294834706324252553310747347741026112020465292887538831535653545744552,384769495690679344630374256968296244760156280860304168005835939778460324844919269562950598612226611236,94213620530769840775138713307121858965478407455472947863774634798666323541196831979321555761759796726314,9465335849962177671762891948680834728454653250214684336937538486234185096163736813862158441502025525676321,10576742957326049348358386043414048167300487120082402818894851001180942403102418274432948523647009072110019215347000522968101,376962431077812632762293291297],
  [10675989344943056476791406720508802095147380769252033824474251510585508],
  [523723372348383436,344706871459142347,1751205795885788843,1859927229260679276,180927887646181549,268110515906909906077,2275525446569841335,3243848281407165,1949644969690052222,2222056093284043,525625670253748934,1340244012085452,289364891522882221,379402382048557222,2418831115183791771,343410281901258429,3525874888015010,216849892317655212,2008324050076,7930007042204,6070683360897,1313611788473,6335618690203,6692253261440,13495595706012,19328425586,20953470596,8281]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c118 : Ready 118 := advance c117 (by decide) e117 (by decide +kernel)

private def e118 : Entry := ⟨[2267136,3171328,983552,1900800,2762880,2888768,1171488,1363984,2253320,1087748,231458,280081,74401,266578,526786,526017,2102348,1049877,10412,49212,131786,65843],
  [41515480608112739438466611854463579033943604497054237175649237691924607,30237256978370604027956658595642033886194894421861722684547158475097080011784465254,863672357645459803255286887015878662037677112514499060281152261141684611053467024024004565037,1007899896869077601595934575319353711044312375985090180877796098416312695506158139085447533684070464294001,4542097535106282003242013577573085423669209718919379329735201633315613443872170707362270651583584,1173150371613424783021733607388350114307784242233359302681050843749872153300197237606178646882950583985253282,146498135635187128180577939595080739187801572536715643405561849730253018167127768304582630723930245959387683,7865215676067826679591324631251528180501008667470756667864468970096874615978476633602844859067806332488624141469796,144777346201488575743266994341326983619998556127163251327375893202884928280203326779897074580339209598556704,49220515629991980977376827212884901181774613359558078137942458183776005586060641437167088725270284528115933107784674086184,86366336983748925908181046175288511630972125681700],
  [3071495566185979057249747667836638471385841320839926697356732867272682666441535555777218594],
  [1607761316494227099,182050137650858,650389392359211712,1137798355433115855,1085305888837775553,1194731972291274949,1642840135463150775,399460158768472709,597404887740675780,1044876819976331787981,2293187313241776835,596590759669231299,596598814996477077,941191388505385663,1833721814646465,1481588989532916933,3565055471034516,1606490133279604409,596767794589155516,1084958518459541632,2310673045966852294,3102773906546885,6898410138278,2327061213019324,4900888670381761,3212037874559680,995798152607266493,5853207628662942,2330714473030332,83642862334575478986,4230873789305527,8061766332,8702652]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c119 : Ready 119 := advance c118 (by decide) e118 (by decide +kernel)

private def e119 : Entry := ⟨[279618,2171393,657544,1085700,4096000,4014080,592641,296708,2236616,1069250,3281025,2383940,853512,1607938,166433,90264,168034,83220,6321,12404,9784,3378],
  [108498454602804554550571444611528923002699181746648968189501223418,108722145857034528376641798115903500499274604840980295810700979502082673,231518357820750972397928431110790841838931674986180653823014714237366804498998,3734539793273885100505231112702676775195664029429488855953893931955561145693776185,16057584374876913088302790641251767380937369064118991704943061554626528069543049445208385890,32537127980771557051314121139278019712090548625148089765014878657047699319086085326873730088,206914943449315416290213031596749003610066089785005690149268198793441643656448607739583528,253592750629266090009353114245368297182443528159910480956213206577069632808584693640848242181475893361391306918,60078969815488811639602705584889981909480050125945022508383337401473197668475750615452181871627301,40347091677791429393170953161087149715069125666077788222998545231590632195017118617549366966582387387656171288532225065,3414158054594137335394339105],
  [168474190273936781241616101548361802860652697013355275412359678658730],
  [3878829531087013,5818780222502510,343405462025226943,217233202051871426,2130143827257246892,841096428223917998796,582136590914088138,343402642215629516,217163049666969796,1534331463767220350,1282477938043331787,975845800947531410,351572246398440092353,1132176090653841,3069853803537568,677110331270316,1300597888575924926,180638843586835148,507507239192174266,494793418958518,217165795238440126,541631877903076551,3314082829105824,4019701112682166,2544636214967487,7575407502504,3104837390650047,11364376043656,9019992365225,21767185537,21612278447,23913627]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c120 : Ready 120 := advance c119 (by decide) e119 (by decide +kernel)

private def e120 : Entry := ⟨[401538,593985,2116104,1082628,1396768,2793488,3325954,3260417,2957320,1970180,2758664,1385476,42514,22817,532692,266472,133522,67169,35601,18210,2776,1508],
  [24607197996977199347710645125764948282008825043796105909,2446245360483367249063298457237068250834610512157959718143700636715200306,4874465802189163210566424835138769645338556794924145746662688034428104289,1051951798005997779727642837671746504013214235276309797413263997947621502185273432055374741653737,266468878699673326454391441866870809126750218466328993094240978733139762468243105570316767336676,2282291366097359965378520305720697528592374761293214508978112147724861577093073316,81907954310513198589285009514143646466017933341365799089226924239662177584323920232098465983672997199602306684966,1502447152769067760936866848214954521662738513118322156021464505464353469562904235108761301518954929971123669088,319027592744092039018659176990070213375311244158511144069426254876624383926952127393861653030548709857070959825087048738,106104667664076824987714934904756600088563024658792101899558794548781133801717580310142625781948802961376392499151295973845032,87193918287459477667596320],
  [60704913360212276929972520379783456076864347434381966574270518011607896132550298792],
  [290064039031679669,9333857028271062729,794224622657126041,722415999686065779,2545285743751555770,6487006941034572,686281576661437121,686279028804210888,1228122008223261313,296177375675282940619,18827018704853690,217515170949561528,2328687312395864241,5254040885163618,307549630581508807,108758337355608265,2715187618050202,3313884302182539,686169215763004593,5934184459931,1664269092702346,1341076582751924,216479009685695,2704373771947,2475575395764877,3376409543309,8202985939650,181444119428799,1249702648490,809842882,4536514]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c121 : Ready 121 := advance c120 (by decide) e120 (by decide +kernel)

private def e121 : Entry := ⟨[2492928,1967104,2203656,1593348,379008,3223808,1377664,2760784,575584,582657,2103874,1058065,427048,264868,2229016,1053460,655476,86147,12371,66442,34922,17573],
  [5132526606777362170270692303651984350691782620419919177378092749605847287,248423531380614211877291656826164939783379953123769569697540947411855774382991323744819,203194307113035398417585921839153255238059042722965652113681384143528636942803115730359129901312226,805197539722650615895761036043204440694871502483006252286490568022433607818661799232742047520809,279934980934808326195474652448841430479202261274292316601761220282983372812057374482631952193609666344,8808751425738530647494217479602781561160377541859339526423800389559235193601805836982403131015036688224471201,4586473386273332165196002953848993334629654584291955346608212484959508893852514766843929246351786040773173,148070172087001207044280094025881310907725672574122671865004117171026797762231415916715432168430099440269746361208612,58304103249547740055030357097456680881618572316539633826712223065705595034621803780663822028109733039290,305673909048657824619373415963836502369252782918879185536364195399547263238154124691685522024048664902640019346427064,6046361313437859632484070437003493039708583452671102496],
  [630818504010878260943762133653177082786248140789881],
  [1158001550334938747,3775817835916945,83822904759406658758,1913299581106955971,1913757459107368128,237643724289276609,416642721816989454993,433938569893611204,579669691244283595,2576312656251587,976304907859050167,3666485145827519,2539268834121420,361883801019540134,3070136849323643,4129106138809034,110660702944951500,3349401000551095,1318159848667690697,2863567311262886,707425429176486,1235177865310926,5079770431276187,2645027035630794,542340657982043344,4341105054490730,717114871979686,1325440523462,2505467701276299,10672864578753,5028201457872,14369497787,8200891]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c122 : Ready 122 := advance c121 (by decide) e121 (by decide +kernel)

private def e122 : Entry := ⟨[2626816,1575552,2441224,1220612,2128896,4067328,3246592,2196738,1075329,159810,1441937,393554,98865,787224,557844,282824,659652,69160,44068,90147,1386,245],
  [1520398427466455771054645990919474093406726268361088562029965217382647,248600882363300377301198869186464720811434685743373410974535107633282071578513450011113,15151156678870695385134886398373130072511518774926851898210775581808140796111009892,1962224532747527233689829546443617555141767872457390266625582121211488889507533588139632,2119528887421811698617436389193356220228600196248244576945763895315454890136136710393533297838496,2404354446839522015894023477389782735996447761432486018384853897862056021934296173607035002292914,53018877007989732806382168630139587619649565137778270540835187940118253217015497029016234851125058734278199720,36282487768936832587692866061045429735622466607163934336745683578369296706113647073513497890669650064794403457482584394021,17061062130998157931822471032420853206664116578499947721693068105364090199976764703348014904596899928930912438576,80130786605059185977268076571968066768094099588644352815831487987071144002624571921707481876099120830013596083609753766442,913299957728931967703681583136],
  [29301746445521763390973704221101089526581464430830260648492401458780586561286926842853344737316],
  [181872166012514448,65357968231921949900,56055115386028233,29637671367972838585,1967803612795544263,693757120206874135160,1823475534473255544,183705456803109574,4019360735197359,668260516665554607,1589110432681468069,3015173653081650781,18367690855229132,27850859680353851084,2058260911297747130,435625010402195655,2823772026199756,848587909729697441,237748376538517157,1728172062220454,632621966001785548,231161926889339702988,5253219061616181,741416588299234464,180608897873414294,3916968190340227,9537779378870564765381,2365175221710021319,884961818378560716,3279996757284531,180573634721031367,3917654976936585,2821710442183361,988895707719870,323792984658172268228,2439222402825888,5515180863680,10401344404124,2824114614970,1630532541913731,5643132979158713,3382034078394,11501661616239,6551854193836,5510055673547,13014715913874,1446485409984716,20941387821,3455638]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c123 : Ready 123 := advance c122 (by decide) e122 (by decide +kernel)

private def e123 : Entry := ⟨[2703360,1474560,156208,102512,3148044,787596,1198600,1136672,804368,2195780,2269472,819408,2760840,1381380,33221,19978,139913,70726,2107682,1055009,532690,267793],
  [218721668738295493074934620749380694916905844828971980370182959,11054264867483042102192787790577275179357178093117146497161055782491850307623,3562337107296650931742305188178828847953023612742214445402011193211011312682,1621626467547324284086357717079254462590088470428846895950867927613585887029346,61150388944053014242589550902271792350751380336992049875732887865548326705453,30231983102523187528277222007345929001352462153332843664618974966379809559346022705,15649475455854622876229015583225643292253317410374798193747831994440646740948519984,6780459868110873780580538173526826794514484863688148789181788628475377408078625683933488,546808086827964705832608640798252730388091971950496756532539041142476813111763369032455001381685856,219357549061982217452157179052873650208735513043965347916604046410024907680308518849326,97789117981783024813588217129772928385072285533936218670982751583103675226260622726924712681305927748392,326324685888403213135396658657512277200742948],
  [28642313365751841],
  [397800681326082325699,635792010104384219,1336838490872175795,1138010017756196055,1337301454627302576,582824384571451740887,1138680854994049226,1895849997237031112,778961962043749079,2222680083365602,582410830837755737779,1697689957152159950,2240521054018376883,776949441161149617,2397651691951776,5149043045756025,2609713137924309,2057977715781347043,1833943408115915,1607617891426463966,4549665442519759,14048861148803,4336562723718886,1520788749211310,2222675923153634,10673822160515,2422512584910,7858739004132,9021052761779,2424810059995,17469370085,30642628311,16869079]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c124 : Ready 124 := advance c123 (by decide) e123 (by decide +kernel)

private def e124 : Entry := ⟨[3346432,2908160,3702792,265732,3182080,2312448,2239616,868928,792096,139672,82264,528504,59649,1118786,1053858,462868,42145,557665,1081738,133510,286741,119],
  [7433431017297898204863895651107419215426552411340575377211639,90495259353209233326753632027711129511281976168475848591177516207700811996262,31296188643998964720741277809090353330257918850991562759998350656646743755745491561251,242242700061454445232852640799901421769205721236266031109426803839516557386450086694,16492344657623267844048442837997463437161913113305712899258186130458172078081346447774843013365,7191697287420417042483495223686503275338599472151004190543588385403056309856421336955321673506985574840356,154386703260907059800947138378657602140996298622200759884673834407626160096963165314332217772216,251721398448434497710228732252093807284394036432624595599386587780016599276315964371305127010,1145659121776196786920137985738169027102004884613737370624229841014814712284753599107581217937918910933538,311615997884225863471552194852960543144142684618299382515599600709500165493715742091317683531569792028574574695323208232,21101995205141653270627082226391198240],
  [32732200346858433951704400397948854621196255660081118358783275922800670149165744398349623375696440353],
  [240982417178112128204,1949503685808946870,2400712608689191567,830460950226477762,425197940974706020553,289254860091651778,10200521991885249722,922863358454070412,20166843954722510,1626339042463903,1030629311393896630,2857095499439820,2527129437384266888,1799924990672524,1645045435856700073557,3285248549234959980,2960214908106770588,19003761707782335,272331378853751485,4724141113010354,2433726724761737,2048061757272242,18932230373075639,1728235135099598,6593042845848689,5535518958880963,2363973790941863,2116240606292132,4623682828478,6890213422256,4621949024423,27117019831,14738103]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c125 : Ready 125 := advance c124 (by decide) e124 (by decide +kernel)

private def e125 : Entry := ⟨[1317376,2884864,1253384,2670596,480256,3842048,694400,3473984,249858,664705,1083922,2180161,2105681,283172,1059096,263528,526740,884,41107,66154,17573,6314],
  [98739451252367643727842436479020849513935329691713783,441374665665078682161180978844719069832205905675092927618924810129648758,4167895719365131428151906493124694838903231500387569184122143618711218406604139346721788729701,1810020462217088415988473361309473219661286825933297179038480976792577009255612586784357365251496937699,119354694039506746571047814370983469768495420235600815704204071294982745115653812623904488,41117879021489387784209938718461491416744193080335449708841380379835427148847065458444551362117770218577811488,145927038182527446720820952063457708518732837127700529534070763393253943059442800517131021646533413033117985,40669824776631652855786872477929424297365206858924601953621926665560034632613160612171224583931314481648279679989883504810,38752097117146529232492038691389369129672535992155802618089922982069064295252651573335270811174212060610734112,62826566193495817063150801276592646910211269873940744858135328684948456158674915190663958811248374635036466202392860704,4951686951815989471671356576],
  [521242576457084379474604907149611711315797861393900771621380693451426929913694702753506417000],
  [703089000984009815244,138693741795739251891,499489637226601554636,741377616595190981,2455529999443980407,37236679346141367497,1976247195615935,37633632244852661452,1174461301127958697,18645397792842663116,1427968760119905473,1374524455090966648,3667439170153139,2436740307266095725,231054227185700541132,564406077398511784,3173556985583258,162486939965801153,1766452429653186,1805001535527595680,7987175961263,394200975225515,924089204697794,1770722163220103,2856144943796935,3456066241236630,11019954204250,3667236768248009,2785488458829004,2771493390024,3452110713521,352611184715468,12051966145191,4556452874409,3875030519497,26864316601,20763256]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c126 : Ready 126 := advance c125 (by decide) e125 (by decide +kernel)

private def e126 : Entry := ⟨[2556928,858112,3309824,1597952,1868416,1200448,2664480,2188304,329252,2230552,530817,1066562,2139170,397512,297128,86100,1081731,533029,24851,132186,67644,4805],
  [530157656884172434086787475434704010760557042691110326606302047453640523903,12971143848772455373474703468037115467746553006980534319139803585385889104683100969,32085669229177837428710752736232975065705850184468002893327018802230291685900758834850695979,34723952766895334708107177637366109300923012554629126636780775229932743979113733414599863869165931194,15748298935098054387201388091606578360176680137626176550187476743447258252162353441819439223947449755948,982155192449044140887093797242558512585097319722880108374027436085678487411605908736646841727746249582603041,4176038847472606765194772054613921098646671465076487347786891153347716363625597329728583579871584,4874779282506664147994761803258933128492166002811212903093184239948040103251849896165181490853387969137699,899191424853912064752023105178220582937934174257910980717458059342498212490475137071198725591661140668206368,39421942896533447700333365584330653406696770427303971864361159585099720758710352735773919527524521515896256575273577000,1507888535585285804332739721720497906288318388258],
  [644237378701898952633633336037031951588297788244803408669233],
  [332927660187224440016,1427232022495808135,9629597640518833358030,19047905882791050563778,884547233646702741,3952220475030675,1101175418671910096,920751952284435629,2383086752384989290,3422389143378603,1303242431090984104,1031475178631912057,4865566878515883,194972730587316532944,1763559358908111,1968435697235046094,3600720615514280,994252733348546,1480780573490334413,3282613717498541,3122871915200422008,2225915823211696,1729682958288587,6349857285792,4831001246770885,8614529534146,9442355866293,5857697949903,11572538566304,9364403482306,8459970242,32047311]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c127 : Ready 127 := advance c126 (by decide) e126 (by decide +kernel)

private def e127 : Entry := ⟨[3672072,1839108,2301954,442369,2950656,3441728,676384,1519616,2803712,1091664,145456,329473,2131138,542340,1122632,70440,51348,1484,2234,8531,17059,4405],
  [724309440935041048220254435570961242923891,13749708282334005981546970042353340048390681537333753415746365958522,56043087129123710945587155777500039339999437596470287674129460542722084195,226129679922412310895185239216106045354650806389329106164225469809280096549,2011318956445914644164612025354261296740488355811421469710160278245466271645536796918585417057141494311024,1007891029450309947255926429557530309508695147576264698780698172535980980866080217925514748438018821331109,74186980825068575008595735789771030929331317785368339225544386088809144938174520104613435389963386298116987855247652,82067858014553447151493532098600417064551996995470248097855565428483278168890565287833538201421829617312073184564650322100,660296205377534300828387814671356433888777098324688883285870735794696798809448857611191913110821062338721651630480674,16724019913374408389881818960617777229809750997157325538072062189263270750971413783690522144747695755957985140053956728979522260000],
  [17087440306895886494831554344395955626408432727157903531421414956957705032481128351080163137980577],
  [1462518573321743010,572989227021416848501,451490761075405486,2256245233150869684,37182600694829507253,398538965597897926,1915238986475671164,194015291963537769965252,1293836792952093197487,54925628387719879,33557190555948584597693,567298363555005,1281986322242774717,380526702896153792,1448148368133787,1449730259101339,1464032125311291035,1658013888843444,887430014747081878,882435262088390,3670538799363779,572866381281451,885737378758870209,2681175653826731,4124908343881922,8820669583033,107757646723268,1207562407040156,7240922993266,4893324935860,13014306438241,2830537908417,9544449151,21823118]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c128 : Ready 128 := advance c127 (by decide) e127 (by decide +kernel)

private def e128 : Entry := ⟨[401538,593985,2116104,1082628,1396768,2793488,3325954,3260417,3018760,1908740,2435080,1709060,43282,22049,532692,266472,132754,67937,34577,19234,2776,1508],
  [24607197996977199347710645125764948282008825043796105909,2446245268335111248307990178399267770643437941491712954606583993509883698,13633209369537005505533380488553966413708003908701054824107529019584531476065,256856277863646378095508542646878733410550390365298858602942114220872975083610559378927274217,8740475317906032852270717654303658980932109815697181813551893700099649192116578970743230528743483498,6278227543403171037413546346858510751350076574720882098893499722318890106016435828590900,4256502737434991128885924425592697172841750610638342390053529183741296611636374067272931523498720001173690978,45015514074637534635208649487023729964532448642248318539910097733566791271646226442790553917772415038019621,81842078727414673899148163728465394874279315464179795979680932787797073617955294439143715909393455174184212015154,434604718752058675149680373369883033962754149002412449380592822471807524051835208950344195202862296961352974786560227103151966248,87193918287459477667596320],
  [248646822066639395217601524056582557522137788822129382313574142231394066774787413936804],
  [508109225964365883,286540796586045256348,2509291168360922304,2635392507686517952,943235729435733168,127125825138535600,481080294552883729508,3493308708452023,157122430431333809344,797537244617450683,1445805737427643,2527095423384984760,307690363883717834,1408231634380287545,1312563089682529,868838461465099791536,533825534619832,307902022690559177,794295259700703408,5373295654557,214002931167431,6072010570415,21095302267,23118971]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c129 : Ready 129 := advance c128 (by decide) e128 (by decide +kernel)

private def e129 : Entry := ⟨[2172936,2245124,1609730,1836033,3563520,2952192,2789888,3260672,407680,1384514,176168,1098017,83268,526097,530578,265412,135841,66898,33592,24684,2716,243],
  [833519078813789173762753494155960409986121958957555,199241487334693982558661372468837191864241765251667021825652987048504636,1028483950193279369040643045339067246271557142688040217407840810244773,14345265684099796426512194013666603386619037329826169330093188436786084545396406363039086770,3733813612618210608400974456136396346315308265700951383707693707573056002788514497529964,15823829670050013853494290877498935984220131858705568299599302271364790529511938605040251901282468,153910032668781220252115314035774416728629800264876699517597981095933891004315013024471055192792980747495891160353,1683624475741169115090216176914620915655892897829793535364621748297921798189151458479076596106150172718550957178959038924897,10972062628953152793702096537658696253855429952203122835926339275314443412811079892762551886278768619738566188,15299811888310610914497251054808034065817549124183340898585288491692023135803645235877049318330414187052058229069471152551405604,202412891257658747107134016032],
  [13724984404160069329233266792465426828393923601861491137759041398333944747690026],
  [194918297684721606806,2492614877790098032,278037999663328035988,2491207502237837421,18270192311826109,74003783979848513223,9260318594181462728,952336397506072045673,850453579523209878,1300246253303051433,598953763675100858,3050709111903925872,333145453936290336328,1665854629282463,1642839034470131900,36487992787695817,580096589103163035,794647310391657651,741838984105673,1657048740741297,3925890384045,4959101863099,10539318162112,4559663573120,11019298070720,10539463384660,22562524784,15060530373,19447417]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c130 : Ready 130 := advance c129 (by decide) e129 (by decide +kernel)

private def e130 : Entry := ⟨[3768320,2125832,396296,1573382,2965632,2777344,1459712,1221648,1152032,2197576,2621892,1077764,919810,329890,34930,279425,140049,69860,45140,5177,2505,1587],
  [2518111505988680466919339219123530059933358622922693386892673271,7671664975439247864561662517915191778630414167565449816238440438990303820531961,43648091511235826877733892412137965476478156083182659379831896058780479511585,70647818204215231980120239843726635424337261525835584620263379152220904634466,726425293807656722445953197272843991949741749878439508696798755199842335682082872,132140625362150022777302313912668942018470800538931315657407861948894788075845167416479822010696040852009,69856283831049941223840094310759580428082719172745111628662251592170267956395516008833628742240315682,233128905431926389976683384488408280329384519028468707873832704730282957371307555785360973637574097549442505636793681856612,37374924628353622695553196340292804718884099133575904635070821908149061745190495401312038063655631887622883748,698405894567374888939603966829546687053068349641847502437942170842882952848248578242967171712402157024268517081264419183921572,3104673036135101761506740256],
  [132716716537142500160886362362639127301903743873006129727859241640206289114567586148153737169193],
  [2274998710038234813,259031610354481565899,434109816156545227,249702583974367936192,83516057180021817034,312062247490352770,162836729099541167,259572435660078914725,1013427933019415183,723150810735528632,1516388813427868,309776019227757256,307240816941805231,469544879855049916,3315465384387731,157159164154741315275,1102196868057996462,2222469818511816777,995057701712890031,469504200201265866,687194031724981413,1465090406581825737,2962481814714,2648194584500403,4865365800987337,13083546508361,622115515066,13564987595898,8874709173,16339125]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c131 : Ready 131 := advance c130 (by decide) e130 (by decide +kernel)

private def e131 : Entry := ⟨[2492928,1967104,2154504,1642500,2732032,3229952,379008,3285312,820384,1139713,2104066,533601,410648,264852,528996,1179988,131704,102531,12611,18714,33450,1205],
  [6224290099476239942535705875525840196041688060531851511,61862040285415938550283236806892171150878854067528294944764344942892100756388767090919,6679143557691237048009840762070231653788428971462754964847500515228524839132224667224226901921130,31535553163643464881563688124503413911405041114551225063997593764891203455619225766179,469722285744792624610897363992824801164046170117882188585946147244844858964707949659953524,491040428501779087030879957053017900922313591514741710255462354526803654977203598551316756689002375224,219522342505437036347263184372589894879538593273304452155646153153740725353301002011021187680014341115108,404757165164419556056234660802511296141964144666328965034602709675564311201930365083549275735537583618170304585910061748,978171717154276341079381296253021029785800589523894667232598027690382909533938927683918994171146479467638165162,3903151642459420544579131733638851347891479076351942940163480746598081691176051823464244152993489206165293440483462000807592,154171901366819114756821166112],
  [351071079503368247364540381579613994265541258182215626172465155103724044985430655527787105768495618088],
  [222480536861723378844,104160876231505075307708,689521566589968524,37526143920745315020,1463151755516004542,4824203043562975215780,28374091437864483530,434538359672064150,629048766141287710884,237996734899636405,2472621944898689,1733191467570383035,19150014326832835,742045224036798145,533490806119609,595920743148624072,2437438515231404,841457102739816368234,2454788035127315583,138657463397800050376,867970921753036477,1245603963789933247,1140267045046765680,291262638237996233,977681230106223234,109761955458241,1808138446241570462,977714833957647035,144473574403545283,4829974871978623,2467936813011656,2293471056349919415,1058356876335305,6804423819158089,5717142360255,2224064429639870,8469418646721,1092991078187197,1163512709988541,81594605164703,6416833745516,987716210736317,11021581081741,4217549674642,25126560397,4007116]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c132 : Ready 132 := advance c131 (by decide) e131 (by decide +kernel)

private def e132 : Entry := ⟨[2755584,1446400,2719752,1335300,3760128,2461952,435328,2120000,1704608,2123010,1118785,368769,533666,6744,164504,1067108,134196,82243,526442,266517,34074,693],
  [101007679247479032227425274244595757000159079504560375,14472286574846579912332308257868780291972524506059372738696303146538495916598,5952884096985027632435429343683990743078702276802139185746748714016625400070864044656743,463851505393359752149748367285402685715614685332578560327440022102073355650133281321,36102325128034093693564331574961502579319026968123694103288880671319442182907786371447436421313481781,14349698581809639340215310133056606667818132838475733281881557890842406486613647116565571906326383664,275956042499306810353474956709008590472075154547611330127368099586564356757536997397988534751538010441116945704,76920051913942539953362442226925229116657398998215063476533972169649753687891521137913106674795455571988087517443394853,120320699019491848893688514102190690008285168423974589648896899256317906379682473827012661077502243160767351384744,315201624767856796787708106845500478890081527340979459292264783726812468164594747064367824007633107333507859834898976,9874515429242917980801304608],
  [54299482883285192455227430215931735055145351328333694536658485852720964535672219641838225726004],
  [156338033897597840715957,961306615718001811540,1444431060921562277,83858756463779482824,656303492595190675630,9458158936404097740,3666545266210996,3279180023779459,3773751005335732,91024038780812492,1120136705535442085,1841241235058393252,1678936131665216676,2653475902301705323,884651960785515166,1173616942120256710,542230091138921625,1841242880016955041,885461131306275478,83895874805814054090,2291889455566540,4759878734240925,417331134904987316,3249536755310560400,1946437856565411,686558102091804868,1336632744595464811,3636111132366486,1842828928778315941,2506630048576179,9020385316035,4619624830245061,5248888941733,6481794884764,9295543983268,4889172567205,9296743848136,24585227395,23398085]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c133 : Ready 133 := advance c132 (by decide) e132 (by decide +kernel)

private def e133 : Entry := ⟨[279618,592129,2236552,1085956,4014080,4096000,2171649,296708,1069250,657608,3215489,2384386,918792,1607748,166161,90280,164946,86564,6321,12850,9528,3188],
  [3266001045033983012242651138676307418806013934742669196958085626,6958163428120911973160915013506540772859946508291625919084140672547842417,3218288099082258795256667345910840376900567679030032668389032101606348764283489382,52932358017314865690302825562957660608683267524568024993439825333452511470817347025431571045,253883875803130419634867820636043113100162080881924069963574955797773878024113941847882296,207010789687316221563682587520351158663691120825529702657251830430681103596218450311289384,1890871932929514767566770124425211088449810613312106239579084019433838838654729063728053098664,152722202309883864133021501192203274778997638355930080984436339729089370943462267559573039624742478244965442587684,15749341530044797624140916680651278647253996563804691453112935563963213636251639506242459379275523606817,9850364179990440526253232716180315084957356063458356433901038297195785976286025322350381603989510879272724801391145,3414158054594137335394339105],
  [745257399501993692301144229729184101477962210759089569054540902953033248],
  [505602870426281163,198899734703595724,9352119230407443115,18899186670407580819,379504775682387148,199148645809229003,9373113953880,7036785692760,3738842180666535,3455022957084347,4888769376458,393094741947556,1657109007126194,705904879396004,7575532288672,5079702383114955,2358882135712,1458432711331,11639769842848,19334992544,21504264362,1842725]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c134 : Ready 134 := advance c133 (by decide) e133 (by decide +kernel)

private def e134 : Entry := ⟨[2234880,1967104,3678216,376836,2744320,3217664,2184320,1476672,705056,1377537,43586,541857,565345,398356,1050968,5528,131704,74115,2105994,6422,17062,262261],
  [98751150758543900251373903449176743238169414836699383,6895616768596439583708600536917574041429621258356395362146294430714678,333992607192701357257523751967293428775749419391139013916299828659482595259123436547490519397,15289457829271740742213948076523420261504432171815578317056392639252777214162498703738997031,424011115479871876342880544234937784485960231705597238344549356328339565162359010778123476982354138305276596,34945014890029591168214143205008140425571807589534192421085791893847833211520905881492648942177233060,18778107250845893387457280496584549399615014048452245186031677882638636540803314282464641189548683739524304040302689,247594643952640548466893716644018322442375230126334431394748413960113564078315717107817092108041449634107077133232467225264,31732373136045113163889178600184737848383677142123919047323377501894561358080353771081416765421546026,15705285588618354282938590225163925626991676173271827332322148449146228025999934463758685970907109862918516701817896],
  [20967983770516309734197833613908455658770483007297596267215934680900909130833676641122874716935373244270461438652967664174595188774,64358432],
  [92631450160161696451,554540476818812905645,241739022469836616318,116341191131385719692265148,249933881354976055495,235747273959348893,488016950471257273,556254943239091305583,407003398206336604829,1300424377815325887,469329090611067078,1462553000730775736,1245533386614061754,2716635545776831,668302297027631224,1410613991514305,9512978946837283525,1606496465526491801,1642697879827833014,426969436594369,916675033362097,535208772840625,4759948653293689,2239322513609114280,5114679129049756,2715055434330812,3808594609349251,885143375114729605,217089436621550790,1768035791201974,2086208590383292,4146816933573,2715811047896775,16127942335,21818047]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c135 : Ready 135 := advance c134 (by decide) e134 (by decide +kernel)

private def e135 : Entry := ⟨[279618,592129,2236552,1085956,4014080,4096000,2171649,296708,1069250,657608,3281025,2384386,853256,1607748,166161,90280,168018,83492,6321,12850,9528,3188],
  [3266001045033983012242651138676307418806013934742669196958085626,6958163428120911973160915013506540772859946508291625919084140672547842417,948299981673912100172981755800522631345062899644815050959505624715219770822184038,15296678697526005984290292799344308521311631233689269842860747991988880446466470586729,15804944170777037031852177836686248067600469661441555926377772192542271721106154972970641840,207010789687323457506162142111835682746185428927991064244636954072959327059991525551939104,29538843952421021035447303107349046122126507824695654833209705304266865893540289748245551652,66381341212748459618278043101392764178587080912595785778160930575993994815293018687099206718025287096718143537940646,246083461406949962877201823135176228863343696309448303954888246760030420519529423056871054266407225897,153911940312350633222706761190317356621761776739872149834025748785877991419936958818150147265354478896331913038377,3414158054594137335394339105],
  [168487354310395347896799013185505913232256826048687771300064920733866],
  [343473918292320970,37094222843971192004,1769324518079221427,2275560836966933174,2328442531469116530,1642555080218049698,676356710779559,961133448071303,277603864369455752314,2574381266296011,111185999559860758693,120445364038974902457,394533706990245,1207354660285053,1591048670224887419,4888769376459,3068275537279648,5150071142519896,6750917967015,1936520971424,9024685523129,17339308189,25221277]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c136 : Ready 136 := advance c135 (by decide) e135 (by decide +kernel)

private def e136 : Entry := ⟨[2886144,1836288,2269192,1134596,3315712,2712064,2557056,1622336,2167426,1180961,39490,91153,533784,1316900,395432,328852,35176,541268,57411,135331,8858,373],
  [57405021569196299904757632773121759273816563889745634305423172452599,15539506288432904895484338198582311071068995723041030101311255281716721797798708415802,7951342084665883646350025545024279071250954875302220712340232763371683519666496345631906,260709708172786919583840533705772370585434746870050782907096758882261365905519803420088420391,37884542415619189659044175988434018124701015926781996911997989668620344129962406693195891509291,130117117184056102007303397954773505742935565620606259945392636182084160863472333225102520,1156210229595424579722526414379567789812934456695133351788279502055218993509531479361616093778094476325686324,41296081456851700284475746288631516162471887870529266875831660448222294496406861576494743070213901813504077432533101718112,75082555420952551983550844717213275178310485767813196703013812247159765998651465232545886883108957663388667178,1344386928165387578704144029795941085906473325212939605213861406966240327371815917529046529372259968676749648210197011655263661352],
  [249135798383752154227547134197433575355928440471143476368377723554119942905737022023915077266017121885883704],
  [1264290100435805323,369786389066738900672,1678940743652377222,139343771068640876739,61659163272624175676616,1679397658920528026,379431100895794885,8791734488952533066816231106,83607115295722144968,469647884436465859,2472552968016062,453066108749951583883,1679041344283174078,1284171469665132224,667985363203321027,922018038823597254,1660695559325366,3595978565001363,235639724483337908,1306511215249096,5660498802855,2467941251646659,348338879176,2568660274888,5502188790232203,13220984429735,1449981191875,3389973930165,19744214705,17104559]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c137 : Ready 137 := advance c136 (by decide) e136 (by decide +kernel)

private def e137 : Entry := ⟨[2885888,1836544,2187272,1216516,3362816,2795520,2720896,1458752,238081,2103682,157762,1115681,795160,1053988,558228,278888,264532,1464,102531,20579,10394,629],
  [96506277107348921190040931620247821796523639806378231,241888741056630107865349059664970119877553884844489423780293560051035168190909925607,32532877411975135155274261620429366352848295625732058057738701662810984382237828970228320427,40385799233724057756731474467156464094200894606353918629788802314737881272674448509294930414364988754019,213429822495305788882816280461792546373429821047265856386881647427371817535956487201,3703445453262388816096728386245502580460897372923500917029480157378700971222493174580,114025883212270608296946605721872456904726037883078624436993651676622802261908807710268318735778355235045,157305026390858039265274444163356444067199474061675333450148097520903300980681993118717141899373789038116448824084517,120320699019489661542839553377232741018369330920511237650988923790999818241454365758601687163194445373064161143594,158328086500118890762908705499054904304675631895723811797510972312960431373628719713850169313880955068306959887199965892479010,120863586594944437192914520096],
  [131479470562903792315824862493552799421717621904543850772174140164808416637550706761113614584881],
  [1913900262338625635,37056745907731122892,305275737912059432598,559610265401136332,1318472042047404167,93751056330924573868,258962126855693714074,177157508337699738827,688918750486152385,1300322129285819565,3388240276042919,749006540461725770917,4583747887077051,1913550411748909695,3174928681101002,1698360182190693035,759461426608033994,2259109723057862,5713020545709200,687050819544628408,923194929268929,9233653097632,3316078898918592,2579685949636812,974181189321,1902720687,9825759935,8696987]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c138 : Ready 138 := advance c137 (by decide) e137 (by decide +kernel)

private def e138 : Entry := ⟨[3016704,1443328,1155080,2641924,3747840,379136,3195520,853312,3285152,600130,2148482,1054241,428056,279316,140392,529508,131764,86275,12451,33433,2390,1369],
  [245244447330136139376724089187142511379390190064166256887,8538014855758798662232564679993164555054590515558221811855577892062604152326867623,63603162649699142208535249869162624611636597129231635355205903013440871969334869538983205,15842761794144196208089769910032166714835437295182171535955500679783989528708452837187279521,7966701033123772646813136252502577770216731454202631095727691852282823881528383501716648143228216,636653299085492713129378398014985261194167580293170972740105823076676145800693106590245591224,4283845240766017119568455495812391801248111246195498722758365940951840950525007716468023393398887022365948692642,18716711260095506312605523149218787890814399344470902159309990272635964545701508680712730280381169656396658166113,256421245392115132803905052519603360833607142284848937604598368911383832218529353819632403961212598981022428801681766,4702361232329496044124723885772496659491459341704819119805638906540100170056771882577533811059576580184625601632761796623004691286050],
  [15319337145270537230557950979880195570285023868735576663423531600991301827085047531527263813184941869378650418325812],
  [564370274024999013,693305917264590347935,542798817970712764,1336841787632039034,1282798592774693022,1790017875858694855,158133353252992395970,217231492928854200,217691360848334010,1284558155375487066,20377953678474412,296522358027673995445,231522962065028587709,867865096947304122,1445349568004002953,64852755630713307847,1282021229593704614,669710908464088690,218147727156805827,1095811666871495,1445065610397008060,560034692312138951,2365065622010557,1932864020166008006,120357370680652933804,1942516689069197,1100225288393400,3388721011417256,1102145405120186,110659844245690,1588396367608006,4444182263672410,1096373083636921,3495786633284761,3948779916541127,3458608855817365,3104681800186239176,600279531737795,888976381101176,6198052315808,3918135206159516,12738609068230,427308067118755,16118232264,6201083046,24692335]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c139 : Ready 139 := advance c138 (by decide) e138 (by decide +kernel)

private def e139 : Entry := ⟨[3220480,2889728,3440648,672260,2770176,2648128,1249824,1491456,1124880,2098632,268817,165154,58434,397601,69816,596100,311617,10456,74886,1081402,524741,567],
  [1754178313577649218870061547262182894135244013715831,49839263574571162865668619422829857344872431098170022827174130253510250359093,487213227886698282251619864503046937764236783314054098547478873691449104554,1864750612943763529997369335744633665935234373755755695270053774531039642785481707137332,4169900161292088029452325124785322519279704052149076604087673683149430559090797468755744139449,290510126822422579024871309961756429433896415139040593936666466117237677416231398939232008568711589,564031974957141522382461304727735024257872718340518470222811413276806940276636901816980698792397349,1066021786479402490742421630866446429149278361336779482022539825959182960037974652982387272190074,2304296173285325951798439507872573566277509149941242815892074536945458695716799207534894095062505042827216792210544,2318894458635546948851829666063327808741130900468068029563815869357623938215041488502803122193339222519125465674793282374304,448131889762726219648860858408],
  [34269648119550736494923542840264494619813358609411938059315964084812086236070056974178490287421287053986104970278],
  [163683148231963331,42593731780265663619276,346964871474901706,669569549820285610,379946018278883541692,165408553083429574,147936321533834790091,922017625837462218,2610472540220568,1086823014509372581,921484637173002426,1336308865396211401,305835132453411716292,1068807447230080167,2039932470009291936,1053560040776679108775,1463574728477829279,3036323777172160,164492861773271230,2256876486396025013,46315582770367778498,3180158346650749,1552481647538014897,684967786092972008622,1804663530509506,4340279747849368,1023878481898625,6627882536822856,494588320628428,1767000315366603,2926651121881247,2538996634828482,1024084639542404,2084349282177731,2552585616070,5325786302160989,6407590341320,3313878795466,6073494559896,7782091527877,7780612261060,27249939658,6653638]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c140 : Ready 140 := advance c139 (by decide) e139 (by decide +kernel)

private def e140 : Entry := ⟨[1753088,2433032,3674120,3590,3153408,1222784,2507520,2442272,1150016,106584,139672,540984,442388,542242,14529,2102049,656258,70753,1577154,337925,262453,32982],
  [25625538674494458638164665601479492452190928052809846948510099377499275511,60117559020105422252712959779839455637475961793080558579555002181438876646688983477,2053584889304741234535814188735428378653744485895075357580788596940761122380398993199069804709,246240921941451075539913605291694817334525990023770690086220371084187150505525674117430,44842221184213231146785137861080523726137045846764961047403599560258458387934230565,29704953020350063692862563399599493758877388420311722895793970166298146659024406584,1066961779298501372748853017510706615292156204209543205755954467504480593252321993232290713831730,814684140390767679133667707978439699438447090775864441181384226106409154416936362335588724002,4462050624093499065279987866610886451056957461229923236449409665292426007187819630511244282817891420777,73321055160285398402070280068451383656257888823819139816211408422848468334014447459666949334512965438289953,4798218064662867204004896],
  [1553259840410846804967268406406866762909456449365606908352556739404907459119978790597117286438],
  [140318946426102002380,250819549530488079563,578824442217556680,1011310480719404167,18932154131354812,1210596275942396594,536148409668015811253,509268178052085444,237927814220795530,996802723630751,234757645716218000,578647898371211458,218324676184215242,5112681825085101,433371484840607,290593110981949624,713948928462539,426830532546252,1897752217043652750,2649157306751151,578858457420065480,1133204315379898,7305751768246,885337610066592,1411928113618616,1462057463243415744,467382928199365,1136710228985029,10332754423951,3042191141562,19328417464,13135544]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c141 : Ready 141 := advance c140 (by decide) e140 (by decide +kernel)

private def e141 : Entry := ⟨[3964928,3235840,2758656,395008,2311232,340352,795408,674336,3178600,2166984,538648,1344644,1066532,164962,299154,92417,557618,1056924,18537,66757,137475,791],
  [206061396868465939972657859690245107626978862003552041172719055221060731007,870528310772674060732226975017437035949992457737757398428092926835162609554157002057899,1014554298833771973871793705834628730226466683941278254967318698390630681909346089914730926,58307580589112394744035139943400382360174478933205366342534393476820385189172349704741,25472773356399667003146028317118180126675280229959579738046035511134611258337584405699500258,67198861632003863938459059485863102853709773725476332484508506027219267630423835308682042671355560085810,64350229169366044629444713454999644393952783195353121758238455430799986561787520482681317649310723211422242,978811611633240004105987228177949306746931010298527725421913563346277069162159607313590520124,67452769641775307812685906983852008067552149602226392961219646916099995231501751300176048494375782819830891007376284321912,995694969411083489307517565985387431519257594363174880460413784647384907793517334463004801411725678417740507240,37486537705512],
  [61802354022320996976327846506630627429605577242912448730547752313749877336750263511453891058849617895481155700582140066],
  [952083738048133396664,1606560645757335242,4964195894880986812081,292638683237802171,109220349691907767,1985568414778599089,1464456123547959423,885316341098693834,345240628532155549,632237277732998328,1462732777841551015,633255766934775493,1201962832100164142232,253727381737138,850464056184070529715,1642589434321630395,1481484534999465159,2077404583402968145,5888046908593310,2329332431019707,596874721288078503,3984241448790180,3419842902029510,2473121566224343679,2962658778748089,8477202742432,632240170275507338,2541537667137192,4972293051708583,11499922057855,1485802343851705,4559665954449,8408629037671,363358154439,6622320042654,3393456502911,6197523869898,13579140257,20266185]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c142 : Ready 142 := advance c141 (by decide) e141 (by decide +kernel)

private def e142 : Entry := ⟨[1201152,2402304,983552,3735808,2666624,1601600,2262176,1329232,442888,3149060,795201,660098,329777,197682,2163105,1114450,61452,10565,5510,3132,33449,16986],
  [3393124163985849308925731418960496477404044259034742674344987121766760575,1270566147485140731346808929546556569924511104692368436067540974351234089194665111477030,749473801953273320786849356186675221149311830365725037265457147988656764891017790261549,25974075090198480214339021204954095982531578958924979165424363797770846938297115305587653232,998929439505558438145927096502943930468420634152544133470838646644836862578315237907130844769027618380130,29523203788617554517201907869679601199740349668532345079042764326243793584131241995842179344877366533866268849,4269565633623371263391434559760432812339512320434898667692079399088541444481064265472043127994690210977,323045442727814648809320678276268550982990214354618146834649968770903001048248139647462625790357583319572478792338937515059364,101430246425994420260277863959045171052783819205184685365658573357140316502392765145850127526796132,2228912528434471401151021450821299498217846868022143890923414331192575757808856938486611700552067125491123542904054110496],
  [3483336906897638602183884340935646142006807455446339622651722497090388479251690088477997757213316972471415790882141880077544884276961489341218],
  [101836664800905081031,138765794712689929415,419762435471495786,651339982155647175,453840831168937783954,1859572558784980678,361557173867199677,271097461604444352,307979141531908278,121296163951749165765,232083269056914091205,110970704407998814395,1967591128816210612,452971043557307077,249916431770166049457,1949433659711332548,1949433311282120900,1588687188610343111,1409357327457907909,1086365893334179964,638634288293573,2095241754112215741,650743086825681092,819091352923327,1319103702726,740596142927559,3739665340876477,2599221050508611705,6682329292482,11296589553335,12739832782508,1273258644669082,9502505627259,3880684298750116,10879028262087,811725477723335,7516065949855,6751157553822,10125531738823,3386728643,16248810676,12156103]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c143 : Ready 143 := advance c142 (by decide) e142 (by decide +kernel)

private def e143 : Entry := ⟨[3346432,2908160,3702792,265732,3182080,2312448,2239616,868928,799776,143512,82264,528504,51969,1114946,1053858,462868,42145,557665,1081738,133510,286741,119],
  [1619106531470959754824164072640201045332074763803164637413623,5790905068404218590067379983341153102989537652961620903168138937721753857448294,15359690980565518361234201836778196139192685657685314515748685246148909326223882464035,13347816366151524856244886639020015105179707686917677141430558197655332384579335097142,211617515189702075453976820170227361100024189365141558767176835657091981290111429247752619343518764261,4431369699022640698595979759249275585398924644142462840679830332573752952931638915906945232837590276823076,59009043814863611057790796507473180245132985206721076979707510103983203187665778040630258773741160632,1014551134901084150565547446138840773763788059524984819765652747070145621857580689255696746,2180035742789227328681861572955745058637370063830216416551765717309170521040888811304106891427635407045908006245446060586,60802102268685997453093446295906221589142205941026443945407006900333218271771055758604352355900320286150468851935264],
  [1073002674018070174323162496904734991064640224250966528474764665363646383216301690446101619053623271083419687979429588723377042335777],
  [453643953278870690,1950456201783338164,22915217276069044,1949575904889738934,21293984277630142,128534639365684424,1227700415848821413,2581594778398686343,628615895695935723176,1264815865480153790,489978739807780668037,2076239167265249437,1048113803309960885,1606597750121882815,831520467770218160,20273502079507128,415973332596080332995,2346668172980305088,18721673346903229,2045517927622343,2926437588606134,1102016891495467708,2049993537306807,536941709990469861575,1621942472326830,1138579570101652134,1626337182303408,1767070896829123,4583543061902507,181414066940347592,1521263925432,12670971221657,10194385433241,8198171440306,8957703303853,13968430274,9786562]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c144 : Ready 144 := advance c143 (by decide) e143 (by decide +kernel)

private def e144 : Entry := ⟨[2364928,1837312,2326536,1597444,3354624,2933248,2755712,1380672,2107010,1181985,115009,90690,573585,297240,138280,1061924,527508,279124,139427,69738,33434,373],
  [97344093746372969344621900229731808927006135697842721800439,133405149863376392297919320875736347345544705054299739999941686256481241051220198,3964956651276917439340546176139705065453149455862658606100476758593121876818152143653043,505029742211313586315948543895337147831111274962886200361002982760581175778055899628012768418,233502386627441373635816491620668176779994133318702840132667512190666043883394697719671898687586,121049394765432698676880526601963642761569845351276832200465791921149925930937776072972640099620,57541586640234585681279651193583286767142771475556832846218867665536341906342675627115900244091427768576183344,636741207793293851807913367208850039486867684126875720657375629909711965536108927959192192668815338533231080149206882400,76938311171314783601455659183051035751344979623468611391470694704061035069219285611794880347848667733750924352802,678296375675961095453910801926602522110964665192236178566910925001405359362909876611760297435881356147283948573184769219207497770],
  [1103485133892535026610463974632471293481459590466071767184460000612841653571798869143099369326844714040],
  [1264535223204626570,342366640404432762559,1588939326146285211,970656617133700378312,939573256736533689,814812771455929994,163266576252721789,90815478111503048,201791257412723905,139109690759150120118,3105728178738348,398473279016342668,866637425931003547,647387036925079940794,273777450573451974,1086154236673999550,687654317614240918,1085448625087082124,506521800420970693,2441217546967175,582172191649502366,4549113128766130,3106902178031803,742327948994238,1263654438697518277,987785573245633,4551935735912055,176751491498692,3032675209776839,4007355822789,2963008737480,14934426821,26308545144,22353070]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c145 : Ready 145 := advance c144 (by decide) e144 (by decide +kernel)

private def e145 : Entry := ⟨[3932162,208897,2393096,1591300,2826752,1511680,1135744,2271296,2155552,1103888,657732,329352,2622050,1311122,394056,590724,34930,17586,26661,37913,8809,4501],
  [157840325265116316880384121414285739392802871056963725379812727161,2031283060484653743203446679620703688150400587198032411878507940420405020672206965,65061291105733583830619960253061060358231299771108865120645048380084216194461476402651146353,2018425511184980135872634795994743722668775130223422496790472835962359442665577389362853,1335245857579735205745817371330523403591338431231925507137680614566939693901441890565434938362554,1231087306941062400116886369162115332958715163224979708875648711813486389119964690033785109223427894975133080751782,1133380892211927325240621935078266709699780961207021070828890608941857790929789916799833105040599307390496,645424581739228651336020653953351478106066790364108812243716731881624605296546234074219516355881713847734558929461578546,69114390433200198955504567612104112832329982089220316055320867587048525202859357150600020773006395178093802,10185901875825740462237650381487748678105670561395488561350325255704395621755613350192230434559366944285270916597400551941086250,1086910786739253420747620034594],
  [8698023129304732478289495338728517118925854580997999764416957876155804373988582601254315701180220089],
  [83265054887023026892,129453406964220515532,55502855629378262220,18609368243504781004,473502994473030552967800,46227943860710232769,383740831777309919327863,9263032405253235908,2399149409512109,1976730520981188,1035095000966391958160,859525298216103342783,922240633612969,1202472356218564,1787271086977138342,361205105727706310,1480391963494383814,595893819588232351,494447401447114,319281317374667,5502257527325362,10882380481159,1397353136284,1207906142056073,9709471193769,2285869255867,12945589315715,8404735141549,4682612551365,10773674693,1128114]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c146 : Ready 146 := advance c145 (by decide) e145 (by decide +kernel)

private def e146 : Entry := ⟨[2758656,1443328,2695176,1359876,3973120,1265920,2310784,1578304,2394272,563266,2211970,1123073,271009,153620,533608,132888,265316,41059,69914,17045,2234,1365],
  [96506257125897471769177531228028669292016782210515191,1941821621705524726538236552479194172339235114818183394203670416472308,31356238105822645577161079648124780251045935713484981372611427751701039782880204199926211611957,13173856888898687726068816353404009843443135936845738654826209925412858086576083339563,85455906137607633738460140988358563080406671338684790648735740661691593449378914821606551575546420,977014149132494410221071163962850494461718830472250021337591434807187664934974664275360848267348193,148067118690336804545616960737987876586582960248643809474641072640705041546158347265226608314410155758577459338578474,1050304134408266838519330367515419473398367528805919138816795383462855885126846720142162979282007651732956649378427899424,157300760176398000907699753855238934345159294289127375551139129906670446975531367681946796442247156762215849560018280,151056460795914652429899698639125974899151413938665047398026234957885334663143428388848431908227397110881452042395148047517802],
  [739100257978510638787116001235163160832427381075155707928737145739483766801561675328635403749126435316608461580675384],
  [363184725388720285,157178207710652468878,472018452387342624456,1680099420061098149,2116716405783726,4814799068342988409030,176688117680622080154,2436951616299543743,362864348878154945,296829131599255245465,2120359992974514,4814799172657120118984,2238793442227436712,332730313386005972680,976483240410681497,1661662738101877435,2726274223568099003,2075820736762906199,184541986581563990670020,2129894640644874942,144821703775957704,4936489271870584,689307573455475836,2047107474731161,531287199284420,6411327696061,3528079772300,1319810762686101631,1453027732024518,707820429847752,4163324404360845,766960813766,4145741374663,7918590958254,23377001115,24451262]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c147 : Ready 147 := advance c146 (by decide) e146 (by decide +kernel)

private def e147 : Entry := ⟨[3016704,1443328,1155080,2641924,3747840,1425664,3195520,853312,2238624,600130,2148482,1054465,428056,279316,140392,529508,131764,86275,12451,33433,2166,1369],
  [96506257125897471769177531228028669292016782210515191,133479112664225977322553306433367744083333685099430132074321804678926734054148327,95443319313323667209923942683757007079864652235370677218409486942944415100624023232784694,235371940826681267833566734796291838818112822263454863894231092688333581142337411745,36541430429884007922394104917691648180691125948761783078028653684127683349719276314562799992,13508518644636189878256755926494772438539753425649493800298718091972521349907769624520924888441392605368,1147265344072258140594548747718165835344497963827125281270445867144744783284738670349460344020906900275258890464,404740966551512653544611434635995086540587986130819847471916297133563763265943866558203609446492359571608742931626592809,3689735382361842790026892190312512684149118341231422653409337344929927405771022878170080780129274811780668791606628,5639697163715571004559421825674640491391794507241866023272996605564105722021520634675462464344830928935630945375573750802916168648742],
  [310603477903355662356679972931194090676337440228801346981399692547127317706545935120177646675516445752078091342260276],
  [1212888895370084449,323865257756216096966,1372338350684397766,344813950359102662,112233545593803853000,1552667776564874744921,434509660969346062021,379821501200127024783,379541879107961533,1032780094523627151,506766850051351238,1480320006290233024,1480958281649000087,426832137639617,288834848658618562,2058932650220228770,33380141557532616391874,1940113933006992,255525511725900719780552,564863993866568641706,1029360337554314905,219805312717507782,1715281243104419521,141296256757435,2644283214343843,8822677360316,6100392101318837,11984045381747,7437140671661,3308239805113,3602026417936557,10195449472656,4971051690650,15463162004,12360670920,12639933]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c148 : Ready 148 := advance c147 (by decide) e147 (by decide +kernel)

private def e148 : Entry := ⟨[2885888,1836544,2183176,1220612,3366912,2791424,2458752,1720896,234497,2140290,26946,1115681,1319204,529944,296084,17256,526676,262584,151619,73891,6298,629],
  [96506277107392392304601699964985560455677120531677431,30295788066666886941157621338917678967131186796603868040396186295394930753647167675,66309685072040585572986263580748071498249716303683653496052911125488436292755601263949303343274,526110680080266739581145804790746916698025202598859663681840803967114318447630238098995649551920729193,370704932095933813466902088196863640181668077569657170813285657535507775033853987,15354377555085044191330966318356210291788713363595535470599477620460250359414526599892660,67262641104051406988633596221546432634540763349586462099230237781723373698188399368019543778982227224628,2390495835470563030480274326001127598728744525216563741136707769122159202811931967017673027717124809197265914305569,75087142365575164376442933246782027874717788942671582669405158191446718663218479436215301905177773959475800866,2979997444644105885641642959087275144433154235764595370296252289257294835905575958922519438091449259821950975294824865761314],
  [565136442788397645401321894781090259984638716762925560745701366938379416439741968578609761690802711035931953504],
  [1066237407249359491,100103676075003241648326,546381855005341665991,489779267096872081,380772574059635895,9711594450374179006,668049744905709760,1047727531369768119,146202498586176154,295996662820955847368,1733122611869687490,794800198240929403584,528331920763370384535,704153295671369459843,163437269131028661,1304865310026431,2082492632627906,1536442043973541489,671964427062688422,723295745226656965,578019192870577338,670374211957442,487693616591173319,1555556777914568,4621960620068459,1428111562260131494,319221607519935,12670164584595,2046354225426068,5652591230145,2188325434452167,7299840892610,1864845831877,10053055763134,22310368962,26531010]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c149 : Ready 149 := advance c148 (by decide) e148 (by decide +kernel)

private def e149 : Entry := ⟨[2758656,1443328,2695176,1359876,3973120,1167616,2310784,1578304,2492576,563266,2211970,1123073,271009,153620,533608,132664,265316,41283,69914,17045,2234,1365],
  [96506257125897471769177531228028669292016782210515191,1941821621705524726538236552479194172339235114818183394203670416472308,134442517713851747844583177270516065698619140714911558400871469734861105957574941724301212646444341,828176224866928895817834068888347007837807385373554652242311540611368987535247915,3989638650457468404823065459230842433745982879084243232017906164989717877676943952799688668372668659832,14950875471820136436054980325991675524380429238816284387271779632751449675905860831479884166605156,3570963875317045770185510713643996823491349754434226340622960355645728338016576294455329955939409856600784931362,1241471852193579653475224330399675853535576901329333906846219487494009071614170333082452278108975872538010220082694689,69263554868034408708985738769717334949862884699854444543133243073430591445476027556384559232868574296562678636882282,151056460795914652429899698639125974899151413937318964345981810449005963343898794659807139710641409510129935466586481518323818],
  [11548441530914228731049078630224728366603779292864803611150657479570389427343436586313632626335517880240163757115448],
  [363325463145510559,452885259420093218504,1065887832333410976,2491347002900626548,90224580461201986254018,185824796182301704841,2436833537674188107647174,647315578086548371651,1516247313901215391,885949719911423171,378919725675048921212,325283584780099784,3032553906785532017,23704265069019914143944,3284405521232964,435159935573847277254,2039930065907136699,1029117207368510663,165162470399626920,2563932361334002876,850356074179230778055,383698798080234638,740431011976655518,454803590801832617,145850447227312793,431716313914027,3244751441672846,2610054859612863,4090822278813361,362375074958093988,708990420467909,5781808473741975,1733544386280127,2825426385600,6404476048063,6409473061054,7921800892607,7788386898062,1276696100936890,21620142772,20268243070,1366194]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c150 : Ready 150 := advance c149 (by decide) e149 (by decide +kernel)

private def e150 : Entry := ⟨[2362880,1839360,2277384,1646596,3490816,2859008,3281536,821568,2107010,115009,659729,1261697,107586,282920,535060,1053348,6712,265316,139411,17578,34906,373],
  [100995999767393911744031314840290533768266315386077431,1078903993719337076029423593158762319598671757309923451144009325496693,19483574567705990620061187911800931219506311131953678328516003945645553025615606909673,16236608065909505382729274941969926408355010676394044830996075556737015337254860419305998499,726353089994067577938133860145158332503895068873688701639371143901828344165599523,4519858748693692180295345696219605537635526439158677403075477935633341901749326943114768755995814415239848,18339283518418424730671002042495072509168976017604501568836385541233564217379817986566122606486262591408689,313959203461567513239221420388313635989986754510320071208992547521023342465324092827943332725826539890663168861285861665,1278795165974230666509284568595381176486299325613672404170893506879020968896979467999222797367892224983680851234,337804909118482365888077812521940088049573810520548536303792206603238314601339138242584922687477776252011173968077450910424513576],
  [649351316169825207410953424284393650938129161587907867395150910264809883968616648106451421484845562015127716],
  [2021879244857577064,333973379730090252940,779382177892198555,325776375759827653,2184502855767214735,146698599299552215378628,1624754816290171565,307763625721401018,2021597558756385977,361524174413722312,452867768250335933,443788621770138129608,867338288740505790,268094228571373751992,526800168987052785282,1209474911631375502,310793957985836744,4548013368623791,1061591631357639,5079701320422562,55468699728673825988,1155532109376996031,668828620162658952,345590203022361786,1299899434437493867,2960320183787631738,2826869092431034,6204752748730,1156415296123789498,1157047855521284789,3949953654751400,1191454258189108391,2397431567825589,352192647880,2085177502261960,1834824666520772,1114581323963,2188603404376718,177446455927994,2192519895506587,8886020824753,6754240583367,26464023216,5775086196,23130807]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c151 : Ready 151 := advance c150 (by decide) e150 (by decide +kernel)

private def e151 : Entry := ⟨[4063232,581640,3215368,395270,364032,2182400,1157248,2901056,1868320,2253072,1188016,528504,190468,267842,1053346,2101586,655476,71177,8601,67971,17733,33445],
  [9922077098235532854227740550595854970057854268609276888293703927,430318737348048184332392319910251990346535025079427789869022727395,45673165677545585334464252131430369370677112104061997643807798357718793824805,5471629735685146395995035054531848869184274401361641038339625602322737905989305506404341568003267619,150059061764102880486796029521808474220017212641820675831321616944363598822407627781146549581916297890486,36971303037580428008429436442591188472637993619349733181326212068138712821170058783674254624683288971843361826,4370277533310534381962193354903966803006767180444445210075945843888436557456072859834686427984436260,15271141956058867947031077263476576983001782380024143298278169595269229072848133558432309956026479860646778548073400690,32878471877032386209354902148975970170043531345413568018225734910949791997730314140464864193296845151829908130,136702136519129872270405633331612864948436255129185462485488445960759462773199020326038033928439992],
  [9949317385998974617630132277121569319055996942263701733122460805217357628430222812388286917573708457833591866077095974],
  [580197811007596735,307518092503226548,325530085562065086,758653560971646128,759851339457316017,166598426953568584388,1823053040811290789,1302430714752211103,650000433017093828,1094237303674557,956955501294853790,560246266704500924,1487729057682607,1090994348800840598659,3107173971077789,3246739731805372,332999577532339401375,1986062447433793731,1200956500673218,1841102280092080800,7515803549866,3518412171946,5994219182022273,4514962650484333,2188121316334768,2221998684319,5641138505295518,17055665813,7694530]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c152 : Ready 152 := advance c151 (by decide) e151 (by decide +kernel)

private def e152 : Entry := ⟨[2279424,3159040,983552,1900800,450624,2917504,3676176,1142816,2241032,1100036,215074,271937,295362,526738,525969,70193,2131084,1049877,6204,24684,131786,65891],
  [96704173142230954281304134913637240045650841963840817981858804568359039,471620195440425977080662450917660569158796732320604440777170239140826131806757595766,83542758297532606194420923369324249201305575365475044590774768733800697061981665424935148,18787272431032383263469119338810973082628591491236917287454398654438210865949648618506320266245409282166787297,284517634458721876518439142640377340491127533349239799261006829922526910415669746174341421366554734021728,76157836270233628235689782962422297428722772776435453225884922713053658855506945546468044152656945940642,58303488018745926267791911210741946133176633157957751836765622689154968909503130389661628658395151211297,628032144448444433972168953979064582876549649171412834014083960057483916220765770853684909240055394518719044828736036,18788269901357357764085513855094970788631414015277100193676597830698479321161949086596463515170044518160542012,5897818433308000305528675887068641302273825800118876170388695807469004419767224946532591679060100927423008362070924096314672],
  [72992524571207826863008366829660775134494774919598547622215652132542138782426179274882631026950674560006632402586081440],
  [2004219027618077369,1192159111592893625,84652976879902466737,488648206511818436,255799823820450427,693758212919573395140,740741132117708488,2004217101593687723,2978334652372121683,219381594206315178,222408055666351876792,2131552024236466348,23954110604684186180795,1192476322831345833,1500449531633629277,1976048567800505,157123101285909085367,2581315091611284598,4091653097311393,334046950183021914782,3244546226988201,1011029405579181255,740151809147208374,1870347947163,1882024889455,4305164632881235,1942789539517108,4971537001382980,5518718644,15791796]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c153 : Ready 153 := advance c152 (by decide) e152 (by decide +kernel)

private def e153 : Entry := ⟨[3342340,3932168,823297,221186,2233536,2196160,1591344,1319216,678016,406560,639504,368960,1114900,2624136,2360648,1182756,7209,33561,19078,9542,37059,24627],
  [78621016391611047815674196990155171105855269733568416377756067,117066227147263847752755160474451660505608744564335768863823630333359572679485539,456357479283111825016840374708019208071504667488368719819140822155202847688402274046582442019,3297830697454283047219349519620370733023025296428587417254674999865613993575816448859780583026481570,2004508707707722861636651262372465405030492740604235019772672402668221253164521600183534704810089,61234509688101868137660571882013233900284777131278777783802237106358929866312454698647898146115577961,910995004026441119439092709204799484256566232144840479597048723607074419429306063241277663116377081897,2480122032440174068013967951483643801364964821624354524735851472816856788248292091427729173192969843699619694628,970455443339177146080171070871323333825623256541639645767016732141574774238719091823626050847511556846249979304360,1954851134435061855852819462503615577355985128749453526447430208515562347837061721366911519861462150440],
  [689132364002904954538146117890738580374686745892342791864609802867745083824900227131165580260869334776465057171706687352110483616],
  [9629651718625859548356,9555900947596571653316,37926921169754171464900,18963541949876117265604,706440780913123485,55066039738505881,4750235183997278282946,89909899978036257538243,523554682256038547,216990837153034939,415571432688415931,73086276027351214,1630049079729302,182859722985384620,75443350185520295,2717046385485999,651691482713763499,1588829024810249390,952065967666297355436,185570447048122626705,38392070770196277929,3387756391715509,1592324910274225,2401427888323254,1642664074805568649,6690226366597,3354358591045783,960720176711321,432131587499657,24304224905,17860430944,6623929]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c154 : Ready 154 := advance c153 (by decide) e153 (by decide +kernel)

private def e154 : Entry := ⟨[544898,303169,2165768,1180420,1388576,2801680,3866626,3604481,2664456,2380808,1614340,1331460,166417,148754,76321,70946,49364,12520,526994,263521,3288,996],
  [419695490031430388783527485965069336073041922273339162261985756853,1846745353067748760064864399013214843033379477559380715405122635279859126675689,124933094881251422725422480146183798685200595472625219158980447442838603909399193785,12429203720786610422645298020633591458635981212221656079688089111466105956519048014662198,196946749355927793229543026464261931956339434066368009296718210948949294213559273440054682113940065,9222801174066608315347313682421158523459276737191924494622042982669901378441612703385482704952809163064,1730418527746668826975915779430620311360986358548028894327964983821961660798437349737323512220633513371653721229862,9747260866143414671784984731839707635646914769083136987014862953845030621973834570589511588716667522681892,1140024935472380381683207229692062460209751936541224332247182164254423819029395001117539380405282639238674215745569,36108059843112256464674964625411526018244410307541641038613338149642273937911920679805878969325258802],
  [84849337074348611265022860757728240379872412065635579038422250771424598986514630287460991065383770079589929589425],
  [1047096629126585534,1010998974389748420,415850228696308932,307337831503199428,1157894482826984644,1123344530693751459,1049562902425574062,1013354330829454532,56126785787340460,65540473429110340742,199077033355555517,1798672176974017,1678799248382794872,64708850166542169284,1353870677027369608,36311790427898531,541630704688135364,2045115004945059,1975905760647854,433970724300946617,8404867266714,3524834682009,3515186750617,20545034893,9722509]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c155 : Ready 155 := advance c154 (by decide) e154 (by decide +kernel)

private def e155 : Entry := ⟨[2626816,1575552,2269192,1392644,2128896,4067328,3246592,2457858,1075329,290882,1474577,393554,98865,590612,656152,529604,143560,85028,3752,57379,1386,245],
  [102219567372795227435567931872149432063872485181624053163114743,948326475447940970703232290419050366466122231911858958574751551303076908023720297,248586718310865066430427094382119513583437833245817650618989891105671013028172639361186,126350761806351698932248941235848153336487547107706899679137622587369822509135424171739239,36183752814426262798274463161653003593417546181845738337009015966781424393244279984487960405769324603,586728455199373611027121407939717167773472644334404524901372109172629774535612939457103268530,141993462803123938346383196514553635525875078876379125694687440258836666246496007321637835495461743493342806805816,5210996866754948911648960371956803693172199059549711705161884107701894432310253719428550125278163480678153941613667433720865,74186872792109767957246325599794596086768603468655499360274948968245936424239674553090245141001252225639163443214376,94315347504251331471894158094763681661855384014014892900615380128760638746347890175144326155263678225952],
  [3963834412552760900534588811195733197643889885710627289402412040726632374778973527164638528033119664111473804426793838452328],
  [54402614770067647,2093973051377547460,14241139226616005230788,55632305268550629058,56690011280069819,55667190585972413,28031815385444614851,2093973669853055623,10090321506534246053,1072258316344839435451,1660747536800999546,1247789798287000686,184096959883712150,55843940850535605,5852382037319790,92613750298053786820,1444398138388940996,436012324391816355,342979196729260228,3879509093837479,2364859616934056,1589393486985904808,887538215942695772862,138641422156226685576,4407060122819,1158632597125151400,5748479255930488,1968364502501637283,183706013420808327,779568546927797,776607820232900,500573228052135,1240681321392824,4936626312646310,4625435528888,6381316540271265,7031281218204,2418746390204,7515008985736,26308274240,13664357]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c156 : Ready 156 := advance c155 (by decide) e155 (by decide +kernel)

private def e156 : Entry := ⟨[3571712,3751936,2366976,1584384,1381440,2761856,2148880,1100064,2491016,1638724,49212,196812,696340,348200,140482,70849,43538,22817,532757,266794,667,359],
  [961758424202537016905231066853668754371673340361002331440095483842353627263,925447107209383641356693566732374543447280696353418601029834415858488092686883,1741102886954825471718876977641503516341549925966843803450981536184394953261836753005153,758870570017967223738999464048511423575397397687017115429148483540000256159557103710259937,1890423388619430397798808602472532730722778809426561789716175598002185785467015927577836669162,116528706653296112045350250120740382324071826937978994912582506516483976992820085659808075749794,255401115779538391167274175252629807807943072360428806759226248810526568381042678381435424605266562910885,27365313239255163784214778599705610009159708767802211827690827785602523895813616236208928884506870729860073696,72681256711899016249596950016285743170305602414238411186891840320781824925183739764539250839333763033426496568,64324078209230768520973602303238644270376447732452434182037200673713740943952833989316648480378365120821204328625342760],
  [1868556631707806152212156820650528],
  [2455775464338553495,905902426573021354,111542792590795936,110273332458635460,903686430695424652,743281566062256275,144964646742089416,742434457454956728,5712745402515587,3668955412851897,9989290486410,3352086416779901,3175752372336839,351807801507,1768036456274618,3521895016124,12257044498054,13175150738,14191762]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c157 : Ready 157 := advance c156 (by decide) e156 (by decide +kernel)

private def e157 : Entry := ⟨[3235840,954368,279144,139668,2168872,1090580,2142340,1654856,1868808,628740,217376,418320,1050194,526441,35973,17250,263825,3148810,2164998,2106242,135585,917585],
  [1678466004188713930069382560432001563897530395052253427124108215095,1861592872168970052902089431150717898770235209010777881846478956103646473925525597362486,85510338358463893279934193478400051455825663234657034982185662694430269436196699819700272128740193,102264486099751904539832491978912175131195536433380576799943460863902318897886258885102409542180144,1592620914275087700233370851164320176216949434876803965046556022121845528230083426474861730863157,1058299992350620507652992964034394671206882112570298922504908175155148271807216346612271089896,698912081766877855672768090238514901263382212545801976927357367554892428147835356507026510780341390386,340434267063162049767842340700706063018129977683369038545544312964755939897912290055428272,782096566260704144128724970494512070212887589746600776518749966440818518026933332393175968036,728384192207549351920316018687857762932534436618605962966052629333537980609735040042],
  [3393568],
  [19110699933940422,1319880996402795671,1096099555736698,1173512765393906836,882434082932924,3137620043661987,10535972935305,5373019847873,1481876600302277,759782554317646973,2839402058393,1943479311558,6061556860614,3175000221973572,6959067640500,3385124532,29681332]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c158 : Ready 158 := advance c157 (by decide) e157 (by decide +kernel)

private def e158 : Entry := ⟨[2736128,1454080,69816,1345796,2630724,803396,1148976,2277636,602248,3286048,315920,159816,2100486,35602,1051809,9417,393541,592514,2163754,1179953,541258,266897],
  [647538131349318661880261246076412812625747207084758037907473069638011,1989058998401100971166833800882558783270698024579865398308370714154377364533092125034857,628524942904320488758158311468837469593490233966555001876764527037066887874267161196082636914,10251699047186751295099152865316048676461885543844500392100044407637254435202878835896301691647438372,284681181949789345726728519572109542198889515788301840624312263131079069003448387205116064665995575971482794,170745660782952351537250063158404774481206998372245615908222956404711330804177616181090895781891236,1585280863996176614548407663613135999590932585620595446454238055590932466917610290590750593436000,1101434343573260801482549170751832639938764400036804481939905068348719758758650657413026760744582122033,13259647655850779270971620560551142974815835924782217646671289704759935001997580090911922340,840936931585005891263119492378933410681727474245455063376431926529240004542793770],
  [86779412826168],
  [920955486072007357,2009988883889857,417290745033326916771,1833514314055357,2331674671861909,1841501995825786,453643816097604283,709620140132996,452232584593737390,2117612960798904,1239032987684952,1625634220110565008,1192758074028922005,3878272396725328,523972004244954304,2185985086766742,846848382509250,2437231141500048,669903653749884,2856544394875587,3595295534714,920728263784065,2414725341883,5579837863083,20962153613,24187018]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c159 : Ready 159 := advance c158 (by decide) e158 (by decide +kernel)

private def e159 : Entry := ⟨[2703362,1474561,156208,102512,3148044,787596,1198600,1136672,804368,2195780,2269472,819408,2760840,1381380,33221,19978,139913,70726,2107682,1055009,532690,267793],
  [44714322531171718771296413642665660245597065109201856759032662204637312610574875690,430163101870717525058689537003945635607707978190700465249911048487339772166690994,44925881918108472257766630571037032718584164690437208853892788778031196134419496,469639156925630431841201741283444781684241933639332958083534166550366293301287088,30309824294095458776179159448154842276410731581640157081088228642144431529546881190,3424113573068193315553026515073781231618171572312866336524225035881331998086507923620,31067895993622216061116126179192170122190707470569654461580156503211519081289022597668,52377635320481217926012755607623070338696947972696507337995914816914341233555739180491690767840331813,66741720211711546746756932295025805134167763660140375256062829555652936029202116023346428250850,27760634124709403034987367801120045448659963607298576890630600490104885380123330726],
  [2113429697335800389557863488561484589],
  [83592344875135707279,9551721143378933945,20523094152085137,163826149543423157,723331270893421179,524466375902150311,849854686716514421,1024138041180354,41524288314533,2256975147377347,1030951747762315,1415089188811955,709963095024287,1660072280807605,1904018601635514,4656181428382395,1028890025834653,18722220013577900,2359569480349,5175310350478,8401502126256,630719574197,11361808059510,12753885365,14500290745,21819578]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c160 : Ready 160 := advance c159 (by decide) e159 (by decide +kernel)

private def e160 : Entry := ⟨[3203072,987136,278744,2232868,561444,336920,1771524,3220484,2310672,1614088,184480,323648,1051674,133793,527621,69137,33250,9546,3147814,2114130,266945,786825],
  [4870644941932264539841322334374413195734829657455422999560635,95153158452029921054541604925556230573998986900766830265154632570431215639125966212065,3854825857742744958006441844164994320519321558748332927475764438041924441702337338289253,146642319168841179142753642545376490470487536798951445773373956369230306652283197881491224823893874777983416,253740252254320651025918612012374185436694239223600727640814872534893532319949048471226894624,55925804905017908889288353646057520737626062562561108655040953127276913523518751393075562614479509101999180129,16280556191936249805127531652188066938194608887003851159180353920835633661941176929064466982,136453380747909085397513117711977237922708702527137340613744773165808374953485172385476924676672040,290930131016136198538635847902294247284791223545699535740683205808937180961011637850294398831020192,6258097828790997205875164560343357875359021614657530853745357859751974],
  [5574848021654709654829212251595191008086048],
  [1354043642497538725,2780034634970062445,1419357065898650,163226436823505596,217274106113748110,856407104336495,883604715277476,814419494329438,2047098760819394,163615524224313508,1101524714659596983,2540371828034722,1410352936190629,1119754484720654967,5605679383484010,2139987161280,2644958191626398,6135912919201,24970816102,6318694]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c161 : Ready 161 := advance c160 (by decide) e160 (by decide +kernel)

private def e161 : Entry := ⟨[3694592,495616,270952,2119940,2365536,1196308,213140,1086784,598184,627716,418432,1613848,8858,7429,33897,2116226,3146562,2622562,1573910,396033,329889,229401],
  [41175897751477051611472541669999818610424503097436342576535419739834677658859,63502499439840111823000838639547471150604375738130342737762436914509272097389119816489185,12670042940952224431822313970720968274148484937924370917302279825969846227941351517886678398822437,105900210456749921823067683528076374826433143467880976022583143616203640047345929836814819575885549947105,864786562511351339591693301039062308873850462232949657525345125258230428206584255196329843663532409358633,463644521903381009453280549269326001960382333604320850087985626501413012901441456822299560296,1592607563892206647168085617536575153859676194683645944404497887310588183621881751472889035688500,326169436590947046962026665190329490585065497345358188741971595581005666530412604697774295208,271355008988708752500306341652753917191140773851657004392987431040368855812123250144623853235922415264,1725232543379140003480591577140912093621475956479467448118248156073122],
  [1173099019521495675761851351351],
  [1137872098388099229,1048256197820182111,970656757592950342805,1138225595400070191,777196069849450177,758125036639414431,533009071926412,289748753813128313,464767955803833,108474734895195329,465527485777578,4515305566549149,1980997435170440,1024835331355306,2786456136336577,1767551251312288,923608298058909,884637639406784,2413914823313,8338683254950,10814868993175,9643548760150,4202500248219,2554637433,16244583060,4237972]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c162 : Ready 162 := advance c161 (by decide) e161 (by decide +kernel)

private def e162 : Entry := ⟨[3203072,987136,2101864,1131540,561448,401556,1771524,2184224,2302480,1622276,434312,323648,1050774,527649,133769,69137,33226,17762,3148834,2105938,266825,786821],
  [6476442811009435978044316653353258118926423977140648963605227,32211601230542194212295469700405324427940738648814013601413120221218082693963733869768231657,34586774591808409242968157211134880515175182830206149521725177956800861566469646296206183270884453681,14142151543819594561955846654062472080097225224993877011903895787071963569760417591987505,136671359819779161433987204979578114093991949108844588987826457990013342249866057102764736805751401,250900627106136014341387371070814155057325625650890613962945034431141929955836342421293349,644838144115826681993253831827492768158373040395974088002038882055620134832665275923705788147108390,8147274167650902698306080649624349867790431467657595112950787965844935644387314600512206944,601960625641039951738642430533621399399930177783505555918814248730674621655071175176563628422934636961958066,40850288877120414178791479041895982525841114338113775409202],
  [149555953759285086095635723433333445313694679092439517360],
  [722269128729114801,4867355993488025,489669102521091758,2689646052205183623,2040104535660982449,1269409939488356,1059869640972477,2762020305327414464,953915736631426,8815701422705,2227359454372488,2929530380015772,5508845827251,1878119188144,2483847989427,3926161416874,1935430153327,7507200464482,16784837700,9472113]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c163 : Ready 163 := advance c162 (by decide) e162 (by decide +kernel)

private def e163 : Entry := ⟨[2736128,1454080,70040,796708,548964,1147928,2394640,2277892,1106948,602304,2494752,1200200,36358,2097946,264593,4577,393765,593026,83018,1180185,2623778,1057985],
  [2280492506220882034428739060256643409122798430082335069115611808571,11949363485282780570105410226252648275002020642758649488613750137187904753751394045279270,1931529011343308570045032868211623843252971776005599984077856892271135617286246359009509,43745071085823415062934264710935820199458191322335963554617787288225400043406615336998126712918646114401,1003800448992173145660015664913317002331667350157877705736694425922149143132544419667322624351675727132960,2239200590100887158863680803387920869658266573114816528027791348911540192639910000701548934325134858405,2292947422430819526436590462357659491819734101976421190267297128544137142186596002309219724798694073014304,9017220856246277929244662799640422724110547963026215952460724486536395011381948601903025837444132,441903742102833180624953219466936146862464231126693554316378878012072708697768391536167480,11175010473754243029332915589450135634006922131548198],
  [6380676610667604591493937885207034944271686957004312333385959],
  [55596031009212428988,2094254114314690188,194089352566597019810,1227729817599820451,750165850906246,598283257953973412,4477441016141970,73645848662175402,326202720922697360,746309506102440,1595002554476211,1096374562352771,1939825764916919,2617870070848735853,561232945895239846,560035299256517817,748790252104830,1166459043633327,4548286372978866,5372479078053,2891251870671018,2401283473737894,4694940854815,7444537341113,2146687038597,6345700463228,4433947303,4783783]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c164 : Ready 164 := advance c163 (by decide) e163 (by decide +kernel)

private def e164 : Entry := ⟨[2801664,1388544,197016,3180612,2121828,1149456,660504,1840132,836100,2240800,123072,290856,35522,527890,1051921,5417,2622502,1311301,2230658,74177,147626,328217],
  [1689212245119044563481030444185305353724916477580107425913904583213883,1122219709005463764909475816483307175015936007025858716616270689679148767449557191413343857830,134835738958473460895240337174334375968449206141366751626521493803776295999203310624623021266176874,64729516563686293295271994640459558650543550883686994677751678049291719721390918666161882016048,2105845614778645111263685083669979943988565784550336136560193007243378827366978455477306,488512894968597205297676119514482253995542316520065597689119193086020968057801882762782116900,8195883291770051333165859621905229951407957135713056538527834322897982901038330546585334374151116849,3400729161984701959122200269476029100131800633535596322923755507001603260937995761621053935179683888,1548464562777131760752042007036980060200732154360924106138972515760115395173866221109945507832828878770894810528290,45220605737977796328030004504569751367000421739382638690],
  [14026010410464514663392638823441263645808823701230909056541203121384849639],
  [397589671651907730,1174074410754967191,379574173621349026,902554276488047750,905973414052253323,614432545820944485,613865460765069499,1764176487346875,147855749863480421,817159021079732,4865705510989954,1198973565846707,2646749442782358,2468282831261329,3442957633725,814969120660056,1932265608810398904,1622204724081850,9643145579176,3726297039531,3045807426189,13559456938,3466410]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c165 : Ready 165 := advance c164 (by decide) e164 (by decide +kernel)

private def e165 : Entry := ⟨[3235840,954368,2103472,279152,1090572,205068,2142344,1654852,1868832,628744,217360,418308,1050182,526449,35977,17234,263841,3148834,2165002,2106242,135569,917573],
  [1118149314745011683742101715430584190263180169123533518349705807091,22905499880927341617932290812649555784909731618123825643081183562837185363008622246,8959203465175123235971807382464928192547016567015308667439951621176497543040669769149954697432612,65419430750150436799958405471513644443455992410877018215620813485328160632713354674885367068772705,1589963802602187660412342675134888497415000737240278032548860250698660081355701051627981391913,16489886350020327573601786411738275189987461307437277641506308672295201570219675941904024302049773616,572651047467190510799925822030364670665214968414600797913064490089272258733758283024723171707391200,5680470756342132761012179442210888025545058858745339647286059385194725038291561258,17480980675782701825270781054078619162224070267484690149495634663031540164110429497213135955312429352,2267655662467914561932385039758511833495592],
  [1794684865299052077798515728164036507093902707583112962216296744979194422412508791343],
  [2718151928215108,760943090059751100,1282230548855597729,523722422076101256,668231580797148791,1336734169456523964,526816736425312038037,731552808087526338619,2400250137976482,1281807368552530100,853794411007538,867093927517517438,778123531018423,852143267149473,650563868701032600,1377841104626350,2504019765679735,778743765352108,1410886577482928,5253558652682864,1799842982318730,708577683109538,634712556358279,7506009563281,5095313405613,7924666029,5788845]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c166 : Ready 166 := advance c165 (by decide) e165 (by decide +kernel)

private def e166 : Entry := ⟨[3260416,929792,70352,2109888,2122020,1639568,672780,180268,1409048,1845252,307296,250368,1051662,67098,264401,527745,10533,3147970,2115330,2130530,135969,917529],
  [10036888222590327682448994015917455639859088395921564831809280139806836147,299030362685332878625147824669458717394899257684946561695853568084188648737088514341584756178725601,274501835201705280933533043284047225725996167433607385906479290561933137980942152009078129123495479908,5485247575710994740782950427985710061834396245494443060733500994685498388557183537420171537627138465,271080800423636244681934070917520170115353767165861315438425910332466814909155296044789961588472944685,670617827000495462434630120340198802649839348796359870306826141378026218413790559113830682900275791929,490166762089305390514038084354868037752308303164026420025812530413383927037154017924922629566895401376,127284122200419406807315465413884813822118512679926979758504812194912257655144376990572322,4317956521313795806727875553412609476725019389396299106027499626794826154481751334588405117831162693553378,356290571383315804393427345637061338809440294],
  [842848996604743881654720409260863464577963624104636270361446003817571435],
  [974963295097793196,37112376049640752828,1119151885619075670,668049326533046941,1301409956034558636,181204828479075515,849215926696424632,1059192095168647,3808382805625520,667915745675226236,668689526982761092,254144159425811120,993261228956660922,1139666980927728193,2188048687261367,2191966780064415,988128912633495,36416725866033340,142806195965618,2715814264344223,232534863092887114929,1657940056802465,709000195536541,3796230515869,1395733877935,3650468228268,1941608110248,10607910231682,4033913527,11547506311,4787900]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c167 : Ready 167 := advance c166 (by decide) e166 (by decide +kernel)

private def e167 : Entry := ⟨[3203072,987136,270568,2167316,1213480,545044,1771524,2266116,2302496,1622280,352400,323648,1050794,527621,134689,68241,34122,16850,3148806,2105954,266833,786825],
  [11298397101013678032974193390778744918843521984779789224772075,242016690652827978271560816993779111812900691944761890046349840243911414011817658858,7484858989371043831231480878740098766699007584284176269771666278111048803917900837,34160136232497792015482164995747663313999502608476749987170948678736772970145858160248926852194714945768,4288230766012955461790852338166447364131152397568865519524921477489437362787771029072489648106289,19599882813702149171166557708059191269564414692624263512328900489011800607650950341994466932414368305,3910983770824952540578605828652403888616297394386853517736629184662262632680562559816021973542,71663347910599070161709795575363090054528995595321992802551894499614887357457876685491704542767047120936,3711465841735105006746126145522474721076753403036935109840067570626401754670897309189781208100,480199802287304378464],
  [152682207959708540549179973100284997364035309699763125088421403282645828214010390229455886942340257305112739168934561,35180136564772],
  [1245605614136632406,600836403944064,1426628450762173108,905938024066778276,1554667339464645788,631881860993028255,268200552094580124856,1554069823610438214,707780396655116452,614252282319022248,1024834234767502,199396654912190116,506554507393019037,544453168613613211,163298386521135788,884085745059506,107552850123931,5007748537547933,3950083302004891,1377838825537696,1170863524439616,885532481879718,4513036225520811,1764257691666068,3524581721251,21369774721,14917636753,18670209]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c168 : Ready 168 := advance c167 (by decide) e167 (by decide +kernel)

private def e168 : Entry := ⟨[2719746,1458177,49560,330276,660548,544968,297264,3277860,3211844,689416,344720,3293256,3244080,1032192,11302,12869,13577,10898,2106442,1057329,530818,268673],
  [1675801404068897446927918505155314583069151225354423097,1722193753488455386714139809330746234868019074357841061,118624231569835650120050614736492072837734848326148533616387994156812619555377837686983481,27230964681439951141871304515022706347009797540956076091577407457129642290647253789489,33576417263363278825825334280872778234382820863802647967420840578615930172229848428912978102576,8800395956469199852561901342415178808150485301538390392656070649879623805558006448329056841752533544,8279582152169453328980651246433441628937564660324509920227173719386975755171270202210143381362789,6482112416072736467587962218967290775067392786085276041455651312231587314235407117786966940358822,8213146855230744295506887007906466161278551029573203394643603994942463224967632731147428,4833360533024320840665252],
  [1036869495982097368066770261847730805755192392130974086386307039628689653648975999263565162975497467876770476490657144406412706,64380114656883064051810],
  [289964190701229670,794368585912850019,19335231200177985107,2891179113923244,10111718424762153059,2540436788097192,2750649397157549,217090199363577012,127123413789107381,1588652136860280995,494650463657135,4093161843006632,2292152645756592,750439909332059,740745914924168,462468388502321023109,1355664737484953249,524359860722139793,10950976255583,2186325611300023,4479004786359,1454125378232,1891933335,12885143]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c169 : Ready 169 := advance c168 (by decide) e168 (by decide +kernel)

private def e169 : Entry := ⟨[3203072,987136,2101872,561456,401548,345100,1771524,3228688,2302472,1622276,176288,323648,1051662,527633,133793,69129,33250,17746,3147826,2105930,266945,786821],
  [3263326843267787827378235281816792828119123278235664236086003,4036245305576504053710873504031504801987538620846961283948861438844285515981191963643759345,34468021789749244195422552988900476583908726459844165049523088917142484543400802468408477906910719273,103718616373231619769019333214298228484350387423303724250515356308925244698503475993485043796012,8746966588467806342803021646687585751800927631427815192637257903543516640371652389935421668913728113,4203684986440655781029931436845579701211879496611412613523344893121119254310555226623883570976805,16488451208636599717138568002989585647191719621250476606743607084274032160482256805664127305005100,4127010442658362585033690521486584632908518629535119571647075212026118353388466101205696463903922,280881268923793761787044421590430579132920602951851755375613326960775503754625370097278431290604592,125881318997187679780309032],
  [4922882874959827720790850473748285620501610637089041035516558761821328182169977492790639003801865343944170099738926,9006134145985632],
  [388248718857746321553,921031363369917058,231090434518087190200,2617236063338912352,462179456635625622695,83735791076554076270,1029114104648894606,600748042035027552934,194377089468580584628,217656251884271761,758299995759729331,1012193108574153892,1059047017085109,816394348591599696,2118851792491092,38851056014495882,163117437128322230,1084285126775218862,1164183533322420,758861908488295063,1083160745941457022,2648814123539588,2931116008033857,2292774345133749,2118847635170964,2072734884019,1834063261683380,2629867723935,1808075393184,12256238686829,6864308363,25488056]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c170 : Ready 170 := advance c169 (by decide) e169 (by decide +kernel)

private def e170 : Entry := ⟨[3203072,987136,20848,2232880,303244,336908,1771524,3228688,2302468,1622280,692384,323648,1051662,526641,133765,69137,33250,17738,3147826,2106946,266945,786825],
  [4869866440182736356040837725488920980837687147200980034749171,123380300123171942189505715611919335365168858902242282403993276049104867166232921524977,66247758964796098880844020620175881671060993324816672428064646136899891999456401146995363623353393,146748706633986717213192248202071224610149452561877906832049265221499750652482589894715320025496801096681888,253736323996985685517839563215967142858752965522399274185338720041775245691835188461013444909,68531140459367051544260189297935722400002308993639538168168949802387925304995452469437984898855194463017,4409838581080547101433109135421703262023270903743057165797294948884675091787194465705940236530889202218,275553028493470991984827020192556984326648841002610713760910295141450142029959458538686062781637209202,14772148852408750520907331922375445510384284683960033089337367998232116783235111432883372745447395961904,442509179269288462372],
  [80243110304758625798434069621702423862152334024224657651186825533567040237625063009792692631600120683214256786988109094],
  [83787048240616088760,433439250152734898,3739806809479247,183037093197984932,487483961682497183,112143017029307237019,145985399383722670,957160628005964946,1065250038698545808,3388303873731200,469433955604315318,4618310567404708,560316298810163848,36974848931509,128925454547880585,564948350618291,1066591518175600814,2080561756694687,455260647416972391,506275298023894690,987585462436512,2841397458528,2144275089075,1523876556998752,1869248024330415,2974406478500,4348683282613,6959061330074,4269740939427,21885668458,8163434]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c171 : Ready 171 := advance c170 (by decide) e170 (by decide +kernel)

private def e171 : Entry := ⟨[2777088,1413120,1131056,2261296,274572,536652,1458336,2719824,352776,692484,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526674,263841,2106438,1054857],
  [466549790483914004232382815445869832797417573920974837935,338908664653012485210336850679206289501790054758598332985618966919069576363,405785013178848345095464146866941198704176877491745647442751667949899715501417798352641137,864620480911299635287494069383575680865820710976699734911855036944456469920634950644786605545777440999720,21568440535070877736945424060452739641659185608320302875544646396323342667380824121870633000,1784764415038264832195217983828904439902984433965658967451181213009517976751871636896354684993941408881,18194337975528647068438902291482359667604240424080460303173735565530014397138436589953180458573998434118470752,1053165491835688919724329285863665274150953515950409377154117029084220865572858418596339482214761929890,1101970735774769659217848931507556082483616252889759101867344877995921739033051052468935721121710050336],
  [23078868534173703438447762590626347908388443345014592313580930635951962962536135711035228277107184052170773157378004749151520937,35167239079984],
  [866772315533761175,758685928638670443,849500574447063714,740991419291033219,323686414699385616043,706792416591805067,1064967257900487331,994142012252398253,1389862983743859844,1318435957482753101,615627431770362532,689412228385894016,307586751569112691,217372778410841257,614182334736420477,686029984192870059,524111372717979828,3386929082308769,1986767024459916922,1481810447251617,951977364748972,603232225281714,3796365515942,109217327371318910,10948164782217,11694019184,17076313]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c172 : Ready 172 := advance c171 (by decide) e171 (by decide +kernel)

private def e172 : Entry := ⟨[3768320,3555328,2636032,1324544,1123648,2239104,2658832,1331488,164500,82280,2246680,1147940,196812,49212,534146,272705,268817,529698,622730,409669,2203,1127],
  [133903157016242255133357403665369122909012160021710521412414305648590683832447,425668429836130640169694291924623902227631963294635392006446847445285819725098560163,55744512453326163441856235519646056945598835961423725857557042290237981489693589479496418,60776615058877161728417431758894080947368127488163811850001781319161722829548359099215871474870329,7783550284904572303819345272954748232512300067907371247340863870145115960042842011276770528953829605,224384907640381185861092224235956525740511536429616581021055214326450744956252252712226,2256761688719826107374578057768666995914789266512338304644999594170941165792220144105885653760594276129058,4874786398685184964518372336686480559429120699582111304249552319395193648976923343030890806614120217074272,574530647922219008879571053183425380253220522795981611309154452983745329072738938008403145069887630096084461616,471683687458838384134688],
  [712603859572974253798555863516975847346798948494103093366715061904578300040671199527496866562729245976133074708521375051121587593169011,8982836350057306749898022136788486688],
  [92435334334412817080,64798324231883535544,101764782841779501751,65881829379166780088,352221717272030678161,1263831390015532714,1913723648450820232,1317700868062375551,201933511438957705,66027142008001053850,1823262362639861936,647116504631314022567,312296573507141440128656,198763268019618484,250698462180536,5816990704112788,199569409514215087,6888599916696,6753987674803,1235873222427278,251457759165107,3101251927712,2579408922927233,19872689826,9252511]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c173 : Ready 173 := advance c172 (by decide) e172 (by decide +kernel)

private def e173 : Entry := ⟨[126,3751937,3547137,919681,856321,2143233,1100289,1155592,2278416,2491584,1639200,2175048,1198128,542884,274754,786912,134290,70412,49692,42010,5318,2854],
  [26205984718185620163224677522198746336763797990394629743553691838915927834878,525186921643012566213304076024137141207867274836021984816275976990073830558357754971475498,120295880430448048941412965262078134095284738231489722611223834185229433520674392640236,67551094608131288844126236078000329308216280499038282439722279639144120234382933831063084807370802,1060166240013337196003722225595059289963622765030280241520116522565322807005571239015359856127588,31573443935308011508146322263300308313691820549853764595022507531430918522694938410183952864,233460746366721153140687724426220016884853059850452514412238792739050291901898621110150933154337,4043229961166805098977719321564971136916205582483199630262891405487895346160862516019124257,71639536626936501192043820733163061698544503983279925303423907603266434478279519196124985440605612153121,938329851498841320170298564004688414398268816427056],
  [],
  [1680417317843426432,2047727665424418,488574871711,4691862023303,1480780578583218,225501297781,2548545402546,7446267472499,9915872876216,15435353207,314487]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c174 : Ready 174 := advance c173 (by decide) e173 (by decide +kernel)

private def e174 : Entry := ⟨[3866624,3457024,1188960,1319744,1114592,2134548,2115612,2762768,168984,150568,2687748,103104,1329440,114828,537154,534818,273425,263045,725002,312449,4127,1251],
  [2829780057564226871819560308434736277557708234166410195299671979928732643,27158066484988673032477914401190404099009824887540150506830183344593579325491,870558030469170745588182578245932629379410749170442834489127003795165555857705981646905,833590396083775056240866941882930359230919623663592759984575406771109086201329720,27628201038245116641498769511924908963892670496848962672488622019560319497174722395358050353,8890243734607633454737319251885606205054758490291350910324445332727663462985134461556570196676258,529782097942043406445627468670044985944166167586302383030383838114168746742992417560566465442257120,19544342710802797595235514845055071192170186291504246425228925333882475056945834066146776691338581693989842725231569504,4432801264979671701519696734636488349432869379267036456623186290436245763833698926514783256541068818525947989921762356,746053062757920],
  [791944424931370505323344757446063800879043646667977280598320607018271076979691455326361092241837952098574984608072704954477095,264971953870555243762940574046227488],
  [212771798670917845159,236516034985128629,74277560466991285409,38265793444050707604,1798755812688021,1318192760867840658,165408624887001775,1191525026763187362,1029579104634030,90568918532146354,320171040905900,1732840102891677346,18199134467337902,1679396556596881537,1696737842582289561,1120630447722498721,36352212920505511,2506629634910357,1840469332750922,38974046418095,4162225575853125,2157952771843636,319142121728182,4351071939254,1305195878111410,8815427500192,9643826654386,7399336602,17997820568,6353560]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c175 : Ready 175 := advance c174 (by decide) e174 (by decide +kernel)

private def e175 : Entry := ⟨[2777088,1413120,1131056,2261296,274572,536652,1458336,2719824,614920,430340,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526930,263585,2106438,1054857],
  [466549790483914004232382815445869832797417573920974837935,338908664653012485210336850679206289501790054758598332985618966919069576363,509228337290997249017865332619324657790561863651578406255276744912691104799404238396071025,13119300000084783824623587362362557367091914539459580259988809851747323028478634135787262874311072293,5654037275625620173473821244903322980623105552107543329749835271702513563756417078813592876664996,9375934454624621036632161935407533997893493263514505268160331384476669935031236504981455256840384284931525745,16944797686793512815979483257656752516302903278270872503240459343216233135881311172884013294797589344,4118684653005947572924001940112449313712602934538483600642851659970548703841251587165901039920651426,38770518991130767489877785899767117351611153116946092947678598802184856017717184313055259301492164664914516000],
  [326339616328435969781534302662475783875748827051861945743433915227731955701028655578308726340262723776144484232694752530292951209,2429972282312736],
  [866772315802196631,758685928370234987,305006647486959360607,341970467128303454861,323685571583220705952,360470232955264764593,314461390370772668027,351247351909679445679,956843750946816147,1065352905162543247,689412228392477871,615627431773796010,596170199395773089,2081187093091484,758546768476549222,1841807067596493962,487731068193536138,2492121124999314595,758509035182939315,1273663300602538,2527164003426548838,1642801231261145263,994107305025419443,7163745970320,2344525314224,4725449601617510,23502555209,14452809]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c176 : Ready 176 := advance c175 (by decide) e175 (by decide +kernel)

private def e176 : Entry := ⟨[2777088,1413120,1131056,2261296,274572,536652,2506912,1671248,352776,692484,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526674,263841,2106502,1054793],
  [466549790483914004232382815445869832797417573920974837935,338908664653012485210336850679206289501790054758598332985618966919069576363,405785013178848345095464146866941198704176877491745647442751667949899715501417798352641137,864620480911299635287494069383575680865820710976699734911855036944456469920634950644786605545777440999720,3731342637003823772042994059203828638698908937626112733549688776252883782750216399201273366568,542167432273405726640450555471795221486962981409564354271409261668048642364240632853909423051082697897,69370972186129860014264175373751913832375683966069034436757803182750699448791786690088206297446524021408,67402863076214200556670143661952587182022517887048602488901307758598910540415758743920894193840825736482,4513672133733456524156309223452946175819901951233094717764667129737910731103208739990393573397685116046624],
  [1385661726780311245322286965550586497552591059606512012724098174523730376879365775255640453206134090573023722818388700479190296872,35167239276592],
  [38032732437811885226,213654679639255742110,614570736403898516,686628335272879725,1293889532811766448296,868729985561208625297,615066272553314466,686493164070296186,1944784039899304,2574592248154783,869485707294962814,1199168840859820,253403976708698280,687968498075599429,2908510793836,1095811527686315,3948575239216748,1101349479459644050,3667926103651930,1692294971981971,1199585470512811,4762455004287,6955976405102,22290673298,11054700]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c177 : Ready 177 := advance c176 (by decide) e176 (by decide +kernel)

private def e177 : Entry := ⟨[3457024,3866624,2131248,2121904,1184268,1116236,169504,101640,159876,92240,1327300,2753184,2687312,1344264,526089,532677,266914,264530,730113,317442,9267,6159],
  [159316458862358052060833785982786520823577914885679592141897079411,14182929534947952898035762082762957072519505127717652407392800021042735283,43167161653752600528541537149837149194312342659424174682744615402610252842,18297800321184457773866913879988449600631602065628490006095886412857845401893,95689152457202201301684544268756609474795001397913616663052129575248853617108005898594,207474087377691379284345598069626557212920166577559947439873604001388253918959729,64506172132592538673178407618187690006456972358239092971392081531987451205380101638488144270081503761438753,151548058501890423351163628939462618112705168463474701508864671867761462662652833284114786538051695827613682912296,24148894265854615296936268307727436224838148383777883975499530744585317040734913730923848230773213119469561776240],
  [11036540389815839436335127089505945173986520886832074639985246397338154888790772402042245561141355241750745125257714535966768,7967743254550274524873778700602182304],
  [1245572354990983828,1263548132888225941,1732874185868892833,1336450010397865121,1787692676686594209,1318369232485413524,1155283886680122005,344143166011942554,1904573186387121,957021739885866674,345659128386746506,957231751867464318,850062833059677345,850061392768467122,234684722556252852,493767594162351,1869532158298795,155303862450,11500047072905,37534949230256,567988635338375,3384654757931184,8882942411431,1876201575349899,10675154102384,532792719237296,6821356268696,18948616826,23915130]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c178 : Ready 178 := advance c177 (by decide) e177 (by decide +kernel)

private def e178 : Entry := ⟨[2777088,1413120,1131056,2261296,274572,536652,2506912,1671248,614920,430340,1726464,2466816,2098738,1050929,34117,19082,133510,67145,526930,263585,2106502,1054793],
  [466549790483914004232382815445869832797417573920974837935,338908664653012485210336850679206289501790054758598332985618966919069576363,509228337290997249017865332619324657790561863651578406255276744912691104799404238396071025,13119300000084783824623587362362557367091914539459580259988809851747323028478634135787262874311072293,978149084234730378898438634655928454663086784545059722276392674048820693568831266072428543065114788,295275995807197918559157487374923527812792742608337430942645418460189571793065076277972540086908058954501289,4134832154877773524514706464982369015634891847296886630460927511030931514704659168977711842617512,3439455966352543926374581702564961636516865568200309315086499200265650613156840436187572484835243105570,2481313215432368867106972308730992938327507531446896228339683332158836271500723251849228857500857602457834232416],
  [1496027912849225998590123707790737771147669672155829089941830643518752881559211448483155255605842934459440356911425475610670098728,530016191285280],
  [28356185684681719942,614219712479670436,614570736672333972,686628334736008813,597334312701967523,668650632427145868,686451163184030867,1941820222249652,2080629944530579,2081180638305415,596170131351840420,1945883270771364,1318719286148119709,1483534866902154,3142151914414163,2903544728240,1128244432668316,952599729997481,1878116104243803804,4126695320215637,3809141544531620,2617000134824,5034521462952,9261868176,11283775114,12628618]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c179 : Ready 179 := advance c178 (by decide) e178 (by decide +kernel)

private def e179 : Entry := ⟨[3203072,987136,2101872,561456,401548,345100,1771524,2184208,2302472,1622276,1220768,323648,1050766,527633,133793,69129,33250,17746,3147826,2105930,267841,786821],
  [3263326843267787827378235281816792828119123278235664236086003,32466230742761104788966837453980349336600501452540066994787476505292663340579978965558512369,142800697329819687952971233071671552915365544982120379371578643081889417687079428736862783523104438234465,5108599338264477543666751192732909234952503647443824519254478207554634638162047660683856164,601098434121155021452343354857410517669481949734434229427823135588424488612897797401542077625261209481923745840,52825895635467122879865807754496654098037553329612458789961923954187004306473978054578415918,1029923159968521664502258477902270723736076156893788916167609229531681331244974114860,85707538522041851127653024572071525017406686587648656209084733237508537848897612148640064179686640,3475203734072070661111146396282577470536907772255852623627696555035216207950179341652245116311600],
  [650747584829675302467630175129181266951670566593299935004780649944484346096694435419446093287914059272726717101316142,623461400458632713869325490498867942901792],
  [742152157304015527,231072524434795202224,741552920229607073,848621718918199461,489386870285878437,741130782933825169,83552226771451834002,2545072916184477815,236974670911665740,471405610304946873947,109146886815935149,992877645018195578,1451789818552951,55700522102491297,397832742240585875,249527296396442,2682830803472527,2419535489822917205,2432683050055312,4054403766827614,1010888049070250147,1060695336347821,559786602378611334,1798190472426631,830602636337933989,1094237430299820,1269477048350300,1062626339144365,1657458360405678,9711064761449,17995977371,10801819]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c180 : Ready 180 := advance c179 (by decide) e179 (by decide +kernel)

private def e180 : Entry := ⟨[3203072,987136,270552,2167332,545060,427032,1771524,2266116,2302480,1622280,1138848,323648,1050778,527621,134673,68257,34122,16866,3147814,2105938,267841,786825],
  [4870644941932264539841322334374413195734829657455422999560635,242483569784386588812792768123708806063021995248486217069856135663668614515591776698,1123936036553783400141269191922763002404543706847718151847960435732976468618299355750335130661,3312952861607890484875216766030079774072727382222940867131471493248137142066225494292479164102953632,2292415807362583504635613751655300125195462139703691551702788793743139272536748746200062080383288250358309,539040822603465034891369787288558984335852906292130670255544421700463533448083317858901625384,104232037636186745242706956175491974767078835755795935991267556792604362854589917322042849855530,1744896618569638497125003444839149805812390474211042903917229482339998837620814365560131459398527782066,207136634286384528467107283207170665189590654837428842276335317427367187557154895819328548],
  [69922665428002484386510098597467063448480045245658511792223798696349644606286912494292155453093452591936135386149964513,27052166115482865561464478242049408522400],
  [634806152710903970,921171756326911138,3349954245504670,524217676385028784,882031144520877,147920563547636815494,940558345877366394,2545353909456371325,637677487993305998443,1240820622849146,28593856462275805320,259319702393511783575,1127796637266286002811,1240748413736077,616264883560264733,524182492403791010,2894142780248654,2681448625372846,2578171312261783,920568249952836258,902624086225129636,3808317986864776,1590063299221021306,4795473267027006,2410435366057,2222680363049116,4823137460377,3583653526697,2151902914855532,5371131618989,9285203088,16382244001,6600853]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c181 : Ready 181 := advance c180 (by decide) e180 (by decide +kernel)

private def e181 : Entry := ⟨[126,2281473,1165313,2433537,3674369,1837185,926721,2334752,216080,676872,3179328,2109732,330258,1067208,271110,787590,528780,1049538,53352,98928,140340,3226],
  [14127718906615996975616615023190272849908768356362865467462708824683883361337598,92170254506978181518242264835784504638469139884733123723678501496608046253922918508346855276746987872340712,15872461365369262364808262507485747737258219888713046100441652974623844422336923898971910768760,407401753844811939161057001015010586270974245027622847564226805441881137899714604154221115442,326951178450502835356490034341890699880121729079279208126049699662273404079105212245817374753,60214564161281156936707496372078120944493300653657600577259918946159371813970227130561494141608,259692582634799167296680062530537171814440511972204947980369847769324649498403667919792242903329,2041142895469333260563353397903261849147268180419934077766777631330930745721533299877076108511456,16836118886158436100375094432209081412602880073792696838575029848154713688644167539581767823625718308],
  [],
  [1120737378299059811,271066947981441615,2997222266129454,1084213243514495107,18579363487588994,849921061940930705,846910119273134,7372445887627,5922225928871,19867144287,12885216928,284283]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c182 : Ready 182 := advance c181 (by decide) e181 (by decide +kernel)

private def e182 : Entry := ⟨[126,3317761,2892033,2769409,3229697,824321,1380481,2247744,1218564,302088,1122976,533392,2106208,23558,303256,82722,689232,328074,148068,1116204,525650,4254],
  [3631850440802370895490470473656514620514498749357701823537142052224077262356734,1019743011013861675945147840936886005366246853111565709088839716910742625422645604175045529314,4366195302854002584789254679809449639136023691612637860356887218673123474315040191783083193806818914,504444038739960293764659725115590935476963162332266660366673372287308152707338772030268017464,846195722948558326800393323356094369954684648483132013234828766378248605581745887852582945,16151883035283056197201046701128796257082170551006190338034544633687901242678567299130694700388,4056922285120322871367352237592446814952229865490649282780836978242881566412805273425438760,67875800830868807388930961160849599471279707587810615517989710149401404104244392295179459172382753,54299355568540465883038019483873421001516960190875923159194429453038120429174372360620794321441,28621723543585],
  [69060557965496],
  [6476274140298,464421944626838,1447590145589405,3321494798920,250156365176502,848009502446252,1040729785010,636358738099881,1730991542810754,1627777036238950,21762983525,14634464283,562805]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c183 : Ready 183 := advance c182 (by decide) e182 (by decide +kernel)

private def e183 : Entry := ⟨[126,3325953,3350529,807937,797185,1345665,2691329,722464,427584,2118032,1059208,2245680,1188424,54292,76298,598306,311492,6534,2163000,1081560,529446,264774],
  [6832708638968479136732286656807197827594492444610645678939818368825137072377299198,12673101533306422796120304542358529432476734031028696970474765568977800706817572144992372121488180,122207970988317351499752570520191627910038312962532631919998149857436471300251331992742,63270953986479304278527829546781101943982429000551117444169244941996687448973706745817274528,104300308272695690212910363087308488321104540054107575328853624426093113530270777085706964208673,438895768055406259962231550804788047659922436762661928706532115020967643620346268958001584,344024371587190842754733614663335549702807557571336053120239849028296567219771839674443041184,849013085211551888110448089696397366378064979232251789883101769654149151580099123233,13516940744980422757609456958324352910433118246573068656186027506790904080780396640],
  [6217992783219285420698401],
  [2083185709579953,2094959450736848973,745491179274832,1065922533377744985,487587593330672793,1390176405621586609,2001478140588,20270958224406658,3245403849902,2967848160411,5517695037029,6132946252967,2483702751917,971060391,25769125]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c184 : Ready 184 := advance c183 (by decide) e183 (by decide +kernel)

private def e184 : Entry := ⟨[3936256,253952,2266624,1251584,676224,365120,2761760,3221520,2400280,1597476,1392708,835720,8253,5058,2100754,1050918,525482,262238,134433,68177,34441,16837],
  [239845806638731207064950589667681341185786394560348101234653739767693439,111223920501626172768920332385533894605285766518139924955780897232657770549882531,12457106837055330973463445607941308292432368263668995094897843236830349762184441570673829130617101369,172332434195614171026119348956718511564326403947916259058648451443048732270498444315253373941170872817949985,15651820595759155571499544102263962001987276560504429498175868351282236258294062345490143931662536444047657830,3469309523000241535515551867720364286817216587735804373892946256772009272531925264163353125963643282496491068991670,1202069246164930340044367382213017372036757710621656834843050268230592645179678902230152089276034900535104648457161316,10767776139151997035516306517043174017251015500687643576300221357026655126891657795942126794139817653306556115826545227487906874,1108275572672608],
  [1121105079057678938622447581930192859641289490373910761170388475230496436648213540136515033373627501659116093252138644622240,2620571496289685276573476913106345313418418243529795256726435108393477577223461796357844790229828236364322],
  [472323962719219299,758263292336601754,123050233896890369109642,541671464876184717,342257570365051030681,1191841343047767199,2491099469719579266,669529340479607953,668473738701380256,277350988780165207187,351247281266854540446,1752684708423050347,469683895311060117,1823053659159183984,542374329702193768,614852550280918684,886655818316424287,1659044822315657,2327817664378467,4338007043245132,1797183304840,6684993440880,470701422591404696,17464342125,11056749]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c185 : Ready 185 := advance c184 (by decide) e184 (by decide +kernel)

private def e185 : Entry := ⟨[126,3934209,3342849,812033,1753089,2396417,209025,1066816,600224,827524,2265224,184578,1576032,3146568,2164888,69168,311620,265300,197162,4890,12438,25638],
  [176641786632632468275623079947926137846460049344055405803630822937321931006,64936740787489163956291699318783067037119667359760876293402619334952662850414915275897485428,6217097502667373664628130622843387223038751555310960748668554553595069861535103727585594,62903881592802839208030086466089707944822804300289527536814390243683178714646795198815933188394,495311010804331068241927308049445662519634417314960867719195251932423063101706703414147172,14862999050765683016941551883902249273985722562257479590502702323293713073182147204235808249605425444,18167844856746974805880216239127966003823320958977791019103647912894802486004949518261405771233205577521376,1134415641211155675267805897787298028924525688789254511418723181411160466542173642207693361312908627560744,14413897388721964573605042544640272145548286418648687981497772489044198034984],
  [7951893563477266714975517163838304616650316329454406026975561145264573538],
  [57005572994425469,920920165057070235,607363559106218,487520790892318894,1697391077237928,2505600849702996,2330780911564872,3740285695732325,776333865318058,2261508991786594,5859144920696,3869101591723,5443480743083,1860799070382,6748080473243,10262160411291,2295635554,26539658]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c186 : Ready 186 := advance c185 (by decide) e185 (by decide +kernel)

private def e186 : Entry := ⟨[126,3186945,2762753,3358721,2900481,1348609,856193,2117184,154626,1249424,598432,1376644,2106208,283654,41368,737314,36424,295692,141424,1082452,526890,4254],
  [113985729767381366217485040758192810501101486574552590714679647463488608665854,169464179255622833237974309970712756051593914220690579432382020638796251749495401942246,6706643881743143484329718811646854885146554272982371515527301046125361167968013038861198377340394751527796,8748477765485600058960153128008772858437834600383190741631620006731586941871059632083098213403725356,506215628937926268047651141910544502965801639860633226349108650684015630321734549434229492064,5806257199852194936440528595946931387193890768902955552946752224225945350480497441,837437353695314965769074077624233812863428080447999144343605754405166798797404283930071261485156385,32353874052336149865967920936387113762026051618828474291534237085253954045401454962496671265,107050757795009358199686475534489090028438484320294880886156985535009],
  [1798972160449264581471888885215041071964621021463504206567833822161738870075631077849121],
  [776279694967115936,1101279799385817766,1272009057417873,2579339257596031,1102368588752773719,1516177014944428,920818127109143145,5999801186965,307236341156721822,1597057323123,2147360475242,4479248575136,2761413154977,2764757289638,2482496645281,352612040353,9024267114074,9093252146799,1754582682,17868403]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c187 : Ready 187 := advance c186 (by decide) e186 (by decide +kernel)

private def e187 : Entry := ⟨[126,2789377,2427905,1466369,2631169,1642625,1100033,2539552,2564160,1382416,1216532,664132,26146,39192,594120,74946,49956,3466,525196,280626,2098792,1048982],
  [294567396388771983512889802165486885493838439435879360624238546392112300286,1010669321324207653555265873119399114687563024835919995797638298468064969350751690949692838,951860163264711711813136243324865994995488938268214018752266488974174705578646638975075946647446852003834170,339940958906248796725851270159293356293155891044871602811466216959573910792902175264657642128285473,1963694354972525383724002328022867527521307659891798435848207376298414242006618268521032002098,66733613791374673192069383433263159561884456185815629184266173223742658664176222829824588351521,259769845439931475897773018607714088521419820252188920885784528792909220515216758049889033249,8219478169553037389805925182604755858206181908482873281053243743019003508873237222037502668043421729,146492671001102010401],
  [4759934148835449691624929979321229955845105767062166117046040775086693883757492943751218790052758329082146621798352061873535777,96618613073182560790258091918172510659910436286964249517000996],
  [1031017022525838933,992943263519098515,470176960123297956,194161161665489438868,1305891811430539,360469700993638000268,307478778652186747,849798620024442,3563606175406138,1805002839854460049,1212217499771774052,270887305075025031,84710042725,523725714306961562,3631774822066751,425727376805028,4337663837247065,1107844970128,5095987660924,4894261797000,6960667462244,2417407326851,19481014432,1355936]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c188 : Ready 188 := advance c187 (by decide) e187 (by decide +kernel)

private def e188 : Entry := ⟨[126,3031041,2198529,1355777,2631169,1706241,1134721,2531392,2445344,1280016,1458196,274980,657736,84120,42306,541324,533316,5794,3466,102450,2098792,1048982],
  [5261071437092294356835396216271502465164280392468739429189374817417691390,15790197978777142347868687810376331423143919298233116415084644415227956599023675674496678,62978533277336803035531312759970153046091192316609984345931781697109181193476044411806064338743847487864,513591738410107978590996471694625987732174239337970278694588429388019654641225089554567320015228132258888360,820060712542232787761746748619018454141837332192094292852706552927565144290640988956625476965312816,2115314765387163359898206123839351094066752698743885662825201874442357775844954601248432628369441,21379758459598975163930999828084870414915123847611443440132908058931861839625302238563452508256,253891523913992514919331430733592241232308188359170230170732629784063421543076891068893344],
  [626654353718751200623276122346881735099834355663327095602056639173612059582594203811845673919149160301287514822234103073,437948902534222528241270601030856436392508899614567230744064138894084302530429140450314786],
  [598249587675794042,1209397452703581817,19394440774323855,722658295815383196,670776722252956,198623837142684316,523654037357009556,1066621681172502582,848405522198062692,163012579530411100,3244331598373944,1246484123921962051,4302203783776843,3243435161580662,1482772514915958,425430575292989343354,1128939955981448,1551566737538162,1083226025297755251,5647614367888,1518443946066496,2468005384301193,38221332157069,9159429886620,1311315355245,690427050135,897801299089,13291766940,4448386194,8345]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c189 : Ready 189 := advance c188 (by decide) e188 (by decide +kernel)

private def e189 : Entry := ⟨[126,3969,405633,2443265,1597953,3183617,753921,3686406,3412034,2555922,925730,1736714,606500,2196500,168088,288864,1061448,20036,34572,7376,68016,9128],
  [5868064469318672424166123377982240125846745503437588357605272343350363958322278654,25640011158415858965358326817753516828571887102602630709925666214465875168,1038928874286010283201486078221304823519767046942131495625548380320693930462164396035668009037189572598561,629265798951199114524409190821759064930218118389648202744129578470769227371212155789957195213963860117427718490556784,9230633277186706757933308925066489281610394003543072086289226161860747542436438955854068404891124181065997476,41710715187411351554536074114449559945911489591470952315674106825227313762822008807266874935975905617557214648760496,565285600274501337300007636182590878707154434820935837385047672973240427852961891420074346678305],
  [10595979642258150601493311921461755393173734245879283855904347656997955777753306751988228491097217674202726904,15125291406590662907068426494267777654542917850488693203755659478417905101176961643589928448696764983430390101681077509680662817,5357343947727036970840431635146912],
  [18649508343976586,601541201820631717505,9693264629851283586,108618228276954730,499362300440746170445,470596487802791034,217900539431405703,9315243738547130466,506133462760865412,179846924254852,9387300296428157576,36205341788615819,320516766881917,20412585036248663,470596760672434288,1065918403230071920,1245533038170092655,3772441176856646,3237738990212,38772018791008,1444362266274706493,596206897350353010,177719309015161,745139256745075,177713011015304,639587213687915,5032091585037,6545132503096,2416481898,14642606672,553030]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c190 : Ready 190 := advance c189 (by decide) e189 (by decide +kernel)

private def e190 : Entry := ⟨[126,3969,2398209,2302977,1458689,639105,1585409,3538978,2326594,2658322,1851402,1646598,213572,313416,2110512,1057572,268584,528792,74900,134752,36048,17292],
  [801956140379497779360182622407606686884336313598751683516001380634055553278,56650069950607311111153007349373751618503358589593852150474156271328069691231080941152423520696,559288980959231982763142213229425783059309841347813020900400670115008781692347735611263726899225627812,29106010541189317411010259596961948532926682108524118101638049467574306691192687890069011366665695447856,771076355558528394728600670206399802789633393167038697000089138270239743961336010669401748034256244328,8586160295755389470087091864343402277691968848638577716227451153107447570459725911397723792564375748920662128,9117772540755843487020471145046268881753528438831225183683717446545762275873237684226326153266],
  [565845141717993160094609469180668903669718681523179071616424601719392361183954538679117187078029756,133750494547279729049238429818113870891583341069777391924413550621391912770623685807090412029548492872858017093065830984225,33905861609582050579336608543138289712],
  [542797915470714449,138802879793960383107,480698571870727878242,9277734312622997614,9856345640688453254,111638190624827798623,903718102827799687,18519471896599762562,127126442535321169,21118886636698673,20623209568431674,3031847614559849,1841241570448536710,27853187355326578294,126419865247726191,1131822533882982,1767069143028282,523899919377408633,1155284848215341684,73192969654910,1410757036636803,181343218230414969,781492661035612,1175881835648,2004948117117,3446587817573,7576734171206,2819117636,1476680327,4217479]⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
private theorem c191 : Ready 191 := advance c190 (by decide) e190 (by decide +kernel)

private theorem examples : RamseyAssembly.CensusExamples := by
  have allRows : ∀ i : Fin 191, ∃ e : Entry, verify e (RamseyScores.expected i) = true :=
    fun i => c191 i i.isLt
  choose e checked using allRows
  have facts (i : Fin 191) := sound (e i) (RamseyScores.expected i) (checked i)
  exact RamseyAssembly.assemble (fun i => graph 22 (e i).adj)
    (fun i => (facts i).1) (fun i => (facts i).2.1)
    (fun i => (facts i).2.2.1) (fun i => (facts i).2.2.2)

end RamseyCompact

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1.H2 := RamseyCompact.examples
