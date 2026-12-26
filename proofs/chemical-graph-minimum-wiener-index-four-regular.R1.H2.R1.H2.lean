import OMAReductions.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1
import Mathlib

-- Step chemical-graph-minimum-wiener-index-four-regular.R1.H2.R1.H2: hypothesis H2 of reduction chemical-graph-minimum-wiener-index-four-regular.R1.H2.R1
-- Credit: @longvvy
-- Credit: @bigdog69-lab

/-!
Finite case `5 ≤ n ≤ 52` of `chemical-graph-minimum-wiener-index-four-regular.R1.H2.R1`.

For each `n ∈ {5, ..., 52}`, we exhibit an explicit connected 4-regular simple graph `H`
on `Fin n` of diameter at most 4 whose Wiener index is strictly below the reduction threshold.
The `n = 52` witness (`W = 3547 < 3548`) is taken from the reduction docstring of `@bigdog69-lab`.

Each witness is verified in the Lean kernel (via plain `decide`, without `native_decide`
or `set_option`) using precomputed `n`-bit distance-ball masks `b1, b2, b3 : List ℕ`:
- Adjacency check: `deg(u) ≤ 4`, all neighbors `< n`, loopless, symmetric.
- Ball check: `b1[u] = {u} ∪ N(u)`, `b2[u] = b1[u] ∪ ⋃_{w ∈ N(u)} b1[w]`,
  `b3[u] = b2[u] ∪ ⋃_{w ∈ N(u)} b2[w]`, and `b3[u] ∪ ⋃_{w ∈ N(u)} b3[w] = 2^n - 1`.
- Wiener bound: since `dist(u,v) ≤ [v ∉ b0[u]] + [v ∉ b1[u]] + [v ∉ b2[u]] + [v ∉ b3[u]]`,
  summing over all `u, v : Fin n` yields
  `(∑ u, ∑ v, dist(u,v)) + n + popSum(b1) + popSum(b2) + popSum(b3) ≤ 4 n²`.
-/

namespace OMA.ChemWienerH2

/-- Popcount of the lowest 13 bits of `m`. -/
def pop13 (m : ℕ) : ℕ :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) +
  ((m / 16) % 2) + ((m / 32) % 2) + ((m / 64) % 2) + ((m / 128) % 2) +
  ((m / 256) % 2) + ((m / 512) % 2) + ((m / 1024) % 2) + ((m / 2048) % 2) +
  ((m / 4096) % 2)

/-- Popcount of the lowest 52 bits of `m`. -/
def pop52 (m : ℕ) : ℕ :=
  pop13 m + pop13 (m / 8192) + pop13 (m / 67108864) + pop13 (m / 549755813888)

/-- Recursive popcount of the lowest `k` bits of `m`. -/
def popCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (m % 2) + popCount k (m / 2)

private lemma popCount_add (a b m : ℕ) :
    popCount (a + b) m = popCount a m + popCount b (m / 2 ^ a) := by
  induction a generalizing m with
  | zero => simp [popCount]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [popCount]
    rw [ih (m / 2), ← Nat.add_assoc]
    congr 2
    rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

private lemma popCount_13 (m : ℕ) : popCount 13 m = pop13 m := by
  unfold pop13
  simp [popCount, Nat.div_div_eq_div_mul]
  omega

private lemma popCount_52 (m : ℕ) : popCount 52 m = pop52 m := by
  unfold pop52
  rw [show (52 : ℕ) = 13 + 39 by omega, popCount_add, popCount_13]
  rw [show (39 : ℕ) = 13 + 26 by omega, popCount_add, popCount_13]
  rw [show (26 : ℕ) = 13 + 13 by omega, popCount_add, popCount_13, popCount_13]
  simp [Nat.div_div_eq_div_mul]
  omega

private lemma popCount_zero (k : ℕ) : popCount k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popCount, ih]

private lemma popCount_eq_pop52 {n m : ℕ} (hn : n ≤ 52) (hm : m < 2 ^ n) :
    popCount n m = pop52 m := by
  rw [← popCount_52]
  have hdiv : m / 2 ^ n = 0 := Nat.div_eq_of_lt hm
  have hadd : n + (52 - n) = 52 := Nat.add_sub_cancel' hn
  rw [← hadd, popCount_add, hdiv, popCount_zero, Nat.add_zero]

private lemma sum_fin_testBit_eq_popCount (n m : ℕ) :
    (∑ v : Fin n, if m.testBit v.val then 1 else 0) = popCount n m := by
  induction n generalizing m with
  | zero => simp [popCount]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    change (if m.testBit 0 = true then 1 else 0) +
      (∑ i : Fin n, if m.testBit (i.val + 1) = true then 1 else 0) = popCount (n + 1) m
    rw [popCount]
    have h0 : (if m.testBit 0 = true then (1 : ℕ) else 0) = m % 2 := by
      rw [Nat.testBit_zero]
      by_cases h : m % 2 = 0
      · simp [h]
      · have h1 : m % 2 = 1 := by omega
        simp [h1]
    have hrest : (∑ i : Fin n, if m.testBit (i.val + 1) = true then (1 : ℕ) else 0) =
        ∑ i : Fin n, if (m / 2).testBit i.val = true then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.testBit_succ]
    rw [h0, hrest, ih (m / 2)]

/-- Sum of `pop52` over a list of masks. -/
def popSum (b : List ℕ) : ℕ :=
  b.foldl (fun acc m => acc + pop52 m) 0

private lemma foldl_add_pop52 (b : List ℕ) (init : ℕ) :
    b.foldl (fun acc m => acc + pop52 m) init = init + popSum b := by
  induction b generalizing init with
  | nil => simp [popSum]
  | cons x xs ih =>
    simp only [List.foldl_cons, popSum]
    rw [ih (init + pop52 x), ih (0 + pop52 x)]
    omega

private lemma sum_fin_getD_pop52 {n : ℕ} (b : List ℕ) (hlen : b.length = n) :
    (∑ u : Fin n, pop52 (b.getD u.val 0)) = popSum b := by
  subst hlen
  have hfold : ∀ (l : List ℕ), (∑ i : Fin l.length, pop52 (l.getD i.val 0)) = popSum l := by
    intro l
    induction l with
    | nil => simp [popSum]
    | cons x xs ih =>
      change (∑ i : Fin (xs.length + 1), pop52 ((x :: xs).getD i.val 0)) = popSum (x :: xs)
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, popSum,
        List.foldl_cons]
      rw [foldl_add_pop52 xs (0 + pop52 x)]
      simp only [Nat.zero_add]
      rw [ih]
  exact hfold b

/-- Bitmask of a list of vertex indices. -/
def maskOf (ws : List ℕ) : ℕ :=
  ws.foldl (fun acc w => acc ||| (1 <<< w)) 0

/-- Union of ball masks over neighbors `ws`. -/
def unionNbrs (ws : List ℕ) (b : List ℕ) : ℕ :=
  ws.foldl (fun acc w => acc ||| b.getD w 0) 0

private lemma testBit_foldl_lor (f : ℕ → ℕ) (ws : List ℕ) (init v : ℕ) :
    (ws.foldl (fun acc w => acc ||| f w) init).testBit v = true ↔
      init.testBit v = true ∨ ∃ w ∈ ws, (f w).testBit v = true := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp]
    tauto

private lemma testBit_one_shiftLeft (u v : ℕ) :
    (1 <<< u).testBit v = true ↔ v = u := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

private lemma testBit_full {n v : ℕ} (hv : v < n) :
    ((1 <<< n) - 1).testBit v = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hv

/-- Boolean check for one vertex row of a diameter-≤-4 certificate. -/
def rowCheck (n : ℕ) (nbrs : List (List ℕ)) (b1 b2 b3 : List ℕ) (u : ℕ) : Bool :=
  let ws := nbrs.getD u []
  let b0u := 1 <<< u
  let b1u := b1.getD u 0
  let b2u := b2.getD u 0
  let b3u := b3.getD u 0
  let full := (1 <<< n) - 1
  (ws.length ≤ 4) &&
  (ws.all fun v => (v < n) && (v != u) && ((nbrs.getD v []).contains u)) &&
  (b1u == (b0u ||| maskOf ws)) &&
  (b2u == (b1u ||| unionNbrs ws b1)) &&
  (b3u == (b2u ||| unionNbrs ws b2)) &&
  ((b3u ||| unionNbrs ws b3) == full)

/-- Check all vertices `0, 1, ..., k-1` (recursion depth is `k ≤ 52`). -/
def checkRows (n : ℕ) (nbrs : List (List ℕ)) (b1 b2 b3 : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => rowCheck n nbrs b1 b2 b3 k && checkRows n nbrs b1 b2 b3 k

/-- Full boolean certificate checker for a graph of order `n ≤ 52` with threshold `target`. -/
def checkCert (n target : ℕ) (nbrs : List (List ℕ)) (b1 b2 b3 : List ℕ) : Bool :=
  (5 ≤ n) && (n ≤ 52) &&
  (nbrs.length == n) && (b1.length == n) && (b2.length == n) && (b3.length == n) &&
  checkRows n nbrs b1 b2 b3 n &&
  (4 * n * n < 2 * target + n + popSum b1 + popSum b2 + popSum b3)

private lemma checkRows_sound {n : ℕ} {nbrs : List (List ℕ)} {b1 b2 b3 : List ℕ} {k : ℕ}
    (h : checkRows n nbrs b1 b2 b3 k = true) :
    ∀ u, u < k → rowCheck n nbrs b1 b2 b3 u = true := by
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · exact ih h.2 u hlt
    · exact h.1

private lemma le_of_testBit_imp {a c : ℕ} (h : ∀ i, a.testBit i = true → c.testBit i = true) :
    a ≤ c := by
  have hland : a &&& c = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : a.testBit i
    · simp
    · simp [h i hi]
  rw [← hland]
  exact Nat.and_le_right

private lemma or_le_left {a b c : ℕ} (h : a ||| b = c) : a ≤ c :=
  le_of_testBit_imp fun i hi => by rw [← h, Nat.testBit_or, hi]; rfl

private lemma cert_sound {n target : ℕ} {nbrs : List (List ℕ)} {b1 b2 b3 : List ℕ}
    (hcert : checkCert n target nbrs b1 b2 b3 = true) :
    ∃ H : SimpleGraph (Fin n),
      OMA.S_chemical_graph_minimum_wiener_index_four_regular.Chemical H ∧
      OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener H < target := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hn5, hn52⟩, _hnbrLen⟩, hb1Len⟩, hb2Len⟩, hb3Len⟩, hrows⟩, hbound⟩
  have hrow : ∀ u : Fin n, rowCheck n nbrs b1 b2 b3 u.val = true :=
    fun u => checkRows_sound hrows u.val u.isLt
  have hdeg : ∀ u : Fin n, (nbrs.getD u.val []).length ≤ 4 := by
    intro u
    have hu := hrow u
    simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hu
    exact hu.1.1.1.1.1
  have hnbrProp : ∀ u : Fin n, ∀ v ∈ nbrs.getD u.val [],
      v < n ∧ v ≠ u.val ∧ u.val ∈ nbrs.getD v [] := by
    intro u v hv
    have hu := hrow u
    simp only [rowCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
      List.contains_eq_mem] at hu
    have hvp := hu.1.1.1.1.2 v hv
    exact ⟨hvp.1.1, hvp.1.2, hvp.2⟩
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => v.val ∈ nbrs.getD u.val []
    symm := ⟨fun u v h => (hnbrProp u v.val h).2.2⟩
    loopless := ⟨fun u h => (hnbrProp u u.val h).2.1 rfl⟩
  }
  have hb1eq : ∀ u : Fin n, b1.getD u.val 0 = (1 <<< u.val) ||| maskOf (nbrs.getD u.val []) := by
    intro u
    have hu := hrow u
    simp only [rowCheck, Bool.and_eq_true, beq_iff_eq] at hu
    exact hu.1.1.1.2
  have hb2eq : ∀ u : Fin n, b2.getD u.val 0 = b1.getD u.val 0 ||| unionNbrs (nbrs.getD u.val []) b1 := by
    intro u
    have hu := hrow u
    simp only [rowCheck, Bool.and_eq_true, beq_iff_eq] at hu
    exact hu.1.1.2
  have hb3eq : ∀ u : Fin n, b3.getD u.val 0 = b2.getD u.val 0 ||| unionNbrs (nbrs.getD u.val []) b2 := by
    intro u
    have hu := hrow u
    simp only [rowCheck, Bool.and_eq_true, beq_iff_eq] at hu
    exact hu.1.2
  have hb4eq : ∀ u : Fin n, b3.getD u.val 0 ||| unionNbrs (nbrs.getD u.val []) b3 = (1 <<< n) - 1 := by
    intro u
    have hu := hrow u
    simp only [rowCheck, Bool.and_eq_true, beq_iff_eq] at hu
    exact hu.2
  -- Monotonicity of ball bits
  have hb0_sub_b1 : ∀ u : Fin n, ∀ v, (1 <<< u.val).testBit v = true → (b1.getD u.val 0).testBit v = true := by
    intro u v hv; rw [hb1eq u, Nat.testBit_or, hv]; rfl
  have hb1_sub_b2 : ∀ u : Fin n, ∀ v, (b1.getD u.val 0).testBit v = true → (b2.getD u.val 0).testBit v = true := by
    intro u v hv; rw [hb2eq u, Nat.testBit_or, hv]; rfl
  have hb2_sub_b3 : ∀ u : Fin n, ∀ v, (b2.getD u.val 0).testBit v = true → (b3.getD u.val 0).testBit v = true := by
    intro u v hv; rw [hb3eq u, Nat.testBit_or, hv]; rfl
  -- Size bounds (< 2^n) for pop52 exactness
  have htwo : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have hb3_lt : ∀ u : Fin n, b3.getD u.val 0 < 2 ^ n := fun u => by
    have hle := or_le_left (hb4eq u)
    rw [htwo] at hle
    omega
  have hb2_lt : ∀ u : Fin n, b2.getD u.val 0 < 2 ^ n := fun u =>
    lt_of_le_of_lt (or_le_left (hb3eq u).symm) (hb3_lt u)
  have hb1_lt : ∀ u : Fin n, b1.getD u.val 0 < 2 ^ n := fun u =>
    lt_of_le_of_lt (or_le_left (hb2eq u).symm) (hb2_lt u)
  have hb0_lt : ∀ u : Fin n, (1 <<< u.val) < 2 ^ n := fun u => by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) u.isLt
  -- Distance bounds by ball level
  have hstep : ∀ (k : ℕ) (bk bk1 : List ℕ),
      (∀ u v : Fin n, (bk.getD u.val 0).testBit v.val = true → H.Reachable u v ∧ H.dist u v ≤ k) →
      (∀ u : Fin n, bk1.getD u.val 0 = bk.getD u.val 0 ||| unionNbrs (nbrs.getD u.val []) bk) →
      ∀ u v : Fin n, (bk1.getD u.val 0).testBit v.val = true → H.Reachable u v ∧ H.dist u v ≤ k + 1 := by
    intro k bk bk1 hprev heq u v hv
    rw [heq u, unionNbrs, Nat.testBit_or, Bool.or_eq_true, testBit_foldl_lor] at hv
    rcases hv with h0 | h1
    · obtain ⟨hr, hd⟩ := hprev u v h0
      exact ⟨hr, by omega⟩
    · rcases h1 with hfalse | ⟨w, hw, hwbit⟩
      · simp at hfalse
      · have hwn : w < n := (hnbrProp u w hw).1
        let w' : Fin n := ⟨w, hwn⟩
        have hadj : H.Adj u w' := hw
        obtain ⟨hr, hd⟩ := hprev w' v hwbit
        refine ⟨hadj.reachable.trans hr, ?_⟩
        obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
        have hle := H.dist_le (SimpleGraph.Walk.cons hadj p)
        simp only [SimpleGraph.Walk.length_cons, hp] at hle
        omega
  have hd1 : ∀ u v : Fin n, (b1.getD u.val 0).testBit v.val = true → H.Reachable u v ∧ H.dist u v ≤ 1 := by
    intro u v hv
    rw [hb1eq u, maskOf, Nat.testBit_or, Bool.or_eq_true, testBit_foldl_lor] at hv
    rcases hv with h0 | h1
    · rw [testBit_one_shiftLeft] at h0
      have huv : u = v := Fin.ext h0.symm
      subst huv
      exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
    · rcases h1 with hfalse | ⟨w, hw, hwbit⟩
      · simp at hfalse
      · rw [testBit_one_shiftLeft] at hwbit
        subst hwbit
        have hadj : H.Adj u v := hw
        exact ⟨hadj.reachable, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]⟩
  have hd2 := hstep 1 b1 b2 hd1 hb2eq
  have hd3 := hstep 2 b2 b3 hd2 hb3eq
  have hd4 : ∀ u v : Fin n, H.Reachable u v ∧ H.dist u v ≤ 4 := by
    intro u v
    have hv : (b3.getD u.val 0 ||| unionNbrs (nbrs.getD u.val []) b3).testBit v.val = true := by
      rw [hb4eq u]
      exact testBit_full v.isLt
    rw [unionNbrs, Nat.testBit_or, Bool.or_eq_true, testBit_foldl_lor] at hv
    rcases hv with h0 | h1
    · obtain ⟨hr, hd⟩ := hd3 u v h0
      exact ⟨hr, by omega⟩
    · rcases h1 with hfalse | ⟨w, hw, hwbit⟩
      · simp at hfalse
      · have hwn : w < n := (hnbrProp u w hw).1
        let w' : Fin n := ⟨w, hwn⟩
        have hadj : H.Adj u w' := hw
        obtain ⟨hr, hd⟩ := hd3 w' v hwbit
        refine ⟨hadj.reachable.trans hr, ?_⟩
        obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
        have hle := H.dist_le (SimpleGraph.Walk.cons hadj p)
        simp only [SimpleGraph.Walk.length_cons, hp] at hle
        omega
  -- Connected + max degree ≤ 4
  have hchem : OMA.S_chemical_graph_minimum_wiener_index_four_regular.Chemical H := by
    refine ⟨?_, ?_⟩
    · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact SimpleGraph.Connected.mk (fun u v => (hd4 u v).1)
    · intro u
      classical
      have hcard_eq : (H.neighborFinset u).card ≤ 4 := by
        calc (H.neighborFinset u).card
            ≤ (nbrs.getD u.val []).toFinset.card :=
              Finset.card_le_card_of_injOn Fin.val
                (fun v hv => by
                  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv
                  exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hv))
                (fun _ _ _ _ h => Fin.ext h)
          _ ≤ (nbrs.getD u.val []).length := List.toFinset_card_le _
          _ ≤ 4 := hdeg u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      convert hcard_eq using 2
      ext v
      simp
  -- Exact additive upper bound on sum of distances
  have hpair : ∀ u v : Fin n,
      H.dist u v +
        (if (1 <<< u.val).testBit v.val then 1 else 0) +
        (if (b1.getD u.val 0).testBit v.val then 1 else 0) +
        (if (b2.getD u.val 0).testBit v.val then 1 else 0) +
        (if (b3.getD u.val 0).testBit v.val then 1 else 0) ≤ 4 := by
    intro u v
    by_cases h0 : (1 <<< u.val).testBit v.val = true
    · have huv : u = v := Fin.ext ((testBit_one_shiftLeft u.val v.val).mp h0).symm
      have h1 := hb0_sub_b1 u v.val h0
      have h2 := hb1_sub_b2 u v.val h1
      have h3 := hb2_sub_b3 u v.val h2
      subst huv
      rw [if_pos h0, if_pos h1, if_pos h2, if_pos h3, SimpleGraph.dist_self]
    · by_cases h1 : (b1.getD u.val 0).testBit v.val = true
      · have h2 := hb1_sub_b2 u v.val h1
        have h3 := hb2_sub_b3 u v.val h2
        have hd := (hd1 u v h1).2
        rw [if_neg h0, if_pos h1, if_pos h2, if_pos h3]; omega
      · by_cases h2 : (b2.getD u.val 0).testBit v.val = true
        · have h3 := hb2_sub_b3 u v.val h2
          have hd := (hd2 u v h2).2
          rw [if_neg h0, if_neg h1, if_pos h2, if_pos h3]; omega
        · by_cases h3 : (b3.getD u.val 0).testBit v.val = true
          · have hd := (hd3 u v h3).2
            rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]; omega
          · have hd := (hd4 u v).2
            rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]; omega
  have hsumRow : ∀ u : Fin n,
      (∑ v : Fin n, H.dist u v) + 1 +
        pop52 (b1.getD u.val 0) + pop52 (b2.getD u.val 0) + pop52 (b3.getD u.val 0) ≤ 4 * n := by
    intro u
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpair u v)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    have hp0 : (∑ v : Fin n, if (1 <<< u.val).testBit v.val then 1 else 0) = 1 := by
      have : ∀ v : Fin n, (1 <<< u.val).testBit v.val = decide (v = u) := by
        intro v
        cases hb : (1 <<< u.val).testBit v.val
        · have : v ≠ u := fun h => by subst h; simp at hb
          simp [this]
        · have : v = u := Fin.ext ((testBit_one_shiftLeft u.val v.val).mp hb)
          simp [this]
      simp [this]
    have hp1 : (∑ v : Fin n, if (b1.getD u.val 0).testBit v.val then 1 else 0) =
        pop52 (b1.getD u.val 0) := by
      rw [sum_fin_testBit_eq_popCount, popCount_eq_pop52 hn52 (hb1_lt u)]
    have hp2 : (∑ v : Fin n, if (b2.getD u.val 0).testBit v.val then 1 else 0) =
        pop52 (b2.getD u.val 0) := by
      rw [sum_fin_testBit_eq_popCount, popCount_eq_pop52 hn52 (hb2_lt u)]
    have hp3 : (∑ v : Fin n, if (b3.getD u.val 0).testBit v.val then 1 else 0) =
        pop52 (b3.getD u.val 0) := by
      rw [sum_fin_testBit_eq_popCount, popCount_eq_pop52 hn52 (hb3_lt u)]
    rw [hp0, hp1, hp2, hp3] at hs
    linarith
  have hsumAll := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hsumRow u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsumAll
  rw [sum_fin_getD_pop52 b1 hb1Len, sum_fin_getD_pop52 b2 hb2Len, sum_fin_getD_pop52 b3 hb3Len]
    at hsumAll
  have hmul : n * (4 * n) = 4 * n * n := by ring
  rw [hmul] at hsumAll
  refine ⟨H, hchem, ?_⟩
  unfold OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener
  omega

-- Verified witnesses for n = 5..52
private theorem cert_5 : checkCert 5 11
  [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3]]
  [0x1f,0x1f,0x1f,0x1f,0x1f]
  [0x1f,0x1f,0x1f,0x1f,0x1f]
  [0x1f,0x1f,0x1f,0x1f,0x1f] = true := by decide

private theorem cert_6 : checkCert 6 19
  [[1,3,4,5],[0,2,3,4],[1,3,4,5],[0,1,2,5],[0,1,2,5],[0,2,3,4]]
  [0x3b,0x1f,0x3e,0x2f,0x37,0x3d]
  [0x3f,0x3f,0x3f,0x3f,0x3f,0x3f]
  [0x3f,0x3f,0x3f,0x3f,0x3f,0x3f] = true := by decide

private theorem cert_7 : checkCert 7 29
  [[1,3,5,6],[0,3,4,6],[3,4,5,6],[0,1,2,4],[1,2,3,5],[0,2,4,6],[0,1,2,5]]
  [0x6b,0x5b,0x7c,0x1f,0x3e,0x75,0x67]
  [0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f]
  [0x7f,0x7f,0x7f,0x7f,0x7f,0x7f,0x7f] = true := by decide

private theorem cert_8 : checkCert 8 41
  [[1,3,4,7],[0,5,6,7],[3,4,5,6],[0,2,4,5],[0,2,3,6],[1,2,3,7],[1,2,4,7],[0,1,5,6]]
  [0x9b,0xe3,0x7c,0x3d,0x5d,0xae,0xd6,0xe3]
  [0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff]
  [0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff] = true := by decide

private theorem cert_9 : checkCert 9 55
  [[2,3,6,8],[3,4,6,7],[0,3,6,8],[0,1,2,5],[1,5,6,7],[3,4,7,8],[0,1,2,4],[1,4,5,8],[0,2,5,7]]
  [0x14d,0xda,0x14d,0x2f,0xf2,0x1b8,0x57,0x1b2,0x1a5]
  [0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff]
  [0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff,0x1ff] = true := by decide

private theorem cert_10 : checkCert 10 71
  [[4,6,7,8],[4,5,6,8],[3,4,6,9],[2,5,8,9],[0,1,2,6],[1,3,7,9],[0,1,2,4],[0,5,8,9],[0,1,3,7],[2,3,5,7]]
  [0x1d1,0x172,0x25c,0x32c,0x57,0x2aa,0x57,0x3a1,0x18b,0x2ac]
  [0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff]
  [0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff,0x3ff] = true := by decide

private theorem cert_11 : checkCert 11 89
  [[1,2,7,10],[0,2,5,8],[0,1,3,4],[2,6,9,10],[2,5,7,10],[1,4,6,8],[3,5,7,9],[0,4,6,8],[1,5,7,9],[3,6,8,10],[0,3,4,9]]
  [0x487,0x127,0x1f,0x64c,0x4b4,0x172,0x2e8,0x1d1,0x3a2,0x748,0x619]
  [0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff]
  [0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff,0x7ff] = true := by decide

private theorem cert_12 : checkCert 12 109
  [[6,7,8,9],[2,5,6,9],[1,4,7,10],[4,6,10,11],[2,3,8,11],[1,6,8,10],[0,1,3,5],[0,2,9,10],[0,4,5,11],[0,1,7,11],[2,3,5,7],[3,4,8,9]]
  [0x3c1,0x266,0x496,0xc58,0x91c,0x562,0x6b,0x685,0x931,0xa83,0x4ac,0xb18]
  [0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff]
  [0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff,0xfff] = true := by decide

private theorem cert_13 : checkCert 13 131
  [[5,7,8,11],[3,4,8,10],[3,6,7,12],[1,2,5,11],[1,6,8,9],[0,3,9,12],[2,4,7,9],[0,2,6,10],[0,1,4,12],[4,5,6,11],[1,7,11,12],[0,3,9,10],[2,5,8,10]]
  [0x9a1,0x51a,0x10cc,0x82e,0x352,0x1229,0x2d4,0x4c5,0x1113,0xa70,0x1c82,0xe09,0x1524]
  [0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff]
  [0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff,0x1fff] = true := by decide

private theorem cert_14 : checkCert 14 155
  [[7,8,10,11],[2,9,11,13],[1,4,6,10],[7,8,10,11],[2,7,9,12],[9,10,12,13],[2,8,12,13],[0,3,4,13],[0,3,6,9],[1,4,5,8],[0,2,3,5],[0,1,3,12],[4,5,6,11],[1,5,6,7]]
  [0xd81,0x2a06,0x456,0xd88,0x1294,0x3620,0x3144,0x2099,0x349,0x332,0x42d,0x180b,0x1870,0x20e2]
  [0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff]
  [0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff,0x3fff] = true := by decide

private theorem cert_15 : checkCert 15 181
  [[1,6,11,12],[0,3,4,9],[6,7,9,10],[1,8,10,12],[1,5,6,14],[4,7,8,11],[0,2,4,8],[2,5,9,12],[3,5,6,13],[1,2,7,13],[2,3,11,14],[0,5,10,13],[0,3,7,14],[8,9,11,14],[4,10,12,13]]
  [0x1843,0x21b,0x6c4,0x150a,0x4072,0x9b0,0x155,0x12a4,0x2168,0x2286,0x4c0c,0x2c21,0x5089,0x6b00,0x7410]
  [0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff]
  [0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff,0x7fff] = true := by decide

private theorem cert_16 : checkCert 16 211
  [[1,7,10,12],[0,3,4,6],[6,8,11,12],[1,11,13,14],[1,5,9,11],[4,8,10,14],[1,2,10,15],[0,8,11,15],[2,5,7,13],[4,12,13,15],[0,5,6,13],[2,3,4,7],[0,2,9,14],[3,8,9,10],[3,5,12,15],[6,7,9,14]]
  [0x1483,0x5b,0x1944,0x680a,0xa32,0x4530,0x8446,0x8981,0x21a4,0xb210,0x2461,0x89c,0x5205,0x2708,0xd028,0xc2c0]
  [0xffff,0xfeff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xfffd,0xffff,0xf7ff,0xfbff,0xffff,0xffff,0xffff,0xffff]
  [0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff,0xffff] = true := by decide

private theorem cert_17 : checkCert 17 248
  [[1,8,9,10],[0,7,14,16],[3,4,11,16],[2,9,13,16],[2,7,8,12],[6,7,9,11],[5,8,15,16],[1,4,5,13],[0,4,6,10],[0,3,5,12],[0,8,11,13],[2,5,10,14],[4,9,14,15],[3,7,10,15],[1,11,12,15],[6,12,13,14],[1,2,3,6]]
  [0x703,0x14083,0x1081c,0x1220c,0x1194,0xae0,0x18160,0x20b2,0x551,0x1229,0x2d01,0x4c24,0xd210,0xa488,0xd802,0xf040,0x1004e]
  [0x17ffb,0x1ffff,0x17ffe,0x1beff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1bff7,0x1ffff,0xefff,0x1ffff,0xfbff,0x1ffff,0x1fef7,0x1fffa,0x1ebff]
  [0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff,0x1ffff] = true := by decide

private theorem cert_18 : checkCert 18 284
  [[1,8,10,16],[0,4,7,17],[5,6,8,12],[8,9,13,17],[1,12,13,14],[2,11,13,16],[2,7,10,14],[1,6,9,11],[0,2,3,11],[3,7,12,16],[0,6,13,15],[5,7,8,15],[2,4,9,15],[3,4,5,10],[4,6,16,17],[10,11,12,17],[0,5,9,14],[1,3,14,15]]
  [0x10503,0x20093,0x1164,0x22308,0x7012,0x12824,0x44c4,0xac2,0x90d,0x11288,0xa441,0x89a0,0x9214,0x2438,0x34050,0x29c00,0x14221,0x2c00a]
  [0x3efff,0x3ffdb,0x1fffd,0x3ffbf,0x3f6ff,0x1fffd,0x3fff7,0x3dfff,0x3bfef,0x3fbff,0x3fdff,0x3bfef,0x3fffe,0x3ff7f,0x3f6ff,0x2ffff,0x37fff,0x3ffdb]
  [0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff,0x3ffff] = true := by decide

private theorem cert_19 : checkCert 19 328
  [[8,10,12,16],[2,11,14,15],[1,4,6,8],[8,9,13,17],[2,5,9,16],[4,12,13,15],[2,7,10,17],[6,9,11,12],[0,2,3,15],[3,4,7,18],[0,6,13,18],[1,7,13,16],[0,5,7,14],[3,5,10,11],[1,12,17,18],[1,5,8,18],[0,4,11,17],[3,6,14,16],[9,10,14,15]]
  [0x11501,0xc806,0x156,0x22308,0x10234,0xb030,0x204c4,0x1ac0,0x810d,0x40298,0x42441,0x12882,0x50a1,0x2c28,0x65002,0x48122,0x30811,0x34048,0x4c600]
  [0x7fdfd,0x7f9f6,0x3cfff,0x7effd,0x7bbff,0x5ffbf,0x77fdf,0x77eff,0x7b77f,0x7fffc,0x7ffed,0x3feff,0x7fff3,0x7bffb,0x7deef,0x4ff3f,0x37fff,0x77fdf,0x6f7fb]
  [0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff,0x7ffff] = true := by decide

private theorem cert_20 : checkCert 20 375
  [[7,10,14,16],[2,6,14,19],[1,7,8,13],[6,7,17,18],[8,9,15,19],[6,9,10,12],[1,3,5,16],[0,2,3,12],[2,4,10,17],[4,5,13,14],[0,5,8,11],[10,13,18,19],[5,7,15,17],[2,9,11,16],[0,1,9,18],[4,12,16,18],[0,6,13,15],[3,8,12,19],[3,11,14,15],[1,4,11,17]]
  [0x14481,0x84046,0x2186,0x600c8,0x88310,0x1660,0x1006a,0x108d,0x20514,0x6230,0xd21,0xc2c00,0x290a0,0x12a04,0x44203,0x59010,0x1a041,0xa1108,0x4c808,0xa0812]
  [0x5ffef,0xf6bff,0xb7fdf,0xfd9ef,0xfff36,0x3fffb,0xff6ef,0x7f5ef,0xabfbf,0xdff77,0xf7ff5,0xfef3f,0xf97fd,0xdeff7,0xdeeff,0xffbf9,0x5feff,0xe9dfe,0xffedb,0xeff5e]
  [0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff,0xfffff] = true := by decide

private theorem cert_21 : checkCert 21 425
  [[4,5,10,18],[3,5,10,15],[5,7,12,19],[1,4,9,20],[0,3,11,19],[0,1,2,17],[7,9,17,20],[2,6,10,16],[14,18,19,20],[3,6,13,18],[0,1,7,14],[4,12,16,17],[2,11,13,20],[9,12,14,15],[8,10,13,17],[1,13,16,19],[7,11,15,18],[5,6,11,14],[0,8,9,16],[2,4,8,15],[3,6,8,12]]
  [0x40431,0x842a,0x810a4,0x10021a,0x80819,0x20027,0x1202c0,0x104c4,0x1c4100,0x42248,0x4483,0x31810,0x103804,0xf200,0x26500,0x9a002,0x58880,0x24860,0x50301,0x88114,0x101148]
  [0xf4fbf,0x1be6bf,0x1bbdf7,0x1cbf7b,0x1f9f3f,0xedcff,0x177fec,0x1fdee7,0x1ff75d,0x17f3db,0x7e5ff,0x1ff8fd,0x1bfbfc,0x1fff4e,0x1effe3,0xdffbe,0xfbfd7,0x137ff7,0x1deff9,0x1df9bf,0x1e7bde]
  [0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff,0x1fffff] = true := by decide

private theorem cert_22 : checkCert 22 478
  [[12,16,18,21],[5,13,16,20],[11,14,17,18],[5,8,10,19],[10,14,15,16],[1,3,11,15],[8,12,13,17],[8,15,18,20],[3,6,7,21],[11,13,15,21],[3,4,13,18],[2,5,9,12],[0,6,11,19],[1,6,9,10],[2,4,20,21],[4,5,7,9],[0,1,4,17],[2,6,16,19],[0,2,7,10],[3,12,17,20],[1,7,14,19],[0,8,9,14]]
  [0x251001,0x112022,0x64804,0x80528,0x1c410,0x882a,0x23140,0x148180,0x2001c8,0x20aa00,0x42418,0x1a24,0x81841,0x2642,0x304014,0x82b0,0x30013,0xb0044,0x40485,0x1a1008,0x184082,0x204301]
  [0x2f5fd7,0x1beefb,0x3f5ef5,0x3ebdfa,0x37e6bf,0x19bfbe,0x2b3fcf,0x3cc7ff,0x3ef7e9,0x20fff7,0xde7ff,0x2efa6f,0x3f3b6d,0x37bf7a,0x3fcf97,0x35efba,0x3ff477,0x1f795f,0x37fd9d,0x1b5def,0x3ff1be,0x35fbdd]
  [0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff,0x3fffff] = true := by decide

private theorem cert_23 : checkCert 23 534
  [[2,7,14,17],[4,5,9,14],[0,4,13,16],[7,8,12,16],[1,2,6,18],[1,8,17,19],[4,10,19,21],[0,3,10,20],[3,5,11,21],[1,12,13,21],[6,7,11,15],[8,10,14,18],[3,9,17,18],[2,9,15,19],[0,1,11,15],[10,13,14,22],[2,3,19,22],[0,5,12,22],[4,11,12,20],[5,6,13,16],[7,18,21,22],[6,8,9,20],[15,16,17,20]]
  [0x24085,0x4232,0x12015,0x11188,0x40056,0xa0122,0x280450,0x100489,0x200928,0x203202,0x8cc0,0x44d00,0x61208,0x8a204,0xc803,0x40e400,0x49000c,0x421021,0x141810,0x92060,0x740080,0x300340,0x538000]
  [0x53fcbf,0x2efb77,0x4fe2df,0x7f1fad,0x3d7e77,0x6b7b7b,0x3daff6,0x77ddcd,0x3f5fea,0x3ef37e,0x7cedd9,0x34ddfb,0x773bbb,0x69f677,0x46efb7,0x5beec7,0x5bb1fd,0x5fd3af,0x765fde,0x6ba77e,0x779fd9,0x7c3ffa,0x7ff4ad]
  [0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff,0x7fffff] = true := by decide

private theorem cert_24 : checkCert 24 593
  [[2,6,20,23],[13,15,17,19],[0,3,10,19],[2,12,14,17],[9,15,21,23],[16,17,22,23],[0,7,11,15],[6,8,9,16],[7,14,18,20],[4,7,13,18],[2,11,13,22],[6,10,16,21],[3,15,20,22],[1,9,10,14],[3,8,13,23],[1,4,6,12],[5,7,11,19],[1,3,5,21],[8,9,19,22],[1,2,16,18],[0,8,12,21],[4,11,17,20],[5,10,12,18],[0,4,5,14]]
  [0x900045,0xaa002,0x8040d,0x2500c,0xa08210,0xc30020,0x88c1,0x103c0,0x144180,0x42290,0x402c04,0x210c40,0x509008,0x6602,0x806108,0x9052,0x908a0,0x22002a,0x4c0300,0xd0006,0x301101,0x320810,0x441420,0x804031]
  [0xb8ddfd,0x2ff67e,0xdf7c4f,0xfaf52f,0xb6faf3,0xef5cbb,0xb19fd7,0x1debf1,0xfd73c9,0xede7d2,0x6d7e6f,0x7bacf5,0x76d57f,0xceef9e,0x9677bf,0xfabadb,0xef0fe6,0xfbf83e,0x5d77b6,0x4fafaf,0xf6d9dd,0xb39f7b,0xdfbf2c,0xf3e37d]
  [0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff,0xffffff] = true := by decide

private theorem cert_25 : checkCert 25 655
  [[9,13,20,23],[3,8,18,23],[6,7,8,21],[1,16,21,24],[7,10,12,20],[7,9,14,17],[2,9,12,22],[2,4,5,16],[1,2,14,15],[0,5,6,24],[4,11,13,22],[10,21,23,24],[4,6,17,19],[0,10,16,19],[5,8,19,20],[8,16,17,22],[3,7,13,15],[5,12,15,23],[1,20,22,24],[12,13,14,21],[0,4,14,18],[2,3,11,19],[6,10,15,18],[0,1,11,17],[3,9,11,18]]
  [0x902201,0x84010a,0x2001c4,0x121000a,0x101490,0x242a0,0x401244,0x100b4,0xc106,0x1000261,0x402c10,0x1a00c00,0xa1050,0x92401,0x184120,0x438100,0x1a088,0x829020,0x1540002,0x287000,0x144011,0x28080c,0x448440,0x820803,0x1040a08]
  [0x19f6e73,0x1f7c90f,0x69dbfe,0x1adab8e,0x5f7cf5,0x19bd3f5,0x16e97f5,0x33f7fc,0xffc1ee,0x1d67aed,0x1fdbcd1,0x1ee2e1f,0xfaf6f4,0xf9fe99,0x3ef3b7,0xc7f5ee,0x16ba5bf,0xcbdbf3,0x1d4cf5b,0x3b7d7d,0x1dc77b3,0x1a97dce,0x157bf56,0x1b6bf2b,0x1f50e6b]
  [0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff,0x1ffffff] = true := by decide

private theorem cert_26 : checkCert 26 720
  [[1,2,4,20],[0,9,14,21],[0,13,18,25],[4,12,13,16],[0,3,11,15],[10,12,14,20],[8,14,15,20],[9,14,16,25],[6,9,11,22],[1,7,8,12],[5,16,17,23],[4,8,17,21],[3,5,9,18],[2,3,21,24],[1,5,6,7],[4,6,23,24],[3,7,10,22],[10,11,24,25],[2,12,22,23],[20,21,23,25],[0,5,6,19],[1,11,13,19],[8,16,18,24],[10,15,18,19],[13,15,17,22],[2,7,17,19]]
  [0x100017,0x204203,0x2042005,0x13018,0x8819,0x105420,0x10c140,0x2014280,0x400b40,0x1382,0x830420,0x220910,0x41228,0x120200c,0x40e2,0x1808050,0x410488,0x3020c00,0xc41004,0x2b80000,0x180061,0x282802,0x1450100,0x8c8400,0x142a000,0x20a0084]
  [0x23cea7f,0x387bf7,0x3fe309f,0x165bebd,0x1b3b95f,0x9f56eb,0x1d8cbf3,0x24b57ee,0x177dbd2,0x2655beb,0x3dfdca8,0x36aaf5b,0xd577be,0x36fb81f,0x231d7e3,0x1deed59,0x3c777b8,0x3ebadb4,0x3cdb72d,0x2beace7,0x2b8d577,0x3ba6b1f,0x1c7bfcc,0x3ff9474,0x3e7ad5c,0x3bf6e85]
  [0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff,0x3ffffff] = true := by decide

private theorem cert_27 : checkCert 27 788
  [[4,6,7,11],[8,9,14,20],[5,15,24,26],[8,13,15,18],[0,9,10,17],[2,20,22,23],[0,23,24,25],[0,8,12,21],[1,3,7,25],[1,4,13,22],[4,15,22,25],[0,16,22,26],[7,15,16,19],[3,9,19,24],[1,18,25,26],[2,3,10,12],[11,12,18,20],[4,19,21,23],[3,14,16,23],[12,13,17,26],[1,5,16,21],[7,17,20,24],[5,9,10,11],[5,6,17,18],[2,6,13,21],[6,8,10,14],[2,11,14,19]]
  [0x8d1,0x104302,0x5008024,0x4a108,0x20611,0xd00024,0x3800041,0x201181,0x200018a,0x402212,0x2408410,0x4410801,0x99080,0x1082208,0x6044002,0x940c,0x151800,0xaa0010,0x854008,0x40a3000,0x310022,0x1320080,0x400e20,0x860060,0x1202044,0x2004540,0x4084804]
  [0x7e31fd1,0x67563ba,0x5f8fc6c,0x38df78e,0x2eaaed3,0x5f78e66,0x3a66df5,0x33b99db,0x234f7cb,0x15a6f3b,0x242df7d,0x45d5ef5,0x43fbd8d,0x56eb35e,0x69d4f4e,0x74db5bc,0x4fdd8ab,0x5be36f1,0x697f96a,0x5abfa9c,0x1f75ba6,0x1bb31f7,0x6d1ae37,0x3ff407d,0x7baa2ed,0x7c4c5db,0x74ff827]
  [0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff,0x7ffffff] = true := by decide

private theorem cert_28 : checkCert 28 859
  [[1,7,19,20],[0,3,6,23],[12,18,20,27],[1,4,26,27],[3,5,7,24],[4,10,19,21],[1,11,16,21],[0,4,16,25],[12,13,15,24],[15,19,23,24],[5,12,14,25],[6,15,22,25],[2,8,10,16],[8,20,21,26],[10,22,23,27],[8,9,11,27],[6,7,12,26],[18,19,25,26],[2,17,21,23],[0,5,9,17],[0,2,13,22],[5,6,13,18],[11,14,20,24],[1,9,14,18],[4,8,9,22],[7,10,11,17],[3,13,16,17],[2,3,14,15]]
  [0x180083,0x80004b,0x8141004,0xc00001a,0x10000b8,0x280430,0x210842,0x2010091,0x100b100,0x1888200,0x2005420,0x2408840,0x11504,0x4302100,0x8c04400,0x8008b00,0x40110c0,0x60e0000,0xa60004,0xa0221,0x502005,0x242060,0x1504800,0x844202,0x1400310,0x2020c80,0x4032008,0x800c00c]
  [0x2db22ff,0xcbd4adb,0x8f7f50d,0xd83e0ff,0xf6907bb,0x32e76f9,0x6e5b8eb,0x71b1cfb,0xd71bf14,0x9cecb33,0xaeb5db4,0xb73cfc2,0xf15f5e4,0x577b16d,0xbd4de2e,0xbc8fb4c,0x6233ddf,0x6af2ead,0xebe7266,0x7be86b3,0xd7c7987,0x4bf2d76,0xbd0ef55,0x9eec64f,0x1d8fbb8,0x64fdcf1,0xe3f31da,0xcd4df1e]
  [0xfffffff,0xffffeff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xffffffd,0xffeffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xffffdff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff,0xfffffff] = true := by decide

private theorem cert_29 : checkCert 29 933
  [[1,3,6,28],[0,4,9,24],[8,13,23,27],[0,19,22,26],[1,14,22,27],[8,11,20,21],[0,18,20,23],[15,24,26,27],[2,5,19,24],[1,13,17,25],[14,15,18,19],[5,14,17,26],[17,23,24,28],[2,9,14,20],[4,10,11,13],[7,10,17,22],[19,20,27,28],[9,11,12,15],[6,10,25,26],[3,8,10,16],[5,6,13,16],[5,22,23,25],[3,4,15,21],[2,6,12,21],[1,7,8,12],[9,18,21,28],[3,7,11,18],[2,4,7,16],[0,12,16,25]]
  [0x1000004b,0x1000213,0x8802104,0x4480009,0x8404012,0x300920,0x940041,0xd008080,0x1080124,0x2022202,0xcc400,0x4024820,0x11821000,0x106204,0x6c10,0x428480,0x18190000,0x29a00,0x6040440,0x90508,0x112060,0x2e00020,0x608018,0xa01044,0x1001182,0x12240200,0x4040888,0x8010094,0x12011001]
  [0x17dd125b,0x1b4273db,0x9b973f4,0x146d8ddb,0x961ee9f,0x7fb6964,0x16b5346f,0xd479d9e,0x9b93dae,0x1336fa17,0x64fedd8,0x436ffb8,0x13a39bc7,0xa936f76,0xc5eee36,0xd6ede98,0x1a1935fd,0x17c2fea2,0x16bccec9,0x1d5dc52d,0x18bd6b65,0x12f49b7c,0xeeac4bb,0x1bf63165,0x1d8a93b7,0x16e73663,0xf4ecce9,0x1dd9e196,0x1bbf124b]
  [0x1fffffff,0x1fffffff,0x1fffffff,0x1fffdfff,0x1fffffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1ff7ffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1ffffff7,0xfffffff,0x1fefffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1ffffdff,0x1fff7fff,0x1fffffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1fffffff,0x1fffbfff] = true := by decide

private theorem cert_30 : checkCert 30 1010
  [[4,5,8,18],[10,13,22,25],[11,12,13,14],[6,16,22,24],[0,7,19,21],[0,20,23,29],[3,25,26,29],[4,15,17,27],[0,13,16,26],[12,17,22,29],[1,11,18,29],[2,10,15,28],[2,9,23,26],[1,2,8,17],[2,18,19,24],[7,11,20,24],[3,8,18,27],[7,9,13,28],[0,10,14,16],[4,14,20,22],[5,15,19,26],[4,24,25,28],[1,3,9,19],[5,12,27,28],[3,14,15,21],[1,6,21,27],[6,8,12,20],[7,16,23,25],[11,17,21,23],[5,6,9,10]]
  [0x40131,0x2402402,0x7804,0x1410048,0x280091,0x20900021,0x26000048,0x8028090,0x4012101,0x20421200,0x20040c02,0x10008c04,0x4801204,0x22106,0x10c4004,0x1108880,0x8050108,0x10022280,0x54401,0x584010,0x4188020,0x13200010,0x48020a,0x18801020,0x120c008,0xa200042,0x4101140,0xa810080,0x10a20800,0x20000660]
  [0x24bd65b1,0x2a6e2f4e,0x158eff06,0x2f6dc34a,0x1b7ec1b1,0x3c9c9771,0x2f71176a,0x1bbbaa91,0xc17317f,0x34ca36ee,0x3245ee67,0x31b6fc86,0x3cd27b64,0x16437f87,0x17dfc1d,0x1d3accbc,0xfc565c9,0x38e2bb96,0x290d4d3f,0x57cc2bf,0x25d8d9f1,0x1baac8db,0x235b765a,0x3eb31aa5,0x137dc8dc,0x3fe124da,0x2699b36d,0x1aa791fa,0x1ba2beb4,0x26d61e6b]
  [0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffefff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffef,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3ffbffff,0x3ffdffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff,0x3fffffff] = true := by decide

private theorem cert_31 : checkCert 31 1090
  [[13,17,18,27],[2,8,19,22],[1,4,10,13],[7,8,10,27],[2,17,20,28],[6,17,24,29],[5,7,19,20],[3,6,11,30],[1,3,14,28],[10,21,22,24],[2,3,9,25],[7,16,22,23],[16,19,21,27],[0,2,26,30],[8,18,25,26],[21,28,29,30],[11,12,17,25],[0,4,5,16],[0,14,20,21],[1,6,12,23],[4,6,18,22],[9,12,15,18],[1,9,11,20],[11,19,24,26],[5,9,23,28],[10,14,16,30],[13,14,23,29],[0,3,12,29],[4,8,15,24],[5,15,26,27],[7,13,15,25]]
  [0x8062001,0x480106,0x2416,0x8000588,0x10120014,0x21020060,0x1800e0,0x400008c8,0x1000410a,0x1600600,0x200060c,0xc10880,0x8291000,0x44002005,0x6044100,0x70208000,0x2031800,0x30031,0x344001,0x881042,0x540050,0x249200,0x500a02,0x5880800,0x11800220,0x42014400,0x24806000,0x28001009,0x11008110,0x2c008020,0x4200a080]
  [0x6c37703d,0x10d87f5e,0x565a271f,0x7a005fcf,0x1157a577,0x3d9b82f1,0x61de18fa,0x4ad9ade8,0x1f4cc59e,0x13f49e2e,0x4b61679e,0x47db1aca,0x2aaf9a4b,0x6e86e497,0x76b5650b,0x7f24b3b0,0x4aeb5cb1,0x3b173875,0xe76f351,0xdf919e6,0x107e4af7,0x797dd601,0x1fd0fd6,0x35c97ae2,0x35ea8f70,0x4607ff8c,0x6f8ce925,0x2c2fb5a9,0x71b2c33e,0x7da2f069,0x7621eccd]
  [0x7fffffff,0x5fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x57ffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fffffff,0x7fbfffff,0x7fffffff,0x7fbffffd,0x7fffffff] = true := by decide

private theorem cert_32 : checkCert 32 1173
  [[2,8,18,31],[2,3,11,23],[0,1,27,29],[1,10,18,24],[8,10,16,19],[6,17,21,28],[5,7,13,31],[6,11,16,24],[0,4,14,25],[11,18,19,30],[3,4,17,22],[1,7,9,15],[13,14,23,27],[6,12,18,22],[8,12,15,29],[11,14,21,26],[4,7,27,30],[5,10,20,30],[0,3,9,13],[4,9,20,26],[17,19,25,29],[5,15,22,27],[10,13,21,25],[1,12,26,28],[3,7,28,29],[8,20,22,28],[15,19,23,31],[2,12,16,21],[5,23,24,25],[2,14,20,24],[9,16,17,31],[0,6,26,30]]
  [0x80040105,0x80080e,0x28000007,0x104040a,0x90510,0x10220060,0x800020e0,0x10108c0,0x2004111,0x400c0a00,0x420418,0x8a82,0x8807000,0x443040,0x2000d100,0x420c800,0x48010090,0x40120420,0x42209,0x4180210,0x221a0000,0x8608020,0x2602400,0x14801002,0x31000088,0x12500100,0x84888000,0x8211004,0x13800020,0x21104004,0xc0030200,0xc4000041]
  [0xee04635f,0x3d849e8f,0xa9b5590f,0x31c62e9f,0x4e5b4799,0xdbf2a4e0,0xd56738e1,0xf901aafa,0xb25dd515,0xc41faa9b,0x437f253a,0x45adcace,0x3ce5f146,0x8ae476e9,0x2fb0f915,0xace8dba2,0xc92b1fd4,0xf27b0678,0xc14c3f4f,0xe69f8f10,0x775a4734,0x1e63fc64,0x1a76b578,0x9f88f82e,0x33954cee,0x33fa6531,0xd4b8da53,0x68e1f0b7,0x37f211ea,0x3b1ad18f,0xcc1f0ef1,0xc48fa3e5]
  [0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xefffffff,0xffffffff,0xfdffffff,0xfffdffff,0xffffffff,0xbfffffff,0xffffffff,0xffffffff,0xffffefff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xffffffff,0xfffff7ff,0xffffffff,0xffffffff,0xfffffdff,0xffffffff,0xffffbfff,0xffffffff] = true := by decide

private theorem cert_33 : checkCert 33 1259
  [[13,18,27,28],[6,7,26,31],[14,18,22,32],[4,6,24,30],[3,5,14,19],[4,17,27,31],[1,3,11,28],[1,12,19,22],[11,15,17,26],[13,16,19,30],[13,15,23,25],[6,8,13,14],[7,27,29,32],[0,9,10,11],[2,4,11,29],[8,10,22,30],[9,24,26,29],[5,8,25,32],[0,2,30,31],[4,7,9,25],[21,22,26,27],[20,23,24,28],[2,7,15,20],[10,21,29,31],[3,16,21,32],[10,17,19,28],[1,8,16,20],[0,5,12,20],[0,6,21,25],[12,14,16,23],[3,9,15,18],[1,5,18,23],[2,12,17,24]]
  [0x18042001,0x840000c2,0x100444004,0x41000058,0x84038,0x88020030,0x1000084a,0x481082,0x4028900,0x40092200,0x280a400,0x6940,0x128001080,0x2e01,0x20004814,0x40408500,0x25010200,0x102020120,0xc0040005,0x2080290,0xc700000,0x11b00000,0x508084,0xa0a00400,0x101210008,0x120a0400,0x4110102,0x8101021,0x12200041,0x20815000,0x40048208,0x80840022,0x101021004]
  [0xda343e65,0x94dd19ea,0x1e156d895,0x1512dca7a,0xeb0a4afc,0x18a9e513b,0xd72069db,0x1ae5892d6,0x14653ed62,0x670dae99,0xf2eaaf01,0x3402ef5f,0x129db50a7,0x5a8def41,0x120cd797c,0x46d6af8c,0x165b9730a,0x19f0a9d34,0x1d8c4e22f,0x524b76ba,0x1df191a7,0x1bff10449,0x14c7cd586,0xb3b5f422,0x175b3125c,0x112aaa7f1,0xad738bc2,0x1bc7630b1,0x1bbe2c4b,0x1ada15e94,0xc14da75d,0xeca604f7,0x12b6751ac]
  [0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1fbffffff,0x1fffeffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1bfffffff,0xffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffdf,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffffef,0x1ffffffff,0x1ffffffff,0x1ffffffff,0x1ffffefff,0x1ffffffff,0x1ffffdfff] = true := by decide

private theorem cert_34 : checkCert 34 1348
  [[4,15,24,32],[8,21,28,30],[12,14,17,27],[4,16,19,26],[0,3,5,21],[4,9,18,31],[9,17,25,33],[8,10,11,25],[1,7,19,24],[5,6,13,16],[7,22,23,32],[7,26,27,29],[2,18,22,25],[9,19,29,32],[2,20,21,29],[0,20,22,27],[3,9,27,30],[2,6,24,30],[5,12,26,28],[3,8,13,22],[14,15,28,33],[1,4,14,25],[10,12,15,19],[10,29,30,31],[0,8,17,31],[6,7,12,21],[3,11,18,33],[2,11,15,16],[1,18,20,32],[11,13,14,23],[1,16,17,23],[5,23,24,33],[0,10,13,28],[6,20,26,31]]
  [0x101008011,0x50200102,0x8025004,0x4090018,0x200039,0x80040230,0x202020240,0x2000d80,0x1080182,0x12260,0x100c00480,0x2c000880,0x2441004,0x120082200,0x20304004,0x8508001,0x48010208,0x41020044,0x14041020,0x482108,0x21010c000,0x2204012,0x489400,0xe0800400,0x81020101,0x22010c0,0x204040808,0x8018804,0x110140002,0x20806800,0x40830002,0x281800020,0x110002401,0x284100040]
  [0x19972a539,0x153bf4192,0x6b77d844,0x24c6d2b39,0x1872dc23b,0x295a53279,0x2c73332e4,0x12fe81dc2,0xd36a2d8b,0x3ea0f2278,0x1f2c8bd81,0x22e85ed8c,0x1e6ed4e4,0x130c96f69,0x23ab2f816,0x31959dc15,0x4c8baa7e,0x2cb835347,0x396541a3e,0x12549b79a,0x3bc74c047,0x723051ff,0x10adcb58d,0x3e1c36ca2,0x3c18a81f7,0x202665fd6,0x2bc1d18f8,0x6c53da8d,0x35434f523,0x1ecb86e84,0xf9a3074e,0x2e5960771,0x131dca693,0x29796ca68]
  [0x3ffffffff,0x3ffffffff,0x2ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffff7f,0x3ffffffff,0x3ffefffdf,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffff7f,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x37fffffff,0x3ffffffff,0x3ffffffff,0x3ffffffff,0x3f7ffffff,0x3fffffffb,0x3ffffffff] = true := by decide

private theorem cert_35 : checkCert 35 1440
  [[9,14,16,32],[5,10,17,33],[6,11,18,34],[7,12,19,30],[8,13,15,31],[1,21,30,34],[2,22,30,31],[3,23,31,32],[4,24,32,33],[0,20,33,34],[1,20,27,31],[2,21,28,32],[3,22,29,33],[4,23,25,34],[0,24,26,30],[4,16,19,20],[0,15,17,21],[1,16,18,22],[2,17,19,23],[3,15,18,24],[9,10,15,26],[5,11,16,27],[6,12,17,28],[7,13,18,29],[8,14,19,25],[13,24,27,28],[14,20,28,29],[10,21,25,29],[11,22,25,26],[12,23,26,27],[3,5,6,14],[4,6,7,10],[0,7,8,11],[1,8,9,12],[2,5,9,13]]
  [0x100014201,0x200020422,0x400040844,0x40081088,0x8000a110,0x440200022,0xc0400044,0x180800088,0x301000110,0x600100201,0x88100402,0x110200804,0x220401008,0x402802010,0x45004001,0x198010,0x238001,0x470002,0x8e0004,0x10c8008,0x4108600,0x8210820,0x10421040,0x20842080,0x3084100,0x1b002000,0x34104000,0x2a200400,0x16400800,0x2c801000,0x40004068,0x800004d0,0x100000981,0x200001302,0x400002224]
  [0x74533cb81,0x6c8771722,0x5d0ee2a64,0x3e1ccd0e8,0x78399a5d0,0x648236e6e,0x4d0465cfc,0x1e08c3dd9,0x38308fb93,0x70411f727,0x2ae3286f2,0x51e6509e5,0x27cca13ca,0x4bb84a3b4,0x177194369,0x853fa719,0x1087fca33,0x210ef9467,0x421cfa8ce,0x439fd19c,0x6bc19c613,0x57a238c27,0x2f647184e,0x5ae8e309c,0x35f0ce119,0x43fe86d10,0x7fd0de01,0xbfb13c22,0x13f727844,0x23ef47488,0x4c56850ef,0x1c8d0a5de,0x391a14b9d,0x72152173b,0x642b42a77]
  [0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff,0x7ffffffff] = true := by decide

private theorem cert_36 : checkCert 36 1535
  [[2,8,29,32],[14,20,23,27],[0,6,14,18],[14,26,30,31],[11,21,23,31],[13,15,21,29],[2,9,23,30],[10,11,22,28],[0,11,24,34],[6,12,15,16],[7,13,16,18],[4,7,8,20],[9,20,34,35],[5,10,20,32],[1,2,3,15],[5,9,14,22],[9,10,24,31],[19,22,30,35],[2,10,19,33],[17,18,21,34],[1,11,12,13],[4,5,19,25],[7,15,17,24],[1,4,6,28],[8,16,22,27],[21,27,28,32],[3,28,29,34],[1,24,25,35],[7,23,25,26],[0,5,26,33],[3,6,17,32],[3,4,16,33],[0,13,25,30],[18,29,31,35],[8,12,19,26],[12,17,27,33]]
  [0x120000105,0x8904002,0x44045,0xc4004008,0x80a00810,0x2020a020,0x40800244,0x10400c80,0x401000901,0x19240,0x52480,0x100990,0xc00101200,0x100102420,0xc00e,0x40c220,0x81010600,0x8404a0000,0x2000c0404,0x4002e0000,0x103802,0x2280030,0x1428080,0x10800052,0x9410100,0x11a200000,0x434000008,0x80b000002,0x16800080,0x224000021,0x140020048,0x280010018,0x142002001,0xaa0040000,0x404081100,0xa08021000]
  [0x767046965,0x81b90f85e,0x3608cc74f,0x7f403c05e,0x292b909fa,0x32678e631,0x15087d25f,0x17d7ad90,0x52d591995,0xcc1d1d664,0x3915d2ea4,0x491f03d93,0xe0c1bbb42,0x16235bca3,0xccd4c26f,0x2163f2ee,0x28945b7d8,0xf496e90c8,0xea02f64c5,0xe466e1534,0xd08907fb2,0x5baaea830,0x8594bcfa0,0xdeb04ad6,0xc8b438f83,0x95fa820b3,0x6f68851a9,0xb1bf35102,0x53ee00cda,0xfb424a12d,0x9c6ca624d,0xae5a54e18,0x17a32256d,0xaac0f143d,0xc353e1b09,0xeeb5e1202]
  [0xfffffffff,0xfdff7ffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xffdffffff,0xfffffffff,0xfbfffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xffffffffd,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xffffffdff,0xfffffffff,0xfffffffff,0xfffffffff,0xffffffffd,0xffffff7ff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff,0xfffffffff] = true := by decide

private theorem cert_37 : checkCert 37 1633
  [[1,20,24,33],[0,12,13,34],[10,11,29,36],[5,11,27,35],[13,15,22,27],[3,6,19,25],[5,20,22,26],[11,14,24,25],[16,20,23,25],[18,26,30,36],[2,15,20,21],[2,3,7,12],[1,11,17,28],[1,4,23,30],[7,16,22,32],[4,10,17,24],[8,14,21,34],[12,15,18,19],[9,17,23,32],[5,17,34,36],[0,6,8,10],[10,16,27,31],[4,6,14,28],[8,13,18,29],[0,7,15,35],[5,7,8,30],[6,9,34,35],[3,4,21,32],[12,22,29,31],[2,23,28,35],[9,13,25,31],[21,28,30,33],[14,18,27,33],[0,31,32,36],[1,16,19,26],[3,24,26,29],[2,9,19,33]]
  [0x201100003,0x400003003,0x1020000c04,0x808000828,0x840a010,0x2080068,0x4500060,0x3004880,0x2910100,0x1044040200,0x308404,0x188c,0x10021802,0x40802012,0x100414080,0x1028410,0x400214100,0xe9000,0x100860200,0x14000a0020,0x100541,0x88210400,0x10404050,0x20842100,0x801008081,0x420001a0,0xc04000240,0x108200018,0xb0401000,0x830800004,0xc2002200,0x2d0200000,0x308044000,0x1380000001,0x404090002,0x825000008,0x1200080204]
  [0x1f8110b5c3,0x6559b3813,0x1a30b89e8c,0x92f2818fc,0x159e2e45a,0x1c4e5a09e8,0xc16584779,0x94341d9ad,0x462b565e1,0x1fc68e2244,0x10a9338d55,0x183b025cae,0x4b04eb88f,0x4eac4b313,0x71b6549d0,0x8097eb495,0x58ef94582,0x15118e9e32,0x136c8ef300,0x16060f926e,0x207f18567,0x7d831c51c,0x1bc51f0f0,0x972972316,0xa2712cc9b,0xc3996be8,0x1c655d026a,0xb8865ec38,0xaf0e25856,0x18b5c43d0c,0x12d6a423b2,0x13fa613601,0x1388e74299,0x13d93c4207,0x1c042b7363,0xc3d808aed,0x17e40e0e25]
  [0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0xfffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0xfffffefff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1ffffffeff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0xfffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffffffff,0x1fffbffeef] = true := by decide

private theorem cert_38 : checkCert 38 1734
  [[14,15,31,37],[7,10,12,18],[7,13,26,28],[5,16,21,28],[13,20,24,36],[3,6,17,33],[5,11,34,35],[1,2,31,34],[19,20,26,34],[10,22,26,33],[1,9,16,27],[6,18,19,23],[1,17,20,32],[2,4,30,35],[0,16,19,30],[0,22,24,28],[3,10,14,20],[5,12,29,37],[1,11,24,25],[8,11,14,29],[4,8,12,16],[3,25,32,36],[9,15,32,34],[11,30,31,33],[4,15,18,33],[18,21,26,37],[2,8,9,25],[10,29,35,36],[2,3,15,29],[17,19,27,28],[13,14,23,32],[0,7,23,36],[12,21,22,30],[5,9,23,24],[6,7,8,22],[6,13,27,37],[4,21,27,31],[0,17,25,35]]
  [0x208000c001,0x41482,0x14002084,0x10210028,0x1001102010,0x200020068,0xc00000860,0x480000086,0x404180100,0x204400600,0x8010602,0x8c0840,0x100121002,0x840002014,0x40094001,0x11408001,0x114408,0x2020021020,0x3040802,0x20084900,0x111110,0x1102200008,0x500408200,0x2c0800800,0x201048010,0x2006240000,0x6000304,0x1828000400,0x3000800c,0x380a0000,0x140806000,0x1080800081,0x140601000,0x201800220,0x4004001c0,0x2808002040,0x1088200010,0x2802020001]
  [0x38d3cbc081,0x58b171e86,0xcf600a39e,0x133233c46c,0x1ac935b114,0x2e31a31a68,0x2e08ce29e8,0x1494c435c7,0x426595bd4,0x70fc18726,0x1a2c55568a,0xee38c4962,0x21607715b2,0x395d9060d4,0x21e099ed09,0x27b144c21d,0x5839573b,0x2b3a1a106b,0x2207ac9cd2,0x47c9f4941,0x15051b751a,0x31de651038,0x7556097c1,0x13c18c6ae1,0x1213d4aa33,0x3907260b0f,0x26167c2784,0x38b82b2652,0x3d6ba0ad,0x38380add2c,0xbc0e97815,0x36c8a0c897,0x1542f2f20a,0x2c5c68e78,0xd84588be6,0x3c6a022c75,0x19abb02499,0x28ae26f061]
  [0x3fffffffff,0x3fffffffff,0x3ffffff7ff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3ffffffffb,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffdfffff,0x3fff7fffff,0x3ffff7ffff,0x3fffffffff,0x3fefefffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fff7fffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff,0x3fffffffff] = true := by decide

private theorem cert_39 : checkCert 39 1838
  [[9,11,21,22],[10,12,17,22],[5,13,17,18],[6,14,18,19],[8,16,20,21],[2,23,29,38],[3,24,30,38],[22,25,31,37],[4,26,32,38],[0,27,33,37],[1,28,34,37],[0,24,29,31],[1,25,30,32],[2,26,31,33],[3,27,32,34],[17,28,29,30],[4,23,33,34],[1,2,15,20],[2,3,21,28],[3,22,23,26],[4,17,24,27],[0,4,18,25],[0,1,7,19],[5,16,19,35],[6,11,20,36],[7,12,21,35],[8,13,19,36],[9,14,20,35],[10,15,18,36],[5,11,15,32],[6,12,15,33],[7,11,13,34],[8,12,14,29],[9,13,16,30],[10,14,16,31],[23,25,27,36],[24,26,28,35],[7,9,10,38],[5,6,8,37]]
  [0x600a01,0x421402,0x62024,0xc4048,0x310110,0x4020800024,0x4041000048,0x2082400080,0x4104000110,0x2208000201,0x2410000402,0xa1000801,0x142001002,0x284002004,0x508004008,0x70028000,0x600810010,0x128006,0x1024000c,0x4c80008,0x9120010,0x2240011,0x480083,0x800890020,0x1001100840,0x802201080,0x1004082100,0x808104200,0x1010048400,0x120008820,0x240009040,0x480002880,0x120005100,0x240012200,0x480014400,0x180a800000,0x1815000000,0x6000000680,0x6000000160]
  [0x22ab6c0a93,0x25525a9487,0x42b4b6a02e,0x455dec404c,0x470fb70111,0x69208fa964,0x72411cd968,0x6c82683e83,0x7124397170,0x6a48716e81,0x749047d682,0x15a170aae1,0xb6262d5c2,0x16c40f2ba4,0xda81d5748,0x1370169c66,0xec0b96730,0x7956b436,0x10122ee47d,0x1804cd61eb,0x180933cb56,0x812751b9d,0x2086ea1e8b,0x5e2ec9003c,0x58fd120859,0x39cae41093,0x5b95c8211c,0x3f0b924219,0x3c7526840e,0x41f182d925,0x437303b24a,0x26a7416c85,0x456e00d93a,0x26cc81b255,0x2798816c9a,0x181fb952a0,0x181f9cad40,0x669a4007e3,0x61658007fc]
  [0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffef7fff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7ffff7ff7f,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffef7fff,0x7ffff7ff7f,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff,0x7fffffffff] = true := by decide

private theorem cert_40 : checkCert 40 1945
  [[10,12,22,23],[11,13,18,23],[6,14,18,19],[7,15,19,20],[8,16,20,21],[9,17,21,22],[2,24,30,39],[3,25,31,39],[4,26,32,38],[5,27,33,39],[0,28,34,38],[1,29,35,38],[0,25,30,32],[1,26,31,33],[2,27,32,34],[3,28,33,35],[4,29,30,34],[5,24,31,35],[1,2,21,25],[2,3,22,29],[3,4,23,24],[4,5,18,28],[0,5,19,26],[0,1,20,27],[6,17,20,36],[7,12,18,37],[8,13,22,36],[9,14,23,37],[10,15,21,36],[11,16,19,37],[6,12,16,33],[7,13,17,34],[8,12,14,35],[9,13,15,30],[10,14,16,31],[11,15,17,32],[24,26,28,37],[25,27,29,36],[8,10,11,39],[6,7,9,38]]
  [0xc01401,0x842802,0xc4044,0x188088,0x310110,0x620220,0x8041000044,0x8082000088,0x4104000110,0x8208000220,0x4410000401,0x4820000802,0x142001001,0x284002002,0x508004004,0xa10008008,0x460010010,0x881020020,0x2240006,0x2048000c,0x1900018,0x10240030,0x4480021,0x8900003,0x1001120040,0x2002041080,0x1004402100,0x2008804200,0x1010208400,0x2020090800,0x240011040,0x480022080,0x900005100,0x24000a200,0x480014400,0x900028800,0x3015000000,0x302a000000,0xc000000d00,0xc0000002c0]
  [0x455ed81423,0x4aaeb42807,0x856b6c404e,0x8ab3d8809c,0x4575b50138,0x8a9d6e0231,0xd2411f52c4,0xe4821eb2c8,0xd904717d10,0xe248e2e2e0,0xd490e1dd01,0xe9208fad02,0x2b42c555c1,0x16c4c6ab82,0x2d888d5744,0x1b503aae88,0x26e0395d50,0x1d8172aae0,0x2012ac78f6,0x20245dc8ed,0x1009bb81db,0x1012778736,0x1024ea372d,0x2009d47e1b,0xb8d592007c,0xb1ea24108f,0x7395482133,0xb72a904227,0x7e15248439,0x7c6a49081e,0x876301b255,0x8e870364aa,0x4d4e02d915,0x8adc01b26a,0x45f8036495,0x4bb102d92a,0x303f72a540,0x303f8d5a80,0xcd34000fd3,0xc2cb000fec]
  [0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff,0xffffffffff] = true := by decide

private theorem cert_41 : checkCert 41 2055
  [[10,12,22,23],[11,13,18,23],[6,14,18,19],[7,15,19,20],[8,16,20,21],[9,17,21,22],[2,24,30,39],[3,25,31,39],[4,26,32,38],[5,27,33,39],[0,28,34,38],[1,29,35,38],[0,25,30,32],[1,26,31,33],[2,27,32,34],[3,28,33,35],[4,29,30,34],[5,24,31,35],[1,2,21,40],[2,3,22,29],[3,4,23,24],[4,5,18,40],[0,5,19,26],[0,1,20,27],[6,17,20,36],[7,12,37,40],[8,13,22,36],[9,14,23,37],[10,15,36,40],[11,16,19,37],[6,12,16,33],[7,13,17,34],[8,12,14,35],[9,13,15,30],[10,14,16,31],[11,15,17,32],[24,26,28,37],[25,27,29,36],[8,10,11,39],[6,7,9,38],[18,21,25,28]]
  [0xc01401,0x842802,0xc4044,0x188088,0x310110,0x620220,0x8041000044,0x8082000088,0x4104000110,0x8208000220,0x4410000401,0x4820000802,0x142001001,0x284002002,0x508004004,0xa10008008,0x460010010,0x881020020,0x10000240006,0x2048000c,0x1900018,0x10000240030,0x4480021,0x8900003,0x1001120040,0x12002001080,0x1004402100,0x2008804200,0x11010008400,0x2020090800,0x240011040,0x480022080,0x900005100,0x24000a200,0x480014400,0x900028800,0x3015000000,0x302a000000,0xc000000d00,0xc0000002c0,0x10012240000]
  [0x455ed81423,0x14aacb42807,0x185696c404e,0x8ab3d8809c,0x14565b50138,0x18a8d6e0231,0xd2411f52c4,0x1e4821ab2c8,0xd904717d10,0xe248e2e2e0,0x1d490c1dd01,0xe9208fad02,0x12b42c155c1,0x16c4c6ab82,0x2d888d5744,0x11b501aae88,0x26e0395d50,0x1d8172aae0,0x10012ac6876,0x20245dc8ed,0x1009bb81db,0x10012770336,0x1024ea372d,0x2009d47e1b,0xb8d592007c,0x1b1fa241089,0x7395482133,0xb72a904227,0x17e17248409,0x7c6a49081e,0x876301b255,0x8e870364aa,0x4d4e02d915,0x8adc01b26a,0x45f8036495,0x4bb102d92a,0x1303f52a540,0x1303f895a80,0xcd34000fd3,0xc2cb000fec,0x130122494b6]
  [0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff,0x1ffffffffff] = true := by decide

private theorem cert_42 : checkCert 42 2216
  [[3,29,35,36],[4,24,30,37],[5,25,31,38],[0,26,32,39],[1,27,33,40],[2,28,34,41],[13,18,19,29],[14,19,20,24],[15,20,21,25],[16,21,22,26],[17,22,23,27],[12,18,23,28],[11,15,35,40],[6,16,30,41],[7,17,31,36],[8,12,32,37],[9,13,33,38],[10,14,34,39],[6,11,25,33],[6,7,26,34],[7,8,27,35],[8,9,28,30],[9,10,29,31],[10,11,24,32],[1,7,23,38],[2,8,18,39],[3,9,19,40],[4,10,20,41],[5,11,21,36],[0,6,22,37],[1,13,21,39],[2,14,22,40],[3,15,23,41],[4,16,18,36],[5,17,19,37],[0,12,20,38],[0,14,28,33],[1,15,29,34],[2,16,24,35],[3,17,25,30],[4,12,26,31],[5,13,27,32]]
  [0x1820000009,0x2041000012,0x4082000024,0x8104000009,0x10208000012,0x20410000024,0x200c2040,0x1184080,0x2308100,0x4610200,0x8c20400,0x10841800,0x10800009800,0x20040012040,0x1080024080,0x2100009100,0x4200012200,0x8400024400,0x202040840,0x4040800c0,0x808100180,0x50200300,0xa0400600,0x101800c00,0x4001800082,0x8002040104,0x10004080208,0x20008100410,0x1010200820,0x2020400041,0x8040202002,0x10080404004,0x20100808008,0x1200050010,0x24000a0020,0x4800101001,0x1210004001,0x2420008002,0x4801010004,0x8042020008,0x10084001010,0x20108002020]
  [0xfb34505049,0x1e669a0a092,0x3cc93454124,0x399668a8209,0x332cd151412,0x2759a2a2824,0x226664d28c1,0x5c8d9a41c2,0xa95a349384,0x142f4692708,0x285a9d24e10,0x11b13a49c60,0x16994949911,0x2c3682d2262,0x196915a4485,0x32d22b0990a,0x25a45652254,0xb4caca44a8,0x92328d3954,0x124251e62e8,0x2480b38d591,0x905671ab22,0x120ace34645,0x24119c69c8a,0x6941994c96,0xc2c236896c,0x185846912d9,0x30b08d225b2,0x21650a45b25,0x3ca04ca64b,0x2a05323235a,0x150a64256b4,0x2a10d80bd29,0x1521a056a53,0x2a4340ac4e6,0x1582911998d,0x1ab02748b9,0x25614a9173,0x4a839132a7,0x854626650f,0x10a8c48da1e,0x2055891a47c]
  [0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x37fbffddfff,0x2ff7fffafff,0x1feffff5fff,0x3edfffebfff,0x3dbfffd7fff,0x3b7fffeefff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3ffffffffff,0x3f77fffefff,0x3febfffdfff,0x3fd7fffbfff,0x3faffff7fff,0x3f5fffeffff,0x3fbbffdffff,0x3ffffff7fff,0x3fffffeffff,0x3fffffdffff,0x3ffffffefff,0x3ffffffdfff,0x3ffffffbfff] = true := by decide

private theorem cert_43 : checkCert 43 2334
  [[2,8,18,34],[21,25,31,35],[0,13,17,24],[6,29,34,39],[18,32,35,37],[9,22,28,34],[3,10,11,32],[20,22,25,29],[0,12,21,26],[5,21,27,30],[6,14,35,41],[6,19,23,40],[8,14,36,40],[2,15,19,33],[10,12,16,30],[13,30,39,42],[14,20,33,37],[2,22,23,41],[0,4,22,39],[11,13,28,35],[7,16,28,31],[1,8,9,23],[5,7,17,18],[11,17,21,37],[2,25,30,32],[1,7,24,42],[8,28,32,38],[9,33,38,40],[5,19,20,26],[3,7,33,41],[9,14,15,24],[1,20,39,40],[4,6,24,26],[13,16,27,29],[0,3,5,36],[1,4,10,19],[12,34,37,42],[4,16,23,36],[26,27,41,42],[3,15,18,31],[11,12,27,31],[10,17,29,38],[15,25,36,38]]
  [0x400040105,0x882200002,0x1022005,0x8420000048,0x2900040010,0x410400220,0x100000c48,0x22500080,0x4201101,0x48200220,0x20800004440,0x10000880840,0x11000005100,0x20008a004,0x40015400,0x4804000a000,0x2200114000,0x20000c20004,0x8000440011,0x810082800,0x90110080,0xa00302,0x4600a0,0x2000a20800,0x143000004,0x40003000082,0x4114000100,0x14208000200,0x14180020,0x20220000088,0x4100c200,0x18080100002,0x105000050,0x228012000,0x1400000029,0x800080412,0x43400001000,0x3000810010,0x6400c000000,0x8080048008,0x10088001800,0x24020020400,0x45002008000]
  [0x940566313d,0x58883b80792,0x20743cea105,0x297a0048ce9,0xb905cd0453,0x145c7e02a9,0x38d25884c58,0x602b35700aa,0x15514a45307,0x14659e0c322,0x249600b5c5a,0x12998aa3c48,0x534cc215d01,0x48a790ba805,0x33a4111d740,0x4d2c30ce20c,0x32f8917490,0x26021e62ca5,0xad804681bd,0x10a1498ac76,0x1a2b65940a2,0x28cea21b23,0x28432d602b5,0x33000eb0b56,0x4014702e2d7,0x459e3708086,0x6411d381171,0x742ec213a20,0x4d94592ba0,0x2c62a5324c8,0x4814b21f624,0x1889a35988a,0x6957040d5c,0x3622819e28c,0x4b43044136d,0x229922c6c52,0x5740281d139,0x43f00b75810,0x7533e028700,0x584e054a05b,0x1d288985b42,0x64a2cc244cc,0x6f44f00b082]
  [0x7fff7eef3ff,0x7f9ffffffff,0x6ff7fefffff,0x7ffffdfffff,0x6ffd7fffdff,0x7fffffffbff,0x3ffffaffdff,0x7ffffffe6ff,0x7fddfff7f7f,0x7ffffffffaf,0x7ffffffffde,0x3ffbdfbff7e,0x7ffdfbddf7f,0x7ffffdfefff,0x7ffffbbffff,0x7ffff7ffeff,0x7fffffffffe,0x7ff7fffefff,0x7bdf7ffb7ff,0x7efffffffff,0x7ffffffffba,0x7ffdfffdff7,0x6ffffffafbf,0x77fffff7fff,0x6ffffffffff,0x7fffffff7ff,0x77fffffffff,0x7f7fffbffee,0x7ffffffffff,0x7ffbfdfeeef,0x7ffdffff7ff,0x5fefffdfffb,0x7fd7fffffff,0x7fefffbfefd,0x7f7fffffffd,0x7fbf7ffffff,0x7fffff7ffff,0x7ffffffffff,0x7fffffbffff,0x7fffb7fffff,0x7fffebfffeb,0x7ff7fffffff,0x7fffffff7bf] = true := by decide

private theorem cert_44 : checkCert 44 2455
  [[6,12,29,40],[7,13,24,41],[8,14,25,36],[9,15,26,37],[10,16,27,38],[11,17,28,39],[0,21,30,41],[1,22,31,36],[2,23,32,37],[3,18,33,38],[4,19,34,39],[5,20,35,40],[0,18,34,36],[1,19,35,37],[2,20,30,38],[3,21,31,39],[4,22,32,40],[5,23,33,41],[9,12,25,35],[10,13,26,30],[11,14,27,31],[6,15,28,32],[7,16,29,33],[8,17,24,34],[1,23,38,42],[2,18,39,43],[3,19,40,42],[4,20,41,43],[5,21,36,42],[0,22,37,43],[6,14,19,33],[7,15,20,34],[8,16,21,35],[9,17,22,30],[10,12,23,31],[11,13,18,32],[2,7,12,28],[3,8,13,29],[4,9,14,24],[5,10,15,25],[0,11,16,26],[1,6,17,27],[24,26,28,43],[25,27,29,42]]
  [0x10020001041,0x20001002082,0x1002004104,0x2004008208,0x4008010410,0x8010020820,0x20040200041,0x1080400082,0x2100800104,0x4200040208,0x8400080410,0x10800100820,0x1400041001,0x2800082002,0x4040104004,0x8080208008,0x10100410010,0x20200820020,0x802041200,0x44082400,0x88104800,0x110208040,0x220410080,0x401820100,0x44001800002,0x88002040004,0x50004080008,0xa0008100010,0x41010200020,0x82020400001,0x240084040,0x480108080,0x900210100,0x240420200,0x480801400,0x900042800,0x1010001084,0x2020002108,0x4001004210,0x8002008420,0x10004010801,0x20008020042,0xc0015000000,0xc002a000000]
  [0xb3464651841,0x67889ca20c2,0x8f152945184,0x5e2a42ca308,0xbc509594610,0x79a12b28c20,0x303782ad043,0x216b151b086,0x3d23a3610c,0x6a4746d218,0xc4ce89b430,0x1899c176821,0x11cb28416c5,0x229650c2d8a,0x52cb184b54,0xa5963086e8,0x14b2c610d91,0x28659c20b62,0x8df02043a0d,0x5ae4408645a,0xb4cc810c8b4,0x699d0218169,0x933e0430293,0x66781821526,0xe4415826392,0xc982a04d724,0xd205509ae09,0xe40aa134c52,0xc91152298e4,0xd222a4131c9,0x242447a6645,0x9488f0dc8a,0x12910e5a954,0x24260cf42e8,0x94819e9591,0x129023d3b22,0x414926451a7,0x82924c8a30f,0x4424995461e,0x884922e8c3c,0x50924591879,0xa0249b220f3,0xd503fa8002a,0xea03f540015]
  [0xf3ffeffffff,0xe7ffdffffff,0xcfffbffffff,0xdeff7ffffff,0xfcfefffffff,0xf9fdfffffff,0xffffdffffff,0xffffbffffff,0xffff7ffffff,0xfffefffffff,0xfffdfffffff,0xffffeffffff,0xffff7ffffff,0xfffefffffff,0xfffdfffffff,0xffffeffffff,0xffffdffffff,0xffffbffffff,0xdffffffffff,0xfefffffffff,0xfdfffffffff,0xfbfffffffff,0xf7fffffffff,0xeffffffffff,0xf7fffff77fe,0xefffffeffbd,0xdfffffdff7b,0xfefffffeef7,0xfdfffffddef,0xfbfffffbbdf,0x7ffffffffff,0xbffffffffff,0x7ffffffffff,0xbffffffffff,0x7ffffffffff,0xbffffffffff,0xffff7f7ffe7,0xfffefefffcf,0xfffdfdfffde,0xffffebffffc,0xffffd7ffff9,0xffffbfbfff3,0xff57fffffff,0xffabfffffff] = true := by decide

private theorem cert_45 : checkCert 45 2579
  [[14,26,30,33],[10,27,31,34],[11,28,30,32],[12,29,31,33],[13,25,32,34],[23,28,31,38],[24,29,32,39],[20,25,33,35],[21,26,34,36],[22,27,30,37],[1,15,30,42],[2,16,31,43],[3,17,32,44],[4,18,33,40],[0,19,34,41],[10,17,18,24],[11,18,19,20],[12,15,19,21],[13,15,16,22],[14,16,17,23],[7,16,28,36],[8,17,29,37],[9,18,25,38],[5,19,26,39],[6,15,27,35],[4,7,22,39],[0,8,23,35],[1,9,24,36],[2,5,20,37],[3,6,21,38],[0,2,9,10],[1,3,5,11],[2,4,6,12],[0,3,7,13],[1,4,8,14],[7,24,26,43],[8,20,27,44],[9,21,28,40],[5,22,29,41],[6,23,25,42],[13,37,42,43],[14,38,43,44],[10,39,40,44],[11,35,40,41],[12,36,41,42]]
  [0x244004001,0x488000402,0x150000804,0x2a0001008,0x502002010,0x4090800020,0x8121000040,0xa02100080,0x1404200100,0x2048400200,0x40040008402,0x80080010804,0x100100021008,0x10200042010,0x20400084001,0x1068400,0x1d0800,0x2a9000,0x45a000,0x8b4000,0x1010110080,0x2020220100,0x4002440200,0x8004880020,0x809008040,0x8002400090,0x804800101,0x1009000202,0x2010100024,0x4020200048,0x40000605,0x8000082a,0x100001054,0x200002089,0x400004112,0x80805000080,0x101008100100,0x12010200200,0x24020400020,0x48002800040,0xd2000002000,0x1a4000004000,0x158000000400,0xb0800000800,0x161000001000]
  [0x20e4488678d,0x414c900cf3a,0x821d0111e75,0x1043a02238eb,0x187024471d6,0x2e0b4d8082e,0x4c92ba0905c,0x89a17512099,0x103c2cb24113,0x1705b640607,0x1584c9068607,0xb09d01d082e,0x1613a02a905c,0xd270245a099,0x1a46448b4113,0x408496fb442,0x81090dfe884,0x102121afd508,0x142035fae10,0x28404bfd821,0x103a1a1d09a4,0x174342a9348,0x2e06a45a2b0,0x4c8968b4161,0x8992d0686c2,0x4cf02d422d0,0x89e45a841a1,0x103cc9508742,0x171d0b10aa4,0x2e3a1621168,0x4235c40ce07,0x846b8811c2e,0x10857302385c,0x10ae6147099,0x2158e286513,0xb0a0f9089c1,0x16141d311382,0xd2078722324,0x1a40b2e44268,0x158127c804f0,0x1faa10242e10,0x1f5c20485821,0x1fb04280b442,0x1f6885016884,0x1fd108125508]
  [0x1fffffffffbf,0x1fffffffff7f,0x1ffffffffeff,0x1ffffffffdff,0x1fffffffffdf,0x1ffffeff5fef,0x1fffffeebffe,0x1fffffddfbfd,0x1fffffbbf7fb,0x1fffff77eff7,0x1fbfdfefff7f,0x1f7ffddffeff,0x1ff7fbbffdff,0x1feff77fffdf,0x1fdfeeffffbf,0x1dffefffffdf,0x1bffdfffffbf,0x17fffdffff7f,0xffffbfffeff,0x1efff7fffdff,0x1fffdffffbbf,0x1ffffdfff77f,0x1ffffbffeeff,0x1ffff7ffddff,0x1fffefffbfdf,0x1fff7fddf7ff,0x1ffeffbbefff,0x1ffdff77dfff,0x1ffbfeff3fff,0x1fffbfeefbff,0x1fffdfffffff,0x1ffffdffffff,0x1ffffbffffff,0x1ffff7ffffff,0x1fffefffffff,0x1fffffffefff,0x1fffffffdfff,0x1fffffffbfff,0x1ffffffffbff,0x1ffffffff7ff,0x1ffffff7ffff,0x1fffffff7fff,0x1ffffffeffff,0x1ffffffdffff,0x1ffffffbffff] = true := by decide

private theorem cert_46 : checkCert 46 2706
  [[21,26,35,42],[22,27,30,43],[23,28,31,42],[18,29,32,43],[19,24,33,42],[20,25,34,43],[9,24,38,39],[10,25,39,40],[11,26,40,41],[6,27,36,41],[7,28,36,37],[8,29,37,38],[15,23,25,30],[16,18,26,31],[17,19,27,32],[12,20,28,33],[13,21,29,34],[14,22,24,35],[3,13,33,36],[4,14,34,37],[5,15,35,38],[0,16,30,39],[1,17,31,40],[2,12,32,41],[4,6,17,45],[5,7,12,44],[0,8,13,45],[1,9,14,44],[2,10,15,45],[3,11,16,44],[1,12,21,37],[2,13,22,38],[3,14,23,39],[4,15,18,40],[5,16,19,41],[0,17,20,36],[9,10,18,35],[10,11,19,30],[6,11,20,31],[6,7,21,32],[7,8,22,33],[8,9,23,34],[0,2,4,44],[1,3,5,45],[25,27,29,42],[24,26,28,43]]
  [0x40804200001,0x80048400002,0x40090800004,0x80120040008,0x40201080010,0x80402100020,0xc001000240,0x18002000480,0x30004000900,0x21008000240,0x3010000480,0x6020000900,0x42809000,0x84052000,0x1080a4000,0x210109000,0x420212000,0x801424000,0x1200042008,0x2400084010,0x4800108020,0x8040210001,0x10080420002,0x20100801004,0x200001020050,0x1000020010a0,0x200004002101,0x100008004202,0x200010008404,0x100020010808,0x2040201002,0x4080402004,0x8100804008,0x10200048010,0x20400090020,0x1800120001,0x1800040600,0x2040080c00,0x4080100840,0x81002000c0,0x10200400180,0x20400800300,0x140000000015,0x28000000002a,0x14002a000000,0x280015000000]
  [0x349844332115,0x3920c862522a,0x364190c0b415,0x38932085682a,0x3526010ec055,0x3a4c021990aa,0x22d189320ad0,0x11b3126015e0,0x236624c02b81,0x12dc09844742,0x21b8520c8e84,0x1360e4190d48,0x122352b090a6,0x2056a465210d,0x10ad09ca421a,0x214a52949434,0x1284e42d2829,0x2119895a4053,0x91ba405a618,0x627490b4c30,0x85e92129861,0x4ad642130c3,0x94ac9426186,0x685d280d30c,0x2cca154a4250,0x1d846a9094a0,0x2f0895252901,0x1e116a4a4242,0x2c3295909484,0x1c652a252908,0x8a04ae99c03,0x54094d72846,0xa8128ae50cc,0x512115cb198,0xa2422b96330,0x4580576c621,0x23a181626c9,0x7470285d92,0xe8a150ab64,0x1c143a146c9,0x38286468d92,0x3150c891b64,0x140abfa80015,0x28057f54002a,0x14002a015abf,0x28001502a57f]
  [0x3ffffffffff7,0x3fffffffffef,0x3fffffffffdf,0x3ffffffffffe,0x3ffffffffffd,0x3ffffffffffb,0x3fffffffefff,0x3fffffffdfff,0x3fffffffbfff,0x3fffffff7fff,0x3ffffffeffff,0x3ffffffdffff,0x3feffafddfbf,0x3fdff5ffaf7f,0x3fbfebff5eff,0x3f7fd7febdff,0x3effeefd7bff,0x3dffddfee7ff,0x3fffbdffffff,0x3fff7bffffff,0x3ffef7ffffff,0x3ffdefffffff,0x3ffbdfffffff,0x3ff7feffffff,0x3fff9d7eefff,0x3fff7af9dfff,0x3ffef5f7afff,0x3ffdebef5fff,0x3ffbd7debfff,0x3ff7eebd7fff,0x3ffffefbffff,0x3ffffdf7ffff,0x3ffffbefffff,0x3ffff7dfffff,0x3fffefbfffff,0x3fffdf7fffff,0x3fffffffefff,0x3fffffffdfff,0x3fffffffbfff,0x3fffffff7fff,0x3ffffffeffff,0x3ffffffdffff,0x37ffffffffff,0x3bffffffffff,0x1fffffffffff,0x2fffffffffff] = true := by decide

private theorem cert_47 : checkCert 47 2836
  [[10,16,31,37],[11,17,32,38],[6,12,33,39],[7,13,34,40],[8,14,29,35],[9,15,30,36],[2,13,25,45],[3,14,26,46],[4,15,27,41],[5,16,28,42],[0,17,23,43],[1,12,24,44],[2,11,15,26],[3,6,16,27],[4,7,17,28],[5,8,12,23],[0,9,13,24],[1,10,14,25],[19,25,41,46],[18,20,26,42],[19,21,27,43],[20,22,28,44],[21,23,24,45],[10,15,22,34],[11,16,22,29],[6,17,18,30],[7,12,19,31],[8,13,20,32],[9,14,21,33],[4,24,38,39],[5,25,39,40],[0,26,35,40],[1,27,35,36],[2,28,36,37],[3,23,37,38],[4,31,32,45],[5,32,33,46],[0,33,34,41],[1,29,34,42],[2,29,30,43],[3,30,31,44],[8,18,37,44],[9,19,38,45],[10,20,39,46],[11,21,40,41],[6,22,35,42],[7,18,36,43]]
  [0x2080010401,0x4100020802,0x8200001044,0x10400002088,0x820004110,0x1040008220,0x200002002044,0x400004004088,0x20008008110,0x40010010220,0x80000820401,0x100001001802,0x4009804,0x8012048,0x10024090,0x809120,0x1012201,0x2024402,0x4200020c0000,0x400041c0000,0x80008380000,0x100010700000,0x200001e00000,0x400c08400,0x21410800,0x42060040,0x84081080,0x108102100,0x210204200,0xc021000010,0x18042000020,0x10884000001,0x1908000002,0x3210000004,0x6400800008,0x200980000010,0x401300000020,0x22600000001,0x44420000002,0x88060000004,0x1100c0000008,0x122000040100,0x244000080200,0x488000100400,0x130000200800,0x240800400040,0x481000040080]
  [0xb2e85832601,0x145d2b025c02,0x28b27600b844,0x5164cc8160c8,0x22c9b902c190,0x459352819320,0x248a4a47304c,0x4914940e7098,0x12292894f130,0x24525129e221,0x48a482d3c403,0x134125639806,0x1082858899e6,0x21050b1123cd,0x400a3622479a,0x2144cc09f34,0x420b9412e69,0x84152864cd3,0x5e30461e01c0,0x6e408e3c1280,0x5c811c7c2500,0x3b0219f84a00,0x340c31f18c40,0x286401e29529,0x30c021e13a13,0x6380420e6466,0x4508841cd88d,0xa190839a15a,0x1432107342b4,0xccc61414916,0x1990e206826c,0x3129c4091499,0x605b88122932,0x42b710205265,0x76620c0a48b,0x2519ac404153,0x483b580482a6,0x12769085050d,0x24e5218a0a1a,0x49c263101474,0x138cc62028a9,0x53260a2c8911,0x244c345d0262,0x489068be0485,0x1320d174190a,0x244983e82254,0x4a93061c44a8]
  [0x7fffffdfffff,0x7fffffffffff,0x7fffffffffff,0x7fffffffffff,0x7ffffff7ffff,0x7fffffefffff,0x6fffffffffff,0x5ffffebfffff,0x7bffffffffff,0x75ffffffffff,0x6bffffffffff,0x37ffffffffff,0x7fffffffffff,0x7fffffffffff,0x7fffffffffff,0x7fffffffffff,0x3ffffffbffff,0x7fffffffffff,0x7ff7ce3effff,0x7ffdfe7fffef,0x7fdbffffffdf,0x7fbffdfffffe,0x3fefbbfbff7f,0x7ffefff3ffff,0x3fedfdf3ff7f,0x7ffbfedfffff,0x7fffdfbfffff,0x7fffbfffffff,0x7fff7ffbffff,0x7feffbfbffff,0x7fdff7bfffff,0x7fbfefffffff,0x7f7fff7fffff,0x7efffef7ffff,0x7ff7fdefffff,0x77fbfffbffff,0x6fffdebfffff,0x5fffbfefffff,0x3fff7fdfffff,0x7dfeffffffff,0x7bfdffffffff,0x5f7ffffffdff,0x6efffffffaff,0x5ff7fffff5ff,0x7beffffffbbf,0x35dfffffff7f,0x5fbffebef7ff] = true := by decide

private theorem cert_48 : checkCert 48 2969
  [[10,16,32,38],[11,17,33,39],[6,12,34,40],[7,13,35,41],[8,14,30,36],[9,15,31,37],[2,13,26,46],[3,14,27,47],[4,15,28,42],[5,16,29,43],[0,17,24,44],[1,12,25,45],[2,11,15,27],[3,6,16,28],[4,7,17,29],[5,8,12,24],[0,9,13,25],[1,10,14,26],[19,23,25,47],[18,20,26,42],[19,21,27,43],[20,22,28,44],[21,23,29,45],[18,22,24,46],[10,15,23,35],[11,16,18,30],[6,17,19,31],[7,12,20,32],[8,13,21,33],[9,14,22,34],[4,25,39,40],[5,26,40,41],[0,27,36,41],[1,28,36,37],[2,29,37,38],[3,24,38,39],[4,32,33,46],[5,33,34,47],[0,34,35,42],[1,30,35,43],[2,30,31,44],[3,31,32,45],[8,19,38,45],[9,20,39,46],[10,21,40,47],[11,22,41,42],[6,23,36,43],[7,18,37,44]]
  [0x4100010401,0x8200020802,0x10400001044,0x20800002088,0x1040004110,0x2080008220,0x400004002044,0x800008004088,0x40010008110,0x80020010220,0x100001020401,0x200002001802,0x8009804,0x10012048,0x20024090,0x1009120,0x2012201,0x4024402,0x8000028c0000,0x400041c0000,0x80008380000,0x100010700000,0x200020e00000,0x400001c40000,0x801808400,0x42050800,0x840a0040,0x108101080,0x210202100,0x420404200,0x18042000010,0x30084000020,0x21108000001,0x3210000002,0x6420000004,0xc801000008,0x401300000010,0x802600000020,0x44c00000001,0x88840000002,0x1100c0000004,0x220180000008,0x244000080100,0x488000100200,0x910000200400,0x260000400800,0x481000800040,0x902000040080]
  [0x165d0b032601,0x28ba56025c02,0x5164ec00b844,0xa2c9990160c8,0x45937202c190,0x8b26a5019320,0x4914948b304c,0x922928167098,0x24525128f130,0x48a4a251e221,0x914905a3c403,0x26824a479806,0x21050b1099e6,0x420a162123cd,0x80146c42479a,0x42899809f34,0x84172052e69,0x1082a50a4cd3,0xd42047dd0880,0xac408ebe0140,0x5c811c7c1280,0xb90238f82500,0x760431f44a00,0xe81823ec8440,0x50c801c69529,0xa180428d3a13,0x4700841e6466,0x8a110838d88d,0x14321071a15a,0x286420e342b4,0x1998c2054916,0x3321c40a826c,0x625388111499,0xc0b710222932,0x856e20405265,0xecc4180a48b,0x4a3358804153,0x9076b00482a6,0x24ed2109050d,0x49ca43120a1a,0x9384c6201474,0x27198c4028a9,0x264c145c8911,0x489868b90262,0x9120d1760485,0x2641a2e8190a,0x489305d42254,0x91260aac44a8]
  [0xffffffbfffff,0xffffff7fffff,0xfffffffbffff,0xfffffff7ffff,0xffffffefffff,0xffffffdfffff,0x5fffffffffff,0xbbffffffffff,0x77ffffffffff,0xebffffffffff,0xd7ffffffffff,0xafffffffffff,0xffffffffffff,0xffffffffffff,0xffffffffffff,0xffffffffffff,0xffffffffffff,0xffffffffffff,0xfdfeeffffffb,0xffeddffffff7,0xffdbfeffffef,0xffb7fdffffdf,0xff7fbbfffffe,0xfeff77fffffd,0xfffdffefffff,0xfffbffdfffff,0xfff7ffbfffff,0xffffbf7fffff,0xffff7ffbffff,0xfffefff7ffff,0xffdff7bfffff,0xffbfef7fffff,0xff7fdffbffff,0xfefffef7ffff,0xfdfffdefffff,0xffeffbdfffff,0xeff7fff7ffff,0xdfffbfefffff,0xbfff7fdfffff,0x7ffeffbfffff,0xfbfdff7fffff,0xf7fbfffbffff,0xaefffffffd7f,0x5dfffffffaff,0xbbeffffff5ff,0x77dffffffbbf,0xebbffffff77f,0xd77ffffffebf] = true := by decide

private theorem cert_49 : checkCert 49 3105
  [[10,30,38,47],[11,31,39,48],[12,32,40,42],[13,33,41,43],[7,34,35,44],[8,28,36,45],[9,29,37,46],[4,14,22,32],[5,15,23,33],[6,16,24,34],[0,17,25,28],[1,18,26,29],[2,19,27,30],[3,20,21,31],[7,17,18,24],[8,18,19,25],[9,19,20,26],[10,14,20,27],[11,14,15,21],[12,15,16,22],[13,16,17,23],[13,18,38,42],[7,19,39,43],[8,20,40,44],[9,14,41,45],[10,15,35,46],[11,16,36,47],[12,17,37,48],[5,10,42,43],[6,11,43,44],[0,12,44,45],[1,13,45,46],[2,7,46,47],[3,8,47,48],[4,9,42,48],[4,25,36,41],[5,26,35,37],[6,27,36,38],[0,21,37,39],[1,22,38,40],[2,23,39,41],[3,24,35,40],[2,21,28,34],[3,22,28,29],[4,23,29,30],[5,24,30,31],[6,25,31,32],[0,26,32,33],[1,27,33,34]]
  [0x804040000401,0x1008080000802,0x50100001004,0xa0200002008,0x100c00000090,0x201010000120,0x402020000240,0x100404090,0x200808120,0x401010240,0x12020401,0x24040802,0x48081004,0x80302008,0x1064080,0x20c8100,0x4190200,0x8124400,0x24c800,0x499000,0x932000,0x44000242000,0x88000480080,0x110000900100,0x220001004200,0x400802008400,0x801004010800,0x1002008021000,0xc0010000420,0x180020000840,0x300040001001,0x600080002002,0xc00100000084,0x1800200000108,0x1040400000210,0x21802000010,0x3804000020,0x7008000040,0xe000200001,0x1c000400002,0x38000800004,0x30801000008,0x40410200004,0x80030400008,0x100060800010,0x2000c1000020,0x400182000040,0x800304000001,0x1000608000002]
  [0xb0e356221401,0x161c6ac442802,0xc78558a81084,0x18b0ab1702108,0x1161d62c04290,0x2c3ad5808520,0x5875ab010a40,0xd88d014e4094,0x1b112129c8128,0x1662425194250,0xcc485a12c421,0x19890a425c842,0x13521484b9005,0x6e4280b7200a,0x22010976ce90,0x400a02eddd20,0x801405dbba40,0x100201b977481,0x440272ee982,0x8804e5d9384,0x11008cbb6708,0x4e49034e80d,0x9c13049d09a,0x13826093a134,0x230cc10742e8,0x4219920e8551,0x803b241d0a23,0x10076481a5446,0x2c143262052d,0x582074c40a5a,0xb040e9881435,0x16081c330286a,0xc503864050d5,0x18a070c80a12b,0x1140e192102d6,0x533c070084b8,0xa2781e010970,0x140f82c221261,0x85f048642443,0x10be080e80887,0x17c901d0110e,0x2b9a0380621c,0x10d4510243634,0x1e8230482ce8,0x390c609019d1,0x7210d1007323,0xe029a200a6c6,0x1c05344010d8d,0x184a688021b1a]
  [0x1fdfbfffffdff,0x1fff7effffbff,0x1ffefdffff7ff,0x1ffdfbfffefff,0x1ffbf7fffdfff,0x1ff7effffff7f,0x1fefdfffffeff,0x1ffdfffffdedf,0x1ffbffffffd3f,0x1ff7ffffffafe,0x1fefffffff5fd,0x1fdffffffebfb,0x1fff7ffffd7f7,0x1ffefffffef6f,0x1ffedffffffff,0x1ffdbffffffff,0x1ffbfefffffff,0x1ff7fdfffffff,0x1feffbfffffff,0x1fdff7fffffff,0x1fff6ffffffff,0x1eff7ffffffff,0x1dfefffffffff,0x1bfdfffffffff,0x17fbfffffffff,0xff7fffffffff,0x1faffffffffff,0x1f5ffffffffff,0x1fffffffefffd,0x1fffffffdfffb,0x1fffffffbfff7,0x1fffffff7ffef,0x1ffffffefffdf,0x1ffffffffbfbf,0x1ffffffff7ffe,0x1ffffffcfeffd,0x1ffffffbf9ffb,0x1ffffff7f7f77,0x1fffffefefeef,0x1fffffdfdfddf,0x1fffffbfbfbbf,0x1fffff7f7f7fe,0x1fffffbffffff,0x1fffff7ffffff,0x1ffffffdfffff,0x1ffffffbfffff,0x1ffffff7fffff,0x1fffffeffffff,0x1fffffdffffff] = true := by decide

private theorem cert_50 : checkCert 50 3244
  [[2,8,16,47],[3,9,17,48],[0,4,18,49],[1,5,19,40],[2,6,10,41],[3,7,11,42],[4,8,12,43],[5,9,13,44],[0,6,14,45],[1,7,15,46],[4,15,38,39],[5,16,30,39],[6,17,30,31],[7,18,31,32],[8,19,32,33],[9,10,33,34],[0,11,34,35],[1,12,35,36],[2,13,36,37],[3,14,37,38],[25,32,35,41],[26,33,36,42],[27,34,37,43],[28,35,38,44],[29,36,39,45],[20,30,37,46],[21,31,38,47],[22,32,39,48],[23,30,33,49],[24,31,34,40],[11,12,25,28],[12,13,26,29],[13,14,20,27],[14,15,21,28],[15,16,22,29],[16,17,20,23],[17,18,21,24],[18,19,22,25],[10,19,23,26],[10,11,24,27],[3,29,41,49],[4,20,40,42],[5,21,41,43],[6,22,42,44],[7,23,43,45],[8,24,44,46],[9,25,45,47],[0,26,46,48],[1,27,47,49],[2,28,40,48]]
  [0x800000010105,0x100000002020a,0x2000000040015,0x1000008002a,0x20000000454,0x400000008a8,0x80000001150,0x1000000022a0,0x200000004141,0x400000008282,0xc000008410,0x8040010820,0xc0021040,0x180042080,0x300084100,0x600008600,0xc00010801,0x1800021002,0x3000042004,0x6000084008,0x20902100000,0x41204200000,0x82408400000,0x104810800000,0x209021000000,0x402042100000,0x804084200000,0x1008108400000,0x2000250800000,0x104a1000000,0x52001800,0xa4003000,0x108106000,0x21020c000,0x420418000,0x800930000,0x1001260000,0x20024c0000,0x4004880400,0x8009000c00,0x2030020000008,0x70000100010,0xe0000200020,0x1c0000400040,0x380000800080,0x700001000100,0xe00002000200,0x1c00004000001,0x3800008000002,0x3010010000004]
  [0x3e00c04054955,0x3c118080a92aa,0x3833010052555,0x30760200a4aaa,0x20fc000149555,0x1f8040292aaa,0x3e00c0425555,0x7c018084aaaa,0xf80301095155,0x1f0060202a6aa,0x2c60d888e54,0x48c5b011ca9,0x818f6023952,0x1031ac1472a4,0x20631838e149,0x40c63061c692,0x808c60d38925,0x10018c1b7124a,0x20031836e2095,0x16306cc452a,0x47294a936010,0x8e529526c020,0x11ca52a4d8040,0x2384a549b0480,0x7194a9260d00,0xe229525c1a00,0x1c452a4a83401,0x388a509506c02,0x3114a52a0d804,0x22394a541b008,0x240a2d2931860,0x8145e52630c0,0x1028b8a5c6180,0x2041754a8c700,0x92ea9418e01,0x125d12931803,0x24ba25263006,0x48744a5c600c,0x90e894a8c418,0x120d169418c30,0x30704b118003e,0x20f092230047c,0x1f12047008f8,0x3e2408e011f0,0x7c4811c023e0,0xf890238043c1,0x1f02047108383,0x3e0408e210307,0x3c1811c42020f,0x383027884001f]
  [0x3fbffffffff77,0x3f7fffffffeef,0x3effffffffddf,0x3dfffffffffbe,0x3bfffffffff7d,0x37ffffffffefb,0x2fffffffffdf7,0x1ffffffffffee,0x3feffffffffdd,0x3fdffffffffbb,0x3fffffdfddfff,0x3fffffbfbbfff,0x3fffff7f77fff,0x3ffffeffefbff,0x3ffffdffdf7ff,0x3ffffffebefff,0x3ffffffd7dfff,0x3ffffffbfbbff,0x3ffffff7f77ff,0x3fffffefeefff,0x3fffffaff7fff,0x3fffff5feffff,0x3ffffebfdffff,0x3ffffd7fbffff,0x3ffffefe7ffff,0x3ffffdfdffbff,0x3ffffffaff7ff,0x3ffffff5fefff,0x3fffffebfdfff,0x3fffffd7fbfff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3ffffffffffff,0x3affffffffeff,0x35ffffffffdff,0x2bffffffffffe,0x17ffffffffffd,0x2fefffffffffb,0x1fdfffffffff7,0x3faffffffffef,0x3f5ffffffffdf,0x3ebffffffffbf,0x3d7ffffffff7f] = true := by decide

private theorem cert_51 : checkCert 51 3401
  [[9,28,32,47],[10,24,33,48],[11,24,34,47],[6,25,29,48],[7,26,30,47],[8,27,31,48],[3,17,43,49],[4,12,44,50],[5,13,45,49],[0,14,46,50],[1,15,41,49],[2,16,42,50],[7,21,39,43],[8,22,40,44],[9,23,35,45],[10,18,36,46],[11,19,37,41],[6,20,38,42],[15,21,27,42],[16,22,28,43],[17,23,28,44],[12,18,24,45],[13,19,25,46],[14,20,26,41],[1,2,21,25],[3,22,24,26],[4,23,25,27],[5,18,26,28],[0,19,20,27],[3,32,36,37],[4,33,37,38],[5,34,38,39],[0,29,39,40],[1,30,35,40],[2,31,35,36],[14,33,34,43],[15,29,34,44],[16,29,30,45],[17,30,31,46],[12,31,32,41],[13,32,33,42],[10,16,23,39],[11,17,18,40],[6,12,19,35],[7,13,20,36],[8,14,21,37],[9,15,22,38],[0,2,4,49],[1,3,5,50],[6,8,10,47],[7,9,11,48]]
  [0x800110000201,0x1000201000402,0x800401000804,0x1000022000048,0x800044000090,0x1000088000120,0x2080000020048,0x4100000001090,0x2200000002120,0x4400000004201,0x2020000008402,0x4040000010804,0x88000201080,0x110000402100,0x200800804200,0x401000048400,0x22000090800,0x44000120040,0x40008248000,0x80010490000,0x100010920000,0x200001241000,0x400002482000,0x20004904000,0x3200006,0x7400008,0xe800010,0x1c040020,0x18180001,0x3120000008,0x6240000010,0xc480000020,0x18120000001,0x10a40000002,0x1c80000004,0x80e00004000,0x101420008000,0x202060010000,0x4040c0020000,0x28180001000,0x50300002000,0x28000810400,0x50000060800,0x80800081040,0x101000102080,0x202000204100,0x404000408200,0x2800000000015,0x500000000002a,0x2800000000540,0x5000000000a80]
  [0x6c18138184215,0x7030a4320842e,0x6841c83210817,0x708312742006a,0x690624e801095,0x720c49c04212a,0x38c48221a1548,0x5989044303a90,0x3b12088606560,0x5e04910c0ca81,0x3c29201858542,0x58724010f0a84,0x43a89812c10d0,0x27513025821a0,0x46a2e04b04301,0x2565428648602,0x42ea070c90c04,0x25d40d0960848,0x65101d269c20,0x4a281a593841,0x16501c9a60c1,0x2ca00b24d186,0x59401749a308,0x32881e934610,0x1a00607641c0e,0x140002fe8205e,0x82005fd440b8,0x104009ebc8131,0x98011cdf0221,0x131b562018049,0xe16ae4030092,0x142ddc8021124,0x87b3b0003209,0x10d6f41006412,0x98dea100c824,0x291ec0885246,0x503da014a48c,0x227360294918,0x44e6c0528270,0xbc5a0a114a1,0x158b60462903,0x202a18499dc02,0x405430837a844,0x2088e106b50c8,0x4111430d2b190,0x2202861a57320,0x44050c24ee601,0x2800555000fd5,0x50002ab000fea,0x2aa000002a57f,0x5540000015abf]
  [0x7fffffddffffd,0x7efffefe5fffe,0x7bffff76fdfff,0x7fdffeffbbfff,0x7fbfffff77fff,0x7f7fffffeffff,0x7fffff7fffdff,0x7fffffffffbff,0x7fffffffff7ff,0x7fffffeffffbf,0x7ffffefffff7f,0x7fffffbfffeff,0x7bfffffffffff,0x7fdfffffffffb,0x7fbfffffffff7,0x7f7ffffffffef,0x7efffffffffdf,0x7dffffefffffd,0x77ff7bffffff7,0x6ffef7fffffed,0x6ffddfedffff9,0x7ffbfffeffffe,0x77f7bffffffff,0x6feffdffffffb,0x7efbeefedfdff,0x7fb777ffffffe,0x7f6eafffff7ff,0x7ffd5dfffffbb,0x7dff9befffbf5,0x7fffff77fffff,0x7ffffeffbffff,0x7fffffdf7ffff,0x7fffffaffffff,0x7ffffe7efffff,0x7ffffebbfffff,0x7fffff5fbffff,0x7fffffbf7ffff,0x7fffff7efffff,0x7fffffedfffff,0x7fffffdbfffff,0x7fffffb7fffff,0x7ffffffffdff7,0x7fffffdffbfef,0x7fffffbff7fdf,0x7fffffefefffd,0x7ffffeffdffff,0x7ffffffffeffb,0x6ffffffbbffff,0x77fffff67ffff,0x3ffffffffffff,0x5ffffffffffff] = true := by decide

private theorem cert_52 : checkCert 52 3548
  [[9,29,33,48],[10,24,34,49],[11,25,35,48],[6,26,30,49],[7,27,31,48],[8,28,32,49],[3,17,44,50],[4,12,45,51],[5,13,46,50],[0,14,47,51],[1,15,42,50],[2,16,43,51],[7,21,40,44],[8,22,41,45],[9,23,36,46],[10,18,37,47],[11,19,38,42],[6,20,39,43],[15,21,28,43],[16,22,29,44],[17,23,24,45],[12,18,25,46],[13,19,26,47],[14,20,27,42],[1,20,25,29],[2,21,24,26],[3,22,25,27],[4,23,26,28],[5,18,27,29],[0,19,24,28],[3,33,37,38],[4,34,38,39],[5,35,39,40],[0,30,40,41],[1,31,36,41],[2,32,36,37],[14,34,35,44],[15,30,35,45],[16,30,31,46],[17,31,32,47],[12,32,33,42],[13,33,34,43],[10,16,23,40],[11,17,18,41],[6,12,19,36],[7,13,20,37],[8,14,21,38],[9,15,22,39],[0,2,4,50],[1,3,5,51],[6,8,10,48],[7,9,11,49]]
  [0x1000220000201,0x2000401000402,0x1000802000804,0x2000044000048,0x1000088000090,0x2000110000120,0x4100000020048,0x8200000001090,0x4400000002120,0x8800000004201,0x4040000008402,0x8080000010804,0x110000201080,0x220000402100,0x401000804200,0x802000048400,0x44000090800,0x88000120040,0x80010248000,0x100020490000,0x200001920000,0x400002241000,0x800004482000,0x40008904000,0x23100002,0x7200004,0xe400008,0x1c800010,0x38040020,0x31080001,0x6240000008,0xc480000010,0x18900000020,0x30240000001,0x21480000002,0x3900000004,0x101c00004000,0x202840008000,0x4040c0010000,0x808180020000,0x50300001000,0xa0600002000,0x50000810400,0xa0000060800,0x101000081040,0x202000102080,0x404000204100,0x808000408200,0x5000000000015,0xa00000000002a,0x5000000000540,0xa000000000a80]
  [0xd830271084215,0xe0614a310842a,0xd083907210815,0xe10624e42006a,0xd20c49c801095,0xe41893804212a,0x71890441a1548,0xb312088303a90,0x7624110606560,0xbc09220c0ca81,0x7852401858542,0xb0e48020f0a84,0x87513022c10d0,0x4ea26045821a0,0x8d45c08b04301,0x4aca850648602,0x85d40e0c90c04,0x4ba8181960848,0xca203a269c20,0x945035493841,0x2ca02b9260c2,0x59401724d184,0xb2802e49a308,0x65101d934610,0x2200437ba0407,0x140082f74180e,0x280005fe8205c,0x10400bed440b8,0x208013dac8131,0x110023b5d0223,0x2636ac4018049,0x1c2d5c8030092,0x285bb90021124,0x10f6760003209,0x21ade81006412,0x131bd4200c824,0x523d80885246,0xa07b4014a48c,0x44e6c0294918,0x89cd80528270,0x178b40a114a1,0x2b16c0462903,0x405430899dc02,0x80a861037a844,0x4111c206b50c8,0x8222841d2b190,0x44050c2a57320,0x880a1844ee601,0x5000aaa000fd5,0xa000555000fea,0x554000002a57f,0xaa80000015abf]
  [0xfdffffbddffff,0xfbffff7bfefff,0xf7fffef7fdfff,0xffbffdffbbfff,0xff7fffef77fff,0xfeffffdeeffff,0xfffffeffffdff,0xfffffdffffbff,0xffffffefff7ff,0xffffffdffffbf,0xffffffbffff7f,0xffffff7fffeff,0xf7ffffffffffd,0xffbfffffffffb,0xff7fffffffff7,0xfefffffffffef,0xfdfffffffffdf,0xfbffffffffffe,0xeffef7ffffff7,0xdffdeffffffef,0xeffbdffffffdf,0xdff7bfffffffe,0xefef7fffffffd,0xdfdffbffffffb,0xf7ebebffffeef,0xff97d7ffffddf,0xff6eafffffbfe,0xfedd5fffff7fd,0xfdfabbfffffbb,0xfbf577fffff77,0xfffffee7fffff,0xfffffddfbffff,0xffffffaf7ffff,0xffffff5efffff,0xfffffebdfffff,0xfffffd7bfffff,0xfffffebfbffff,0xfffffd7f7ffff,0xfffffeeefffff,0xfffffdddfffff,0xffffffabfffff,0xffffff57fffff,0xffffffdffdff7,0xffffffbffbfef,0xffffff7ff7fdf,0xfffffeffefffe,0xfffffdffdfffd,0xffffffeffeffb,0xdffffffabffff,0xeffffff57ffff,0x7ffffffffffff,0xbffffffffffff] = true := by decide

theorem main : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H2 := by
  intro n hn5 hn52
  interval_cases n
  · simpa using cert_sound cert_5
  · simpa using cert_sound cert_6
  · simpa using cert_sound cert_7
  · simpa using cert_sound cert_8
  · simpa using cert_sound cert_9
  · simpa using cert_sound cert_10
  · simpa using cert_sound cert_11
  · simpa using cert_sound cert_12
  · simpa using cert_sound cert_13
  · simpa using cert_sound cert_14
  · simpa using cert_sound cert_15
  · simpa using cert_sound cert_16
  · simpa using cert_sound cert_17
  · simpa using cert_sound cert_18
  · simpa using cert_sound cert_19
  · simpa using cert_sound cert_20
  · simpa using cert_sound cert_21
  · simpa using cert_sound cert_22
  · simpa using cert_sound cert_23
  · simpa using cert_sound cert_24
  · simpa using cert_sound cert_25
  · simpa using cert_sound cert_26
  · simpa using cert_sound cert_27
  · simpa using cert_sound cert_28
  · simpa using cert_sound cert_29
  · simpa using cert_sound cert_30
  · simpa using cert_sound cert_31
  · simpa using cert_sound cert_32
  · simpa using cert_sound cert_33
  · simpa using cert_sound cert_34
  · simpa using cert_sound cert_35
  · simpa using cert_sound cert_36
  · simpa using cert_sound cert_37
  · simpa using cert_sound cert_38
  · simpa using cert_sound cert_39
  · simpa using cert_sound cert_40
  · simpa using cert_sound cert_41
  · simpa using cert_sound cert_42
  · simpa using cert_sound cert_43
  · simpa using cert_sound cert_44
  · simpa using cert_sound cert_45
  · simpa using cert_sound cert_46
  · simpa using cert_sound cert_47
  · simpa using cert_sound cert_48
  · simpa using cert_sound cert_49
  · simpa using cert_sound cert_50
  · simpa using cert_sound cert_51
  · simpa using cert_sound cert_52

end OMA.ChemWienerH2

theorem OMA.solution : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H2 :=
  OMA.ChemWienerH2.main
