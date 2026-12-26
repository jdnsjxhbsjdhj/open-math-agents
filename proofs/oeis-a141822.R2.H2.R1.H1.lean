import OMAReductions.R_oeis_a141822_R2_H2_R1

-- Step oeis-a141822.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a141822.R2.H2.R1
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A141822
-- Source: https://lefttosolve.com/r/133754#reductions/oeis-a141822.R2.H2.R1.lean

namespace OMA.Cert141822

open OMA.S_oeis_a141822

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b8de3aceb84e68bea2dea6658e7a6b715771b1a/proofs/oeis-a141822.R1.H1.lean#L17-L34 (via LTS Wiki)
-- Credit: @YevhenDiachenko0 for cfF and its agreement with cfMax
def cfF (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ ih k n => if k = 0 then 0 else max (n / k) (ih (n % k) k)) f

lemma cfF_succ (f k n : ℕ) :
    cfF (f + 1) k n = if k = 0 then 0 else max (n / k) (cfF f (n % k) k) := rfl

lemma cfF_eq : ∀ f k n, k < f → cfF f k n = cfMax k n := by
  intro f
  induction f with
  | zero => intro k n h; omega
  | succ f ih =>
    intro k n h
    rw [cfF_succ]
    rcases k with _ | j
    · rw [if_pos rfl, cfMax]
    · rw [if_neg (Nat.succ_ne_zero j), cfMax,
        ih (n % (j + 1)) (j + 1) (lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos j)) (by omega))]

/- For each n the low three bits of field n store the claimed minimum.
The other nine bits give a numerator attaining it. We also test every
competing numerator, so the table certifies exact optima. -/
def packed : ℕ :=
  0x37a6a22cb3a227b36a29b3622cb6a237a2ab68a68a3ba35267a29b34a34236a36a35b29b2ab3a224b24b60a32233b5fa30b61231a5e25da30a36a36a64b26327b3235da5e25aa2e359a59a1bc5aa5ba2632db22356a2c35db56220b58223b5422bb56a20b56223b2ca2ab20329b2031ec1e31eb1f358b2131eb1f32eb1eb1db20318c1cb20b1db28a1db1db28227a2621fb1eb1bb1cb1db1c31ab4821ab1a325a1db25a28a23a25249b1ab22a23a41a22246b21a1ab23245b25240a40220a40244b2021fa3ca17b23223a3ca3aa3a215c3ba15b3a23aa1631cb37a12c36a36a38237a1c30ed14314b14b14b1631ba1db13b14b12b13b12b12b1ab14b13b12311b19217b18a17a1131bb10b2fb2ca10b17215b1622db15a16a28a2cb0f314a14a2bb16a27a14b25a25225a12b27b23a24a2320db23a0ec0eb13b0cb10b0cb09c11222b0bb0cb0bb0cb0b30bb0fa0fa0ea1eb1131ba0ea0fa0da09b0d20ea19218a18a0cb17216a1720bb08b17b09308b08307b0aa08d07314b14309a09212b11208a09a0fa0fa05c0ea05b07304c05305b0db06a0530cb06205a0620bc09a09a03b03b03b08b04204c03a06a06203b02305b02a02a04201b03b01a02a02d01201b01200a000000

def fieldAt (n : ℕ) := (packed >>> (12*n)) % 4096
def bound (n : ℕ) := fieldAt n % 8
def witness (n : ℕ) := fieldAt n / 8

private def check (n : ℕ) : Bool :=
  let k := witness n
  decide (0 < k ∧ k < n ∧ Nat.gcd k n = 1 ∧ cfF (k+1) k n ≤ bound n ∧ bound n ≤ 5) &&
    (List.range n).all fun t =>
      decide (Nat.gcd t n ≠ 1 ∨ bound n ≤ cfF (t+1) t n)

private def block (lo len : ℕ) := (List.range' lo len).all check

private theorem readBlock {lo len : ℕ} (h : block lo len = true)
    (n : ℕ) (a : lo ≤ n) (b : n < lo+len) : check n = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨n-lo, by omega, by omega⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b0 : block 2 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b1 : block 40 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b2 : block 78 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b3 : block 116 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b4 : block 154 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b5 : block 192 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b6 : block 230 38 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private theorem b7 : block 268 35 = true := by decide +kernel

private theorem valid (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 302) : check n = true := by
  by_cases h0 : n < 40
  · exact readBlock b0 n (by omega) (by omega)
  by_cases h1 : n < 78
  · exact readBlock b1 n (by omega) (by omega)
  by_cases h2 : n < 116
  · exact readBlock b2 n (by omega) (by omega)
  by_cases h3 : n < 154
  · exact readBlock b3 n (by omega) (by omega)
  by_cases h4 : n < 192
  · exact readBlock b4 n (by omega) (by omega)
  by_cases h5 : n < 230
  · exact readBlock b5 n (by omega) (by omega)
  by_cases h6 : n < 268
  · exact readBlock b6 n (by omega) (by omega)
  exact readBlock b7 n (by omega) (by omega)

theorem optimal (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 302) :
    0 < witness n ∧ witness n < n ∧ Nat.Coprime (witness n) n ∧
    cfMax (witness n) n = bound n ∧ bound n ≤ 5 ∧
    ∀ t : ℕ, t < n → Nat.Coprime t n → bound n ≤ cfMax t n := by
  have h := valid n lo hi
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨pos,lt,cop,up,five⟩,all⟩ := h
  rw [cfF_eq _ _ _ (Nat.lt_succ_self _)] at up
  have lower (t : ℕ) (ht : t < n) (hc : Nat.Coprime t n) : bound n ≤ cfMax t n := by
    have e := List.all_eq_true.mp all t (List.mem_range.mpr ht)
    have low := (of_decide_eq_true e).resolve_left (not_not.mpr (show Nat.gcd t n = 1 from hc))
    rwa [cfF_eq _ _ _ (Nat.lt_succ_self _)] at low
  exact ⟨pos,lt,cop,le_antisymm up (lower _ lt cop),five,lower⟩

private theorem list_five :
    ((List.range' 2 301).filter fun n => decide (bound n = 5)) = [6,54,150] := by
  decide +kernel

theorem requires_five (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 302) :
    (∀ t : ℕ, 0 < t → t < n → Nat.Coprime t n → 5 ≤ cfMax t n) ↔
    n ∈ [6,54,150] := by
  obtain ⟨pos,lt,cop,eq,le,lower⟩ := optimal n lo hi
  rw [← list_five,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h
    have := h _ pos lt cop
    exact ⟨List.mem_range'.mpr ⟨n-2, by omega, by omega⟩,by omega⟩
  · rintro ⟨_,h⟩ t _ ht hc
    rw [← h]
    exact lower t ht hc

end OMA.Cert141822

theorem OMA.solution : OMA.R_oeis_a141822_R2_H2_R1.H1 := by
  intro n lo hi _ _
  obtain ⟨pos,lt,cop,eq,le,_⟩ := OMA.Cert141822.optimal n lo hi
  exact ⟨_,pos,lt,cop,eq.le.trans le⟩
