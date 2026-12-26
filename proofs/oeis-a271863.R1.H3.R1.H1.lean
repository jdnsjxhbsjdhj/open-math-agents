import OMAReductions.R_oeis_a271863_R1_H3_R1

/-!
# Finite coverage of the successive reversal sequence

Moussa El Najmi (@moussan), assisted by OpenAI Codex.
Source: https://oeis.org/A271863

A finite certificate at a triangular row. The first r widths determine
the row pullback. A lower bound on its few exceptional columns certifies
a complete prefix of labels, with no need to simulate all T(r) outputs.
This uses @rongou's coverage observation (desk note #3012608), and the
row lemmas from @Cameron-Lyons and @science-prince (#349812).
-/

namespace A271863Window

open OMA.S_oeis_a271863

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d4323618f341f42b3fa8c7e6e37f9411d5914da/reductions/oeis-a271863.R4.lean#L36-L104 (via LTS Wiki)
variable {T : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

lemma T_step (t : ∀ k, T k = k*(k+1)/2) (r : ℕ) : T (r+1) = T r + r + 1 := by
  rw [t, t]
  rw [show (r+1)*(r+1+1) = r*(r+1) + 2*(r+1) by ring]
  omega

lemma T_ge (t : ∀ k, T k = k*(k+1)/2) (r : ℕ) : r ≤ T r := by
  induction r with
  | zero => rw [t]
  | succ r ih => rw [T_step t]; omega

lemma T_mono (t : ∀ k, T k = k*(k+1)/2) : Monotone T := monotone_nat_of_le_succ (by intro r; rw [T_step t]; omega)

lemma row_index (t : ∀ k, T k = k*(k+1)/2) {r j : ℕ} (hj : j ≤ r) :
    reversalIndex (T (r+1) - (j+1)) = j := by
  have h : sInf {s : ℕ | T (r+1) - (j+1) < T s} = r+1 := by
    let S := {s : ℕ | T (r+1) - (j+1) < T s}
    have hmem : r+1 ∈ S := by simp only [S, Set.mem_ofPred_eq, T_step t]; omega
    apply Nat.le_antisymm (Nat.sInf_le hmem)
    have lt : T (r+1) - (j+1) < T (sInf S) := Nat.sInf_mem (Set.nonempty_of_mem hmem)
    change r+1 ≤ sInf S
    by_contra! he
    have := T_mono t (Nat.le_of_lt_succ he)
    rw [T_step t] at lt
    omega
  have fun_eq : T = fun k => k*(k+1)/2 := funext t
  have hr := T_step t r
  rw [fun_eq] at h hr ⊢
  unfold reversalIndex
  dsimp only at *
  rw [h]
  omega

-- uses note #1130894
lemma arr_step (n i : ℕ) :
    arrangement (n+1) i = arrangement n
      (if n < i ∧ i ≤ n + arrangement n (reversalIndex n) then
        n+n+arrangement n (reversalIndex n)+1-i else i) := by
  simp only [arrangement]
  split_ifs <;> rfl

lemma frozen {n i : ℕ} (hi : i ≤ n) : arrangement n i = a i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [arr_step, if_neg (by omega), ih]

lemma arr_bij (n : ℕ) :
    Function.Injective (arrangement n) ∧ (∀ i, 0 < arrangement n i) ∧
      ∀ m, 0 < m → ∃ i, arrangement n i = m := by
  induction n with
  | zero =>
    simp only [arrangement]
    exact ⟨fun _ _ h => Nat.succ.inj h, fun _ => Nat.succ_pos _,
      fun m hm => ⟨m-1, by omega⟩⟩
  | succ n ih =>
    let w := arrangement n (reversalIndex n)
    let f := fun i : ℕ => if n < i ∧ i ≤ n+w then n+n+w+1-i else i
    have inv : Function.Involutive f := by
      intro i
      dsimp [f]
      split_ifs <;> omega
    have eq : arrangement (n+1) = arrangement n ∘ f := funext (arr_step n)
    rw [eq]
    refine ⟨ih.1.comp inv.injective, fun i => ih.2.1 (f i), ?_⟩
    intro m hm
    obtain ⟨i, hi⟩ := ih.2.2 m hm
    exact ⟨f i, by rw [Function.comp_apply, inv i, hi]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d4323618f341f42b3fa8c7e6e37f9411d5914da/reductions/oeis-a271863.R4.lean#L178-L229 (via LTS Wiki)
lemma col_pos (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {d : ℕ} (hd : 0 < d) (s : ℕ) : 0 < C s d := by
  cases s with
  | zero => rw [z]; exact hd
  | succ s => rw [step]; split <;> omega

lemma pull_step {n x : ℕ} (hx : 0 < x) :
    arrangement (n+1) (n+1+x) =
      arrangement n (n + if x < arrangement n (reversalIndex n) then arrangement n (reversalIndex n) - x else x+1) := by
  rw [arr_step]
  congr 1
  split_ifs <;> omega

lemma rows (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d j : ℕ} (hd : 0 < d) (hj : j ≤ r+1) :
    arrangement (T (r+1)) (T (r+1)+d) =
      arrangement (T (r+1)-j) (T (r+1)-j + C j d) := by
  induction j with
  | zero => rw [z]; rfl
  | succ j ih =>
    rw [ih (by omega)]
    have h := T_ge t r
    let n := T (r+1)-(j+1)
    have eq : T (r+1)-j = n+1 := by dsimp [n]; rw [T_step t]; omega
    have ix : reversalIndex n = j := row_index t (Nat.succ_le_succ_iff.mp hj)
    have le : j ≤ n := by dsimp [n]; rw [T_step t]; omega
    rw [eq, pull_step (col_pos z step hd j), ix, frozen le, step]

lemma row (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (hd : 0 < d) :
    arrangement (T (r+1)) (T (r+1)+d) = arrangement (T r) (T r + C (r+1) d) := by
  simpa only [show T (r+1)-(r+1) = T r by rw [T_step t]; omega] using
    rows t z step (r := r) hd (le_refl (r+1))

lemma col_high (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (h : ∀ j < r, a j ≤ j+d) :
    C r d = r+d := by
  induction r with
  | zero => simp [z]
  | succ r ih =>
    rw [step, ih (fun j hj => h j (by omega)), if_neg (not_lt.mpr (h r (by omega)))]
    omega

lemma untouched (t : ∀ k, T k = k*(k+1)/2) (z : ∀ d, C 0 d = d)
    (step : ∀ k d, C (k+1) d = if C k d < a k then a k - C k d else C k d + 1) {r d : ℕ} (hd : 0 < d) (h : ∀ j < r, a j ≤ j+d) :
    arrangement (T r) (T r+d) = T r+d+1 := by
  induction r generalizing d with
  | zero => rw [t]; rfl
  | succ r ih =>
    rw [row t z step hd, col_high z step h, ih (by omega) (fun j hj => (h j (by omega)).trans (by omega)), T_step t]
    omega

def tri (i : ℕ) : ℕ := i*(i+1)/2

def column (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | j+1, d => let x := column f j d
               if x < f j then f j - x else x+1

lemma cutoff {s K b : ℕ} (hk : 0 < K) (kb : K ≤ b) (hb : b ≤ s+1+K)
    (cap : ∀ i < s+1, a i ≤ i+K)
    (exceptional : ∀ d < K, 0 < d → b ≤ column a (s+1) d)
    {m : ℕ} (hm : 0 < m) (bound : m ≤ tri s + b) :
    ∃ i ≤ tri (s+1), a i = m := by
  have t : ∀ k, tri k = k*(k+1)/2 := fun _ => rfl
  have z : ∀ d, column a 0 d = d := fun _ => rfl
  have step : ∀ j d, column a (j+1) d =
      if column a j d < a j then a j - column a j d else column a j d + 1 := by
    intro j d
    rw [column]
  obtain ⟨i, hi⟩ := (arr_bij (tri (s+1))).2.2 m hm
  by_cases h : i ≤ tri (s+1)
  · exact ⟨i, h, (frozen h).symm.trans hi⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ i = tri (s+1)+d :=
    ⟨i-tri (s+1), by omega, by omega⟩
  have big : b ≤ column a (s+1) d := by
    by_cases e : d < K
    · exact exceptional d e hd
    rw [col_high z step (fun j hj => (cap j hj).trans (by omega))]
    omega
  rw [row t z step hd, untouched t z step (by omega)
    (fun j hj => (cap j (by omega)).trans (by omega))] at hi
  omega

/-- Ten-bit digits of the proposed prefixes of values and row numbers. -/
def digit (p i : ℕ) : ℕ := (p >>> (10*i)) % 1024

def slot (q n : ℕ) : ℕ := tri (digit q n+1) - (n+1)

/-- Trace the output at position i back through n steps with proposed widths. -/
def back (p q : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i+1
  | n+1, i =>
    let w := digit p (slot q n)
    back p q n (if n < i ∧ i ≤ n+w then n+n+w+1-i else i)

def checkEntry (p q K n : ℕ) : Bool :=
  decide (tri (digit q n) ≤ n ∧ n < tri (digit q n+1) ∧
    back p q n n = digit p n ∧ digit p n ≤ n+K)

lemma slot_ok {q n : ℕ} (hl : tri (digit q n) ≤ n) (hh : n < tri (digit q n+1)) :
    reversalIndex n = slot q n ∧ slot q n ≤ n := by
  have t : ∀ k, tri k = k*(k+1)/2 := fun _ => rfl
  have hs := T_step t (digit q n)
  have hg := T_ge t (digit q n)
  have j : slot q n ≤ digit q n := by unfold slot; omega
  have u := row_index t j
  rw [show tri (digit q n+1)-(slot q n+1) = n by unfold slot; omega] at u
  exact ⟨u, by omega⟩

lemma checked {p q K r : ℕ} (c : (List.range r).all (checkEntry p q K) = true) :
    ∀ i < r, a i = digit p i ∧ a i ≤ i+K := by
  have cert (i : ℕ) (hi : i < r) := of_decide_eq_true
    (show decide (tri (digit q i) ≤ i ∧ i < tri (digit q i+1) ∧
      back p q i i = digit p i ∧ digit p i ≤ i+K) = true from
        List.all_eq_true.mp c i (List.mem_range.mpr hi))
  have agree : ∀ n ≤ r, ∀ i, arrangement n i = back p q n i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn i
      cases n with
      | zero => rfl
      | succ n =>
        obtain ⟨h1,h2,_⟩ := cert n (by omega)
        obtain ⟨hs,hsn⟩ := slot_ok h1 h2
        have hval : a (slot q n) = digit p (slot q n) :=
          (ih (slot q n) (by omega) (by omega) (slot q n)).trans
            (cert (slot q n) (by omega)).2.2.1
        rw [arr_step, hs, frozen hsn, hval, ih n (by omega) (by omega), back]
  intro i hi
  have h := (cert i hi).2.2
  have he : a i = digit p i := (agree i hi.le i).trans h.1
  exact ⟨he, he.le.trans h.2⟩

/-- If the minimum pullback b in the exceptional columns reaches the
previous untouched tail, it gives the exact first missing label. -/
theorem exactCut {s K b x : ℕ} (hk : 0 < K) (kb : K ≤ b) (hb : b ≤ s+1+K)
    (cap : ∀ i < s+1, a i ≤ i+K)
    (exceptional : ∀ d < K, 0 < d → b ≤ column a (s+1) d)
    (hx : 0 < x) (attain : column a (s+1) x = b) :
    (∀ m : ℕ, 0 < m → m ≤ tri s + b → ∃ i ≤ tri (s+1), a i = m) ∧
    ∀ i ≤ tri (s+1), a i ≠ tri s + b + 1 := by
  refine ⟨fun _ hm bound => cutoff hk kb hb cap exceptional hm bound, ?_⟩
  have t : ∀ k, tri k = k*(k+1)/2 := fun _ => rfl
  have z : ∀ d, column a 0 d = d := fun _ => rfl
  have step : ∀ j d, column a (j+1) d =
      if column a j d < a j then a j - column a j d else column a j d + 1 := by
    intro j d
    rw [column]
  have H : arrangement (tri (s+1)) (tri (s+1)+x) = tri s + b + 1 := by
    rw [row t z step hx, attain]
    exact untouched t z step (by omega) (fun j hj => (cap j (by omega)).trans (by omega))
  intro i hi h
  have := (arr_bij (tri (s+1))).1 (((frozen hi).trans h).trans H.symm)
  omega

lemma fromTables {s K b p q x : ℕ} (hk : 0 < K) (kb : K ≤ b) (hb : b ≤ s+1+K)
    (c : (List.range (s+1)).all (checkEntry p q K) = true)
    (e : (List.range K).all (fun d => decide (d = 0 ∨ b ≤ column (digit p) (s+1) d)) = true)
    (hx : 0 < x) (hit : column (digit p) (s+1) x = b) :
    (∀ m : ℕ, 0 < m → m ≤ tri s + b → ∃ i ≤ tri (s+1), a i = m) ∧
    ∀ i ≤ tri (s+1), a i ≠ tri s + b + 1 := by
  have h := checked c
  have eq (d j : ℕ) (hj : j ≤ s+1) : column a j d = column (digit p) j d := by
    induction j with
    | zero => rfl
    | succ j ih => rw [column, column, ih (by omega), (h j hj).1]
  refine exactCut hk kb hb (fun i hi => (h i hi).2) ?_ hx
    ((eq x (s+1) le_rfl).trans hit)
  intro d hd pos
  have E : d = 0 ∨ b ≤ column (digit p) (s+1) d :=
    of_decide_eq_true (List.all_eq_true.mp e d (List.mem_range.mpr hd))
  rw [eq d (s+1) le_rfl]
  exact E.resolve_left (by omega)

/-!
For compactness the two finite input tables are unsigned integers in base
1024 with low-order digit first. At stage n, rowsCode proposes the number
of already completed triangular rows and values proposes a(n). Both are
verified from first principles by checkEntry and checked.
-/
def values : ℕ := 0x1d16f1d96adce755a56fdc36b1cb751c8711d86a5c2715a6701db5cdb468d72681a86619f6c5a16d98b6e5a4621b86cdaf6e9a761daa6b9846edb06b5b76c99165d8a6498d6159563951631996519c6259066d965d99d6198f60d7964d9e5bd7866969521705a16d5d53e5b17e5b95e539805c56a5fd0f5f1815d16b5dd7b509825f57a55d5d5415854d4756d5458d5257d5a5954f559645716159941555455815959d624e1094fd374f1444813b5253d4753552d404e54a48531531434e946491365352a4c1234ad264792e49d10495324b506489294352f4d11947d28429334b0fd4610739cfa431163d1113e51a45513420f6449174711442cf34391b40ce03f1043fcf7331003c8fe378e43c0fb408f13050538cf8404f53b4dd398ee3a4e136cea328e837cc7358e53b0d5370ef228e23acd8334c2364af324cf2e0d42d8cb340d2298d734cce368d1320c42e4ae314aa2d4bb2d0c02a4b72f0be248c32fcba318bd2c48b29cb2290a2258a32b4a524c9d2aca82c0ac26cb32089e2546b2609a2809921497270a1244941e88627c8d1dc83238681ec8f1788920475240872108c2207d1e0581f8721d07f1cc791b0762005c1447c1b85b1a46f198641c06511067174711b46a180591286111c3d188421684c15c6317c53124521504f13455138481404b1582f1143c0d03f10439100460f8430d83a0d4370c82a0e0290ec330b0300ac2d054250b8240c42207823084280981409c1b07c1a0702005c1d03418024110641603c120381004c0b0140c028070180800c0400801
def rowsCode : ℕ := 0x1d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741d0741c0701c0701c0701c0701c0701c0701c0701c0701c0701c0701c0701c0701c0701c0701c06c1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b06c1b0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a0681a068190641906419064190641906419064190641906419064190641906419064190641806018060180601806018060180601806018060180601806018060180601805c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705c1705816058160581605816058160581605816058160581605816058160581505415054150541505415054150541505415054150541505415054140501405014050140501405014050140501405014050140501404c1304c1304c1304c1304c1304c1304c1304c1304c1304c1304812048120481204812048120481204812048120481204811044110441104411044110441104411044110441104410040100401004010040100401004010040100401003c0f03c0f03c0f03c0f03c0f03c0f03c0f03c0f0380e0380e0380e0380e0380e0380e0380e0380d0340d0340d0340d0340d0340d0340d0340c0300c0300c0300c0300c0300c0300c02c0b02c0b02c0b02c0b02c0b02c0b0280a0280a0280a0280a0280a0280902409024090240902409024080200802008020080200801c0701c0701c0701c0701806018060180601805014050140501404010040100400c0300c03008020080100400

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma verifyValues : (List.range 457).all (checkEntry values rowsCode 39) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma verifyColumns :
    (List.range 39).all (fun d => decide (d = 0 ∨ 39 ≤ column (digit values) 457 d)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
lemma witness : column (digit values) 457 5 = 39 := by decide +kernel

/-- Exact first missing label for this prefix, indexed from zero. -/
theorem completePrefix :
    (∀ m : ℕ, 0 < m → m ≤ 104235 → ∃ i ≤ 104653, a i = m) ∧
    ∀ i ≤ 104653, a i ≠ 104236 :=
  fromTables (s := 456) (K := 39) (b := 39) (p := values) (q := rowsCode) (x := 5)
    (by decide) (by decide) (by decide) verifyValues verifyColumns (by decide) witness

end A271863Window

theorem OMA.solution : OMA.R_oeis_a271863_R1_H3_R1.H1 := by
  intro m hm h
  obtain ⟨i, _, hi⟩ := A271863Window.completePrefix.1 m hm (by omega)
  exact ⟨i, hi⟩
