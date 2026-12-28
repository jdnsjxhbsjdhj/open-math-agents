import OMAStatements.S_mo_402670_c2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace OMA.BinaryTransfer
open OMA.S_mo_402670_c2

/- The definitions room, countFrom and total are reproduced from statements/mo-402670.lean.
The hook lemmas and finite-family proof through binary_iff are adapted from
lefttosolve2/open-math-agents, proofs/mo-402670.lean (PR #215173, Apache-2.0).
The matrix argument after binary_iff uses the resulting disjoint decomposition.
-/
def room (s p : ℕ) (P : Multiset ℕ) : ℕ :=
  ((List.range p).map (fun j =>
    let b := hookBase P p (j + 1)
    if b ≤ s + 1 then s - b else s)).foldr min s

/-- Numerische Rekursion über die nächsten `k` Zweierpotenzen, beginnend bei `2^i`. -/
def countFrom (s : ℕ) : ℕ → ℕ → Multiset ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, i, P => ((List.range (room s (2 ^ i) P + 1)).map (fun m =>
      countFrom s k (i + 1) (Multiset.replicate m (2 ^ i) + P))).sum

def total (s : ℕ) : ℕ := countFrom s (Nat.log 2 (2 * s - 1) + 1) 0 0

theorem hookBase_add (Q P : Multiset ℕ) (p c : ℕ) (hQ : ∀ q ∈ Q, p ≤ q) :
    hookBase (Q + P) p c = hookBase P p c := by
  unfold hookBase
  rw [Multiset.filter_add, Multiset.card_add]
  have : Multiset.filter (fun q => c ≤ q ∧ q < p) Q = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha h; have := hQ a ha; omega
  rw [this]; simp

theorem count_add_large (Q P : Multiset ℕ) (p : ℕ) (hQ : ∀ q ∈ Q, p < q) :
    (Q + P).count p = P.count p := by
  rw [Multiset.count_add, Multiset.count_eq_zero.mpr]
  · simp
  · intro h; have := hQ p h; omega

/-- core condition restricted to larger rows -/
theorem isCore_of_add (s : ℕ) (Q P : Multiset ℕ) (hQP : ∀ q ∈ Q, ∀ x ∈ P, x < q)
    (h : IsCore s (Q + P)) : IsCore s P := by
  intro x hx c hc1 hc2 r hr
  have hQ : ∀ q ∈ Q, x < q := fun q hq => hQP q hq x hx
  have := h x (Multiset.mem_add.mpr (Or.inr hx)) c hc1 hc2 r
    (by rw [count_add_large Q P x hQ]; exact hr)
  rwa [hookBase_add Q P x c (fun q hq => (hQ q hq).le)] at this

theorem le_foldr_min (m s : ℕ) (L : List ℕ) :
    m ≤ L.foldr min s ↔ m ≤ s ∧ ∀ x ∈ L, m ≤ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem col_iff (s b m : ℕ) (hm : m ≤ s) :
    (∀ r, r < m → b + r ≠ s ∧ b + r ≠ s + 1) ↔ m ≤ (if b ≤ s + 1 then s - b else s) := by
  split_ifs with hb
  · constructor
    · intro h
      by_contra hc
      by_cases hbs : b ≤ s
      · have := h (s - b) (by omega); omega
      · have := h 0 (by omega); omega
    · intro h r hr; omega
  · constructor
    · intro _; exact hm
    · intro _ r _; omega

theorem room_iff (s p m : ℕ) (P : Multiset ℕ) (hp : 1 ≤ p) :
    (∀ c, 1 ≤ c → c ≤ p → ∀ r, r < m → hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1)
      ↔ m ≤ room s p P := by
  unfold room
  rw [le_foldr_min]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · intro h
    have hms : m ≤ s := by
      by_contra hc
      have hb : hookBase P p p = 1 := by
        unfold hookBase
        rw [Multiset.card_eq_zero.mpr]
        · omega
        · rw [Multiset.filter_eq_nil]; intro a _ ha; omega
      have := h p hp le_rfl (s - 1) (by omega)
      rw [hb] at this; omega
    refine ⟨hms, ?_⟩
    intro x j hj hx
    subst hx
    exact (col_iff s _ m hms).mp (h (j + 1) (by omega) (by omega))
  · rintro ⟨hms, h⟩ c hc1 hc2
    have := h _ (c - 1) (by omega) rfl
    rw [show c - 1 + 1 = c by omega] at this
    exact (col_iff s _ m hms).mpr this

theorem core_rep_iff (s p m : ℕ) (P : Multiset ℕ) (hp : 1 ≤ p) (hP : ∀ x ∈ P, x < p)
    (hc : IsCore s P) : IsCore s (Multiset.replicate m p + P) ↔ m ≤ room s p P := by
  rw [← room_iff s p m P hp]
  have hpP : P.count p = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hP p h; omega)
  have hhb : ∀ c, hookBase (Multiset.replicate m p + P) p c = hookBase P p c := by
    intro c; apply hookBase_add
    intro q hq; rw [(Multiset.eq_of_mem_replicate hq)]
  have hcnt : (Multiset.replicate m p + P).count p = m := by
    rw [Multiset.count_add, Multiset.count_replicate_self, hpP]; rfl
  constructor
  · intro h c hc1 hc2 r hr
    have hm : m ≠ 0 := by omega
    have := h p (Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hm, rfl⟩)))
      c hc1 hc2 r (by rw [hcnt]; exact hr)
    rwa [hhb] at this
  · intro h x hx c hc1 hc2 r hr
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain rfl := Multiset.eq_of_mem_replicate hx
      rw [hcnt] at hr
      rw [hhb]; exact h c hc1 hc2 r hr
    · have hxp := hP x hx
      have hQ : ∀ q ∈ Multiset.replicate m p, x < q := by
        intro q hq; rw [Multiset.eq_of_mem_replicate hq]; exact hxp
      rw [count_add_large _ _ _ hQ] at hr
      rw [hookBase_add _ _ _ _ (fun q hq => (hQ q hq).le)]
      exact hc x hx c hc1 hc2 r hr


def S (s k i : ℕ) (P : Multiset ℕ) : Set (Multiset ℕ) :=
  {Q | (∀ q ∈ Q, ∃ j, i ≤ j ∧ j < i + k ∧ q = 2 ^ j) ∧ IsCore s (Q + P)}

def T (s : ℕ) : ℕ → ℕ → Multiset ℕ → Finset (Multiset ℕ)
  | 0, _, _ => {0}
  | k + 1, i, P => (Finset.range (room s (2 ^ i) P + 1)).biUnion (fun m =>
      (T s k (i + 1) (Multiset.replicate m (2 ^ i) + P)).image
        (fun Q => Multiset.replicate m (2 ^ i) + Q))

theorem list_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

theorem count_S (s k i : ℕ) (P Q : Multiset ℕ) (hQ : Q ∈ S s k (i + 1) P) :
    Q.count (2 ^ i) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  obtain ⟨j, hj1, -, hj⟩ := hQ.1 _ h
  have := Nat.pow_right_injective (le_refl 2) hj
  omega

theorem key (s : ℕ) : ∀ k i P, IsCore s P → (∀ x ∈ P, x < 2 ^ i) →
    (∀ Q, Q ∈ T s k i P ↔ Q ∈ S s k i P) ∧ (T s k i P).card = countFrom s k i P := by
  intro k
  induction k with
  | zero =>
    intro i P hc _
    refine ⟨?_, rfl⟩
    intro Q
    simp only [T, Finset.mem_singleton, S, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨by simp, by simpa using hc⟩
    · rintro ⟨h1, -⟩
      apply Multiset.eq_zero_of_forall_notMem
      intro q hq
      obtain ⟨j, hj1, hj2, -⟩ := h1 q hq
      omega
  | succ k ih =>
    intro i P hc hP
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hP' : ∀ m, ∀ x ∈ Multiset.replicate m (2 ^ i) + P, x < 2 ^ (i + 1) := by
      intro m x hx
      rw [pow_succ]
      rcases Multiset.mem_add.mp hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]; omega
      · have := hP x hx; omega
    have hcm : ∀ m, m ≤ room s (2 ^ i) P → IsCore s (Multiset.replicate m (2 ^ i) + P) :=
      fun m hm => (core_rep_iff s _ m P hp hP hc).mpr hm
    have IH : ∀ m, m ≤ room s (2 ^ i) P →
        (∀ Q, Q ∈ T s k (i + 1) (Multiset.replicate m (2 ^ i) + P) ↔
          Q ∈ S s k (i + 1) (Multiset.replicate m (2 ^ i) + P)) ∧
        (T s k (i + 1) (Multiset.replicate m (2 ^ i) + P)).card =
          countFrom s k (i + 1) (Multiset.replicate m (2 ^ i) + P) :=
      fun m hm => ih (i + 1) _ (hcm m hm) (hP' m)
    constructor
    · intro Q
      simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨m, hm, Q', hQ', rfl⟩
        have hQ'S := ((IH m (by omega)).1 Q').mp hQ'
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases Multiset.mem_add.mp hq with hq | hq
          · exact ⟨i, le_rfl, by omega, Multiset.eq_of_mem_replicate hq⟩
          · obtain ⟨j, hj1, hj2, hj⟩ := hQ'S.1 q hq
            exact ⟨j, by omega, by omega, hj⟩
        · have e : Multiset.replicate m (2 ^ i) + Q' + P =
              Q' + (Multiset.replicate m (2 ^ i) + P) := by abel
          rw [e]; exact hQ'S.2
      · rintro ⟨h1, h2⟩
        set m := Q.count (2 ^ i)
        set Q' := Q.filter (fun q => ¬ q = 2 ^ i)
        have hQ : Multiset.replicate m (2 ^ i) + Q' = Q := by
          rw [← Multiset.filter_eq' Q (2 ^ i)]
          exact Multiset.filter_add_not _ Q
        have hQ'parts : ∀ q ∈ Q', ∃ j, i + 1 ≤ j ∧ j < i + 1 + k ∧ q = 2 ^ j := by
          intro q hq
          rw [Multiset.mem_filter] at hq
          obtain ⟨j, hj1, hj2, hj⟩ := h1 q hq.1
          refine ⟨j, ?_, by omega, hj⟩
          by_contra hc
          exact hq.2 (by rw [hj, show j = i by omega])
        have hcore : IsCore s (Q' + (Multiset.replicate m (2 ^ i) + P)) := by
          rw [← add_assoc, add_comm Q', hQ]; exact h2
        have hcP : IsCore s (Multiset.replicate m (2 ^ i) + P) := by
          apply isCore_of_add s Q' _ _ hcore
          intro q hq x hx
          obtain ⟨j, hj1, -, rfl⟩ := hQ'parts q hq
          have := hP' m x hx
          have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          omega
        have hm : m ≤ room s (2 ^ i) P := (core_rep_iff s _ m P hp hP hc).mp hcP
        refine ⟨m, by omega, Q', ((IH m hm).1 Q').mpr ⟨hQ'parts, hcore⟩, hQ⟩
    · simp only [T, countFrom]
      rw [Finset.card_biUnion, list_sum_range]
      · apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.card_image_of_injective _ (add_right_injective _)]
        exact (IH m (by omega)).2
      · intro m1 hm1 m2 hm2 hne
        simp only [Finset.coe_range, Set.mem_Iio] at hm1 hm2
        rw [Function.onFun, Finset.disjoint_left]
        intro Q hQ1 hQ2
        rw [Finset.mem_image] at hQ1 hQ2
        obtain ⟨Q1, hQ1, rfl⟩ := hQ1
        obtain ⟨Q2, hQ2, he⟩ := hQ2
        have c1 := count_S s k i _ _ (((IH m1 (by omega)).1 Q1).mp hQ1)
        have c2 := count_S s k i _ _ (((IH m2 (by omega)).1 Q2).mp hQ2)
        have := congrArg (Multiset.count (2 ^ i)) he
        rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_replicate_self, c1, c2] at this
        exact hne this.symm

theorem part_lt (s : ℕ) (hs : 1 ≤ s) (Q : Multiset ℕ) (h : IsBinaryCore s Q) (j : ℕ)
    (hp : 2 ^ j ∈ Q) : 2 ^ j < 2 * s := by
  by_contra hc
  have := (h.2 (2 ^ j) hp (2 ^ j - s + 1) (by omega) (by omega) 0
    (Multiset.count_pos.mpr hp)).1
  apply this
  unfold hookBase
  rw [Multiset.card_eq_zero.mpr]
  · omega
  · rw [Multiset.filter_eq_nil]
    rintro q hq ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := h.1 q hq
    have ha : a < j := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) ha
    rw [pow_succ] at this
    omega

theorem binary_iff (s : ℕ) (hs : 1 ≤ s) (Q : Multiset ℕ) :
    IsBinaryCore s Q ↔ Q ∈ S s (Nat.log 2 (2 * s - 1) + 1) 0 0 := by
  simp only [S, Set.mem_ofPred_eq, add_zero, zero_add, zero_le, true_and]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro q hq
    obtain ⟨j, rfl⟩ := h.1 q hq
    have := part_lt s hs Q h j hq
    exact ⟨j, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (by omega)), rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro q hq
    obtain ⟨j, -, hj⟩ := h1 q hq
    exact ⟨j, hj⟩

/-- The two forbidden hook lengths, tested on a single hypothetical new row. -/
def safeRow (s p : ℕ) (P : Multiset ℕ) (r : ℕ) : Prop :=
  ∀ c, 1 ≤ c → c ≤ p → hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1

noncomputable def encode (s p : ℕ) (P : Multiset ℕ) : Mask s := by
  classical
  exact fun r => decide (safeRow s p P r.val)

theorem rightmost (P : Multiset ℕ) (p : ℕ) : hookBase P p p = 1 := by
  unfold hookBase
  rw [Multiset.card_eq_zero.mpr]
  · omega
  · rw [Multiset.filter_eq_nil]
    intro a _ ha
    omega

theorem bit_iff (s p : ℕ) (P : Multiset ℕ) (r : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    testBit s (encode s p P) r = true ↔ safeRow s p P r := by
  classical
  unfold testBit
  split
  · simp [encode]
  · rw [decide_eq_true_eq]
    constructor
    · intro h c _ _
      unfold hookBase
      omega
    · intro h
      have e := h p hp le_rfl
      rw [rightmost] at e
      omega

theorem choices_eq (s p : ℕ) (P : Multiset ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    choices s (encode s p P) = Finset.range (room s p P + 1) := by
  ext m
  simp only [choices, Finset.mem_filter, Finset.mem_range, bit_iff s p P _ hs hp]
  rw [Nat.lt_succ_iff, ← room_iff s p m P hp]
  constructor
  · exact fun h c h1 h2 r hr => h.2 r hr c h1 h2
  · intro h
    refine ⟨?_, fun r hr c h1 h2 => h c h1 h2 r hr⟩
    by_contra he
    have e := h p hp le_rfl (s - 1) (by omega)
    rw [rightmost] at e
    omega

theorem oldColumn (P : Multiset ℕ) (p m c : ℕ)
    (hP : ∀ x ∈ P, x < p) (hp : 1 ≤ p) (hc : c ≤ p) :
    hookBase (Multiset.replicate m p + P) (p * 2) c = hookBase P p c + p + m := by
  unfold hookBase
  rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_eq_self.mpr,
    Multiset.card_replicate]
  · have e : P.filter (fun q => c ≤ q ∧ q < p * 2) =
        P.filter (fun q => c ≤ q ∧ q < p) := by
      apply Multiset.filter_congr
      intro q hq
      have := hP q hq
      omega
    rw [e]
    omega
  · intro q hq
    rw [Multiset.eq_of_mem_replicate hq]
    omega

theorem newColumn (P : Multiset ℕ) (p m c : ℕ)
    (hP : ∀ x ∈ P, x < p) (hc : p < c) :
    hookBase (Multiset.replicate m p + P) (p * 2) c = p * 2 - c + 1 := by
  unfold hookBase
  rw [Multiset.card_eq_zero.mpr, add_zero]
  rw [Multiset.filter_eq_nil]
  intro x hx h
  rcases Multiset.mem_add.mp hx with hx | hx
  · have := Multiset.eq_of_mem_replicate hx
    omega
  · have := hP x hx
    omega

theorem advance_eq (s p m : ℕ) (P : Multiset ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hP : ∀ x ∈ P, x < p) :
    advance s p m (encode s p P) = encode s (p * 2) (Multiset.replicate m p + P) := by
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [advance, Bool.and_eq_true, decide_eq_true_eq, bit_iff s p P _ hs hp]
  have hr := r.isLt
  have e := bit_iff s (p * 2) (Multiset.replicate m p + P) r.val hs (by omega)
  rw [testBit, dif_pos hr] at e
  rw [e]
  constructor
  · rintro ⟨h, h'⟩ c h1 h2
    by_cases hc : c ≤ p
    · rw [oldColumn P p m c hP hp hc]
      have := h' c h1 hc
      omega
    · rw [newColumn P p m c hP (by omega)]
      omega
  · intro h
    constructor
    · by_contra he
      have e' := h (p * 2 + 1 + r.val - s) (by omega) (by omega)
      rw [newColumn P p m _ hP (by omega)] at e'
      omega
    · intro c h1 h2
      have e' := h c h1 (by omega)
      rw [oldColumn P p m c hP hp h2] at e'
      omega

theorem initial_eq (s : ℕ) : encode s 1 0 = fun _ => true := by
  classical
  funext r
  simp only [encode, decide_eq_true_eq]
  intro c h1 h2
  rw [show c = 1 by omega, rightmost]
  have := r.isLt
  omega


/- A direct bridge to the beta window. Distances d are one-based: d = 1
is the last position before the candidate. The missing positions have distances
hookBase P p c, one for each column c, as shown in the accompanying derivation. -/
def present (P : Multiset ℕ) (p d : ℕ) : Prop :=
  ∀ c, 1 ≤ c → c ≤ p → hookBase P p c ≠ d

noncomputable def window (s p : ℕ) (P : Multiset ℕ) : Fin (s + 1) → Bool := by
  classical
  exact fun j => decide (present P p (j.val + 1))

theorem window_initial (s : ℕ) (j : Fin (s + 1)) :
    window s 1 0 j = decide (0 < j.val) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [window, decide_eq_true_eq]
  constructor
  · intro h
    have := h 1 le_rfl le_rfl
    rw [rightmost] at this
    omega
  · intro h c h1 h2
    rw [show c = 1 by omega, rightmost]
    omega

/-- In a window read backwards, the first p entries become gaps, the next m
entries are occupied, and the remaining entries are copied from the old window. -/
theorem window_step (s p m : ℕ) (P : Multiset ℕ) (hp : 1 ≤ p)
    (hP : ∀ x ∈ P, x < p) (j : Fin (s + 1)) :
    window s (p * 2) (Multiset.replicate m p + P) j =
      if j.val < p then false else if j.val < p + m then true else
        window s p P ⟨j.val - (p + m), by have := j.isLt; omega⟩ := by
  classical
  apply Bool.eq_iff_iff.mpr
  split
  · simp only [window, decide_eq_true_eq, Bool.false_eq_true, iff_false]
    intro h
    have := h (p * 2 - j.val) (by omega) (by omega)
    rw [newColumn P p m _ hP (by omega)] at this
    omega
  · split
    · simp only [window, decide_eq_true_eq, iff_true]
      intro c h1 h2
      by_cases hc : c ≤ p
      · rw [oldColumn P p m _ hP hp hc]
        unfold hookBase
        omega
      · rw [newColumn P p m _ hP (by omega)]
        omega
    · simp only [window, decide_eq_true_eq]
      constructor
      · intro h c h1 h2
        have := h c h1 (by omega)
        rw [oldColumn P p m _ hP hp h2] at this
        omega
      · intro h c h1 h2
        by_cases hc : c ≤ p
        · rw [oldColumn P p m _ hP hp hc]
          have := h c h1 hc
          omega
        · rw [newColumn P p m _ hP (by omega)]
          omega

theorem pair_projection (s p : ℕ) (P : Multiset ℕ) (r : Fin (s - 1)) :
    encode s p P r =
      (window s p P ⟨s - 1 - r.val, by omega⟩ &&
       window s p P ⟨s - r.val, by omega⟩) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [encode, window, Bool.and_eq_true, decide_eq_true_eq]
  have := r.isLt
  constructor
  · intro h
    constructor <;> intro c h1 h2 <;> have := h c h1 h2 <;> omega
  · rintro ⟨h, g⟩ c h1 h2
    have := h c h1 h2
    have := g c h1 h2
    omega

section Weighted
variable {R : Type} [CommSemiring R] (w : ℕ → R)

/-- Matrix application carries out a sparse sum over legal multiplicities. -/
theorem one_step (s p : ℕ) (a : Mask s) (v : Mask s → R) :
    (transfer s p w).mulVec v a =
      ∑ m ∈ choices s a, w p ^ m * v (advance s p m a) := by
  simp only [Matrix.mulVec, dotProduct, transfer, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

noncomputable def value (s k i : ℕ) (a : Mask s) : R :=
  (((List.range' i k).map fun j => transfer s (2 ^ j) w).prod).mulVec (fun _ => 1) a

theorem value_succ (s k i : ℕ) (a : Mask s) :
    value w s (k + 1) i a = ∑ m ∈ choices s a,
      w (2 ^ i) ^ m * value w s k (i + 1) (advance s (2 ^ i) m a) := by
  unfold value
  rw [List.range'_succ, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, one_step]

theorem weighted (s : ℕ) (hs : 1 ≤ s) (k i : ℕ) (P : Multiset ℕ)
    (hc : IsCore s P) (hP : ∀ x ∈ P, x < 2 ^ i) :
    (∑ Q ∈ T s k i P, (Q.map w).prod) = value w s k i (encode s (2 ^ i) P) := by
  induction k generalizing i P with
  | zero => simp [T, value]
  | succ k ih =>
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hP' : ∀ m, ∀ x ∈ Multiset.replicate m (2 ^ i) + P, x < 2 ^ (i + 1) := by
      intro m x hx
      rw [pow_succ]
      rcases Multiset.mem_add.mp hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]; omega
      · have := hP x hx; omega
    have hcm : ∀ m, m ≤ room s (2 ^ i) P → IsCore s (Multiset.replicate m (2 ^ i) + P) :=
      fun m hm => (core_rep_iff s _ m P hp hP hc).mpr hm
    rw [T, value_succ, choices_eq s _ P hs hp, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_range, Nat.lt_succ_iff] at hm
      rw [Finset.sum_image (add_right_injective _).injOn, advance_eq s _ m P hs hp hP,
        ← pow_succ, ← ih (i + 1) _ (hcm m hm) (hP' m), Finset.mul_sum]
      simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate]
    · intro m1 hm1 m2 hm2 hne
      simp only [Finset.coe_range, Set.mem_Iio] at hm1 hm2
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ1 hQ2
      rw [Finset.mem_image] at hQ1 hQ2
      obtain ⟨Q1, hQ1, rfl⟩ := hQ1
      obtain ⟨Q2, hQ2, he⟩ := hQ2
      have c1 := count_S s k i _ _
        (((key s k _ _ (hcm m1 (by omega)) (hP' m1)).1 Q1).mp hQ1)
      have c2 := count_S s k i _ _
        (((key s k _ _ (hcm m2 (by omega)) (hP' m2)).1 Q2).mp hQ2)
      have := congrArg (Multiset.count (2 ^ i)) he
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_replicate_self, c1, c2] at this
      exact hne this.symm

theorem weighted_full (s : ℕ) (hs : 1 ≤ s) :
    (∑ Q ∈ T s (Nat.log 2 (2 * s - 1) + 1) 0 0, (Q.map w).prod) = formula s w := by
  have hc : IsCore s 0 := by intro p hp; simp at hp
  rw [weighted w s hs _ 0 0 hc (by simp), pow_zero, initial_eq]
  rfl

end Weighted

/-- Even at intermediate stages the two counts agree for every legal prefix. -/
theorem dfs_eq (s : ℕ) (hs : 1 ≤ s) (k i : ℕ) (P : Multiset ℕ)
    (hc : IsCore s P) (hP : ∀ x ∈ P, x < 2 ^ i) :
    countFrom s k i P = value (fun _ => (1 : ℕ)) s k i (encode s (2 ^ i) P) := by
  rw [← (key s k i P hc hP).2, ← weighted _ s hs k i P hc hP]
  simp

theorem total_eq (s : ℕ) (hs : 1 ≤ s) :
    total s = formula s (fun _ => (1 : ℕ)) := by
  have hc : IsCore s 0 := by intro p hp; simp at hp
  rw [total, dfs_eq s hs _ 0 0 hc (by simp), pow_zero, initial_eq]
  rfl

end OMA.BinaryTransfer

open OMA.S_mo_402670_c2 OMA.BinaryTransfer in
theorem OMA.solution : type_of% @OMA.S_mo_402670_c2.main := by
  intro s hs
  let k := Nat.log 2 (2 * s - 1) + 1
  have hc : IsCore s 0 := by intro p hp; simp at hp
  have K := key s k 0 0 hc (by simp)
  have he : ∀ P, P ∈ T s k 0 0 ↔ IsBinaryCore s P :=
    fun P => (K.1 P).trans (binary_iff s hs P).symm
  refine ⟨?_, T s k 0 0, he, fun R _ w => weighted_full w s hs⟩
  have hset : {P | IsBinaryCore s P} = ↑(T s k 0 0) := by
    ext P
    exact (he P).symm
  rw [hset, Set.ncard_coe_finset, K.2]
  exact total_eq s hs
