import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1_H1_R1

-- Step swm-committee-probability-three-valued-approval-complexity.R1.H1.R1.H2: hypothesis H2 of reduction swm-committee-probability-three-valued-approval-complexity.R1.H1.R1
-- Credit: @nlhoahiep

/-!
# The dominance swap never lowers the SWM probability

Let `c ∈ W`, `d ∉ W`, and suppose the score interval of `d` dominates that of `c`:
`a_c ≤ a_d` and `a_c + b_c ≤ a_d + b_d`. Then `W' = W - c + d` is SWM at least as often as `W`.

* Realizations are counted by score vectors `s` (`count_eq`): exactly `∏_e N_e(s_e)` consistent
  realizations have scores `s`, where `N_e(j) = C(b_e, j - a_e)` (`col_eq`, `prod_count`).
* Swapping the coordinates `c` and `d` of `s` maps the score vectors where `W` is SWM into those
  where `W'` is SWM. On such a vector `s_d ≤ s_c`, and the likelihood-ratio inequality
  `N_c(x) N_d(y) ≤ N_c(y) N_d(x)` for `y ≤ x` (`N_lr`, by induction with
  `Nat.choose_succ_right_eq`) compares the two terms.
-/

open OMA.S_swm_committee_probability_three_valued_approval_complexity
open scoped Classical
open Finset

namespace OMA.SwmSwap

/-- column `c` of a realization agrees with the matrix -/
def ColOK (x : Input) (c : Fin x.m) (v : Fin x.n → Bool) : Prop :=
  ∀ i, (x.p i c = 0 → v i = false) ∧ (x.p i c = 2 → v i = true)

/-- number of `true` entries -/
def sc {n : ℕ} (v : Fin n → Bool) : ℕ := (univ.filter fun i => v i = true).card

/-- the certain voters of `c` -/
def Tset (x : Input) (c : Fin x.m) : Finset (Fin x.n) := univ.filter fun i => x.p i c = 2

/-- the unknown voters of `c` -/
def Uset (x : Input) (c : Fin x.m) : Finset (Fin x.n) := univ.filter fun i => x.p i c = 1

lemma sc_le {n : ℕ} (v : Fin n → Bool) : sc v ≤ n := by
  unfold sc
  exact (card_le_univ _).trans (by simp)

/-- consistent columns ↔ subsets of the unknown voters -/
lemma col_count (x : Input) (c : Fin x.m) (P : ℕ → Prop) :
    (univ.filter fun v : Fin x.n → Bool => ColOK x c v ∧ P (sc v)).card =
      ((Uset x c).powerset.filter fun s => P ((Tset x c).card + s.card)).card := by
  refine card_nbij' (fun v => (Uset x c).filter fun i => v i = true)
    (fun s i => decide (i ∈ Tset x c ∨ i ∈ s)) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    obtain ⟨hok, hP⟩ := hv
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq]
    refine ⟨filter_subset _ _, ?_⟩
    convert hP using 2
    unfold sc
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Tset, Uset, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (hok i).2 h
        · exact h
      · intro h
        have h0 := (hok i).1
        match hpi : x.p i c with
        | 0 => rw [hpi] at h0; rw [h0 rfl] at h; exact absurd h (by simp)
        | 1 => exact Or.inr ⟨rfl, h⟩
        | 2 => exact Or.inl rfl
    · rw [disjoint_left]
      intro i hi hi'
      simp only [Tset, Uset, mem_filter, mem_univ, true_and] at hi hi'
      rw [hi] at hi'
      exact absurd hi'.1 (by decide)
  · intro s hs
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hs
    obtain ⟨hsU, hP⟩ := hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun i => ⟨fun h0 => ?_, fun h2 => ?_⟩, ?_⟩
    · simp only [decide_eq_false_iff_not, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp [Tset, h0] at h
      · have := hsU h
        simp [Uset, h0] at this
    · simp [Tset, h2]
    · convert hP using 2
      unfold sc
      rw [← card_union_of_disjoint]
      · congr 1
        ext i
        simp
      · rw [disjoint_left]
        intro i hi hi'
        have := hsU hi'
        simp only [Tset, Uset, mem_filter, mem_univ, true_and] at hi this
        rw [hi] at this
        exact absurd this (by decide)
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    funext i
    have h0 := (hv.1 i).1
    have h2 := (hv.1 i).2
    simp only [Tset, Uset, mem_filter, mem_univ, true_and]
    match hpi : x.p i c with
    | 0 => rw [hpi] at h0; simp [h0 rfl]
    | 1 => simp
    | 2 => rw [hpi] at h2; simp [h2 rfl]
  · intro s hs
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hs
    ext i
    simp only [mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hU, h | h⟩
      · simp only [Tset, Uset, mem_filter, mem_univ, true_and] at h hU
        rw [h] at hU
        exact absurd hU (by decide)
      · exact h
    · intro h
      exact ⟨hs.1 h, Or.inr h⟩

lemma col_eq (x : Input) (c : Fin x.m) (j : ℕ) :
    (univ.filter fun v : Fin x.n → Bool => ColOK x c v ∧ sc v = j).card =
      if (Tset x c).card ≤ j then (Uset x c).card.choose (j - (Tset x c).card) else 0 := by
  have hc : (univ.filter fun v : Fin x.n → Bool => ColOK x c v ∧ sc v = j).card =
      ((Uset x c).powerset.filter fun s => (Tset x c).card + s.card = j).card := by
    convert col_count x c (fun y => y = j)
  rw [hc]
  split_ifs with h
  · rw [← card_powersetCard, powersetCard_eq_filter]
    congr 1
    ext s
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro s _
    omega

/-- realizations, column by column -/
lemma prod_count (x : Input) (Q : Fin x.m → (Fin x.n → Bool) → Prop) :
    (univ.filter fun A : Fin x.n → Fin x.m → Bool =>
        Consistent x A ∧ ∀ c, Q c (fun i => A i c)).card =
      ∏ c, (univ.filter fun v : Fin x.n → Bool => ColOK x c v ∧ Q c v).card := by
  rw [← Fintype.card_piFinset]
  refine card_nbij' (fun A c i => A i c) (fun B i c => B c i) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hA
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, mem_filter, mem_univ,
      true_and, forall_const]
    intro c
    exact ⟨fun i => hA.1 i c, hA.2 c⟩
  · intro B hB
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, mem_coe, mem_filter, mem_univ,
      true_and, forall_const] at hB
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun i c => (hB c).1 i, fun c => (hB c).2⟩
  · intro A _; rfl
  · intro B _; rfl


/-! ### The binomial likelihood-ratio inequality -/

lemma choose_lr (b b' i i' k : ℕ) (hi : i' ≤ i) (hb : b - i ≤ b' - i') :
    b.choose (i + k) * b'.choose i' ≤ b.choose i * b'.choose (i' + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) = i + k + 1 by omega, show i' + (k + 1) = i' + k + 1 by omega]
    have e1 := Nat.choose_succ_right_eq b (i + k)
    have e2 := Nat.choose_succ_right_eq b' (i' + k)
    have f1 : b - (i + k) ≤ b' - (i' + k) := by omega
    have f2 : i' + k + 1 ≤ i + k + 1 := by omega
    have hpos : 0 < (i + k + 1) * (i' + k + 1) := by positivity
    have key : b.choose (i + k + 1) * b'.choose i' * ((i + k + 1) * (i' + k + 1)) ≤
        b.choose i * b'.choose (i' + k + 1) * ((i + k + 1) * (i' + k + 1)) := by
      calc b.choose (i + k + 1) * b'.choose i' * ((i + k + 1) * (i' + k + 1))
          = (b.choose (i + k + 1) * (i + k + 1)) * b'.choose i' * (i' + k + 1) := by ring
        _ = (b.choose (i + k) * (b - (i + k))) * b'.choose i' * (i' + k + 1) := by rw [e1]
        _ = (b.choose (i + k) * b'.choose i') * ((b - (i + k)) * (i' + k + 1)) := by ring
        _ ≤ (b.choose i * b'.choose (i' + k)) * ((b' - (i' + k)) * (i + k + 1)) :=
            Nat.mul_le_mul ih (Nat.mul_le_mul f1 f2)
        _ = b.choose i * (b'.choose (i' + k) * (b' - (i' + k))) * (i + k + 1) := by ring
        _ = b.choose i * (b'.choose (i' + k + 1) * (i' + k + 1)) * (i + k + 1) := by rw [e2]
        _ = b.choose i * b'.choose (i' + k + 1) * ((i + k + 1) * (i' + k + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right key hpos

lemma N_lr (a b a' b' x y : ℕ) (hy : y ≤ x) (ha : a ≤ a') (hab : a + b ≤ a' + b') :
    (if a ≤ x then b.choose (x - a) else 0) * (if a' ≤ y then b'.choose (y - a') else 0) ≤
      (if a ≤ y then b.choose (y - a) else 0) * (if a' ≤ x then b'.choose (x - a') else 0) := by
  by_cases h : a' ≤ y
  · have h1 : a ≤ x := by omega
    have h2 : a ≤ y := by omega
    have h3 : a' ≤ x := by omega
    simp only [h, h1, h2, h3, if_true]
    have := choose_lr b b' (y - a) (y - a') (x - y) (by omega) (by omega)
    rwa [show y - a + (x - y) = x - a by omega, show y - a' + (x - y) = x - a' by omega] at this
  · simp [h]

/-! ### Counting realizations by their score vectors -/

/-- the score vector of a realization -/
def scores (x : Input) (A : Fin x.n → Fin x.m → Bool) : Fin x.m → ℕ := fun e => sc fun i => A i e

/-- `W` is SWM for the score vector `s` -/
def Sw {m : ℕ} (V : Finset (Fin m)) (s : Fin m → ℕ) : Prop := ∀ e ∈ V, ∀ e' ∉ V, s e' ≤ s e

/-- the possible score vectors -/
def Pv (x : Input) : Finset (Fin x.m → ℕ) := Fintype.piFinset fun _ => range (x.n + 1)

lemma count_eq (x : Input) (V : Finset (Fin x.m)) :
    (univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A ∧ Sw V (scores x A)).card =
      ∑ s ∈ Pv x, if Sw V s then
        ∏ e, (univ.filter fun v : Fin x.n → Bool => ColOK x e v ∧ sc v = s e).card else 0 := by
  rw [card_eq_sum_card_fiberwise (f := scores x) (t := Pv x)]
  · refine sum_congr rfl fun s _ => ?_
    rw [filter_filter]
    split_ifs with hs
    · convert prod_count x (fun e v => sc v = s e) using 2
      · ext A
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨h1, fun e => by rw [← h3]; rfl⟩
        · rintro ⟨h1, h2⟩
          have h3 : scores x A = s := funext h2
          exact ⟨⟨h1, h3 ▸ hs⟩, h3⟩
      · convert rfl
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro A - ⟨⟨_, h⟩, h3⟩
      exact hs (h3 ▸ h)
  · intro A _
    simp only [Pv, mem_coe, Fintype.mem_piFinset, mem_range]
    intro e
    exact Nat.lt_succ_of_le (sc_le _)

lemma card_swm (x : Input) (V : Finset (Fin x.m)) :
    (univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A ∧ IsSWM A V).card =
      ∑ s ∈ Pv x, if Sw V s then
        ∏ e, (univ.filter fun v : Fin x.n → Bool => ColOK x e v ∧ sc v = s e).card else 0 :=
  count_eq x V

/-! ### The swap -/

theorem swap_le (x : Input) (W : Finset (Fin x.m)) (c d : Fin x.m) (hc : c ∈ W) (hd : d ∉ W)
    (h1 : (Tset x c).card ≤ (Tset x d).card)
    (h2 : (Tset x c).card + (Uset x c).card ≤ (Tset x d).card + (Uset x d).card) :
    (univ.filter fun A : Fin x.n → Fin x.m → Bool => Consistent x A ∧ IsSWM A W).card ≤
      (univ.filter fun A : Fin x.n → Fin x.m → Bool =>
        Consistent x A ∧ IsSWM A (insert d (W.erase c))).card := by
  have hcd : c ≠ d := fun h => hd (h ▸ hc)
  let τ := Equiv.swap c d
  have hmem : ∀ e, e ∈ insert d (W.erase c) ↔ τ e ∈ W := by
    intro e
    by_cases hec : e = c
    · subst hec
      simp [τ, Equiv.swap_apply_left, hd, hcd]
    · by_cases hed : e = d
      · subst hed
        simp [τ, Equiv.swap_apply_right, hc]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hec hed, hec, hed]
  let F : Fin x.m → ℕ → ℕ := fun e j =>
    (univ.filter fun v : Fin x.n → Bool => ColOK x e v ∧ sc v = j).card
  rw [card_swm, card_swm]
  have hre : ∑ s ∈ Pv x, (if Sw (insert d (W.erase c)) s then ∏ e, F e (s e) else 0) =
      ∑ s ∈ Pv x, (if Sw (insert d (W.erase c)) (s ∘ τ) then ∏ e, F e ((s ∘ τ) e) else 0) := by
    symm
    refine sum_nbij' (fun s => s ∘ τ) (fun s => s ∘ τ) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Pv, Fintype.mem_piFinset] at hs ⊢
      exact fun e => hs _
    · intro s hs
      simp only [Pv, Fintype.mem_piFinset] at hs ⊢
      exact fun e => hs _
    · intro s _
      funext e
      simp [τ, Equiv.swap_apply_self]
    · intro s _
      funext e
      simp [τ, Equiv.swap_apply_self]
    · intro s _
      rfl
  change (∑ s ∈ Pv x, if Sw W s then ∏ e, F e (s e) else 0) ≤
    ∑ s ∈ Pv x, (if Sw (insert d (W.erase c)) s then ∏ e, F e (s e) else 0)
  rw [hre]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : Sw W s
  · have hs' : Sw (insert d (W.erase c)) (s ∘ τ) := by
      intro e he e' he'
      exact hs (τ e) ((hmem e).1 he) (τ e') fun h => he' ((hmem e').2 h)
    rw [if_pos hs, if_pos hs']
    have hdc : s d ≤ s c := hs c hc d hd
    have hlr : F c (s c) * F d (s d) ≤ F c (s d) * F d (s c) := by
      simp only [F, col_eq]
      exact N_lr _ _ _ _ _ _ hdc h1 h2
    have hd' : d ∈ univ.erase c := mem_erase.2 ⟨hcd.symm, mem_univ d⟩
    rw [← mul_prod_erase univ _ (mem_univ c), ← mul_prod_erase (univ.erase c) _ hd',
      ← mul_prod_erase univ _ (mem_univ c), ← mul_prod_erase (univ.erase c) _ hd']
    have hrest : ∏ e ∈ (univ.erase c).erase d, F e ((s ∘ τ) e) =
        ∏ e ∈ (univ.erase c).erase d, F e (s e) := by
      refine prod_congr rfl fun e he => ?_
      simp only [mem_erase] at he
      simp [τ, Equiv.swap_apply_of_ne_of_ne he.2.1 he.1]
    rw [hrest]
    simp only [Function.comp, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    calc F c (s c) * (F d (s d) * ∏ e ∈ (univ.erase c).erase d, F e (s e))
        = (F c (s c) * F d (s d)) * ∏ e ∈ (univ.erase c).erase d, F e (s e) := by ring
      _ ≤ (F c (s d) * F d (s c)) * ∏ e ∈ (univ.erase c).erase d, F e (s e) :=
          Nat.mul_le_mul_right _ hlr
      _ = F c (s d) * (F d (s c) * ∏ e ∈ (univ.erase c).erase d, F e (s e)) := by ring
  · rw [if_neg hs]
    exact Nat.zero_le _

end OMA.SwmSwap

theorem OMA.solution :
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H1_R1.H2 := by
  intro x W c d hc hd a b h1 h2
  unfold OMA.S_swm_committee_probability_three_valued_approval_complexity.probSWM
  have hle := OMA.SwmSwap.swap_le x W c d hc hd h1 h2
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
