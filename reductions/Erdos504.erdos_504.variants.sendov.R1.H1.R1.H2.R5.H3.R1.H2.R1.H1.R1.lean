import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1
import Mathlib

/-!
# Grade three, n = 9: one slot decides

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H1.  A counterexample has 134 points.  The
parent gives a slot t with 22 or 23 changes.  Rotate the ticks so that t = 0.

* The points without a change at slot 0 lie in 2 C(8, 3) = 112 classes: a sign s and three of the
  eight cells (2a+1, 2a+3).  Each class has at most one point.  At least 134 - 23 = 111 of these
  points exist.  So at most one class is empty.
* The points with a change at slot 0 lie in C(7, 2) = 21 classes for each direction of the change.
  So 22 changes give an opposite pair, and 23 changes give two opposite pairs with different cells.
* H1: with no empty class, slot 0 has no opposite pair.
* H2: with at most one empty class, slot 0 does not have two opposite pairs with different cells.

Both are finite, and much smaller than the parent: the classes give each point up to at most eight
words.  Evidence (constraint solver, not a proof): the analogue of H1 is infeasible for n = 5, 6, 7, 8,
and H1 for the 7 cell pairs that were run at n = 9.  The analogue of H2 is infeasible for n = 5, 6,
and in the samples that were run for n = 7 and for H2 itself.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 17) →
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) →
    (∀ x t, b x (t + 17) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ x y, b x 0 = true → b x 1 = false → b y 0 = false → b y 1 = true →
      (∀ i ≤ 7, b y (2 + 2 * i) = !(b x (2 + 2 * i))) →
    False

def H2 : Prop :=
  ∀ {N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (s₀ : Bool) (i₀ j₀ k₀ : ℕ),
    (∀ x y, x ≠ y → d x y < 2 * 17) →
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) →
    (∀ x t, b x (t + 17) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → (s, i, j, k) ≠ (s₀, i₀, j₀, k₀) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ x y x' y', b x 0 = true → b x 1 = false → b y 0 = false → b y 1 = true →
      (∀ i ≤ 7, b y (2 + 2 * i) = !(b x (2 + 2 * i))) →
      b x' 0 = true → b x' 1 = false → b y' 0 = false → b y' 1 = true →
      (∀ i ≤ 7, b y' (2 + 2 * i) = !(b x' (2 + 2 * i))) →
      (∃ i ≤ 7, b x (2 + 2 * i) ≠ b x' (2 + 2 * i)) →
    False

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1 (window)
open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1 (still_window collide)

/-- Rotation of the ticks by `t`. -/
lemma rot {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : (∀ x y, x ≠ y → d x y < 2 * 17) ∧
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) ∧
    (∀ x t, b x (t + 17) = !(b x t)) ∧
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
    (∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 3)) (t : ℕ) (ht : t < 17) :
    ∃ (d' : Fin N → Fin N → ℕ) (b' : Fin N → ℕ → Bool), (∀ x s, b' x s = b x (t + s)) ∧
    (∀ x y, x ≠ y → d' x y < 2 * 17) ∧
    (∀ x y, x ≠ y → d' y x + 17 = d' x y ∨ d' x y + 17 = d' y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d' x y) (d' y z)
      let v := turn (d' y z) (d' z x)
      let w := turn (d' z x) (d' x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) ∧
    (∀ x t, b' x (t + 17) = !(b' x t)) ∧
    (∀ x t, b' x t ≠ b' x (t + 1) → b' x (t + 1) = b' x (t + 2)) ∧
    (∀ x y, x ≠ y → b' x (d' x y) = true ∧ b' x (d' x y + 1) = true) ∧
    (∀ x, ((Finset.range 17).filter (fun t => b' x t ≠ b' x (t + 1))).card = 3) := by
  refine ⟨fun x y => if t ≤ d x y then d x y - t else d x y + 34 - t, fun x s => b x (t + s),
    fun _ _ => rfl, ?_⟩
  obtain ⟨bd, rev, tri, anti, isl, fit, gr⟩ := h
  have per : ∀ x s, b x (s + 34) = b x s := by
    intro x s
    rw [show s + 34 = s + 17 + 17 by ring, anti, anti, Bool.not_not]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have := bd x y h
    dsimp only
    split_ifs <;> omega
  · intro x y h
    have := bd x y h
    have := bd y x h.symm
    have := rev x y h
    dsimp only
    split_ifs <;> omega
  · intro x y z h1 h2 h3
    have a1 := bd x y h1
    have a2 := bd y z h2
    have a3 := bd z x h3.symm
    have := tri x y z h1 h2 h3
    dsimp only at this ⊢
    generalize d x y = p at *
    generalize d y z = q at *
    generalize d z x = r at *
    have e : ∀ p q, p < 34 → q < 34 →
        (if (if t ≤ p then p - t else p + 34 - t) ≤ (if t ≤ q then q - t else q + 34 - t)
          then (if t ≤ q then q - t else q + 34 - t) - (if t ≤ p then p - t else p + 34 - t)
          else (if t ≤ q then q - t else q + 34 - t) + 2 * 17 - (if t ≤ p then p - t else p + 34 - t))
        = (if p ≤ q then q - p else q + 2 * 17 - p) := by
      intro p q hp hq
      split_ifs <;> omega
    rw [e p q (by omega) (by omega), e q r (by omega) (by omega), e r p (by omega) (by omega)]
    exact this
  · intro x s
    exact anti x (t + s)
  · intro x s hs
    exact isl x (t + s) hs
  · intro x y h
    have := bd x y h
    obtain ⟨f1, f2⟩ := fit x y h
    dsimp only
    split_ifs with c
    · rw [show t + (d x y - t) = d x y by omega, show t + (d x y - t + 1) = d x y + 1 by omega]
      exact ⟨f1, f2⟩
    · rw [show t + (d x y + 34 - t) = d x y + 34 by omega,
        show t + (d x y + 34 - t + 1) = d x y + 1 + 34 by omega, per, per]
      exact ⟨f1, f2⟩
  · intro x
    have pp : Function.Periodic (fun s => b x s ≠ b x (s + 1)) 17 := by
      intro s
      simp only [eq_iff_iff]
      rw [show s + 17 + 1 = s + 1 + 17 by ring, anti, anti]
      simp
    have pq : Function.Periodic (fun s => b x (t + s) ≠ b x (t + (s + 1))) 17 := by
      intro s
      have := pp (t + s)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    rw [← gr x]
    have e1 := Nat.filter_Ico_card_eq_of_periodic t 17 (fun s => b x s ≠ b x (s + 1)) pp
    have e2 := Nat.filter_Ico_card_eq_of_periodic 0 17 (fun s => b x s ≠ b x (s + 1)) pp
    rw [Finset.range_eq_Ico]
    rw [Nat.zero_add] at e2
    rw [e2, ← e1]
    refine Finset.card_bij (fun s _ => t + s) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      exact ⟨by omega, hs.2⟩
    · intro s _ s' _ hh
      omega
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_Ico] at hs
      refine ⟨s - t, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨by omega, ?_⟩
      dsimp only
      rw [show t + (s - t) = s by omega, show t + (s - t + 1) = s + 1 by omega]
      exact hs.2

/-- Two points without a change at slot `t` have different classes. -/
lemma still_inj {n K N : ℕ} (hn : 3 ≤ n) (hK : K = 2 * n - 1)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (anti : ∀ x t, b x (t + K) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (t : ℕ) (ht : t < K) (x y : Fin N) (hx' : b x t = b x (t + 1)) (hy' : b y t = b y (t + 1))
    (hxy : (fun x => (b x t, (Finset.range (n - 1)).filter
      (fun i => b x (t + 1 + 2 * i) ≠ b x (t + 1 + 2 * (i + 1))))) x = (fun x => (b x t,
      (Finset.range (n - 1)).filter
      (fun i => b x (t + 1 + 2 * i) ≠ b x (t + 1 + 2 * (i + 1))))) y) : x = y := by
  have e0 : b x t = b y t := congrArg Prod.fst hxy
  have e1 := congrArg Prod.snd hxy
  simp only at e1
  by_contra hne
  have odds : ∀ i ≤ n - 1, b x (t + 1 + 2 * i) = b y (t + 1 + 2 * i) := by
    intro i
    induction i with
    | zero => intro _; simpa [← hx', ← hy'] using e0
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have h2 := Finset.ext_iff.mp e1 i
      simp only [Finset.mem_filter, Finset.mem_range, show i < n - 1 by omega,
        true_and] at h2
      revert h h2
      cases b x (t + 1 + 2 * i) <;> cases b y (t + 1 + 2 * i) <;>
        cases b x (t + 1 + 2 * (i + 1)) <;> cases b y (t + 1 + 2 * (i + 1)) <;> simp
  have lift : ∀ u, b x u = b y u → ∀ m, b x (u + K * m) = b y (u + K * m) := by
    intro u hu m
    induction m with
    | zero => simpa using hu
    | succ m ih => rw [show u + K * (m + 1) = u + K * m + K by ring, anti, anti, ih]
  obtain ⟨x1, x2⟩ := fit x y hne
  have y12 : b y (d x y) = false ∧ b y (d x y + 1) = false := by
    obtain ⟨y1, y2⟩ := fit y x (Ne.symm hne)
    rcases rev x y hne with e | e
    · rw [← e, show d y x + K + 1 = d y x + 1 + K by ring, anti, anti, y1, y2]; simp
    · rw [← e, anti] at y1
      rw [← e, show d x y + K + 1 = d x y + 1 + K by ring, anti] at y2
      simpa using And.intro y1 y2
  -- one of the two ticks of the edge is a sampled tick
  have hq := Nat.div_add_mod (d x y + K - t) K
  have hj := Nat.mod_lt (d x y + K - t) (show 0 < K by omega)
  generalize (d x y + K - t) / K = m at hq
  generalize (d x y + K - t) % K = j at hq hj
  have pos : d x y + K = t + j + K * m := by omega
  have back : ∀ u, b x (u + K) = b y (u + K) → b x u = b y u := by
    intro u h; rw [anti, anti] at h; simpa using h
  rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · have h := lift t e0 m
      rw [show t + K * m = d x y + K by omega] at h
      have := back _ h
      rw [x1, y12.1] at this
      simp at this
    · have h := lift _ (odds i (by omega)) m
      rw [show t + 1 + 2 * i + K * m = d x y + 1 + K by omega] at h
      have := back _ h
      rw [x2, y12.2] at this
      simp at this
  · have h := lift _ (odds i (by omega)) m
    rw [show t + 1 + 2 * i + K * m = d x y + K by omega] at h
    have := back _ h
    rw [x1, y12.1] at this
    simp at this

/-- The word of a class at the sampled ticks. -/
lemma shape {N : ℕ} (b : Fin N → ℕ → Bool) (x : Fin N) (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (h0 : b x 0 = b x (0 + 1))
    (hf : (Finset.range 8).filter (fun i => b x (0 + 1 + 2 * i) ≠ b x (0 + 1 + 2 * (i + 1)))
      = {i, j, k}) :
    ∀ m ≤ 8, b x (2 * m + 1)
      = (b x 0 ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))) := by
  intro m
  induction m with
  | zero => intro _; simpa using h0.symm
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have h2 := Finset.ext_iff.mp hf m
    simp only [Finset.mem_filter, Finset.mem_range, show m < 8 by omega, true_and,
      Finset.mem_insert, Finset.mem_singleton] at h2
    rw [show 0 + 1 + 2 * m = 2 * m + 1 by ring, show 0 + 1 + 2 * (m + 1) = 2 * (m + 1) + 1 by ring] at h2
    by_cases c : m = i ∨ m = j ∨ m = k
    · have h3 := h2.mpr c
      have h4 : b x (2 * (m + 1) + 1) = !(b x (2 * m + 1)) := by
        revert h3; cases b x (2 * m + 1) <;> cases b x (2 * (m + 1) + 1) <;> simp
      rw [h4, h]
      rcases c with c | c | c
      · subst c
        simp [show ¬ j < m by omega, show ¬ k < m by omega, show ¬ j < m + 1 by omega,
          show ¬ k < m + 1 by omega]
      · subst c
        simp [show i < m by omega, show ¬ k < m by omega, show i < m + 1 by omega,
          show ¬ k < m + 1 by omega]
      · subst c
        simp [show i < m by omega, show j < m by omega, show i < m + 1 by omega,
          show j < m + 1 by omega]
    · have h4 : b x (2 * (m + 1) + 1) = b x (2 * m + 1) := by
        by_contra hh
        exact c (h2.mp (Ne.symm hh))
      push Not at c
      rw [h4, h, show decide (i < m + 1) = decide (i < m) from decide_eq_decide.mpr (by omega),
        show decide (j < m + 1) = decide (j < m) from decide_eq_decide.mpr (by omega),
        show decide (k < m + 1) = decide (k < m) from decide_eq_decide.mpr (by omega)]

lemma slot_split {N : ℕ} (b : Fin N → ℕ → Bool) :
    (Finset.univ.filter (fun x => b x 0 = b x (0 + 1))).card
      + (Finset.univ.filter (fun x => b x 0 ≠ b x (0 + 1))).card = N := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have : ∀ x : Fin N, (if b x 0 = b x (0 + 1) then 1 else 0)
      + (if b x 0 ≠ b x (0 + 1) then 1 else 0) = 1 := by
    intro x; by_cases h : b x 0 = b x (0 + 1) <;> simp [h]
  rw [Finset.sum_congr rfl (fun x _ => this x)]
  simp

/-- With `134` points and at most `c` changes at slot 0, at most `c - 22` classes are empty. -/
lemma classes {d : Fin 134 → Fin 134 → ℕ} {b : Fin 134 → ℕ → Bool} (h : (∀ x y, x ≠ y → d x y < 2 * 17) ∧
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) ∧
    (∀ x t, b x (t + 17) = !(b x t)) ∧
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
    (∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 3)) :
    ∃ E : Finset (Bool × Finset ℕ),
      E.card + 22 ≤ (Finset.univ.filter (fun x => b x 0 ≠ b x (0 + 1))).card ∧
      ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < 8 → (s, ({i, j, k} : Finset ℕ)) ∉ E →
      ∃ x, b x 0 = s ∧ ∀ m ≤ 8,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))) := by
  obtain ⟨-, rev, -, anti, isl, fit, gr⟩ := h
  let f : Fin 134 → Bool × Finset ℕ := fun x => (b x 0, (Finset.range (9 - 1)).filter
      (fun i => b x (0 + 1 + 2 * i) ≠ b x (0 + 1 + 2 * (i + 1))))
  let U := (Finset.univ : Finset Bool) ×ˢ (Finset.range 8).powersetCard 3
  let Z := (Finset.univ : Finset (Fin 134)).filter (fun x => b x 0 = b x (0 + 1))
  have hZ : (Z.image f).card = Z.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact still_inj (n := 9) (by omega) rfl d b rev anti fit 0 (by omega) x y
      (by simpa [Z] using hx) (by simpa [Z] using hy) hxy
  have hsub : Z.image f ⊆ U := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hx' : b x 0 = b x (0 + 1) := by simpa [Z] using hx
    rw [Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨Finset.mem_univ _, Finset.filter_subset _ _,
      (window (n := 9) (by omega) rfl (anti x) (isl x) 0 hx').trans (gr x)⟩
  have hU : U.card = 112 := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_range, Finset.card_univ,
      Fintype.card_bool]
    decide
  have split := slot_split b
  refine ⟨U \ Z.image f, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hsub
    have e : Z.card = (Finset.univ.filter (fun x => b x 0 = b x (0 + 1))).card := rfl
    omega
  · intro s i j k hij hjk hk hE
    have hmem : (s, ({i, j, k} : Finset ℕ)) ∈ U := by
      rw [Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rw [Finset.mem_range]
        omega
      · exact Finset.card_eq_three.mpr ⟨i, j, k, by omega, by omega, by omega, rfl⟩
    have : (s, ({i, j, k} : Finset ℕ)) ∈ Z.image f := by
      by_contra hh
      exact hE (Finset.mem_sdiff.mpr ⟨hmem, hh⟩)
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp this
    have hx' : b x 0 = b x (0 + 1) := by simpa [Z] using hx
    have e0 : b x 0 = s := congrArg Prod.fst hfx
    refine ⟨x, e0, ?_⟩
    rw [← e0]
    exact shape b x i j k hij hjk hx' (congrArg Prod.snd hfx)

/-- `23` changes at slot 0 give two opposite pairs with different cells. -/
lemma pairs {N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : (∀ x y, x ≠ y → d x y < 2 * 17) ∧
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) ∧
    (∀ x t, b x (t + 17) = !(b x t)) ∧
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
    (∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 3))
    (h23 : 23 ≤ (Finset.univ.filter (fun x => b x 0 ≠ b x (0 + 1))).card) :
    ∃ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ i ≤ 7, b y (2 + 2 * i) = !(b x (2 + 2 * i))) ∧
      (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ i ≤ 7, b y' (2 + 2 * i) = !(b x' (2 + 2 * i))) ∧
      ∃ i ≤ 7, b x (2 + 2 * i) ≠ b x' (2 + 2 * i) := by
  obtain ⟨-, rev, -, anti, isl, fit, gr⟩ := h
  let f : Fin N → Finset ℕ := fun x => (Finset.range 7).filter
      (fun i => b x (0 + 2 + 2 * i) ≠ b x (0 + 2 + 2 * (i + 1)))
  let X : Bool → Finset (Fin N) := fun s =>
    Finset.univ.filter (fun x => b x 0 = s ∧ b x (0 + 1) = !s)
  have two : ∀ x s, x ∈ X s → b x 0 = s ∧ b x 1 = !s ∧ b x 2 = !s := by
    intro x s hx
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hx).2
    have := isl x 0 (by rw [h0, h1]; cases s <;> simp)
    exact ⟨h0, h1, by rw [← h1]; exact this.symm⟩
  have walk : ∀ x y, f x = f y → ∀ i ≤ 7, (b x (0 + 2 + 2 * i) = b y (0 + 2 + 2 * i) ↔ b x 2 = b y 2) := by
    intro x y hf i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      have h2 := Finset.ext_iff.mp hf i
      simp only [f, Finset.mem_filter, Finset.mem_range, show i < 7 by omega, true_and] at h2
      revert h2
      cases b x (0 + 2 + 2 * i) <;> cases b y (0 + 2 + 2 * i) <;>
        cases b x (0 + 2 + 2 * (i + 1)) <;> cases b y (0 + 2 + 2 * (i + 1)) <;> simp
  have inj : ∀ s, ((X s).image f).card = (X s).card := by
    intro s
    apply Finset.card_image_of_injOn
    intro x hx y hy hf
    obtain ⟨x0, x1, x2⟩ := two x s hx
    obtain ⟨y0, y1, y2⟩ := two y s hy
    by_contra hne
    exact collide (n := 9) (by omega) rfl d b rev anti fit 0 (by omega) x y hne (x0.trans y0.symm)
      (x1.trans y1.symm) (fun i hi => (walk x y hf i hi).mpr (x2.trans y2.symm))
  have sub : ∀ s, (X s).image f ⊆ (Finset.range 7).powersetCard 2 := by
    intro s p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨x0, x1, x2⟩ := two x s hx
    have hw := still_window (n := 9) (by omega) rfl (anti x) (isl x) 0
      (by rw [x0, Nat.zero_add, x1]; cases s <;> simp)
    rw [gr x] at hw
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.filter_subset _ _, Nat.succ_injective hw⟩
  have tot : (Finset.univ.filter (fun x => b x 0 ≠ b x (0 + 1))).card = (X true).card + (X false).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases b x 0 <;> cases b x (0 + 1) <;> simp
    · rw [Finset.disjoint_left]
      intro x h1 h2
      have := (two x _ h1).1
      rw [(two x _ h2).1] at this
      simp at this
  have hun := Finset.card_union_add_card_inter ((X true).image f) ((X false).image f)
  have hle := Finset.card_le_card (Finset.union_subset (sub true) (sub false))
  rw [Finset.card_powersetCard, Finset.card_range, show Nat.choose 7 2 = 21 by decide] at hle
  rw [inj, inj] at hun
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
    (show 1 < ((X true).image f ∩ (X false).image f).card by omega)
  have mk : ∀ p ∈ (X true).image f ∩ (X false).image f, ∃ x y, f x = p ∧ b x 2 = false ∧
      (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ i ≤ 7, b y (2 + 2 * i) = !(b x (2 + 2 * i))) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp h2
    obtain ⟨x0, x1, x2⟩ := two x _ hx
    obtain ⟨y0, y1, y2⟩ := two y _ hy
    refine ⟨x, y, ex, x2, x0, x1, y0, y1, ?_⟩
    intro i hi
    have := walk x y (ex.trans ey.symm) i hi
    rw [x2, y2, Nat.zero_add] at this
    revert this
    cases b x (2 + 2 * i) <;> cases b y (2 + 2 * i) <;> simp
  obtain ⟨x, y, ex, x2, hxy⟩ := mk p hp
  obtain ⟨x', y', ex', x2', hxy'⟩ := mk q hq
  refine ⟨x, y, x', y', hxy, hxy', ?_⟩
  by_contra hcon
  push Not at hcon
  apply hpq
  rw [← ex, ← ex']
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.zero_add, hcon i (by omega), hcon (i + 1) (by omega)]

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1.H1 := by
  intro h1 h2 d b bd rev tri anti isl fit gr heavy same opp light
  obtain ⟨t, ht, hl⟩ := light
  have hv := heavy t ht
  obtain ⟨d', b', hb, hc⟩ := rot ⟨bd, rev, tri, anti, isl, fit, gr⟩ t ht
  obtain ⟨E, hE, hcl⟩ := classes hc
  have hc' := hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc'
  have hE' := hE
  simp only [hb, Nat.add_zero, Nat.zero_add] at hE'
  rcases Nat.eq_zero_or_pos E.card with e0 | e0
  · rw [Finset.card_eq_zero] at e0
    subst e0
    obtain ⟨x, y, o1, o2, o3, o4, o5⟩ := opp t ht
    exact h1 _ _ c1 c2 c3 c4 c5 c6 c7
      (fun s i j k hij hjk hk => hcl s i j k hij hjk hk (Finset.notMem_empty _)) x y
      (by rw [hb]; exact o1) (by rw [hb]; exact o2) (by rw [hb]; exact o3) (by rw [hb]; exact o4)
      (fun i hi => by rw [hb, hb]; simpa only [Nat.add_assoc] using o5 i hi)
  · have e1 : E.card = 1 := by omega
    have h23 : 23 ≤ (Finset.univ.filter (fun x => b' x 0 ≠ b' x (0 + 1))).card := by omega
    obtain ⟨⟨s₀, S⟩, rfl⟩ := Finset.card_eq_one.mp e1
    obtain ⟨x, y, x', y', ⟨o1, o2, o3, o4, o5⟩, ⟨q1, q2, q3, q4, q5⟩, hne⟩ := pairs hc h23
    by_cases hS : ∃ i j k, i < j ∧ j < k ∧ S = ({i, j, k} : Finset ℕ)
    · obtain ⟨i₀, j₀, k₀, hi, hj, rfl⟩ := hS
      refine h2 _ _ s₀ i₀ j₀ k₀ c1 c2 c3 c4 c5 c6 c7 ?_ x y x' y' o1 o2 o3 o4 o5 q1 q2 q3 q4 q5 hne
      intro s i j k hij hjk hk hn
      refine hcl s i j k hij hjk hk ?_
      intro hm
      apply hn
      rw [Finset.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, hm⟩ := hm
      have a1 := (Finset.ext_iff.mp hm i).mp (by simp)
      have a2 := (Finset.ext_iff.mp hm j).mp (by simp)
      have a3 := (Finset.ext_iff.mp hm k).mp (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2 a3
      simp only [Prod.mk.injEq, true_and]
      omega
    · refine h1 _ _ c1 c2 c3 c4 c5 c6 c7 ?_ x y o1 o2 o3 o4 o5
      intro s i j k hij hjk hk
      refine hcl s i j k hij hjk hk ?_
      intro hm
      rw [Finset.mem_singleton, Prod.mk.injEq] at hm
      exact hS ⟨i, j, k, hij, hjk, hm.2.symm⟩

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H1_R1
