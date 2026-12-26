import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1
import Mathlib

/-!
# Grade three, n at least 10: everything at one slot

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H2.  Put K = 2n-1, B = C(n-2, 2),
S = 2 C(n-1, 3).  A counterexample has S + B + 1 points and a slot t with K c <= 3 (S + B + 1), where
c is the number of points with a change at t.  Rotate the ticks so that t = 0.

* The points without a change at slot 0 have different classes: a sign s and three of the n-1 cells
  (2a+1, 2a+3).  So exactly e = c - B - 1 of the S classes are empty, and
  K (e + 1) <= (n-2)(n-3) + 3.
* A point with a change at slot 0 has a direction of the change and two of the n-2 cells (2a+2, 2a+4).
  Points with the same direction have different cell pairs.  So at least c - B = e + 1 cell pairs
  carry an opposite pair: two points with opposite words at all even ticks 2, 4, .., 2n-2.
* H1: if no class is empty, then slot 0 has no opposite pair with adjacent cells i, i+1.  For n = 5, .., 10
  a solver refutes it with 5n - 16 points, so a proof for all n is in reach.
* H2: if no class is empty, then slot 0 has no opposite pair with cells i, j and i + 1 < j.
* H3 is the case e >= 1: with e empty classes there are not e + 1 opposite pairs.  H3 keeps the bound
  at the levels 9 <= m < n as a hypothesis.

H2 and H3 are open and conjectural.  The same statements for n = 5, .., 9 follow from the accepted bounds
of these levels.  Proved here for every n: the rotation, the classes, and the count of the opposite pairs.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * (2 * n - 1)) →
    (∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1))) →
    (∀ x t, b x (t + (2 * n - 1)) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ i, i + 1 < n - 2 → ∀ x y, ¬ (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (i + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (i + 1 < m)))

def H2 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * (2 * n - 1)) →
    (∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1))) →
    (∀ x t, b x (t + (2 * n - 1)) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    ∀ i j, i + 1 < j → j < n - 2 → ∀ x y, ¬ (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))

def H3 : Prop :=
  let cfg (m N : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) : Prop :=
      (∀ x y, x ≠ y → d x y < 2 * (2 * m - 1)) ∧
      (∀ x y, x ≠ y → d y x + (2 * m - 1) = d x y ∨ d x y + (2 * m - 1) = d y x) ∧
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * m - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * m - 1) ∧ 2 ≤ v ∧ v ≤ (2 * m - 1) ∧ 2 ≤ w ∧ w ≤ (2 * m - 1)) ∨
      ((2 * m - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * m - 1) ∧ (2 * m - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * m - 1) ∧ (2 * m - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * m - 1))) ∧
      (∀ x t, b x (t + (2 * m - 1)) = !(b x t)) ∧
      (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
      (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
      (∀ x, ((Finset.range (2 * m - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3)
  ∀ {n N : ℕ}, 10 ≤ n →
    (∀ m M, 9 ≤ m → m < n → 2 * (m - 1).choose 3 + (m - 2).choose 2 < M → ∀ d b, ¬ cfg m M d b) →
    ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool), cfg n N d b →
    ∀ (E : Finset (Bool × Finset ℕ)) (Q : Finset (Finset ℕ)), 1 ≤ E.card → E.card < Q.card →
    (2 * n - 1) * (E.card + 1) ≤ (n - 2) * (n - 3) + 3 →
    (∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → (s, ({i, j, k} : Finset ℕ)) ∉ E →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m))))) →
    Q ⊆ (Finset.range (n - 2)).powersetCard 2 →
    (∀ i j, i < j → ({i, j} : Finset ℕ) ∈ Q → ∃ x y, b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) →
    False

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1 (window)
open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1 (still_window collide)

/-- Rotation of the ticks by `t`. -/
lemma rot {K N : ℕ} (hK : 0 < K) {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : (∀ x y, x ≠ y → d x y < 2 * K) ∧
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) ∧
    (∀ x t, b x (t + K) = !(b x t)) ∧
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3))
    (t : ℕ) (ht : t < K) :
    ∃ (d' : Fin N → Fin N → ℕ) (b' : Fin N → ℕ → Bool), (∀ x s, b' x s = b x (t + s)) ∧
    (∀ x y, x ≠ y → d' x y < 2 * K) ∧
    (∀ x y, x ≠ y → d' y x + K = d' x y ∨ d' x y + K = d' y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d' x y) (d' y z)
      let v := turn (d' y z) (d' z x)
      let w := turn (d' z x) (d' x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) ∧
    (∀ x t, b' x (t + K) = !(b' x t)) ∧
    (∀ x t, b' x t ≠ b' x (t + 1) → b' x (t + 1) = b' x (t + 2)) ∧
    (∀ x y, x ≠ y → b' x (d' x y) = true ∧ b' x (d' x y + 1) = true) ∧
    (∀ x, ((Finset.range K).filter (fun t => b' x t ≠ b' x (t + 1))).card = 3) := by
  refine ⟨fun x y => if t ≤ d x y then d x y - t else d x y + 2 * K - t, fun x s => b x (t + s),
    fun _ _ => rfl, ?_⟩
  obtain ⟨bd, rev, tri, anti, isl, fit, gr⟩ := h
  have per : ∀ x s, b x (s + 2 * K) = b x s := by
    intro x s
    rw [show s + 2 * K = s + K + K by ring, anti, anti, Bool.not_not]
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
    have e : ∀ p q, p < 2 * K → q < 2 * K →
        (if (if t ≤ p then p - t else p + 2 * K - t) ≤ (if t ≤ q then q - t else q + 2 * K - t)
          then (if t ≤ q then q - t else q + 2 * K - t) - (if t ≤ p then p - t else p + 2 * K - t)
          else (if t ≤ q then q - t else q + 2 * K - t) + 2 * K - (if t ≤ p then p - t else p + 2 * K - t))
        = (if p ≤ q then q - p else q + 2 * K - p) := by
      intro p q hp hq
      split_ifs <;> omega
    rw [e p q (by omega) (by omega), e q r (by omega) (by omega), e r p (by omega) (by omega)]
    exact this
  · intro x s
    show b x (t + (s + K)) = !(b x (t + s))
    rw [← Nat.add_assoc]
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
    · rw [show t + (d x y + 2 * K - t) = d x y + 2 * K by omega,
        show t + (d x y + 2 * K - t + 1) = d x y + 1 + 2 * K by omega, per, per]
      exact ⟨f1, f2⟩
  · intro x
    have pp : Function.Periodic (fun s => b x s ≠ b x (s + 1)) K := by
      intro s
      simp only [eq_iff_iff]
      rw [show s + K + 1 = s + 1 + K by ring, anti, anti]
      simp
    have pq : Function.Periodic (fun s => b x (t + s) ≠ b x (t + (s + 1))) K := by
      intro s
      have := pp (t + s)
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    rw [← gr x]
    have e1 := Nat.filter_Ico_card_eq_of_periodic t K (fun s => b x s ≠ b x (s + 1)) pp
    have e2 := Nat.filter_Ico_card_eq_of_periodic 0 K (fun s => b x s ≠ b x (s + 1)) pp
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
lemma shape {n N : ℕ} (b : Fin N → ℕ → Bool) (x : Fin N) (i j k : ℕ) (hij : i < j) (hjk : j < k)
    (h0 : b x 0 = b x (0 + 1))
    (hf : (Finset.range (n - 1)).filter (fun i => b x (0 + 1 + 2 * i) ≠ b x (0 + 1 + 2 * (i + 1)))
      = {i, j, k}) :
    ∀ m ≤ n - 1, b x (2 * m + 1)
      = (b x 0 ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))) := by
  intro m
  induction m with
  | zero => intro _; simpa using h0.symm
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have h2 := Finset.ext_iff.mp hf m
    simp only [Finset.mem_filter, Finset.mem_range, show m < n - 1 by omega, true_and,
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

/-- The set of empty classes at slot 0. -/
lemma classes {n N : ℕ} (hn : 4 ≤ n) {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : (∀ x y, x ≠ y → d x y < 2 * (2 * n - 1)) ∧
    (∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1))) ∧
    (∀ x t, b x (t + (2 * n - 1)) = !(b x t)) ∧
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
    (∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3)) :
    ∃ E : Finset (Bool × Finset ℕ),
      E.card + N = (Finset.univ.filter (fun x => b x 0 ≠ b x (0 + 1))).card + 2 * (n - 1).choose 3 ∧
      ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → (s, ({i, j, k} : Finset ℕ)) ∉ E →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (s ^^ (decide (i < m) ^^ (decide (j < m) ^^ decide (k < m)))) := by
  obtain ⟨-, rev, -, anti, isl, fit, gr⟩ := h
  let f : Fin N → Bool × Finset ℕ := fun x => (b x 0, (Finset.range (n - 1)).filter
      (fun i => b x (0 + 1 + 2 * i) ≠ b x (0 + 1 + 2 * (i + 1))))
  let U := (Finset.univ : Finset Bool) ×ˢ (Finset.range (n - 1)).powersetCard 3
  let Z := (Finset.univ : Finset (Fin N)).filter (fun x => b x 0 = b x (0 + 1))
  have hZ : (Z.image f).card = Z.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact still_inj (n := n) (by omega) rfl d b rev anti fit 0 (by omega) x y
      (by simpa [Z] using hx) (by simpa [Z] using hy) hxy
  have hsub : Z.image f ⊆ U := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hx' : b x 0 = b x (0 + 1) := by simpa [Z] using hx
    rw [Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨Finset.mem_univ _, Finset.filter_subset _ _,
      (window (n := n) (by omega) rfl (anti x) (isl x) 0 hx').trans (gr x)⟩
  have hU : U.card = 2 * (n - 1).choose 3 := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_range, Finset.card_univ,
      Fintype.card_bool]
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

/-- The cell pairs that carry an opposite pair at slot 0. -/
lemma pairs {n N : ℕ} (hn : 4 ≤ n) {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (h : (∀ x y, x ≠ y → d x y < 2 * (2 * n - 1)) ∧
    (∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1))) ∧
    (∀ x t, b x (t + (2 * n - 1)) = !(b x t)) ∧
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
    (∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3)) :
    ∃ Q : Finset (Finset ℕ), Q ⊆ (Finset.range (n - 2)).powersetCard 2 ∧
      (Finset.univ.filter (fun x => b x 0 ≠ b x (0 + 1))).card ≤ Q.card + (n - 2).choose 2 ∧
      ∀ i j, i < j → ({i, j} : Finset ℕ) ∈ Q → ∃ x y, b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)) := by
  obtain ⟨-, rev, -, anti, isl, fit, gr⟩ := h
  let f : Fin N → Finset ℕ := fun x => (Finset.range (n - 2)).filter
      (fun i => b x (0 + 2 + 2 * i) ≠ b x (0 + 2 + 2 * (i + 1)))
  let X : Bool → Finset (Fin N) := fun s =>
    Finset.univ.filter (fun x => b x 0 = s ∧ b x (0 + 1) = !s)
  have two : ∀ x s, x ∈ X s → b x 0 = s ∧ b x 1 = !s ∧ b x 2 = !s := by
    intro x s hx
    obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hx).2
    have := isl x 0 (by rw [h0, h1]; cases s <;> simp)
    exact ⟨h0, h1, by rw [← h1]; exact this.symm⟩
  have walk : ∀ x y, f x = f y → ∀ i ≤ n - 2, (b x (0 + 2 + 2 * i) = b y (0 + 2 + 2 * i) ↔ b x 2 = b y 2) := by
    intro x y hf i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      have h2 := Finset.ext_iff.mp hf i
      simp only [f, Finset.mem_filter, Finset.mem_range, show i < n - 2 by omega, true_and] at h2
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
    exact collide (n := n) (by omega) rfl d b rev anti fit 0 (by omega) x y hne (x0.trans y0.symm)
      (x1.trans y1.symm) (fun i hi => (walk x y hf i hi).mpr (x2.trans y2.symm))
  have sub : ∀ s, (X s).image f ⊆ (Finset.range (n - 2)).powersetCard 2 := by
    intro s p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨x0, x1, x2⟩ := two x s hx
    have hw := still_window (n := n) (by omega) rfl (anti x) (isl x) 0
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
  rw [Finset.card_powersetCard, Finset.card_range] at hle
  rw [inj, inj] at hun
  refine ⟨(X true).image f ∩ (X false).image f, Finset.inter_subset_left.trans (sub true), by omega, ?_⟩
  intro i j hij hp
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hp
  obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp h1
  obtain ⟨y, hy, ey⟩ := Finset.mem_image.mp h2
  obtain ⟨x0, x1, x2⟩ := two x _ hx
  obtain ⟨y0, y1, y2⟩ := two y _ hy
  have hj : i < n - 2 ∧ j < n - 2 := by
    have := (Finset.mem_powersetCard.mp (sub true h1)).1
    exact ⟨Finset.mem_range.mp (this (by simp)), Finset.mem_range.mp (this (by simp))⟩
  have wx : ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) := by
    intro m
    induction m with
    | zero => intro _; simpa using x2
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      have h2 := Finset.ext_iff.mp ex m
      simp only [f, Finset.mem_filter, Finset.mem_range, show m < n - 2 by omega, true_and,
        Finset.mem_insert, Finset.mem_singleton] at h2
      rw [show 0 + 2 + 2 * m = 2 * m + 2 by ring,
        show 0 + 2 + 2 * (m + 1) = 2 * (m + 1) + 2 by ring, h] at h2
      rcases Nat.lt_trichotomy m i with c | c | c <;> rcases Nat.lt_trichotomy m j with c' | c' | c' <;>
        first
        | omega
        | (revert h2
           have a1 : decide (i < m + 1) = decide (i ≤ m) := decide_eq_decide.mpr (by omega)
           have a2 : decide (j < m + 1) = decide (j ≤ m) := decide_eq_decide.mpr (by omega)
           rw [a1, a2]
           cases b x (2 * (m + 1) + 2) <;> simp <;> omega)
  refine ⟨x, y, x0, x1, y0, y1, fun m hm => ⟨wx m hm, ?_⟩⟩
  have h := walk x y (ex.trans ey.symm) m hm
  rw [x2, y2, show 0 + 2 + 2 * m = 2 * m + 2 by ring, wx m hm] at h
  revert h
  cases b y (2 * m + 2) <;> cases (decide (i < m) ^^ decide (j < m)) <;> simp

/-- The number of empty classes is small. -/
lemma small {n e c N : ℕ} (hn : 10 ≤ n) (hN : N = 2 * (n - 1).choose 3 + (n - 2).choose 2 + 1)
    (h1 : e + N = c + 2 * (n - 1).choose 3) (h2 : (2 * n - 1) * c ≤ 3 * N) :
    (2 * n - 1) * (e + 1) ≤ (n - 2) * (n - 3) + 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : 3 * (m + 2).choose 3 = (m + 1).choose 2 * (m + 2) := by
    have := Nat.add_one_mul_choose_eq (m + 1) 2
    linarith
  have e2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
    have := Nat.add_one_mul_choose_eq m 1
    rw [Nat.choose_one_right] at this
    linarith
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, show 2 * (m + 3) - 1 = 2 * m + 5 by omega] at *
  have hc : c = e + 1 + (m + 1).choose 2 := by omega
  subst hc hN
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3
  intro n K N hn hK hN ih d b hc heavy same opp light
  subst hK
  obtain ⟨t, ht, hl⟩ := light
  have hv := heavy t ht
  obtain ⟨d', b', hb, hc'⟩ := rot (by omega) hc t ht
  obtain ⟨E, hE, hcl⟩ := classes (by omega) hc'
  obtain ⟨Q, hQ, hcard, hopp⟩ := pairs (by omega) hc'
  have hl' : (2 * n - 1) * (Finset.univ.filter (fun x => b' x 0 ≠ b' x (0 + 1))).card ≤ 3 * N := by
    simpa only [hb, Nat.add_zero, Nat.zero_add] using hl
  have hs := small hn hN hE hl'
  have hEQ : E.card < Q.card := by omega
  rcases Nat.eq_zero_or_pos E.card with e0 | e0
  · rw [Finset.card_eq_zero] at e0
    subst e0
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hEQ)
    obtain ⟨hp1, hp2⟩ := Finset.mem_powersetCard.mp (hQ hp)
    obtain ⟨i, j, hij, rfl⟩ : ∃ i j, i < j ∧ p = {i, j} := by
      obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp hp2
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, rfl⟩
      · exact ⟨j, i, h, Finset.pair_comm _ _⟩
    obtain ⟨x, y, hxy⟩ := hopp i j hij hp
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc'
    have hj : j < n - 2 := Finset.mem_range.mp (hp1 (by simp))
    have full := fun s i j k hij hjk hk => hcl s i j k hij hjk hk (Finset.notMem_empty _)
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with e | e
    · subst e
      exact h1 hn d' b' c1 c2 c3 c4 c5 c6 c7 full i hj x y hxy
    · exact h2 hn d' b' c1 c2 c3 c4 c5 c6 c7 full i j e hj x y hxy
  · exact h3 hn ih d' b' hc' E Q e0 hEQ hs hcl hQ hopp

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1
