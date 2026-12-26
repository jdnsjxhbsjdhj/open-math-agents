import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2
import Mathlib

/-!
# Grade three: a minimal counterexample has a peak and an opposite valley at every slot

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.  Put c = 2 C(n-1, 3) + C(n-2, 2) and
K = 2n-1.  The parent says that N ≤ c.  Each H excludes a counterexample with exactly c + 1 points
that also has an opposite pair at each slot t: a point x whose word goes from true to false at t, and
a point y whose word goes from false to true at t, with b y = not b x at the ticks
t+2, t+4, .., t+2n-2.

* H1, H2, H3 are the finite cases n = 5, 6, 7 (12, 27 and 51 points).  A constraint-solver search
  found no counterexample there.  That search is evidence, not a proof.
* H4 is the case 8 ≤ n.  It is open and conjectural.  It has more hypotheses than the parent, but
  it is not known to be easier.
* Proved here: the passage to exactly c + 1 points, the opposite pairs (lemma opposite, valid for
  each grade), and the case n = 4 by a double count.

The opposite pairs come from a pigeonhole.  The points that change at slot t have r - 1 other
changes, all seen by the n - 1 ticks above, so there are C(n-2, r-1) possible change sets.  Two
points with the same change set and the same direction of change at t cannot be joined.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2 (slot_free)

def H1 : Prop :=
  ∀ (d : Fin 12 → Fin 12 → ℕ) (b : Fin 12 → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 9) →
    (∀ x y, x ≠ y → d y x + 9 = d x y ∨ d x y + 9 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 9 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 9 ∧ 2 ≤ v ∧ v ≤ 9 ∧ 2 ≤ w ∧ w ≤ 9) ∨
      (9 ≤ u ∧ u + 2 ≤ 2 * 9 ∧ 9 ≤ v ∧ v + 2 ≤ 2 * 9 ∧ 9 ≤ w ∧ w + 2 ≤ 2 * 9)) →
    (∀ x t, b x (t + 9) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 9).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ t < 9, 3 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < 9, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ 3, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    False

def H2 : Prop :=
  ∀ (d : Fin 27 → Fin 27 → ℕ) (b : Fin 27 → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 11) →
    (∀ x y, x ≠ y → d y x + 11 = d x y ∨ d x y + 11 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 11 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 11 ∧ 2 ≤ v ∧ v ≤ 11 ∧ 2 ≤ w ∧ w ≤ 11) ∨
      (11 ≤ u ∧ u + 2 ≤ 2 * 11 ∧ 11 ≤ v ∧ v + 2 ≤ 2 * 11 ∧ 11 ≤ w ∧ w + 2 ≤ 2 * 11)) →
    (∀ x t, b x (t + 11) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 11).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ t < 11, 6 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < 11, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ 4, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    False

def H3 : Prop :=
  ∀ (d : Fin 51 → Fin 51 → ℕ) (b : Fin 51 → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 13) →
    (∀ x y, x ≠ y → d y x + 13 = d x y ∨ d x y + 13 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 13 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 13 ∧ 2 ≤ v ∧ v ≤ 13 ∧ 2 ≤ w ∧ w ≤ 13) ∨
      (13 ≤ u ∧ u + 2 ≤ 2 * 13 ∧ 13 ≤ v ∧ v + 2 ≤ 2 * 13 ∧ 13 ≤ w ∧ w + 2 ≤ 2 * 13)) →
    (∀ x t, b x (t + 13) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 13).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ t < 13, 10 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < 13, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ 5, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    False

def H4 : Prop :=
  ∀ {n K N : ℕ}, 8 ≤ n → K = 2 * n - 1 → N = 2 * (n - 1).choose 3 + (n - 2).choose 2 + 1 →
    ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ t < K, (n - 2).choose 2 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < K, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ n - 2, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    False

/-- Sampling a word that changes at slot `t` at every second tick keeps all other changes. -/
lemma still_window {n K : ℕ} {b : ℕ → Bool} (hn : 4 ≤ n) (hK : K = 2 * n - 1)
    (anti : ∀ t, b (t + K) = !(b t))
    (isl : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) (t : ℕ) (ht : b t ≠ b (t + 1)) :
    ((Finset.range (n - 2)).filter
      (fun i => b (t + 2 + 2 * i) ≠ b (t + 2 + 2 * (i + 1)))).card + 1
    = ((Finset.range K).filter (fun s => b s ≠ b (s + 1))).card := by
  let c : ℕ → ℕ := fun s => if b s ≠ b (s + 1) then 1 else 0
  have cper : ∀ s, c (s + K) = c s := by
    intro s
    simp only [c]
    rw [show s + K + 1 = s + 1 + K by ring, anti, anti]
    cases b s <;> cases b (s + 1) <;> simp
  have shift : ∀ u, ∑ s ∈ Finset.range K, c (u + s) = ∑ s ∈ Finset.range K, c s := by
    intro u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [← ih]
      have e1 := Finset.sum_range_succ (fun s => c (u + s)) K
      have e2 := Finset.sum_range_succ' (fun s => c (u + s)) K
      simp only [add_zero, cper] at e1 e2
      have e3 : ∑ s ∈ Finset.range K, c (u + 1 + s) = ∑ s ∈ Finset.range K, c (u + (s + 1)) :=
        Finset.sum_congr rfl (fun s _ => by rw [show u + 1 + s = u + (s + 1) by ring])
      omega
  have pairs : ∀ m, ∑ s ∈ Finset.range (2 * m), c (t + 2 + s) = ∑ i ∈ Finset.range m,
      (if b (t + 2 + 2 * i) ≠ b (t + 2 + 2 * (i + 1)) then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      congr 1
      have h := isl (t + 2 + 2 * m)
      simp only [c]
      rw [show t + 2 + (2 * m + 1) = t + 2 + 2 * m + 1 by ring,
        show t + 2 + 2 * (m + 1) = t + 2 + 2 * m + 2 by ring,
        show t + 2 + 2 * m + 1 + 1 = t + 2 + 2 * m + 2 by ring]
      revert h
      cases b (t + 2 + 2 * m) <;> cases b (t + 2 + 2 * m + 1) <;>
        cases b (t + 2 + 2 * m + 2) <;> simp
  rw [Finset.card_filter, Finset.card_filter, ← pairs (n - 2)]
  have h1 := shift (t + 2)
  have hKe : K = 2 * (n - 2) + 1 + 1 + 1 := by omega
  have s1 : ∑ s ∈ Finset.range K, c (t + 2 + s)
      = ∑ s ∈ Finset.range (2 * (n - 2)), c (t + 2 + s) + c (t + 2 + 2 * (n - 2))
        + c (t + 2 + (2 * (n - 2) + 1)) + c (t + 2 + (2 * (n - 2) + 1 + 1)) := by
    conv_lhs => rw [hKe]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have c0 : c (t + 2 + (2 * (n - 2) + 1)) = 1 := by
    rw [show t + 2 + (2 * (n - 2) + 1) = t + K by omega, cper]
    simp [c, ht]
  have c1 : c (t + 2 + (2 * (n - 2) + 1 + 1)) = 0 := by
    rw [show t + 2 + (2 * (n - 2) + 1 + 1) = t + 1 + K by omega, cper]
    simpa [c] using isl t ht
  have c2 : c (t + 2 + 2 * (n - 2)) = 0 := by
    by_contra h
    have hne : b (t + 2 + 2 * (n - 2)) ≠ b (t + 2 + 2 * (n - 2) + 1) := by
      intro he; exact h (by simp only [c, he, ne_eq, not_true_eq_false, if_false])
    have h2 := isl _ hne
    rw [show t + 2 + 2 * (n - 2) + 1 = t + K by omega,
      show t + 2 + 2 * (n - 2) + 2 = t + 1 + K by omega, anti, anti] at h2
    apply ht
    simpa using h2
  change ∑ s ∈ Finset.range (2 * (n - 2)), c (t + 2 + s) + 1 = ∑ s ∈ Finset.range K, c s
  omega

/-- Two joined points that both change at slot `t` differ at one of the sampled ticks. -/
lemma collide {n K N : ℕ} (hn : 4 ≤ n) (hK : K = 2 * n - 1)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (anti : ∀ x t, b x (t + K) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (t : ℕ) (ht : t < K) (x y : Fin N) (hne : x ≠ y) (e0 : b x t = b y t)
    (e1 : b x (t + 1) = b y (t + 1))
    (es : ∀ i ≤ n - 2, b x (t + 2 + 2 * i) = b y (t + 2 + 2 * i)) : False := by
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
  have hq := Nat.div_add_mod (d x y + K - t) K
  have hj := Nat.mod_lt (d x y + K - t) (show 0 < K by omega)
  generalize (d x y + K - t) / K = m at hq
  generalize (d x y + K - t) % K = j at hq hj
  have pos : d x y + K = t + j + K * m := by omega
  have back : ∀ u, b x (u + K) = b y (u + K) → b x u = b y u := by
    intro u h; rw [anti, anti] at h; simpa using h
  have first : ∀ u, b x u = b y u → d x y + K = u + K * m → False := by
    intro u hu hp
    have h := lift u hu m
    rw [← hp] at h
    have := back _ h
    rw [x1, y12.1] at this
    simp at this
  have second : ∀ u, b x u = b y u → d x y + K + 1 = u + K * m → False := by
    intro u hu hp
    have h := lift u hu m
    rw [← hp, show d x y + K + 1 = d x y + 1 + K by ring] at h
    have := back _ h
    rw [x2, y12.2] at this
    simp at this
  rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact first t e0 (by omega)
    · exact first _ (es (i - 1) (by omega)) (by omega)
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact first _ e1 (by omega)
    · exact second _ (es i (by omega)) (by omega)

/-- If more than `C(n-2, r-1)` points of grade `r` change at slot `t`, then two of them are opposite
at slot `t` and at all sampled ticks. -/
lemma opposite {n K N r : ℕ} (hn : 4 ≤ n) (hK : K = 2 * n - 1)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (anti : ∀ x t, b x (t + K) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = r)
    (t : ℕ) (ht : t < K)
    (heavy : (n - 2).choose (r - 1) < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) :
    ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ n - 2, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i)) := by
  let f : Fin N → Finset ℕ := fun x => (Finset.range (n - 2)).filter
      (fun i => b x (t + 2 + 2 * i) ≠ b x (t + 2 + 2 * (i + 1)))
  obtain ⟨x, hx, y, hy, hne, hf⟩ : ∃ x ∈ Finset.univ.filter (fun x => b x t ≠ b x (t + 1)),
      ∃ y ∈ Finset.univ.filter (fun x => b x t ≠ b x (t + 1)), x ≠ y ∧ f x = f y := by
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := (Finset.range (n - 2)).powersetCard (r - 1))
    · rw [Finset.card_powersetCard, Finset.card_range]; exact heavy
    · intro x hx
      have hx' : b x t ≠ b x (t + 1) := by simpa using hx
      have hw := still_window hn hK (anti x) (isl x) t hx'
      rw [gr x] at hw
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      simp only [f]
      omega
  have hx' : b x t ≠ b x (t + 1) := by simpa using hx
  have hy' : b y t ≠ b y (t + 1) := by simpa using hy
  have ix := isl x t hx'
  have iy := isl y t hy'
  have step : ∀ i < n - 2, (b x (t + 2 + 2 * i) ≠ b x (t + 2 + 2 * (i + 1)) ↔
      b y (t + 2 + 2 * i) ≠ b y (t + 2 + 2 * (i + 1))) := by
    intro i hi
    have h2 := Finset.ext_iff.mp hf i
    simpa only [f, Finset.mem_filter, Finset.mem_range, hi, true_and] using h2
  have far : b x t ≠ b y t := by
    intro e0
    have e1 : b x (t + 1) = b y (t + 1) := by
      revert hx' hy' e0
      cases b x t <;> cases b x (t + 1) <;> cases b y t <;> cases b y (t + 1) <;> simp
    refine collide hn hK d b rev anti fit t ht x y hne e0 e1 ?_
    intro i
    induction i with
    | zero => intro _; simpa [← ix, ← iy] using e1
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have h2 := step i (by omega)
      revert h h2
      cases b x (t + 2 + 2 * i) <;> cases b y (t + 2 + 2 * i) <;>
        cases b x (t + 2 + 2 * (i + 1)) <;> cases b y (t + 2 + 2 * (i + 1)) <;> simp
  have opp1 : b y (t + 1) = !(b x (t + 1)) := by
    revert hx' hy' far
    cases b x t <;> cases b x (t + 1) <;> cases b y t <;> cases b y (t + 1) <;> simp
  have opp : ∀ i ≤ n - 2, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i)) := by
    intro i
    induction i with
    | zero => intro _; simpa [← ix, ← iy] using opp1
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have h2 := step i (by omega)
      revert h h2
      cases b x (t + 2 + 2 * i) <;> cases b y (t + 2 + 2 * i) <;>
        cases b x (t + 2 + 2 * (i + 1)) <;> cases b y (t + 2 + 2 * (i + 1)) <;> simp
  rcases hxt : b x t with _ | _
  · refine ⟨y, x, ?_, ?_, hxt, ?_, fun i hi => ?_⟩
    · revert far; rw [hxt]; cases b y t <;> simp
    · revert hx' opp1; rw [hxt]; cases b x (t + 1) <;> simp
    · revert hx'; rw [hxt]; cases b x (t + 1) <;> simp
    · rw [opp i hi, Bool.not_not]
  · refine ⟨x, y, hxt, ?_, ?_, ?_, opp⟩
    · revert hx'; rw [hxt]; cases b x (t + 1) <;> simp
    · revert far; rw [hxt]; cases b y t <;> simp
    · revert hx' opp1; rw [hxt]; cases b x (t + 1) <;> simp

/-- Double count of the pairs (point, slot of change). -/
lemma double_count {K N r A : ℕ} (b : Fin N → ℕ → Bool)
    (gr : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = r)
    (heavy : ∀ t < K, A < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) :
    K * (A + 1) ≤ N * r := by
  have h1 : ∑ t ∈ Finset.range K, (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card
      = ∑ x : Fin N, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun x _ => gr x)] at h1
  have h2 : ∑ _t ∈ Finset.range K, (A + 1) ≤
      ∑ t ∈ Finset.range K, (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card :=
    Finset.sum_le_sum (fun t ht => heavy t (Finset.mem_range.mp ht))
  rw [h1] at h2
  simpa using h2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2.H2 := by
  intro h1 h2 h3 h4 n K N' hn hK d' b' bd' rev' tri' anti' isl' fit' gr' _
  by_contra hlt
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (n - 1).choose 3 + (n - 2).choose 2 + 1 := ⟨_, rfl⟩
  have hle : N ≤ N' := by omega
  let e : Fin N → Fin N' := Fin.castLE hle
  have ne : ∀ i j, i ≠ j → e i ≠ e j := fun i j h h' => h (Fin.castLE_injective hle h')
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Fin N → ℕ, d = fun i j => d' (e i) (e j) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin N → ℕ → Bool, b = fun i => b' (e i) := ⟨_, rfl⟩
  have bd : ∀ x y, x ≠ y → d x y < 2 * K := by
    subst hd; exact fun i j h => bd' _ _ (ne i j h)
  have rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x := by
    subst hd; exact fun i j h => rev' _ _ (ne i j h)
  have tri := fun i j k (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) =>
    tri' (e i) (e j) (e k) (ne i j h) (ne j k h') (ne i k h'')
  have anti : ∀ x t, b x (t + K) = !(b x t) := by
    subst hb; exact fun i => anti' _
  have isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2) := by
    subst hb; exact fun i => isl' _
  have fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true := by
    subst hb hd; exact fun i j h => fit' _ _ (ne i j h)
  have gr : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3 := by
    subst hb; exact fun i => gr' _
  have heavy : ∀ t < K, (n - 2).choose 2 <
      (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card := by
    intro t ht
    have := slot_free (by omega) hK d b rev anti isl fit gr t ht
    omega
  have opp := fun t (ht : t < K) => opposite hn hK d b rev anti isl fit gr t ht (heavy t ht)
  have dc := double_count b gr heavy
  subst hd
  rcases Nat.lt_or_ge n 8 with h8 | h8
  · interval_cases n
    · simp [Nat.choose] at hN dc
      omega
    · obtain rfl : N = 12 := by rw [hN]; decide
      obtain rfl : K = 9 := hK
      exact h1 _ b bd rev tri anti isl fit gr heavy opp
    · obtain rfl : N = 27 := by rw [hN]; decide
      obtain rfl : K = 11 := hK
      exact h2 _ b bd rev tri anti isl fit gr heavy opp
    · obtain rfl : N = 51 := by rw [hN]; decide
      obtain rfl : K = 13 := hK
      exact h3 _ b bd rev tri anti isl fit gr heavy opp
  · exact h4 h8 hK hN _ b bd rev tri anti isl fit gr heavy opp

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1
