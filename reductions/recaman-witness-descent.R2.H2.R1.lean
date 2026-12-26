import OMAReductions.R_recaman_witness_descent_R2

-- Reduction recaman-witness-descent.R2.H2.R1 of step recaman-witness-descent.R2.H2
-- Credit: @justinehler
-- Independent formalization and structural reduction building on recaman-witness-descent.R2 (@lania980).

/-!
# Upper-tail budget telescoping, refined shallow matching, and the multi-deep obstruction

At a balanced record `n` with height cut `a` (the last maximum of `Φ` on `(-∞, u n]`):
1. We prove the exact upper-tail budget identity (by step-by-step induction on `n`):
   `max a (u n) + |B_{≥ a-1}| - |R_{≥ a}| = max a (u 0) + |U_{≥ a}| + |B_{a-1}| + |B_a|`,
   which yields the exact telescoping formula for `Φ a`.
2. We prove strict cut separation `a < u n` and forced boundary multiplicity
   `1 ≤ |B_{a-1}| < |R_a|`.
3. We prove the exact quadratic descent-height area identity for every witness window.
4. We prove a refined shallow local matching strengthening `R2.H1`: every finite set `T`
   of rises admitting a witness avoiding ordered `(p + 2, p - 2)` embeds injectively into
   earlier descents `f t < t` with `u t ∈ {u (f t), u (f t) + 1}`, shifted area on `[f t, t)`
   in `{-1, -2}`, and shallow window `[f t, t)`.
5. Applying this matching to `insert n R_shal` forces `Φ a + 1 ≤ |R_deep|`.
   - In the tight case `|R_deep| = Φ a + 1` (in particular whenever there is a single deep rise
     in the upper tail), `f` is a bijection onto `B_{≥ a-1}` whose inverse triggers `H1`
     (upper-tail area-`{-1, -2}` saturation forbids drawdown 4 from height `≥ a + 1`),
     contradicting the deep rise.
   - The remaining case `Φ a + 2 ≤ |R_deep|` (at least two deep rises in the upper tail,
     together with the proved boundary multiplicity and budget equation) is isolated as `H2`.
-/

namespace OMA.R_recaman_witness_descent_R2_H2_R1

open OMA.S_recaman_witness_descent
open OMA.R_recaman_witness_descent_R2

/-- Upper-tail saturation forbids a drawdown of 4 from any height `≥ a + 1`:
if every descent `d < n` from height `≥ a - 1` injects into a later rise `g d ≤ n`
at height `≥ a` with `u (g d) ∈ {u d, u d + 1}`, shifted area in `{-1, -2}`, and
shallow window `[d, g d)`, then no pair `i ≤ j < n` with `u i ≥ a + 1` drops below `u i - 3`. -/
def H1 : Prop :=
  ∀ u : ℕ → ℤ, IsWalk u → ∀ n : ℕ, (∀ m ≤ n, u m ≤ u n) → u (n + 1) = u n + 1 →
    ∀ a : ℤ,
      let B := (Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ a - 1 ≤ u d
      (∃ g : ℕ → ℕ, Set.InjOn g (B : Set ℕ) ∧
        ∀ d ∈ B, d < g d ∧ g d ≤ n ∧ u (g d + 1) = u (g d) + 1 ∧ a ≤ u (g d) ∧
          (u (g d) = u d ∨ u (g d) = u d + 1) ∧
          (∑ i ∈ Finset.Ico d (g d), (u i - (u (g d) - 1)) = -1 ∨
           ∑ i ∈ Finset.Ico d (g d), (u i - (u (g d) - 1)) = -2) ∧
          ∀ i j : ℕ, d ≤ i → i ≤ j → j < g d → u i = u (g d) + 1 → u (g d) - 2 ≤ u j) →
      ∀ i j : ℕ, i ≤ j → j < n → a + 1 ≤ u i → u i - 3 ≤ u j

/-- Multi-deep upper-tail obstruction at a balanced record:
at a balanced record `n` with cut `a < u n`, forced boundary multiplicity
`1 ≤ |B_{a-1}| < |R_a|`, the exact upper-tail budget identity, and at least
`Φ a + 2` (in particular at least two) deep witnessed rises in the upper tail,
the record rise `n` cannot have a witness. -/
def H2 : Prop :=
  ∀ u : ℕ → ℤ, IsWalk u → ∀ n : ℕ,
    (∀ m ≤ n, W u m ≤ D u m) → W u n = D u n →
    (∀ m ≤ n, u m ≤ u n) → u (n + 1) = u n + 1 →
    let R := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t
    let B := (Finset.range n).filter fun d => u (d + 1) = u d - 1
    let U := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ ¬ HasWitness u t
    let Φ := fun z : ℤ =>
      ((B.filter fun d => u d + 1 < z).card : ℤ) - (R.filter fun t => u t < z).card
    ∀ a : ℤ, a < u n → 0 ≤ Φ a →
      (∀ z ≤ a, Φ z ≤ Φ a) → (∀ z, a < z → z ≤ u n → Φ z < Φ a) →
      1 ≤ (B.filter fun d => u d = a - 1).card →
      (B.filter fun d => u d = a - 1).card < (R.filter fun t => u t = a).card →
      ((U.filter fun t => a ≤ u t).card : ℤ) +
        (B.filter fun d => u d = a - 1).card + (B.filter fun d => u d = a).card + Φ a =
        u n - max a (u 0) →
      Φ a + 2 ≤ (((R.filter fun t => a ≤ u t ∧ ∀ s < t, WitnessCond u s t →
        ∃ i < t, ∃ j < t, s ≤ i ∧ i ≤ j ∧ u i = u s + 2 ∧ u j ≤ u s - 2).card) : ℤ) →
      ¬ HasWitness u n

/-! ### Section 1: Exact upper-tail budget identity and cut-boundary multiplicity -/

lemma upper_budget_identity (u : ℕ → ℤ) (hw : IsWalk u) (a : ℤ) (n : ℕ) :
    max a (u n) +
      (((Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ a - 1 ≤ u d).card : ℤ) -
      (((Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t ∧ a ≤ u t).card : ℤ) =
    max a (u 0) +
      (((Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ ¬ HasWitness u t ∧ a ≤ u t).card : ℤ) +
      (((Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ u d = a - 1).card : ℤ) +
      (((Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ u d = a).card : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have fresh : ∀ p : ℕ → Prop, ∀ [DecidablePred p],
        k ∉ (Finset.range k).filter p := by
      intro p _ hmem
      exact (lt_irrefl k) (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    have hstep : ∀ (p : ℕ → Prop) [DecidablePred p],
        (((Finset.range (k + 1)).filter p).card : ℤ) =
        (((Finset.range k).filter p).card : ℤ) + (if p k then 1 else 0) := by
      intro p _
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem (fresh p)]
        push_cast
        ring
      · ring
    rw [hstep, hstep, hstep, hstep, hstep]
    rcases hw k with hup | hdn
    · have hnd1 : ¬ (u (k + 1) = u k - 1 ∧ a - 1 ≤ u k) := by omega
      have hnd2 : ¬ (u (k + 1) = u k - 1 ∧ u k = a - 1) := by omega
      have hnd3 : ¬ (u (k + 1) = u k - 1 ∧ u k = a) := by omega
      rw [if_neg hnd1, if_neg hnd2, if_neg hnd3]
      by_cases hge : a ≤ u k
      · by_cases hwit : HasWitness u k
        · have hp1 : u (k + 1) = u k + 1 ∧ HasWitness u k ∧ a ≤ u k := ⟨hup, hwit, hge⟩
          have hp2 : ¬ (u (k + 1) = u k + 1 ∧ ¬ HasWitness u k ∧ a ≤ u k) := fun h => h.2.1 hwit
          rw [if_pos hp1, if_neg hp2]
          have hm1 : max a (u k) = u k := max_eq_right hge
          have hm2 : max a (u (k + 1)) = u k + 1 := by
            rw [hup]
            exact max_eq_right (by omega)
          omega
        · have hp1 : ¬ (u (k + 1) = u k + 1 ∧ HasWitness u k ∧ a ≤ u k) := fun h => hwit h.2.1
          have hp2 : u (k + 1) = u k + 1 ∧ ¬ HasWitness u k ∧ a ≤ u k := ⟨hup, hwit, hge⟩
          rw [if_neg hp1, if_pos hp2]
          have hm1 : max a (u k) = u k := max_eq_right hge
          have hm2 : max a (u (k + 1)) = u k + 1 := by
            rw [hup]
            exact max_eq_right (by omega)
          omega
      · have hp1 : ¬ (u (k + 1) = u k + 1 ∧ HasWitness u k ∧ a ≤ u k) := fun h => hge h.2.2
        have hp2 : ¬ (u (k + 1) = u k + 1 ∧ ¬ HasWitness u k ∧ a ≤ u k) := fun h => hge h.2.2
        rw [if_neg hp1, if_neg hp2]
        have hm1 : max a (u k) = a := max_eq_left (by omega)
        have hm2 : max a (u (k + 1)) = a := max_eq_left (by omega)
        omega
    · have hnu1 : ¬ (u (k + 1) = u k + 1 ∧ HasWitness u k ∧ a ≤ u k) := by omega
      have hnu2 : ¬ (u (k + 1) = u k + 1 ∧ ¬ HasWitness u k ∧ a ≤ u k) := by omega
      rw [if_neg hnu1, if_neg hnu2]
      by_cases hlt : u k < a - 1
      · have hd1 : ¬ (u (k + 1) = u k - 1 ∧ a - 1 ≤ u k) := by omega
        have hd2 : ¬ (u (k + 1) = u k - 1 ∧ u k = a - 1) := by omega
        have hd3 : ¬ (u (k + 1) = u k - 1 ∧ u k = a) := by omega
        rw [if_neg hd1, if_neg hd2, if_neg hd3]
        have hm1 : max a (u k) = a := max_eq_left (by omega)
        have hm2 : max a (u (k + 1)) = a := max_eq_left (by omega)
        omega
      · have hd1 : u (k + 1) = u k - 1 ∧ a - 1 ≤ u k := ⟨hdn, by omega⟩
        rw [if_pos hd1]
        by_cases heq1 : u k = a - 1
        · have hd2 : u (k + 1) = u k - 1 ∧ u k = a - 1 := ⟨hdn, heq1⟩
          have hd3 : ¬ (u (k + 1) = u k - 1 ∧ u k = a) := by omega
          rw [if_pos hd2, if_neg hd3]
          have hm1 : max a (u k) = a := max_eq_left (by omega)
          have hm2 : max a (u (k + 1)) = a := max_eq_left (by omega)
          omega
        · by_cases heq2 : u k = a
          · have hd2 : ¬ (u (k + 1) = u k - 1 ∧ u k = a - 1) := by omega
            have hd3 : u (k + 1) = u k - 1 ∧ u k = a := ⟨hdn, heq2⟩
            rw [if_neg hd2, if_pos hd3]
            have hm1 : max a (u k) = a := max_eq_left (by omega)
            have hm2 : max a (u (k + 1)) = a := max_eq_left (by omega)
            omega
          · have hd2 : ¬ (u (k + 1) = u k - 1 ∧ u k = a - 1) := by omega
            have hd3 : ¬ (u (k + 1) = u k - 1 ∧ u k = a) := by omega
            rw [if_neg hd2, if_neg hd3]
            have hm1 : max a (u k) = u k := max_eq_right (by omega)
            have hm2 : max a (u (k + 1)) = u k - 1 := by
              rw [hdn]
              exact max_eq_right (by omega)
            omega

lemma phi_telescoping (u : ℕ → ℤ) (hw : IsWalk u) (n : ℕ) (bal : W u n = D u n)
    (a : ℤ) (ha : a ≤ u n) :
    let R := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t
    let B := (Finset.range n).filter fun d => u (d + 1) = u d - 1
    let U := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ ¬ HasWitness u t
    let Φ := fun z : ℤ =>
      ((B.filter fun d => u d + 1 < z).card : ℤ) - (R.filter fun t => u t < z).card
    ((U.filter fun t => a ≤ u t).card : ℤ) +
      (B.filter fun d => u d = a - 1).card + (B.filter fun d => u d = a).card + Φ a =
      u n - max a (u 0) := by
  intro R B U Φ
  have hbud := upper_budget_identity u hw a n
  have hmax : max a (u n) = u n := max_eq_right ha
  rw [hmax] at hbud
  have hBup : ((Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ a - 1 ≤ u d) =
      B.filter (fun d => ¬ u d + 1 < a) := by
    ext d
    simp only [B, Finset.mem_filter]
    exact ⟨fun ⟨hd, hdn, hge⟩ => ⟨⟨hd, hdn⟩, by omega⟩,
           fun ⟨⟨hd, hdn⟩, hge⟩ => ⟨hd, hdn, by omega⟩⟩
  have hRup : ((Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t ∧ a ≤ u t) =
      R.filter (fun t => ¬ u t < a) := by
    ext t
    simp only [R, Finset.mem_filter]
    exact ⟨fun ⟨ht, hup, hwit, hge⟩ => ⟨⟨ht, hup, hwit⟩, by omega⟩,
           fun ⟨⟨ht, hup, hwit⟩, hge⟩ => ⟨ht, hup, hwit, by omega⟩⟩
  have hUup : ((Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ ¬ HasWitness u t ∧ a ≤ u t) =
      U.filter (fun t => a ≤ u t) := by
    ext t
    simp only [U, Finset.mem_filter]
    tauto
  have hBa1 : ((Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ u d = a - 1) =
      B.filter (fun d => u d = a - 1) := by
    ext d
    simp only [B, Finset.mem_filter]
    tauto
  have hBa0 : ((Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ u d = a) =
      B.filter (fun d => u d = a) := by
    ext d
    simp only [B, Finset.mem_filter]
    tauto
  rw [hBup, hRup, hUup, hBa1, hBa0] at hbud
  have hRsplit := Finset.card_filter_add_card_filter_not (s := R) (fun t => u t < a)
  have hBsplit := Finset.card_filter_add_card_filter_not (s := B) (fun d => u d + 1 < a)
  have hbal : R.card = B.card := bal
  dsimp only [Φ]
  omega

lemma phi_succ_diff (u : ℕ → ℤ) (n : ℕ) (a : ℤ) :
    let R := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t
    let B := (Finset.range n).filter fun d => u (d + 1) = u d - 1
    let Φ := fun z : ℤ =>
      ((B.filter fun d => u d + 1 < z).card : ℤ) - (R.filter fun t => u t < z).card
    Φ a - Φ (a + 1) =
      ((R.filter fun t => u t = a).card : ℤ) - ((B.filter fun d => u d = a - 1).card : ℤ) := by
  intro R B Φ
  have hB : (B.filter fun d => u d + 1 < a + 1).card =
      (B.filter fun d => u d + 1 < a).card + (B.filter fun d => u d = a - 1).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := B.filter fun d => u d + 1 < a + 1) (fun d => u d + 1 < a)
    have h1 : (B.filter fun d => u d + 1 < a + 1).filter (fun d => u d + 1 < a) =
        B.filter (fun d => u d + 1 < a) := by
      ext d; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hd, _⟩, h⟩ => ⟨hd, h⟩, fun ⟨hd, h⟩ => ⟨⟨hd, by omega⟩, h⟩⟩
    have h2 : (B.filter fun d => u d + 1 < a + 1).filter (fun d => ¬ u d + 1 < a) =
        B.filter (fun d => u d = a - 1) := by
      ext d; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hd, h1⟩, h2⟩ => ⟨hd, by omega⟩, fun ⟨hd, h⟩ => ⟨⟨hd, by omega⟩, by omega⟩⟩
    rw [h1, h2] at hsplit
    exact hsplit.symm
  have hR : (R.filter fun t => u t < a + 1).card =
      (R.filter fun t => u t < a).card + (R.filter fun t => u t = a).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := R.filter fun t => u t < a + 1) (fun t => u t < a)
    have h1 : (R.filter fun t => u t < a + 1).filter (fun t => u t < a) =
        R.filter (fun t => u t < a) := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ht, _⟩, h⟩ => ⟨ht, h⟩, fun ⟨ht, h⟩ => ⟨⟨ht, by omega⟩, h⟩⟩
    have h2 : (R.filter fun t => u t < a + 1).filter (fun t => ¬ u t < a) =
        R.filter (fun t => u t = a) := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨ht, h1⟩, h2⟩ => ⟨ht, by omega⟩, fun ⟨ht, h⟩ => ⟨⟨ht, by omega⟩, by omega⟩⟩
    rw [h1, h2] at hsplit
    exact hsplit.symm
  dsimp only [Φ]
  omega

lemma witness_implies_earlier_descent {u : ℕ → ℤ} (hw : IsWalk u) {s t : ℕ}
    (hst : s < t) (hwit : WitnessCond u s t) :
    ∃ d, s ≤ d ∧ d < t ∧ u (d + 1) = u d - 1 ∧ u d = u s := by
  have hex : ∃ j, s ≤ j ∧ j < t ∧ u j < u s := by
    by_contra h
    have hge : ∀ j ∈ Finset.Ico s t, 0 ≤ u j - u s := by
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      by_contra hlt
      exact h ⟨j, h1, h2, by omega⟩
    have hnn := Finset.sum_nonneg hge
    have htot := hwit.2
    omega
  obtain ⟨j0, hj0s, hj0t, hj0lt⟩ := hex
  let L := (Finset.Ico s t).filter fun j => u j < u s
  have hne : L.Nonempty :=
    ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj0s, hj0t⟩, hj0lt⟩⟩
  let k := L.min' hne
  have hkL : k ∈ L := L.min'_mem hne
  obtain ⟨hkIco, hklt⟩ := Finset.mem_filter.mp hkL
  obtain ⟨hsk, hkt⟩ := Finset.mem_Ico.mp hkIco
  have hklt : u k < u s := hklt
  have hsk' : s < k := by
    by_contra h
    have hks : k = s := by omega
    rw [hks] at hklt
    omega
  have hk1_ge : u s ≤ u (k - 1) := by
    by_contra h
    have hmem : k - 1 ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    have := L.min'_le _ hmem
    omega
  have hwk := hw (k - 1)
  rw [Nat.sub_add_cancel (by omega)] at hwk
  refine ⟨k - 1, by omega, by omega, ?_, by omega⟩
  rw [Nat.sub_add_cancel (by omega)]
  omega

lemma cut_boundary_multiplicity {u : ℕ → ℤ} (hw : IsWalk u) {n : ℕ} {a : ℤ}
    (ha_lt : a < u n)
    (hhigh :
      let R := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t
      let B := (Finset.range n).filter fun d => u (d + 1) = u d - 1
      let Φ := fun z : ℤ =>
        ((B.filter fun d => u d + 1 < z).card : ℤ) - (R.filter fun t => u t < z).card
      ∀ z, a < z → z ≤ u n → Φ z < Φ a) :
    let R := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ HasWitness u t
    let B := (Finset.range n).filter fun d => u (d + 1) = u d - 1
    1 ≤ (B.filter fun d => u d = a - 1).card ∧
      (B.filter fun d => u d = a - 1).card < (R.filter fun t => u t = a).card := by
  intro R B
  have hlt := hhigh (a + 1) (by omega) (by omega)
  have hdiff := phi_succ_diff u n a
  have hBR : (B.filter fun d => u d = a - 1).card < (R.filter fun t => u t = a).card := by
    dsimp only [R, B] at hlt hdiff ⊢
    omega
  have hRpos : 0 < (R.filter fun t => u t = a).card := by omega
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp hRpos
  obtain ⟨ht0R, ht0a⟩ := Finset.mem_filter.mp ht0
  obtain ⟨ht0rng, _, hwit0⟩ := Finset.mem_filter.mp ht0R
  have ht0lt : t0 < n := Finset.mem_range.mp ht0rng
  obtain ⟨s0, hs0lt, hs0w⟩ := hwit0
  obtain ⟨d0, _, hd0lt, hd0dn, hd0u⟩ := witness_implies_earlier_descent hw hs0lt hs0w
  have hd0mem : d0 ∈ B.filter fun d => u d = a - 1 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd0dn⟩, ?_⟩
    have := hs0w.1
    omega
  exact ⟨Finset.card_pos.mpr ⟨d0, hd0mem⟩, hBR⟩

/-! ### Section 2: Quadratic descent-height area identity -/

lemma quadratic_descent_area (u : ℕ → ℤ) (hw : IsWalk u) (p : ℤ) {s t : ℕ} (hst : s ≤ t) :
    2 * (∑ i ∈ Finset.Ico s t, (u i - p)) =
      ((u t - p) * (u t - p - 1) - (u s - p) * (u s - p - 1)) +
      2 * (∑ d ∈ (Finset.Ico s t).filter (fun d => u (d + 1) = u d - 1),
        (2 * (u d - p) - 1)) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ k hsk ih =>
    rw [Finset.sum_Ico_succ_top hsk]
    have hIco : Finset.Ico s (k + 1) = insert k (Finset.Ico s k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hfresh : k ∉ (Finset.Ico s k).filter (fun d => u (d + 1) = u d - 1) := by
      intro hmem
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).2
      omega
    rw [hIco, Finset.filter_insert]
    rcases hw k with hup | hdn
    · have hnd : ¬ u (k + 1) = u k - 1 := by omega
      rw [if_neg hnd, hup]
      have hq : (u k + 1 - p) * (u k + 1 - p - 1) - (u k - p) * (u k - p - 1) =
          2 * (u k - p) := by ring
      linarith
    · rw [if_pos hdn, Finset.sum_insert hfresh, hdn]
      have hq : (u k - 1 - p) * (u k - 1 - p - 1) - (u k - p) * (u k - p - 1) =
          -2 * (u k - p) + 2 := by ring
      linarith

lemma witness_descent_area {u : ℕ → ℤ} (hw : IsWalk u) {s t : ℕ}
    (hst : s ≤ t) (hwit : WitnessCond u s t) :
    ∑ d ∈ (Finset.Ico s t).filter (fun d => u (d + 1) = u d - 1),
      (2 * (u d - u s) - 1) = -1 := by
  have h := quadratic_descent_area u hw (u s) hst
  have h1 : u t = u s + 1 := hwit.1
  have h2 : ∑ i ∈ Finset.Ico s t, (u i - u s) = -1 := hwit.2
  rw [h1, h2] at h
  have hq : (u s + 1 - u s) * (u s + 1 - u s - 1) - (u s - u s) * (u s - u s - 1) = 0 := by ring
  linarith

/-! ### Section 3: Refined local matching for shallow rises with area in {-1, -2} -/

lemma sum_Ico_step (u : ℕ → ℤ) (p : ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a (b + 1), (u i - p) =
      (∑ i ∈ Finset.Ico a b, (u i - p)) + (u b - p) :=
  Finset.sum_Ico_succ_top hab (fun i => u i - p)

lemma sum_Ico_step2 (u : ℕ → ℤ) (p : ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a (b + 2), (u i - p) =
      (∑ i ∈ Finset.Ico a b, (u i - p)) + (u b - p) + (u (b + 1) - p) := by
  rw [show b + 2 = (b + 1) + 1 by omega, sum_Ico_step u p (by omega), sum_Ico_step u p hab]

lemma good_reset {u : ℕ → ℤ} (hw : IsWalk u) {s t i b : ℕ}
    (hst : s < t) (hwit : WitnessCond u s t)
    (hgood : ∀ i' j', s ≤ i' → i' ≤ j' → j' < t → u i' = u s + 2 → u s - 1 ≤ u j')
    (hsi : s ≤ i) (hib : i < b) (hbt : b < t)
    (hi : u i = u s + 2) (hb : 1 ≤ ∑ k ∈ Finset.Ico s b, (u k - u s)) :
    ∃ r, b < r ∧ r < t ∧ WitnessCond u r t ∧
      ∀ i' j', r ≤ i' → i' ≤ j' → j' < t → u i' = u r + 2 → u r - 1 ≤ u j' := by
  classical
  have hlow : ∀ j, i ≤ j → j < t → u s - 1 ≤ u j := fun j hij hjt => hgood i j hsi hij hjt hi
  have htot : ∑ k ∈ Finset.Ico s t, (u k - u s) = -1 := hwit.2
  let Z := (Finset.Icc b t).filter fun r => ∑ k ∈ Finset.Ico s r, (u k - u s) ≤ 0
  have htZ : t ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbt.le, le_rfl⟩, by omega⟩
  have hZne : Z.Nonempty := ⟨t, htZ⟩
  let r := Z.min' hZne
  have hrZ : r ∈ Z := Z.min'_mem hZne
  obtain ⟨hrIcc, hrle⟩ := Finset.mem_filter.mp hrZ
  obtain ⟨hbr, hrt⟩ := Finset.mem_Icc.mp hrIcc
  have hrle : ∑ k ∈ Finset.Ico s r, (u k - u s) ≤ 0 := hrle
  have hbr' : b < r := by
    by_contra h
    have hrb : r = b := by omega
    rw [hrb] at hrle
    omega
  have hr1_pos : 1 ≤ ∑ k ∈ Finset.Ico s (r - 1), (u k - u s) := by
    by_contra h
    have hmem : r - 1 ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have := Z.min'_le _ hmem
    omega
  have hstep : ∑ k ∈ Finset.Ico s r, (u k - u s) =
      (∑ k ∈ Finset.Ico s (r - 1), (u k - u s)) + (u (r - 1) - u s) := by
    have := sum_Ico_step u (u s) (a := s) (b := r - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hlow_r1 : u s - 1 ≤ u (r - 1) := hlow (r - 1) (by omega) (by omega)
  have hr0 : ∑ k ∈ Finset.Ico s r, (u k - u s) = 0 := by omega
  have hr1_eq : u (r - 1) = u s - 1 := by omega
  have hrt' : r < t := by
    by_contra h
    have hreq : r = t := by omega
    rw [hreq] at hr0
    omega
  have hlow_r : u s - 1 ≤ u r := hlow r (by omega) hrt'
  have hur : u r = u s := by
    have := hw (r - 1)
    rw [Nat.sub_add_cancel (by omega)] at this
    omega
  have hsum_rt : ∑ k ∈ Finset.Ico r t, (u k - u s) = -1 := by
    have := Finset.sum_Ico_consecutive (fun k => u k - u s) (by omega : s ≤ r) hrt'.le
    omega
  refine ⟨r, hbr', hrt', ⟨by rw [hur]; exact hwit.1, by rw [hur]; exact hsum_rt⟩, ?_⟩
  intro i' j' hi' hij' hj' heq
  rw [hur] at heq ⊢
  exact hgood i' j' (by omega) hij' hj' heq

lemma exists_max_good {u : ℕ → ℤ} {t : ℕ}
    (h : ∃ s < t, WitnessCond u s t ∧
      ∀ i j, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j) :
    ∃ s < t, WitnessCond u s t ∧
      (∀ i j, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j) ∧
      ∀ s' < t, WitnessCond u s' t →
        (∀ i j, s' ≤ i → i ≤ j → j < t → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s := by
  classical
  obtain ⟨s0, hs0lt, hs0w, hs0g⟩ := h
  let S := (Finset.range t).filter fun s =>
    WitnessCond u s t ∧ ∀ i j, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j
  have hne : S.Nonempty :=
    ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs0lt, hs0w, hs0g⟩⟩
  let s := S.max' hne
  obtain ⟨hsrng, hsw, hsg⟩ := Finset.mem_filter.mp (S.max'_mem hne)
  refine ⟨s, Finset.mem_range.mp hsrng, hsw, hsg, ?_⟩
  intro s' hs'lt hs'w hs'g
  exact S.le_max' s' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs'lt, hs'w, hs'g⟩)

lemma max_good_inj {u : ℕ → ℤ} (hw : IsWalk u) {s t1 t2 : ℕ}
    (up1 : u (t1 + 1) = u t1 + 1) (up2 : u (t2 + 1) = u t2 + 1)
    (hs1 : s < t1) (hw1 : WitnessCond u s t1)
    (hg1 : ∀ i j, s ≤ i → i ≤ j → j < t1 → u i = u s + 2 → u s - 1 ≤ u j)
    (hs2 : s < t2) (hw2 : WitnessCond u s t2)
    (hg2 : ∀ i j, s ≤ i → i ≤ j → j < t2 → u i = u s + 2 → u s - 1 ≤ u j)
    (hmax1 : ∀ s' < t1, WitnessCond u s' t1 →
      (∀ i j, s' ≤ i → i ≤ j → j < t1 → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s)
    (hmax2 : ∀ s' < t2, WitnessCond u s' t2 →
      (∀ i j, s' ≤ i → i ≤ j → j < t2 → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s) :
    t1 = t2 := by
  have aux : ∀ {a b : ℕ}, u (a + 1) = u a + 1 →
      s < a → WitnessCond u s a →
      s < b → WitnessCond u s b →
      (∀ i j, s ≤ i → i ≤ j → j < b → u i = u s + 2 → u s - 1 ≤ u j) →
      (∀ s' < b, WitnessCond u s' b →
        (∀ i j, s' ≤ i → i ≤ j → j < b → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s) →
      a < b → False := by
    intro a b upa hsa hwa hsb hwb hgb hmaxb hab
    have hua : u a = u s + 1 := hwa.1
    have hub : u b = u s + 1 := hwb.1
    have ha1 : u (a + 1) = u s + 2 := by omega
    have ha1b : a + 1 < b := by
      by_contra h
      have heq : a + 1 = b := by omega
      rw [heq] at ha1; omega
    have hsum2 : ∑ k ∈ Finset.Ico s (a + 2), (u k - u s) = 2 := by
      have := sum_Ico_step2 u (u s) hsa.le
      have hta := hwa.2
      omega
    have ha2b : a + 2 < b := by
      by_contra h
      have heq : a + 2 = b := by omega
      have htb := hwb.2
      rw [heq] at hsum2; omega
    obtain ⟨r, hr1, hrt, hrw, hrg⟩ :=
      good_reset hw (i := a + 1) (b := a + 2) hsb hwb hgb (by omega) (by omega) ha2b ha1 (by omega)
    have := hmaxb r hrt hrw hrg
    omega
  rcases lt_trichotomy t1 t2 with h | h | h
  · exact (aux up1 hs1 hw1 hs2 hw2 hg2 hmax2 h).elim
  · exact h
  · exact (aux up2 hs2 hw2 hs1 hw1 hg1 hmax1 h).elim

lemma zigzag_of_max_good {u : ℕ → ℤ} (hw : IsWalk u) {s t : ℕ}
    (hst : s < t) (hwit : WitnessCond u s t)
    (hgood : ∀ i j, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j)
    (hmax : ∀ s' < t, WitnessCond u s' t →
      (∀ i j, s' ≤ i → i ≤ j → j < t → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s) :
    ∃ m : ℕ, s + 2 * m + 1 < t ∧
      u (s + 2 * m + 1) = u s - 1 ∧
      (∀ j ≤ m, u (s + 2 * j) = u s) ∧
      (∀ j < m, u (s + 2 * j + 1) = u s + 1) := by
  classical
  obtain ⟨d0, hd0s, hd0t, hd0dn, hd0u⟩ := witness_implies_earlier_descent hw hst hwit
  let N := (Finset.Ico (s + 1) t).filter fun j => u j = u s - 1
  have hd01t : d0 + 1 < t := by
    by_contra h
    have heq : d0 + 1 = t := by omega
    have := hwit.1
    rw [heq] at hd0dn; omega
  have hNne : N.Nonempty :=
    ⟨d0 + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hd01t⟩, by omega⟩⟩
  let k := N.min' hNne
  have hkN : k ∈ N := N.min'_mem hNne
  obtain ⟨hkIco, hkeq⟩ := Finset.mem_filter.mp hkN
  obtain ⟨hsk1, hkt⟩ := Finset.mem_Ico.mp hkIco
  have hkeq : u k = u s - 1 := hkeq
  have hge : ∀ j, s ≤ j → j < k → u s ≤ u j := by
    intro j hsj hjk
    induction j, hsj using Nat.le_induction with
    | base => exact le_rfl
    | succ r hsr ih =>
      have ihr := ih (by omega)
      have hwr := hw r
      have hne' : u (r + 1) ≠ u s - 1 := by
        intro heq
        have hmem : r + 1 ∈ N :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heq⟩
        have := N.min'_le _ hmem
        omega
      omega
  have hno2 : ∀ j, s ≤ j → j < k → u j ≠ u s + 2 := by
    intro j hsj hjk heq
    have hnn : 0 ≤ ∑ r ∈ Finset.Ico s j, (u r - u s) :=
      Finset.sum_nonneg fun r hr => by
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
        have := hge r h1 (by omega)
        omega
    have hst1 := sum_Ico_step u (u s) hsj
    obtain ⟨r, hr1, hrt, hrw, hrg⟩ :=
      good_reset hw (i := j) (b := j + 1) hst hwit hgood hsj (by omega) (by omega) heq (by omega)
    have := hmax r hrt hrw hrg
    omega
  have hband : ∀ j, s ≤ j → j < k → u j = u s ∨ u j = u s + 1 := by
    intro j hsj hjk
    induction j, hsj using Nat.le_induction with
    | base => exact Or.inl rfl
    | succ r hsr ih =>
      have ihr := ih (by omega)
      have hwr := hw r
      have hge' := hge (r + 1) (by omega) hjk
      have hne2 := hno2 (r + 1) (by omega) hjk
      omega
  have halt : ∀ d, s + d < k →
      (d % 2 = 0 → u (s + d) = u s) ∧ (d % 2 = 1 → u (s + d) = u s + 1) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hd' := ih (by omega)
      have hwd := hw (s + d)
      have hband' := hband (s + d + 1) (by omega) (by omega)
      rw [show s + (d + 1) = s + d + 1 by omega]
      by_cases hp : d % 2 = 0
      · have hprev := hd'.1 hp
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hprev := hd'.2 (by omega)
        exact ⟨fun _ => by omega, fun _ => by omega⟩
  have hk1_eq : u (k - 1) = u s := by
    have := hband (k - 1) (by omega) (by omega)
    have hwk := hw (k - 1)
    rw [Nat.sub_add_cancel (by omega)] at hwk
    omega
  have heven : (k - 1 - s) % 2 = 0 := by
    have h := halt (k - 1 - s) (by omega)
    rw [show s + (k - 1 - s) = k - 1 by omega] at h
    by_contra hodd
    have := h.2 (by omega)
    omega
  let m := (k - 1 - s) / 2
  have hk_eq : k = s + 2 * m + 1 := by omega
  refine ⟨m, by omega, by rwa [← hk_eq], ?_, ?_⟩
  · intro j hjm
    exact (halt (2 * j) (by omega)).1 (by omega)
  · intro j hjm
    exact (halt (2 * j + 1) (by omega)).2 (by omega)

lemma spacing_pos_one {u : ℕ → ℤ} (hw : IsWalk u) {s1 t1 s2 t2 : ℕ}
    (up1 : u (t1 + 1) = u t1 + 1) (up2 : u (t2 + 1) = u t2 + 1)
    (hs1 : s1 < t1) (hw1 : WitnessCond u s1 t1)
    (hg1 : ∀ i j, s1 ≤ i → i ≤ j → j < t1 → u i = u s1 + 2 → u s1 - 1 ≤ u j)
    (hmax1 : ∀ s' < t1, WitnessCond u s' t1 →
      (∀ i j, s' ≤ i → i ≤ j → j < t1 → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s1)
    (hs2 : s2 < t2) (hw2 : WitnessCond u s2 t2)
    (hg2 : ∀ i j, s2 ≤ i → i ≤ j → j < t2 → u i = u s2 + 2 → u s2 - 1 ≤ u j)
    (hmax2 : ∀ s' < t2, WitnessCond u s' t2 →
      (∀ i j, s' ≤ i → i ≤ j → j < t2 → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s2)
    (hs12 : s1 < s2) (hs2t1 : s2 < t1) (hlev : u s1 = u s2)
    (hsum : ∑ k ∈ Finset.Ico s1 s2, (u k - u s1) = 1) : False := by
  have hu1 : u t1 = u s1 + 1 := hw1.1
  have hu2 : u t2 = u s1 + 1 := by rw [hw2.1, ← hlev]
  have hup1 : u (t1 + 1) = u s1 + 2 := by omega
  have hup2 : u (t2 + 1) = u s1 + 2 := by omega
  have htot1 : ∑ k ∈ Finset.Ico s1 t1, (u k - u s1) = -1 := hw1.2
  have htot2 : ∑ k ∈ Finset.Ico s2 t2, (u k - u s1) = -1 := by rw [hlev]; exact hw2.2
  rcases lt_trichotomy t1 t2 with ht12 | heq | ht21
  · have hst1 : ∑ k ∈ Finset.Ico s2 t1, (u k - u s1) = -2 := by
      have := Finset.sum_Ico_consecutive (fun k => u k - u s1) hs12.le hs2t1.le
      omega
    have hst1_2 : ∑ k ∈ Finset.Ico s2 (t1 + 2), (u k - u s1) = 1 := by
      have := sum_Ico_step2 u (u s1) hs2t1.le
      omega
    have ht12_1 : t1 + 1 < t2 := by
      by_contra h
      have he : t1 + 1 = t2 := by omega
      rw [he] at hup1; omega
    have ht12_2 : t1 + 2 < t2 := by
      by_contra h
      have he : t1 + 2 = t2 := by omega
      rw [he] at hst1_2; omega
    have hpos : 1 ≤ ∑ k ∈ Finset.Ico s2 (t1 + 2), (u k - u s2) := by rw [← hlev]; omega
    obtain ⟨r, hr1, hrt, hrw, hrg⟩ :=
      good_reset hw (i := t1 + 1) (b := t1 + 2) hs2 hw2 hg2 (by omega) (by omega) ht12_2
        (by rw [← hlev]; exact hup1) hpos
    have := hmax2 r hrt hrw hrg
    omega
  · rw [← heq] at hs2 hw2 hg2
    have := hmax1 s2 hs2 hw2 hg2
    omega
  · have hst2 : ∑ k ∈ Finset.Ico s1 t2, (u k - u s1) = 0 := by
      have := Finset.sum_Ico_consecutive (fun k => u k - u s1) hs12.le hs2.le
      omega
    have hst2_2 : ∑ k ∈ Finset.Ico s1 (t2 + 2), (u k - u s1) = 3 := by
      have := sum_Ico_step2 u (u s1) (by omega : s1 ≤ t2)
      omega
    have ht21_1 : t2 + 1 < t1 := by
      by_contra h
      have he : t2 + 1 = t1 := by omega
      rw [he] at hup2; omega
    have ht21_2 : t2 + 2 < t1 := by
      by_contra h
      have he : t2 + 2 = t1 := by omega
      rw [he] at hst2_2; omega
    obtain ⟨r, hr1, hrt, hrw, hrg⟩ :=
      good_reset hw (i := t2 + 1) (b := t2 + 2) hs1 hw1 hg1 (by omega) (by omega) ht21_2 hup2 (by omega)
    have := hmax1 r hrt hrw hrg
    omega

lemma spacing_neg_one {u : ℕ → ℤ} (hw : IsWalk u) {s1 t1 s2 t2 : ℕ}
    (up1 : u (t1 + 1) = u t1 + 1) (up2 : u (t2 + 1) = u t2 + 1)
    (hs1 : s1 < t1) (hw1 : WitnessCond u s1 t1)
    (hg1 : ∀ i j, s1 ≤ i → i ≤ j → j < t1 → u i = u s1 + 2 → u s1 - 1 ≤ u j)
    (hmax1 : ∀ s' < t1, WitnessCond u s' t1 →
      (∀ i j, s' ≤ i → i ≤ j → j < t1 → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s1)
    (hs2 : s2 < t2) (hw2 : WitnessCond u s2 t2)
    (hg2 : ∀ i j, s2 ≤ i → i ≤ j → j < t2 → u i = u s2 + 2 → u s2 - 1 ≤ u j)
    (hmax2 : ∀ s' < t2, WitnessCond u s' t2 →
      (∀ i j, s' ≤ i → i ≤ j → j < t2 → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s2)
    (hs12 : s1 < s2) (hs2t1 : s2 < t1) (hlev : u s1 = u s2)
    (hsum : ∑ k ∈ Finset.Ico s1 s2, (u k - u s1) = -1) : False := by
  have hu1 : u t1 = u s1 + 1 := hw1.1
  have hu2 : u t2 = u s1 + 1 := by rw [hw2.1, ← hlev]
  have hup1 : u (t1 + 1) = u s1 + 2 := by omega
  have hup2 : u (t2 + 1) = u s1 + 2 := by omega
  have htot1 : ∑ k ∈ Finset.Ico s1 t1, (u k - u s1) = -1 := hw1.2
  have htot2 : ∑ k ∈ Finset.Ico s2 t2, (u k - u s1) = -1 := by rw [hlev]; exact hw2.2
  rcases lt_trichotomy t1 t2 with ht12 | heq | ht21
  · have hst1 : ∑ k ∈ Finset.Ico s2 t1, (u k - u s1) = 0 := by
      have := Finset.sum_Ico_consecutive (fun k => u k - u s1) hs12.le hs2t1.le
      omega
    have hst1_2 : ∑ k ∈ Finset.Ico s2 (t1 + 2), (u k - u s1) = 3 := by
      have := sum_Ico_step2 u (u s1) hs2t1.le
      omega
    have ht12_1 : t1 + 1 < t2 := by
      by_contra h
      have he : t1 + 1 = t2 := by omega
      rw [he] at hup1; omega
    have ht12_2 : t1 + 2 < t2 := by
      by_contra h
      have he : t1 + 2 = t2 := by omega
      rw [he] at hst1_2; omega
    have hpos : 1 ≤ ∑ k ∈ Finset.Ico s2 (t1 + 2), (u k - u s2) := by rw [← hlev]; omega
    obtain ⟨r, hr1, hrt, hrw, hrg⟩ :=
      good_reset hw (i := t1 + 1) (b := t1 + 2) hs2 hw2 hg2 (by omega) (by omega) ht12_2
        (by rw [← hlev]; exact hup1) hpos
    have := hmax2 r hrt hrw hrg
    omega
  · rw [← heq] at hs2 hw2 hg2
    have := hmax1 s2 hs2 hw2 hg2
    omega
  · have hst2 : ∑ k ∈ Finset.Ico s1 t2, (u k - u s1) = -2 := by
      have := Finset.sum_Ico_consecutive (fun k => u k - u s1) hs12.le hs2.le
      omega
    have hst2_2 : ∑ k ∈ Finset.Ico s1 (t2 + 2), (u k - u s1) = 1 := by
      have := sum_Ico_step2 u (u s1) (by omega : s1 ≤ t2)
      omega
    have ht21_1 : t2 + 1 < t1 := by
      by_contra h
      have he : t2 + 1 = t1 := by omega
      rw [he] at hup2; omega
    have ht21_2 : t2 + 2 < t1 := by
      by_contra h
      have he : t2 + 2 = t1 := by omega
      rw [he] at hst2_2; omega
    obtain ⟨r, hr1, hrt, hrw, hrg⟩ :=
      good_reset hw (i := t2 + 1) (b := t2 + 2) hs1 hw1 hg1 (by omega) (by omega) ht21_2 hup2 (by omega)
    have := hmax1 r hrt hrw hrg
    omega

lemma shallow_area_matching {u : ℕ → ℤ} (hw : IsWalk u) (T : Finset ℕ)
    (hT : ∀ t ∈ T, u (t + 1) = u t + 1 ∧
      ∃ s < t, WitnessCond u s t ∧
        ∀ i j : ℕ, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j) :
    ∃ f : ℕ → ℕ, Set.InjOn f (T : Set ℕ) ∧
      ∀ t ∈ T, f t < t ∧ u (f t + 1) = u (f t) - 1 ∧
        (u t = u (f t) ∨ u t = u (f t) + 1) ∧
        (∑ i ∈ Finset.Ico (f t) t, (u i - (u t - 1)) = -1 ∨
         ∑ i ∈ Finset.Ico (f t) t, (u i - (u t - 1)) = -2) ∧
        ∀ i j : ℕ, f t ≤ i → i ≤ j → j < t → u i = u t + 1 → u t - 2 ≤ u j := by
  classical
  have hmax_ex : ∀ t ∈ T, ∃ s < t, WitnessCond u s t ∧
      (∀ i j, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j) ∧
      ∀ s' < t, WitnessCond u s' t →
        (∀ i j, s' ≤ i → i ≤ j → j < t → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ s :=
    fun t ht => exists_max_good (hT t ht).2
  let sw : ℕ → ℕ := fun t => if ht : t ∈ T then (hmax_ex t ht).choose else 0
  have hsw_lt : ∀ t ∈ T, sw t < t := fun t ht => by
    simp only [sw, dif_pos ht]; exact (hmax_ex t ht).choose_spec.1
  have hsw_wit : ∀ t ∈ T, WitnessCond u (sw t) t := fun t ht => by
    simp only [sw, dif_pos ht]; exact (hmax_ex t ht).choose_spec.2.1
  have hsw_good : ∀ t ∈ T,
      ∀ i j, sw t ≤ i → i ≤ j → j < t → u i = u (sw t) + 2 → u (sw t) - 1 ≤ u j := fun t ht => by
    simp only [sw, dif_pos ht]; exact (hmax_ex t ht).choose_spec.2.2.1
  have hsw_max : ∀ t ∈ T, ∀ s' < t, WitnessCond u s' t →
      (∀ i j, s' ≤ i → i ≤ j → j < t → u i = u s' + 2 → u s' - 1 ≤ u j) → s' ≤ sw t := fun t ht => by
    simp only [sw, dif_pos ht]; exact (hmax_ex t ht).choose_spec.2.2.2
  have hsw_inj : Set.InjOn sw (T : Set ℕ) := fun t1 ht1 t2 ht2 heq =>
    max_good_inj hw (hT t1 ht1).1 (hT t2 ht2).1
      (hsw_lt t1 ht1) (hsw_wit t1 ht1) (hsw_good t1 ht1)
      (by rw [heq]; exact hsw_lt t2 ht2)
      (by rw [heq]; exact hsw_wit t2 ht2)
      (by rw [heq]; exact hsw_good t2 ht2)
      (hsw_max t1 ht1)
      (fun s' hs' hsw' hsg' => by rw [heq]; exact hsw_max t2 ht2 s' hs' hsw' hsg')
  have hzz : ∀ t ∈ T, ∃ m : ℕ, sw t + 2 * m + 1 < t ∧
      u (sw t + 2 * m + 1) = u (sw t) - 1 ∧
      (∀ j ≤ m, u (sw t + 2 * j) = u (sw t)) ∧
      (∀ j < m, u (sw t + 2 * j + 1) = u (sw t) + 1) :=
    fun t ht => zigzag_of_max_good hw (hsw_lt t ht) (hsw_wit t ht) (hsw_good t ht) (hsw_max t ht)
  let mw : ℕ → ℕ := fun t => if ht : t ∈ T then (hzz t ht).choose else 0
  have hmw_lt : ∀ t ∈ T, sw t + 2 * mw t + 1 < t := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.1
  have hmw_end : ∀ t ∈ T, u (sw t + 2 * mw t + 1) = u (sw t) - 1 := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.2.1
  have hmw_even : ∀ t ∈ T, ∀ j ≤ mw t, u (sw t + 2 * j) = u (sw t) := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.2.2.1
  have hmw_odd : ∀ t ∈ T, ∀ j < mw t, u (sw t + 2 * j + 1) = u (sw t) + 1 := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.2.2.2
  let TD : Finset ℕ := T.filter fun t => mw t = 0
  let sD : Finset ℕ := TD.image sw
  let f : ℕ → ℕ := fun t =>
    if mw t = 0 then sw t
    else if mw t = 1 then sw t + 2
    else if sw t + 1 ∈ sD then sw t + 3
    else sw t + 1
  have hf_not_sD : ∀ t ∈ T, mw t ≠ 0 → f t ∉ sD := by
    intro t ht hm0 hmem
    obtain ⟨t', ht'D, hsw_eq⟩ := Finset.mem_image.mp hmem
    obtain ⟨ht'T, hm'0⟩ := Finset.mem_filter.mp ht'D
    dsimp only [f] at hsw_eq
    rw [if_neg hm0] at hsw_eq
    by_cases hm1 : mw t = 1
    · rw [if_pos hm1] at hsw_eq
      have hlev : u (sw t) = u (sw t') := by
        rw [hsw_eq, show sw t + 2 = sw t + 2 * 1 by omega]
        exact (hmw_even t ht 1 (by omega)).symm
      have hsum : ∑ k ∈ Finset.Ico (sw t) (sw t'), (u k - u (sw t)) = 1 := by
        rw [hsw_eq, sum_Ico_step2 u (u (sw t)) le_rfl]
        have ho : u (sw t + 1) = u (sw t) + 1 := by
          rw [show sw t + 1 = sw t + 2 * 0 + 1 by omega]
          exact hmw_odd t ht 0 (by omega)
        simp only [Finset.Ico_self, Finset.sum_empty]
        omega
      have hlt_t : sw t' < t := by have := hmw_lt t ht; omega
      exact spacing_pos_one hw (hT t ht).1 (hT t' ht'T).1
        (hsw_lt t ht) (hsw_wit t ht) (hsw_good t ht) (hsw_max t ht)
        (hsw_lt t' ht'T) (hsw_wit t' ht'T) (hsw_good t' ht'T) (hsw_max t' ht'T)
        (by omega) hlt_t hlev hsum
    · rw [if_neg hm1] at hsw_eq
      by_cases h1 : sw t + 1 ∈ sD
      · rw [if_pos h1] at hsw_eq
        obtain ⟨t'', ht''D, hsw_eq''⟩ := Finset.mem_image.mp h1
        obtain ⟨ht''T, hm''0⟩ := Finset.mem_filter.mp ht''D
        have hlev1 : u (sw t'') = u (sw t) + 1 := by
          rw [hsw_eq'', show sw t + 1 = sw t + 2 * 0 + 1 by omega]
          exact hmw_odd t ht 0 (by omega)
        have hlev2 : u (sw t') = u (sw t) + 1 := by
          rw [hsw_eq, show sw t + 3 = sw t + 2 * 1 + 1 by omega]
          exact hmw_odd t ht 1 (by omega)
        have hlev : u (sw t'') = u (sw t') := by omega
        have ht''_gt : sw t' < t'' := by
          have h1' : u (sw t'' + 1) = u (sw t'') - 1 := by
            have h := hmw_end t'' ht''T
            rw [hm''0, show sw t'' + 2 * 0 + 1 = sw t'' + 1 by omega] at h
            exact h
          have h2' : u (sw t'' + 2) = u (sw t'') := by
            rw [show sw t'' + 2 = sw t' by omega, ← hlev]
          have h3' := (hsw_wit t'' ht''T).1
          have h4' := hsw_lt t'' ht''T
          have hne1 : t'' ≠ sw t'' + 1 := fun hh => by
            have := congrArg u hh; omega
          have hne2 : t'' ≠ sw t'' + 2 := fun hh => by
            have := congrArg u hh; omega
          omega
        have hsum : ∑ k ∈ Finset.Ico (sw t'') (sw t'), (u k - u (sw t'')) = -1 := by
          rw [show sw t' = sw t'' + 2 by omega, sum_Ico_step2 u (u (sw t'')) le_rfl]
          have hd : u (sw t'' + 1) = u (sw t'') - 1 := by
            have h := hmw_end t'' ht''T
            rw [hm''0, show sw t'' + 2 * 0 + 1 = sw t'' + 1 by omega] at h
            exact h
          simp only [Finset.Ico_self, Finset.sum_empty]
          omega
        exact spacing_neg_one hw (hT t'' ht''T).1 (hT t' ht'T).1
          (hsw_lt t'' ht''T) (hsw_wit t'' ht''T) (hsw_good t'' ht''T) (hsw_max t'' ht''T)
          (hsw_lt t' ht'T) (hsw_wit t' ht'T) (hsw_good t' ht'T) (hsw_max t' ht'T)
          (by omega) ht''_gt hlev hsum
      · rw [if_neg h1] at hsw_eq
        exact h1 (hsw_eq ▸ Finset.mem_image.mpr ⟨t', ht'D, rfl⟩)
  have hf_mem_sD : ∀ t ∈ T, mw t = 0 → f t ∈ sD := fun t ht hm0 => by
    dsimp only [f]; rw [if_pos hm0]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hm0⟩, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro t1 ht1 t2 ht2 hfeq
    by_cases hm1 : mw t1 = 0
    · by_cases hm2 : mw t2 = 0
      · dsimp only [f] at hfeq
        rw [if_pos hm1, if_pos hm2] at hfeq
        exact hsw_inj ht1 ht2 hfeq
      · exact (hf_not_sD t2 ht2 hm2 (hfeq ▸ hf_mem_sD t1 ht1 hm1)).elim
    · by_cases hm2 : mw t2 = 0
      · exact (hf_not_sD t1 ht1 hm1 (hfeq.symm ▸ hf_mem_sD t2 ht2 hm2)).elim
      · have aux_1_ge2 : ∀ {a b : ℕ}, a ∈ T → b ∈ T → mw a = 1 →
            mw b ≠ 0 → mw b ≠ 1 → f a = f b → False := by
          intro a b ha hb hma1 hmb0 hmb1 hab
          dsimp only [f] at hab
          rw [if_neg (by omega), if_pos hma1, if_neg hmb0, if_neg hmb1] at hab
          have hda : u (sw a + 2) = u (sw a) := by
            rw [show sw a + 2 = sw a + 2 * 1 by omega]; exact hmw_even a ha 1 (by omega)
          have hda1 : u (sw a + 1) = u (sw a) + 1 := by
            rw [show sw a + 1 = sw a + 2 * 0 + 1 by omega]; exact hmw_odd a ha 0 (by omega)
          by_cases h1 : sw b + 1 ∈ sD
          · rw [if_pos h1] at hab
            have hdb : u (sw b + 3) = u (sw b) + 1 := by
              rw [show sw b + 3 = sw b + 2 * 1 + 1 by omega]; exact hmw_odd b hb 1 (by omega)
            have hdb1 : u (sw b + 2) = u (sw b) := by
              rw [show sw b + 2 = sw b + 2 * 1 by omega]; exact hmw_even b hb 1 (by omega)
            have heq1 : sw a + 1 = sw b + 2 := by omega
            rw [heq1] at hda1
            rw [hab] at hda
            omega
          · rw [if_neg h1] at hab
            have hdb : u (sw b + 1) = u (sw b) + 1 := by
              rw [show sw b + 1 = sw b + 2 * 0 + 1 by omega]; exact hmw_odd b hb 0 (by omega)
            have heq1 : sw a + 1 = sw b := by omega
            rw [heq1] at hda1
            rw [hab] at hda
            omega
        by_cases ha1 : mw t1 = 1
        · by_cases hb1 : mw t2 = 1
          · dsimp only [f] at hfeq
            rw [if_neg hm1, if_pos ha1, if_neg hm2, if_pos hb1] at hfeq
            exact hsw_inj ht1 ht2 (by omega)
          · exact (aux_1_ge2 ht1 ht2 ha1 hm2 hb1 hfeq).elim
        · by_cases hb1 : mw t2 = 1
          · exact (aux_1_ge2 ht2 ht1 hb1 hm1 ha1 hfeq.symm).elim
          · by_contra hne
            have hsne : sw t1 ≠ sw t2 := fun h => hne (hsw_inj ht1 ht2 h)
            have hfh : ∀ t ∈ T, mw t ≠ 0 → mw t ≠ 1 → u (f t) = u (sw t) + 1 := by
              intro t ht h0 h1
              dsimp only [f]; rw [if_neg h0, if_neg h1]
              split_ifs
              · rw [show sw t + 3 = sw t + 2 * 1 + 1 by omega]; exact hmw_odd t ht 1 (by omega)
              · rw [show sw t + 1 = sw t + 2 * 0 + 1 by omega]; exact hmw_odd t ht 0 (by omega)
            have hlev_eq : u (sw t1) = u (sw t2) := by
              have h1 := hfh t1 ht1 hm1 ha1
              have h2 := hfh t2 ht2 hm2 hb1
              rw [hfeq] at h1; omega
            dsimp only [f] at hfeq
            rw [if_neg hm1, if_neg ha1, if_neg hm2, if_neg hb1] at hfeq
            have aux_ge2 : ∀ {a b : ℕ}, a ∈ T → b ∈ T → mw a ≠ 0 → mw a ≠ 1 →
                u (sw a) = u (sw b) → sw a < sw b → sw b ≤ sw a + 2 → False := by
              intro a b ha hb hma0 hma1 hlev hlt hle
              have hsb : sw b = sw a + 2 := by
                by_contra hne2
                have : sw b = sw a + 1 := by omega
                have ho : u (sw a + 1) = u (sw a) + 1 := by
                  rw [show sw a + 1 = sw a + 2 * 0 + 1 by omega]; exact hmw_odd a ha 0 (by omega)
                rw [← this] at ho
                omega
              have hsum : ∑ k ∈ Finset.Ico (sw a) (sw b), (u k - u (sw a)) = 1 := by
                rw [hsb, sum_Ico_step2 u (u (sw a)) le_rfl]
                have ho : u (sw a + 1) = u (sw a) + 1 := by
                  rw [show sw a + 1 = sw a + 2 * 0 + 1 by omega]; exact hmw_odd a ha 0 (by omega)
                simp only [Finset.Ico_self, Finset.sum_empty]
                omega
              have hsbt : sw b < a := by have := hmw_lt a ha; omega
              exact spacing_pos_one hw (hT a ha).1 (hT b hb).1
                (hsw_lt a ha) (hsw_wit a ha) (hsw_good a ha) (hsw_max a ha)
                (hsw_lt b hb) (hsw_wit b hb) (hsw_good b hb) (hsw_max b hb)
                hlt hsbt hlev hsum
            rcases lt_or_gt_of_ne hsne with h | h
            · apply aux_ge2 ht1 ht2 hm1 ha1 hlev_eq h
              split_ifs at hfeq <;> omega
            · apply aux_ge2 ht2 ht1 hm2 hb1 hlev_eq.symm h
              split_ifs at hfeq <;> omega
  · intro t ht
    have hwit := hsw_wit t ht
    have hut : u t = u (sw t) + 1 := hwit.1
    have htot : ∑ i ∈ Finset.Ico (sw t) t, (u i - u (sw t)) = -1 := hwit.2
    have hlt := hmw_lt t ht
    have hend := hmw_end t ht
    have hev := hmw_even t ht
    have hodd := hmw_odd t ht
    have hwin : ∀ d : ℕ, sw t ≤ d →
        ∀ i j : ℕ, d ≤ i → i ≤ j → j < t → u i = u t + 1 → u t - 2 ≤ u j := by
      intro d hd i j hi hij hj hui
      have := hsw_good t ht i j (by omega) hij hj (by omega)
      omega
    have hpshift : u t - 1 = u (sw t) := by omega
    rw [hpshift]
    dsimp only [f]
    by_cases hm0 : mw t = 0
    · rw [if_pos hm0]
      rw [hm0, show sw t + 2 * 0 + 1 = sw t + 1 by omega] at hend
      exact ⟨hsw_lt t ht, hend, Or.inr hut, Or.inl htot, hwin _ le_rfl⟩
    · rw [if_neg hm0]
      by_cases hm1 : mw t = 1
      · rw [if_pos hm1]
        have he1 : u (sw t + 2) = u (sw t) := by
          rw [show sw t + 2 = sw t + 2 * 1 by omega]; exact hev 1 (by omega)
        have ho0 : u (sw t + 1) = u (sw t) + 1 := by
          rw [show sw t + 1 = sw t + 2 * 0 + 1 by omega]; exact hodd 0 (by omega)
        rw [hm1] at hend
        have hsum2 : ∑ i ∈ Finset.Ico (sw t) (sw t + 2), (u i - u (sw t)) = 1 := by
          rw [sum_Ico_step2 u (u (sw t)) le_rfl]
          simp only [Finset.Ico_self, Finset.sum_empty]
          omega
        have hrem : ∑ i ∈ Finset.Ico (sw t + 2) t, (u i - u (sw t)) = -2 := by
          have := Finset.sum_Ico_consecutive (fun i => u i - u (sw t))
            (by omega : sw t ≤ sw t + 2) (by omega : sw t + 2 ≤ t)
          omega
        refine ⟨by omega, ?_, Or.inr (by omega), Or.inr hrem, hwin _ (by omega)⟩
        rw [show sw t + 2 + 1 = sw t + 2 * 1 + 1 by omega, hend, he1]
      · rw [if_neg hm1]
        by_cases h1 : sw t + 1 ∈ sD
        · rw [if_pos h1]
          have ho0 : u (sw t + 1) = u (sw t) + 1 := by
            rw [show sw t + 1 = sw t + 2 * 0 + 1 by omega]; exact hodd 0 (by omega)
          have he1 : u (sw t + 2) = u (sw t) := by
            rw [show sw t + 2 = sw t + 2 * 1 by omega]; exact hev 1 (by omega)
          have ho1 : u (sw t + 3) = u (sw t) + 1 := by
            rw [show sw t + 3 = sw t + 2 * 1 + 1 by omega]; exact hodd 1 (by omega)
          have he2 : u (sw t + 4) = u (sw t) := by
            rw [show sw t + 4 = sw t + 2 * 2 by omega]; exact hev 2 (by omega)
          have hsum3 : ∑ i ∈ Finset.Ico (sw t) (sw t + 3), (u i - u (sw t)) = 1 := by
            rw [show sw t + 3 = (sw t + 2) + 1 by omega, sum_Ico_step u (u (sw t)) (by omega),
              sum_Ico_step2 u (u (sw t)) le_rfl]
            simp only [Finset.Ico_self, Finset.sum_empty]
            omega
          have hrem : ∑ i ∈ Finset.Ico (sw t + 3) t, (u i - u (sw t)) = -2 := by
            have := Finset.sum_Ico_consecutive (fun i => u i - u (sw t))
              (by omega : sw t ≤ sw t + 3) (by omega : sw t + 3 ≤ t)
            omega
          refine ⟨by omega, ?_, Or.inl (by omega), Or.inr hrem, hwin _ (by omega)⟩
          rw [show sw t + 3 + 1 = sw t + 4 by omega, he2, ho1]
          omega
        · rw [if_neg h1]
          have ho0 : u (sw t + 1) = u (sw t) + 1 := by
            rw [show sw t + 1 = sw t + 2 * 0 + 1 by omega]; exact hodd 0 (by omega)
          have he1 : u (sw t + 2) = u (sw t) := by
            rw [show sw t + 2 = sw t + 2 * 1 by omega]; exact hev 1 (by omega)
          have hsum1 : ∑ i ∈ Finset.Ico (sw t) (sw t + 1), (u i - u (sw t)) = 0 := by
            rw [sum_Ico_step u (u (sw t)) le_rfl]
            simp only [Finset.Ico_self, Finset.sum_empty]
            omega
          have hrem : ∑ i ∈ Finset.Ico (sw t + 1) t, (u i - u (sw t)) = -1 := by
            have := Finset.sum_Ico_consecutive (fun i => u i - u (sw t))
              (by omega : sw t ≤ sw t + 1) (by omega : sw t + 1 ≤ t)
            omega
          refine ⟨by omega, ?_, Or.inl (by omega), Or.inl hrem, hwin _ (by omega)⟩
          rw [show sw t + 1 + 1 = sw t + 2 by omega, he1, ho0]
          omega

/-! ### Section 4: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_recaman_witness_descent_R2.H2 := by
  intro hH1 hH2 u hw n good bal recd up R B Φ a top bot low high deep wh
  let U := (Finset.range n).filter fun t => u (t + 1) = u t + 1 ∧ ¬ HasWitness u t
  obtain ⟨tstar, htstarR, htstar_ge, htstar_deep⟩ := deep
  have htstar_lt : tstar < n := Finset.mem_range.mp (Finset.mem_filter.mp htstarR).1
  have htstar_up : u (tstar + 1) = u tstar + 1 := (Finset.mem_filter.mp htstarR).2.1
  have ha_lt : a < u n := by
    have := recd (tstar + 1) (by omega)
    omega
  obtain ⟨hB1, hBR⟩ := cut_boundary_multiplicity hw ha_lt high
  have hTel := phi_telescoping u hw n bal a top
  let R_deep := R.filter fun t => a ≤ u t ∧ ∀ s < t, WitnessCond u s t →
    ∃ i < t, ∃ j < t, s ≤ i ∧ i ≤ j ∧ u i = u s + 2 ∧ u j ≤ u s - 2
  let R_shal := R.filter fun t => a ≤ u t ∧ ∃ s < t, WitnessCond u s t ∧
    ∀ i < t, ∀ j < t, s ≤ i → i ≤ j → u i = u s + 2 → u s - 1 ≤ u j
  let B_up := (Finset.range n).filter fun d => u (d + 1) = u d - 1 ∧ a - 1 ≤ u d
  have hR_part : R_deep.card + R_shal.card = (R.filter fun t => ¬ u t < a).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := R.filter fun t => ¬ u t < a)
      (fun t => ∀ s < t, WitnessCond u s t →
        ∃ i < t, ∃ j < t, s ≤ i ∧ i ≤ j ∧ u i = u s + 2 ∧ u j ≤ u s - 2)
    have h1 : (R.filter fun t => ¬ u t < a).filter
        (fun t => ∀ s < t, WitnessCond u s t →
          ∃ i < t, ∃ j < t, s ≤ i ∧ i ≤ j ∧ u i = u s + 2 ∧ u j ≤ u s - 2) = R_deep := by
      ext t; simp only [R_deep, Finset.mem_filter]
      exact ⟨fun ⟨⟨ht, hge⟩, hd⟩ => ⟨ht, by omega, hd⟩,
             fun ⟨ht, hge, hd⟩ => ⟨⟨ht, by omega⟩, hd⟩⟩
    have h2 : (R.filter fun t => ¬ u t < a).filter
        (fun t => ¬ ∀ s < t, WitnessCond u s t →
          ∃ i < t, ∃ j < t, s ≤ i ∧ i ≤ j ∧ u i = u s + 2 ∧ u j ≤ u s - 2) = R_shal := by
      ext t; simp only [R_shal, Finset.mem_filter]
      constructor
      · rintro ⟨⟨ht, hge⟩, hnd⟩
        have hex : ∃ s < t, WitnessCond u s t ∧
            ∀ i < t, ∀ j < t, s ≤ i → i ≤ j → u i = u s + 2 → u s - 1 ≤ u j := by
          by_contra hnone
          apply hnd
          intro s hs hsw
          by_contra hno
          apply hnone
          refine ⟨s, hs, hsw, fun i hi j hj hsi hij hui => ?_⟩
          by_contra hlt
          exact hno ⟨i, hi, j, hj, hsi, hij, hui, by omega⟩
        exact ⟨ht, by omega, hex⟩
      · rintro ⟨ht, hge, s, hs, hsw, hsg⟩
        refine ⟨⟨ht, by omega⟩, fun hd => ?_⟩
        obtain ⟨i, hi, j, hj, hsi, hij, hui, huj⟩ := hd s hs hsw
        have := hsg i hi j hj hsi hij hui
        omega
    rw [h1, h2] at hsplit
    exact hsplit
  have hBup_eq : B_up = B.filter fun d => ¬ u d + 1 < a := by
    ext d; simp only [B_up, B, Finset.mem_filter]
    exact ⟨fun ⟨hd, hdn, hge⟩ => ⟨⟨hd, hdn⟩, by omega⟩,
           fun ⟨⟨hd, hdn⟩, hge⟩ => ⟨hd, hdn, by omega⟩⟩
  have hPhi_up : ((R.filter fun t => ¬ u t < a).card : ℤ) - (B_up.card : ℤ) = Φ a := by
    have hRsplit := Finset.card_filter_add_card_filter_not (s := R) (fun t => u t < a)
    have hBsplit := Finset.card_filter_add_card_filter_not (s := B) (fun d => u d + 1 < a)
    have hbal : R.card = B.card := bal
    rw [hBup_eq]
    dsimp only [Φ]
    omega
  let T := insert n R_shal
  have hn_not_mem : n ∉ R_shal := fun hmem =>
    (lt_irrefl n) (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).1)
  have hT_card : T.card = R_shal.card + 1 := Finset.card_insert_of_notMem hn_not_mem
  have hT_shal : ∀ t ∈ T, u (t + 1) = u t + 1 ∧
      ∃ s < t, WitnessCond u s t ∧
        ∀ i j : ℕ, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htS
    · obtain ⟨s, hs, hsw⟩ := wh
      refine ⟨up, s, hs, hsw, ?_⟩
      intro i j hi hij hj hui
      have := hsw.1
      have := recd i (by omega)
      omega
    · obtain ⟨htR, _, s, hs, hsw, hsg⟩ := Finset.mem_filter.mp htS
      refine ⟨(Finset.mem_filter.mp htR).2.1, s, hs, hsw, ?_⟩
      intro i j hi hij hj hui
      exact hsg i (by omega) j hj hi hij hui
  obtain ⟨f, hf_inj, hf_spec⟩ := shallow_area_matching hw T hT_shal
  have hf_maps : Set.MapsTo f (T : Set ℕ) (B_up : Set ℕ) := by
    intro t ht
    obtain ⟨hlt, hdn, hlev, _, _⟩ := hf_spec t ht
    have htle : t ≤ n ∧ a ≤ u t := by
      rcases Finset.mem_insert.mp ht with rfl | htS
      · exact ⟨le_rfl, top⟩
      · obtain ⟨htR, hge, _⟩ := Finset.mem_filter.mp htS
        exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp htR).1).le, hge⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdn, by omega⟩
  have hT_le_B : T.card ≤ B_up.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
  by_cases hmany : Φ a + 2 ≤ (R_deep.card : ℤ)
  · exact hH2 u hw n good bal recd up a ha_lt bot low high hB1 hBR hTel hmany wh
  · have hB_le_T : B_up.card ≤ T.card := by omega
    have himg_sub : T.image f ⊆ B_up := by
      intro d hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      exact hf_maps ht
    have himg_card : (T.image f).card = T.card := Finset.card_image_of_injOn hf_inj
    have himg_eq : T.image f = B_up := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hsurj : ∀ d ∈ B_up, ∃ t ∈ T, f t = d := fun d hd => by
      rw [← himg_eq] at hd
      exact Finset.mem_image.mp hd
    let g : ℕ → ℕ := fun d => if hd : d ∈ B_up then (hsurj d hd).choose else 0
    have hg_mem : ∀ d ∈ B_up, g d ∈ T := fun d hd => by
      simp only [g, dif_pos hd]; exact (hsurj d hd).choose_spec.1
    have hfg : ∀ d ∈ B_up, f (g d) = d := fun d hd => by
      simp only [g, dif_pos hd]; exact (hsurj d hd).choose_spec.2
    have hg_inj : Set.InjOn g (B_up : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      have h1 := hfg d1 hd1
      have h2 := hfg d2 hd2
      rw [heq] at h1
      exact h1.symm.trans h2
    have hg_spec : ∀ d ∈ B_up, d < g d ∧ g d ≤ n ∧ u (g d + 1) = u (g d) + 1 ∧ a ≤ u (g d) ∧
        (u (g d) = u d ∨ u (g d) = u d + 1) ∧
        (∑ i ∈ Finset.Ico d (g d), (u i - (u (g d) - 1)) = -1 ∨
         ∑ i ∈ Finset.Ico d (g d), (u i - (u (g d) - 1)) = -2) ∧
        ∀ i j : ℕ, d ≤ i → i ≤ j → j < g d → u i = u (g d) + 1 → u (g d) - 2 ≤ u j := by
      intro d hd
      have hgt : g d ∈ T := hg_mem d hd
      have hfeq : f (g d) = d := hfg d hd
      obtain ⟨hlt, _, hlev, harea, hwin⟩ := hf_spec (g d) hgt
      have hbounds : g d ≤ n ∧ a ≤ u (g d) := by
        rcases Finset.mem_insert.mp hgt with hgn | hgtS
        · exact ⟨hgn.le, by rw [hgn]; exact top⟩
        · obtain ⟨htR, hge, _⟩ := Finset.mem_filter.mp hgtS
          exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp htR).1).le, hge⟩
      have hup_gd : u (g d + 1) = u (g d) + 1 := (hT_shal (g d) hgt).1
      rw [hfeq] at hlt hlev harea hwin
      exact ⟨hlt, hbounds.1, hup_gd, hbounds.2, hlev, harea, hwin⟩
    have hdrop := hH1 u hw n recd up a ⟨g, hg_inj, hg_spec⟩
    obtain ⟨s0, hs0lt, hs0w⟩ := (Finset.mem_filter.mp htstarR).2.2
    obtain ⟨i0, j0, hi0, hij0, hj0, hui0, huj0⟩ := htstar_deep s0 hs0lt hs0w
    have h1 := hs0w.1
    have hbd := hdrop i0 j0 hij0 (by omega) (by omega)
    omega

end OMA.R_recaman_witness_descent_R2_H2_R1
