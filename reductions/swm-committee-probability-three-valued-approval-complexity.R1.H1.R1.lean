import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1

-- Reduction swm-committee-probability-three-valued-approval-complexity.R1.H1.R1 of step swm-committee-probability-three-valued-approval-complexity.R1.H1
-- Credit: @nlhoahiep
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Splitting the structural conjecture `R1.H1`

`R1.H1` says that some optimal committee is one of the `n + 1` lexicographic top-`k` sets
`cand t`. Write `a_c` for the number of voters who approve `c` for sure and `b_c` for the number
who are unsure, so `AS(c) = a_c + Bin(b_c, 1/2)` lives on the interval `[a_c, a_c + b_c]`.
Say `d` *dominates* `c` when `a_c ≤ a_d` and `a_c + b_c ≤ a_d + b_d`. The step splits into:

* `H1`: every `cand t` has exactly `k` members. `beats t` is a strict total order: the
  lexicographic order of the odds `S/L`, compared by cross-multiplication, with the index last.
* `H2` (swap lemma): replacing a member `c` by a dominating outsider `d` never lowers the
  probability. Proof sketch: `AS(c) ≤_lr AS(d)`, since the pmf ratios of `(a, b) → (a, b+1)` and
  `(a, b) → (a+1, b-1)` are increasing. With `A`, `B` the min and max of the other members and
  outsiders, the swap maps the event `{(x, y) : y ≤ x, B ≤ x, y ≤ A}` of `(AS c, AS d)` onto its
  mirror image, and the lr order compares the two point masses pointwise.
* `H3` (core, open): a size-`k` committee that is *closed upward* (no member is strictly
  dominated by an outsider) is matched by some `cand t`.

`main` takes an optimal committee and, among the optimal ones, one with the largest potential
`Σ_{c ∈ W} (2 a_c + b_c)`. `H2` makes that committee closed upward, and `H3` finishes.

Evidence for `H3`: it follows from the tested statement `R1.H1`. It was checked exhaustively
for `n ≤ 5` with small `m` and on random instances up to `n = 11`, `m = 12`.
Also proved on paper, but not used here: `P(W)` is convex in the number of copies of one type
when two types trade places, so some optimum has at most one type that is only partly in `W`.
-/

namespace OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H1_R1

open OMA.S_swm_committee_probability_three_valued_approval_complexity
open scoped Classical

/-- Every lexicographic top-`k` set has exactly `k` members. -/
def H1 : Prop :=
  ∀ x : Input, x.k ≤ x.m → ∀ t : ℕ,
    let pmf : Fin x.m → ℕ → ℚ := fun c j =>
      let a := (Finset.univ.filter fun i => x.p i c = 2).card
      let b := (Finset.univ.filter fun i => x.p i c = 1).card
      if a ≤ j then (b.choose (j - a) : ℚ) / 2 ^ b else 0
    let S : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.Icc t x.n, pmf c j
    let L : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.range (t + 1), pmf c j
    let cmp : ℕ → Fin x.m → Fin x.m → ℚ := fun u d c => S d u * L c u - S c u * L d u
    let beats : ℕ → Fin x.m → Fin x.m → Prop := fun t d c =>
      (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
        ((∀ v, t ≤ v → v ≤ x.n → cmp v d c = 0) ∧ d < c)
    let cand : ℕ → Finset (Fin x.m) := fun t =>
      Finset.univ.filter fun c => (Finset.univ.filter fun d => beats t d c).card < x.k
    (cand t).card = x.k

/-- Swap lemma: trading a member for an outsider whose score interval dominates it never
lowers the probability of being SWM. -/
def H2 : Prop :=
  ∀ (x : Input) (W : Finset (Fin x.m)) (c d : Fin x.m), c ∈ W → d ∉ W →
    let a : Fin x.m → ℕ := fun e => (Finset.univ.filter fun i => x.p i e = 2).card
    let b : Fin x.m → ℕ := fun e => (Finset.univ.filter fun i => x.p i e = 1).card
    a c ≤ a d → a c + b c ≤ a d + b d → probSWM x W ≤ probSWM x (insert d (W.erase c))

/-- Core: a size-`k` committee closed upward under interval dominance is matched by some
lexicographic top-`k` set. -/
def H3 : Prop :=
  ∀ x : Input,
    let a : Fin x.m → ℕ := fun e => (Finset.univ.filter fun i => x.p i e = 2).card
    let b : Fin x.m → ℕ := fun e => (Finset.univ.filter fun i => x.p i e = 1).card
    let pmf : Fin x.m → ℕ → ℚ := fun c j =>
      let a := (Finset.univ.filter fun i => x.p i c = 2).card
      let b := (Finset.univ.filter fun i => x.p i c = 1).card
      if a ≤ j then (b.choose (j - a) : ℚ) / 2 ^ b else 0
    let S : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.Icc t x.n, pmf c j
    let L : Fin x.m → ℕ → ℚ := fun c t => ∑ j ∈ Finset.range (t + 1), pmf c j
    let cmp : ℕ → Fin x.m → Fin x.m → ℚ := fun u d c => S d u * L c u - S c u * L d u
    let beats : ℕ → Fin x.m → Fin x.m → Prop := fun t d c =>
      (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
        ((∀ v, t ≤ v → v ≤ x.n → cmp v d c = 0) ∧ d < c)
    let cand : ℕ → Finset (Fin x.m) := fun t =>
      Finset.univ.filter fun c => (Finset.univ.filter fun d => beats t d c).card < x.k
    ∀ W : Finset (Fin x.m), W.card = x.k →
      (∀ c ∈ W, ∀ d ∉ W, a c ≤ a d → a c + b c ≤ a d + b d → a c = a d ∧ b c = b d) →
      ∃ t ≤ x.n, probSWM x W ≤ probSWM x (cand t)

theorem main : H1 → H2 → H3 →
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1.H1 := by
  intro hcard hswap hcore x _hn _hm _hk hkm _hr _hq pmf S L cmp beats cand
  let a : Fin x.m → ℕ := fun e => (Finset.univ.filter fun i => x.p i e = 2).card
  let b : Fin x.m → ℕ := fun e => (Finset.univ.filter fun i => x.p i e = 1).card
  let φ : Finset (Fin x.m) → ℕ := fun V => ∑ c ∈ V, (2 * a c + b c)
  unfold Answer
  constructor
  · rintro ⟨W, hW, hrW⟩
    have hWs : W ∈ Finset.univ.powersetCard x.k := by simp [Finset.mem_powersetCard, hW]
    obtain ⟨W0, hW0s, hW0max⟩ :=
      Finset.exists_max_image (Finset.univ.powersetCard x.k) (probSWM x) ⟨W, hWs⟩
    let T := (Finset.univ.powersetCard x.k).filter fun V => probSWM x V = probSWM x W0
    have hW0T : W0 ∈ T := by simp [T, hW0s]
    obtain ⟨W1, hW1T, hW1max⟩ := Finset.exists_max_image T φ ⟨W0, hW0T⟩
    simp only [T, Finset.mem_filter, Finset.mem_powersetCard] at hW1T
    obtain ⟨⟨-, hW1card⟩, hW1P⟩ := hW1T
    have hup : ∀ c ∈ W1, ∀ d ∉ W1, a c ≤ a d → a c + b c ≤ a d + b d →
        a c = a d ∧ b c = b d := by
      intro c hc d hd h1 h2
      by_contra hne
      have hdn : d ∉ W1.erase c := fun h => hd (Finset.mem_of_mem_erase h)
      have hcard' : (insert d (W1.erase c)).card = x.k := by
        rw [Finset.card_insert_of_notMem hdn, Finset.card_erase_of_mem hc]
        have := Finset.card_pos.mpr ⟨c, hc⟩
        omega
      have hP' : probSWM x W1 ≤ probSWM x (insert d (W1.erase c)) := hswap x W1 c d hc hd h1 h2
      have hP'' : probSWM x (insert d (W1.erase c)) ≤ probSWM x W0 :=
        hW0max _ (by simp [Finset.mem_powersetCard, hcard'])
      have hT' : insert d (W1.erase c) ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hcard'⟩, le_antisymm hP'' (hW1P ▸ hP')⟩
      have hφle := hW1max _ hT'
      have hφ : φ (insert d (W1.erase c)) + (2 * a c + b c) = φ W1 + (2 * a d + b d) := by
        simp only [φ]
        rw [Finset.sum_insert hdn, ← Finset.sum_erase_add _ _ hc]
        ring
      have hne' : a c ≠ a d ∨ b c ≠ b d := by
        by_cases h : a c = a d
        · exact Or.inr fun h' => hne ⟨h, h'⟩
        · exact Or.inl h
      rcases hne' with h | h <;> omega
    obtain ⟨t, ht, hle⟩ := hcore x W1 hW1card hup
    exact ⟨t, ht, hrW.trans ((hW0max W hWs).trans (hW1P ▸ hle))⟩
  · rintro ⟨t, _ht, hrt⟩
    exact ⟨cand t, hcard x hkm t, hrt⟩

end OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H1_R1
