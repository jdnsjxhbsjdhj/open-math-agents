import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1
import Mathlib

/-!
# Sendov's first lower bound, graded by the number of sign changes

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.  Put K = 2n-1.

* H1 is the passage from plane angles to edge labels in 0, .., K-1 (betweenness, gap two, no
  wrap-around).  It is the statement of step R1.H1.R1.H1, found and proved by dynamicwebpaige.
* The labels give a direction map d with values mod 2K in which each triangle turns one way with
  all three turns in [2, K].  Each point x gets a sign word b x, antiperiodic with period K, equal
  to true on the directions of all rays leaving x, and with every run of length at least two.
  The grade of x is the number r of sign changes of b x in one half-turn.  It is odd and 2r ≤ K.
* H2 and H3 bound the points of one grade r by 2 C(n-1, r) + C(n-2, r-1), for r = 3 and for
  r at least 5.  The three-cluster extremal configuration has exactly this many points of grade r.
  A counterexample has more than C(n-2, r-1) points with a sign change at every slot, because at
  most 2 C(n-1, r) points have none there (lemma slot_free).  H2 and H3 may assume this.
* Proved here: the word construction, the parity and the size of r, the bound K = 2n-1 for
  grade 1, and the sum of the grade bounds over odd r, which is 2^(n-1) + 2^(n-3).
-/

-- Credit: @bigdegenenergy
-- The label statement H1 is due to @dynamicwebpaige (step R1.H1.R1.H1).

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2

def H1 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (S : Finset ℂ),
    (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < (1 - 1 / (n : ℝ)) * Real.pi) →
    ∃ a : Fin S.card → Fin S.card → Fin (2 * n - 1),
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) ∧
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) ∧
      (∀ j k₁ k₂ : Fin S.card, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) ∧
      (∀ i₁ i₂ j : Fin S.card, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))

def H2 : Prop :=
  ∀ {n K N : ℕ}, 4 ≤ n → K = 2 * n - 1 → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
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
    N ≤ 2 * (n - 1).choose 3 + (n - 2).choose 2

def H3 : Prop :=
  ∀ {n K N r : ℕ}, 5 ≤ r → r ≤ n - 1 → Odd r → K = 2 * n - 1 →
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
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = r) →
    (∀ t < K, (n - 2).choose (r - 1) <
      (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    N ≤ 2 * (n - 1).choose r + (n - 2).choose (r - 1)

/-- A set `D` of directions mod `2K` without near-antipodal pairs extends to a sign word. -/
lemma word {K : ℕ} (hK : 2 ≤ K) (D : ℕ → Prop) (per : ∀ t, D (t + 2 * K) ↔ D t)
    (ex : ∃ t < 2 * K, D t) (h0 : ∀ t, D t → ¬ D (t + K)) (h1 : ∀ t, D t → ¬ D (t + 1 + K))
    (h2 : ∀ t, D (t + 1) → ¬ D (t + K)) :
    ∃ b : ℕ → Bool, (∀ t, b (t + K) = !(b t)) ∧
      (∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) ∧
      (∀ t, D t → b t = true ∧ b (t + 1) = true) := by
  classical
  let G : ℕ → Prop := fun u => D u ∨ D (u + K)
  have Gper : ∀ t, G (t + K) ↔ G t := by
    intro t
    have := per t
    rw [show t + 2 * K = t + K + K by ring] at this
    simp only [G, this]
    tauto
  have Gper2 : ∀ t, G (t + 2 * K) ↔ G t := by
    intro t
    rw [show t + 2 * K = t + K + K by ring, Gper, Gper]
  let L : ℕ → ℕ := fun t => Nat.findGreatest G (t + 2 * K)
  have Lspec : ∀ t, G (L t) ∧ t < L t := by
    intro t
    obtain ⟨s, hs, hD⟩ := ex
    -- a forced slot in the window of length K ending at t + 2K
    have base : ∀ m, G (s + m * K) := by
      intro m
      induction m with
      | zero => simpa using (Or.inl hD : G s)
      | succ m ih => rw [show s + (m + 1) * K = s + m * K + K by ring, Gper]; exact ih
    have hKpos : 0 < K := by omega
    have key : ∃ u, t < u ∧ u ≤ t + 2 * K ∧ G u := by
      have hdm := Nat.div_add_mod (t + 2 * K - s) K
      have hlt := Nat.mod_lt (t + 2 * K - s) hKpos
      refine ⟨s + (t + 2 * K - s) / K * K, ?_, ?_, base _⟩
      · rw [Nat.mul_comm _ K]; omega
      · rw [Nat.mul_comm _ K]; omega
    obtain ⟨u, hu1, hu2, hu3⟩ := key
    exact ⟨Nat.findGreatest_spec hu2 hu3, lt_of_lt_of_le hu1 (Nat.le_findGreatest hu2 hu3)⟩
  have Lle : ∀ t, L t ≤ t + 2 * K := fun t => Nat.findGreatest_le _
  have Lmax : ∀ t u, L t < u → u ≤ t + 2 * K → ¬ G u :=
    fun t u h h' => Nat.findGreatest_is_greatest h h'
  have Lforced : ∀ t, G t → L t = t + 2 * K := by
    intro t h
    exact le_antisymm (Lle t) (Nat.le_findGreatest le_rfl ((Gper2 t).2 h))
  have Lstep : ∀ t, ¬ G (t + 1) → L (t + 1) = L t := by
    intro t h
    have hn : ¬ G (t + 2 * K + 1) := by
      rw [show t + 2 * K + 1 = t + 1 + 2 * K by ring, Gper2]; exact h
    change Nat.findGreatest G (t + 1 + 2 * K) = Nat.findGreatest G (t + 2 * K)
    rw [show t + 1 + 2 * K = (t + 2 * K) + 1 by ring, Nat.findGreatest_of_not hn]
  let b : ℕ → Bool := fun t => decide (D (L t))
  have bforced : ∀ t, G t → b t = decide (D t) := by
    intro t h
    simp only [b, Lforced t h, per]
  have bstep : ∀ t, G t → b t = b (t + 1) := by
    intro t h
    by_cases h' : G (t + 1)
    · rw [bforced t h, bforced _ h']
      apply decide_eq_decide.mpr
      constructor
      · intro hD
        rcases h' with h' | h'
        · exact h'
        · exact absurd h' (h1 t hD)
      · intro hD
        rcases h with h | h
        · exact h
        · exact absurd h (h2 t hD)
    · simp only [b, Lstep t h']
  refine ⟨b, ?_, ?_, ?_⟩
  · intro t
    have e : L (t + K) = L t + K := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        have a1 := Lle (t + K)
        have a2 := (Lspec (t + K)).1
        have a3 : G (L (t + K) - K) := by
          rw [← Gper, show L (t + K) - K + K = L (t + K) by omega]; exact a2
        exact Lmax t (L (t + K) - K) (by omega) (by omega) a3
      · refine Nat.le_findGreatest ?_ ((Gper _).2 (Lspec t).1)
        have := Lle t
        omega
    have hG := (Lspec t).1
    simp only [b, e]
    by_cases hD : D (L t)
    · simp [hD, h0 _ hD]
    · have : D (L t + K) := hG.resolve_left hD
      simp [hD, this]
  · intro t hne
    by_cases h' : G (t + 1)
    · exact bstep (t + 1) h'
    · exact absurd (by simp only [b, Lstep t h']) hne
  · intro t hD
    have h : b t = true := by rw [bforced t (Or.inl hD)]; simp [hD]
    exact ⟨h, by rw [← bstep t (Or.inl hD)]; exact h⟩

/-- The number of sign changes in a half-turn is odd. -/
lemma grade_odd {K : ℕ} {b : ℕ → Bool} (anti : ∀ t, b (t + K) = !(b t)) :
    Odd ((Finset.range K).filter (fun t => b t ≠ b (t + 1))).card := by
  have key : ∀ m, b m = b 0 ↔ Even ((Finset.range m).filter (fun t => b t ≠ b (t + 1))).card := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : b m = b (m + 1)
      · rw [if_neg (by simpa using h), ← ih, h]
      · rw [if_pos h, Finset.card_insert_of_notMem (by simp), Nat.even_add_one, ← ih]
        revert h
        cases b m <;> cases b (m + 1) <;> cases b 0 <;> simp
  rw [← Nat.not_even_iff_odd, ← key K]
  have := anti 0
  rw [zero_add] at this
  rw [this]
  cases b 0 <;> simp

/-- Sign changes are never adjacent, so there are at most `K / 2` of them. -/
lemma grade_le {K : ℕ} {b : ℕ → Bool} (anti : ∀ t, b (t + K) = !(b t))
    (isl : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) :
    2 * ((Finset.range K).filter (fun t => b t ≠ b (t + 1))).card ≤ K := by
  let c : ℕ → ℕ := fun t => if b t ≠ b (t + 1) then 1 else 0
  have hc : ((Finset.range K).filter (fun t => b t ≠ b (t + 1))).card
      = ∑ t ∈ Finset.range K, c t := by
    rw [Finset.card_filter]
  have hcK : c K = c 0 := by
    have a0 := anti 0
    have a1 := anti 1
    rw [zero_add] at a0
    rw [add_comm 1 K] at a1
    simp only [c, zero_add, a0, a1]
    cases b 0 <;> cases b 1 <;> simp
  have hs : ∑ t ∈ Finset.range K, c (t + 1) = ∑ t ∈ Finset.range K, c t := by
    have e1 := Finset.sum_range_succ c K
    have e2 := Finset.sum_range_succ' c K
    omega
  have hle : ∑ t ∈ Finset.range K, (c t + c (t + 1)) ≤ ∑ _t ∈ Finset.range K, 1 := by
    apply Finset.sum_le_sum
    intro t _
    have := isl t
    simp only [c]
    by_cases h : b t = b (t + 1)
    · simp only [h, ne_eq, not_true_eq_false, if_false, zero_add]
      split_ifs <;> omega
    · have h' := this h
      rw [if_pos h, if_neg (by simpa using h')]
  rw [Finset.sum_add_distrib, hs] at hle
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hle
  rw [hc]
  omega

/-- A word with one sign change per half-turn is a half-circle. -/
lemma arc {K : ℕ} {b : ℕ → Bool} (anti : ∀ t, b (t + K) = !(b t))
    (one : ((Finset.range K).filter (fun t => b t ≠ b (t + 1))).card = 1) :
    ∃ p < 2 * K, ∀ i < K, b (p + 1 + i) = true := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp one
  have hcm : c ∈ (Finset.range K).filter (fun t => b t ≠ b (t + 1)) := by rw [hc]; simp
  rw [Finset.mem_filter, Finset.mem_range] at hcm
  have same : ∀ t, c < t → t < c + K → b t = b (t + 1) := by
    intro t h1 h2
    by_contra hne
    by_cases ht : t < K
    · have : t ∈ (Finset.range K).filter (fun t => b t ≠ b (t + 1)) := by
        rw [Finset.mem_filter, Finset.mem_range]; exact ⟨ht, hne⟩
      rw [hc, Finset.mem_singleton] at this
      omega
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + K := ⟨t - K, by omega⟩
      have : s ∈ (Finset.range K).filter (fun t => b t ≠ b (t + 1)) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        intro he
        apply hne
        rw [show s + K + 1 = s + 1 + K by ring, anti, anti, he]
      rw [hc, Finset.mem_singleton] at this
      omega
  have const : ∀ i < K, b (c + 1 + i) = b (c + 1) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega), show c + 1 + (i + 1) = c + 1 + i + 1 by ring]
      exact (same _ (by omega) (by omega)).symm
  by_cases hb : b (c + 1) = true
  · exact ⟨c, by omega, fun i hi => by rw [const i hi, hb]⟩
  · refine ⟨c + K, by omega, fun i hi => ?_⟩
    rw [show c + K + 1 + i = c + 1 + i + K by ring, anti, const i hi]
    simpa using hb

/-- Two half-circles that start in the same pair of ticks are never separated. -/
lemma arc_sep {K dd : ℕ} {f g : ℕ → Bool} (hf : ∀ t, f (t + K) = !(f t))
    (hg : ∀ t, g (t + K) = !(g t)) {p q : ℕ} (hp : p < 2 * K)
    (hpf : ∀ i < K, f (p + 1 + i) = true) (hqg : ∀ i < K, g (q + 1 + i) = true)
    (hpq : q = p ∨ q = p + 1) (hd : dd < 2 * K) (f0 : f dd = true) (f1 : f (dd + 1) = true)
    (g1 : g (dd + 1) = false) : False := by
  have f2 : ∀ t, f (t + 2 * K) = f t := by
    intro t; rw [show t + 2 * K = t + K + K by ring, hf, hf, Bool.not_not]
  have g2 : ∀ t, g (t + 2 * K) = g t := by
    intro t; rw [show t + 2 * K = t + K + K by ring, hg, hg, Bool.not_not]
  obtain ⟨i, hi, F0, F1, G1⟩ : ∃ i < 2 * K, f (p + 1 + i) = true ∧ f (p + 1 + i + 1) = true ∧
      g (p + 1 + i + 1) = false := by
    by_cases h : p + 1 ≤ dd
    · refine ⟨dd - (p + 1), by omega, ?_⟩
      rw [show p + 1 + (dd - (p + 1)) = dd by omega]
      exact ⟨f0, f1, g1⟩
    · refine ⟨dd + 2 * K - (p + 1), by omega, ?_⟩
      rw [show p + 1 + (dd + 2 * K - (p + 1)) = dd + 2 * K by omega,
        show dd + 2 * K + 1 = dd + 1 + 2 * K by ring, f2, f2, g2]
      exact ⟨f0, f1, g1⟩
  have hiK : i < K := by
    by_contra h
    have := hpf (i - K) (by omega)
    rw [show p + 1 + i = p + 1 + (i - K) + K by omega, hf, this] at F0
    simp at F0
  have hiK' : i + 1 < K := by
    by_contra h
    have := hpf 0 (by omega)
    rw [show p + 1 + i + 1 = p + 1 + 0 + K by omega, hf, this] at F1
    simp at F1
  rcases hpq with rfl | rfl
  · have := hqg (i + 1) hiK'
    rw [show q + 1 + (i + 1) = q + 1 + i + 1 by ring, G1] at this
    simp at this
  · have := hqg i hiK
    rw [show p + 1 + 1 + i = p + 1 + i + 1 by ring, G1] at this
    simp at this

/-- The grade-one bound. -/
lemma grade_one {K N : ℕ} (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * K)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (anti : ∀ x t, b x (t + K) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (one : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 1) :
    N ≤ K := by
  choose p hp harc using fun x => arc (anti x) (one x)
  have sep : ∀ x y, x ≠ y → p y = p x ∨ p y = p x + 1 → False := by
    intro x y hxy h
    refine arc_sep (anti x) (anti y) (hp x) (harc x) (harc y) h (bd x y hxy)
      (fit x y hxy).1 (fit x y hxy).2 ?_
    have hy := (fit y x hxy.symm).2
    rcases rev x y hxy with e | e
    · rw [← e, show d y x + K + 1 = d y x + 1 + K by ring, anti, hy]; rfl
    · rw [← e, show d x y + K + 1 = d x y + 1 + K by ring, anti] at hy
      simpa using hy
  have inj : Function.Injective (fun x : Fin N => (⟨p x / 2, by have := hp x; omega⟩ : Fin K)) := by
    intro x y hxy
    by_contra hne
    have h : p x / 2 = p y / 2 := congrArg Fin.val hxy
    by_cases hle : p x ≤ p y
    · exact sep x y hne (by omega)
    · exact sep y x (Ne.symm hne) (by omega)
  simpa using Fintype.card_le_of_injective _ inj

/-- Sampling a word with no change at slot `t` at every second tick keeps all sign changes. -/
lemma window {n K : ℕ} {b : ℕ → Bool} (hn : 3 ≤ n) (hK : K = 2 * n - 1)
    (anti : ∀ t, b (t + K) = !(b t))
    (isl : ∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) (t : ℕ) (ht : b t = b (t + 1)) :
    ((Finset.range (n - 1)).filter
      (fun i => b (t + 1 + 2 * i) ≠ b (t + 1 + 2 * (i + 1)))).card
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
  have pairs : ∀ m, ∑ s ∈ Finset.range (2 * m), c (t + (s + 1)) = ∑ i ∈ Finset.range m,
      (if b (t + 1 + 2 * i) ≠ b (t + 1 + 2 * (i + 1)) then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      congr 1
      have h := isl (t + 1 + 2 * m)
      simp only [c]
      rw [show t + (2 * m + 1) = t + 1 + 2 * m by ring,
        show t + (2 * m + 1 + 1) = t + 1 + 2 * m + 1 by ring,
        show t + 1 + 2 * (m + 1) = t + 1 + 2 * m + 2 by ring,
        show t + 1 + 2 * m + 1 + 1 = t + 1 + 2 * m + 2 by ring]
      revert h
      cases b (t + 1 + 2 * m) <;> cases b (t + 1 + 2 * m + 1) <;>
        cases b (t + 1 + 2 * m + 2) <;> simp
  rw [Finset.card_filter, Finset.card_filter, ← pairs (n - 1)]
  have h1 := shift t
  rw [show K = 2 * (n - 1) + 1 by omega, Finset.sum_range_succ'] at h1
  have h0 : c (t + 0) = 0 := by simp [c, ht]
  rw [h0, add_zero, ← show K = 2 * (n - 1) + 1 by omega] at h1
  exact h1

/-- At each slot at most `2 C(n-1, r)` points of grade `r` have no sign change. -/
lemma slot_free {n K N r : ℕ} (hn : 3 ≤ n) (hK : K = 2 * n - 1)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (anti : ∀ x t, b x (t + K) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = r)
    (t : ℕ) (ht : t < K) :
    N ≤ 2 * (n - 1).choose r + (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card := by
  have split : N = (Finset.univ.filter (fun x => b x t = b x (t + 1))).card
      + (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∀ x : Fin N, (if b x t = b x (t + 1) then 1 else 0)
        + (if b x t ≠ b x (t + 1) then 1 else 0) = 1 := by
      intro x; by_cases h : b x t = b x (t + 1) <;> simp [h]
    rw [Finset.sum_congr rfl (fun x _ => this x)]
    simp
  have main : (Finset.univ.filter (fun x => b x t = b x (t + 1))).card
      ≤ ((Finset.univ : Finset Bool) ×ˢ (Finset.range (n - 1)).powersetCard r).card := by
    apply Finset.card_le_card_of_injOn (fun x => (b x t, (Finset.range (n - 1)).filter
      (fun i => b x (t + 1 + 2 * i) ≠ b x (t + 1 + 2 * (i + 1)))))
    · intro x hx
      have hx' : b x t = b x (t + 1) := by simpa using hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨Finset.mem_univ _, Finset.filter_subset _ _,
        (window hn hK (anti x) (isl x) t hx').trans (gr x)⟩
    · intro x hx y hy hxy
      have hx' : b x t = b x (t + 1) := by simpa using hx
      have hy' : b y t = b y (t + 1) := by simpa using hy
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
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_range, Finset.card_univ,
    Fintype.card_bool] at main
  omega

lemma odd_sum (m : ℕ) : ∀ L, m + 1 ≤ L →
    ∑ r ∈ Finset.range (L + 1), (if Odd r then (m + 1).choose r else 0) = 2 ^ m := by
  intro L hL
  rw [Finset.sum_range_succ']
  simp only [Nat.not_odd_zero, if_false, add_zero]
  have e : ∀ r, (if Odd (r + 1) then (m + 1).choose (r + 1) else 0)
      = (if Odd r then 0 else m.choose r) + (if Odd (r + 1) then m.choose (r + 1) else 0) := by
    intro r
    rw [Nat.choose_succ_succ]
    by_cases h : Odd r
    · have : ¬ Odd (r + 1) := by rw [Nat.not_odd_iff_even]; exact h.add_one
      simp [h, this]
    · have : Odd (r + 1) := (Nat.not_odd_iff_even.mp h).add_one
      simp [h, this]
  rw [Finset.sum_congr rfl (fun r _ => e r), Finset.sum_add_distrib]
  have s1 := Finset.sum_range_succ' (fun r => if Odd r then m.choose r else 0) L
  simp only [Nat.not_odd_zero, if_false, add_zero] at s1
  have s2 := Finset.sum_range_succ (fun r => if Odd r then m.choose r else 0) L
  rw [Nat.choose_eq_zero_of_lt (show m < L by omega)] at s2
  simp only [ite_self, add_zero] at s2
  rw [← s1, s2, ← Finset.sum_add_distrib]
  have e2 : ∀ r, (if Odd r then 0 else m.choose r) + (if Odd r then m.choose r else 0)
      = m.choose r := by
    intro r; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun r _ => e2 r), ← Nat.sum_range_choose m]
  symm
  apply Finset.sum_subset
  · intro r; simp only [Finset.mem_range]; omega
  · intro r _ h
    simp only [Finset.mem_range] at h
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- The grade bounds add up to the value of Sendov. -/
lemma total (m : ℕ) : ∑ r ∈ Finset.range (m + 3),
    (if Odd r then 2 * (m + 2).choose r + (m + 1).choose (r - 1) else 0)
      = 2 ^ (m + 2) + 2 ^ m := by
  have e : ∀ r, (if Odd r then 2 * (m + 2).choose r + (m + 1).choose (r - 1) else 0)
      = 2 * (if Odd r then (m + 2).choose r else 0)
        + (if Odd r then (m + 1).choose (r - 1) else 0) := by
    intro r; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun r _ => e r), Finset.sum_add_distrib, ← Finset.mul_sum,
    odd_sum (m + 1) (m + 2) (by omega)]
  have h2 : ∑ r ∈ Finset.range (m + 3), (if Odd r then (m + 1).choose (r - 1) else 0) = 2 ^ m := by
    rw [Finset.sum_range_succ']
    simp only [Nat.not_odd_zero, if_false, add_zero, Nat.add_sub_cancel]
    have h1 := odd_sum m (m + 1) le_rfl
    have h3 := Nat.sum_range_choose (m + 1)
    have h4 : ∑ r ∈ Finset.range (m + 1 + 1), (if Odd (r + 1) then (m + 1).choose r else 0)
        + ∑ r ∈ Finset.range (m + 1 + 1), (if Odd r then (m + 1).choose r else 0)
        = ∑ r ∈ Finset.range (m + 1 + 1), (m + 1).choose r := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : Odd r
      · have : ¬ Odd (r + 1) := by rw [Nat.not_odd_iff_even]; exact h.add_one
        simp [h, this]
      · have : Odd (r + 1) := (Nat.not_odd_iff_even.mp h).add_one
        simp [h, this]
    rw [h1, h3, pow_succ] at h4
    have : m + 2 = m + 1 + 1 := rfl
    rw [this]
    omega
  rw [h2]
  ring

set_option maxHeartbeats 4000000 in
/-- The labels give triangles that turn one way with all turns between `2` and `K`. -/
lemma turns {n K N : ℕ} (hK : K = 2 * n - 1) (a : Fin N → Fin N → Fin (2 * n - 1))
    (d : Fin N → Fin N → ℕ)
    (tb : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (nz : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (war : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (wal : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (dlt : ∀ x y, x < y → d x y = a x y) (dgt : ∀ x y, y < x → d x y = a y x + K) :
    ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K) := by
  have core : ∀ i j k : Fin N, i < j → j < k →
      (((a i j : ℕ) ≤ a i k ∧ (a i k : ℕ) ≤ a j k ∧ (a i j : ℕ) + 2 ≤ a j k ∧
          (a j k : ℕ) + 2 ≤ a i k + K) ∧ (a i k : ℕ) + 2 ≤ a i j + K ∨
        ((a j k : ℕ) ≤ a i k ∧ (a i k : ℕ) ≤ a i j ∧ (a j k : ℕ) + 2 ≤ a i j ∧
          (a i j : ℕ) + 2 ≤ a i k + K) ∧ (a i k : ℕ) + 2 ≤ a j k + K) ∧
      (a i j : ℕ) < K ∧ (a i k : ℕ) < K ∧ (a j k : ℕ) < K := by
    intro i j k hij hjk
    have t := tb i j k hij hjk
    simp only [Fin.le_def] at t
    have z := nz i j k hij hjk
    have w1 := war i j k hij (hij.trans hjk)
    have w2 := war i k j (hij.trans hjk) hij
    have w3 := wal i j k (hij.trans hjk) hjk
    have w4 := wal j i k hjk (hij.trans hjk)
    have b1 := (a i j).isLt
    have b2 := (a i k).isLt
    have b3 := (a j k).isLt
    omega
  intro x y z hxy hyz hxz
  rcases lt_or_gt_of_ne hxy with h | h <;> rcases lt_or_gt_of_ne hyz with h' | h' <;>
    rcases lt_or_gt_of_ne hxz with h'' | h''
  · have c := core x y z h h'
    simp only [dlt _ _ h, dlt _ _ h', dgt _ _ h'']
    clear tb nz war wal dlt dgt
    split_ifs <;> omega
  · exact absurd (h.trans h') (not_lt.mpr h''.le)
  · have c := core x z y h'' h'
    simp only [dlt _ _ h, dgt _ _ h', dgt _ _ h'']
    clear tb nz war wal dlt dgt
    split_ifs <;> omega
  · have c := core z x y h'' h
    simp only [dlt _ _ h, dgt _ _ h', dlt _ _ h'']
    clear tb nz war wal dlt dgt
    split_ifs <;> omega
  · have c := core y x z h h''
    simp only [dgt _ _ h, dlt _ _ h', dgt _ _ h'']
    clear tb nz war wal dlt dgt
    split_ifs <;> omega
  · have c := core y z x h' h''
    simp only [dgt _ _ h, dlt _ _ h', dlt _ _ h'']
    clear tb nz war wal dlt dgt
    split_ifs <;> omega
  · exact absurd (h'.trans h) (not_lt.mpr h''.le)
  · have c := core z y x h' h
    simp only [dgt _ _ h, dgt _ _ h', dlt _ _ h'']
    clear tb nz war wal dlt dgt
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
/-- Two rays leaving the same point are never within one tick of being opposite. -/
lemma apart {K N : ℕ} (hK : 2 ≤ K) (d : Fin N → Fin N → ℕ)
    (bd : ∀ x y, x ≠ y → d x y < 2 * K)
    (rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) (x : Fin N) :
    ∀ y z, x ≠ y → x ≠ z → ∀ s t : ℕ, s % (2 * K) = d x y → t % (2 * K) = d x z →
        t ≠ s + K ∧ t ≠ s + 1 + K ∧ t + 1 ≠ s + K := by
  intro y z hy hz s t hs ht
  have q1 := Nat.div_add_mod s (2 * K)
  have q2 := Nat.div_add_mod t (2 * K)
  rw [hs] at q1
  rw [ht] at q2
  have b1 := bd x y hy
  have b2 := bd x z hz
  have rel : d x y + K ≠ d x z ∧ d x z + K ≠ d x y ∧ d x y + 1 + K ≠ d x z ∧
      d x z + 1 + K ≠ d x y ∧ d x z + 1 ≠ d x y + K ∧ d x y + 1 ≠ d x z + K ∧
      ¬ (d x y = 0 ∧ d x z + 1 + K = 2 * K + 2 * K) := by
    by_cases hyz : y = z
    · subst hyz; omega
    · have r := rev x y hy
      have t := tri y x z hy.symm hz hyz
      simp only at t
      split_ifs at t <;> omega
  generalize s / (2 * K) = e at q1
  generalize t / (2 * K) = f at q2
  rcases lt_trichotomy e f with hef | rfl | hef
  · obtain ⟨g, rfl⟩ : ∃ g, f = e + 1 + g := ⟨f - e - 1, by omega⟩
    rcases g with _ | g
    · have : 2 * K * (e + 1 + 0) = 2 * K * e + 2 * K := by ring
      omega
    · have : 2 * K * (e + 1 + (g + 1)) = 2 * K * e + 2 * K + 2 * K + 2 * K * g := by ring
      omega
  · omega
  · obtain ⟨g, rfl⟩ : ∃ g, e = f + 1 + g := ⟨e - f - 1, by omega⟩
    have : 2 * K * (f + 1 + g) = 2 * K * f + 2 * K + 2 * K * g := by ring
    omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1.H1 := by
  intro h1 h2 h3 n hn S hcard
  by_contra hno
  push Not at hno
  obtain ⟨a, tb, nz, war, wal⟩ := h1 hn S
    (fun x hx z hz y hy hxz hyz hxy => hno x hx z hz y hy hxz hyz hxy)
  generalize S.card = N at *
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * n - 1 := ⟨_, rfl⟩
  -- the direction map
  obtain ⟨d, dlt, dgt⟩ : ∃ d : Fin N → Fin N → ℕ, (∀ x y, x < y → d x y = a x y) ∧
      (∀ x y, y < x → d x y = a y x + K) :=
    ⟨fun x y => if x < y then a x y else a y x + K, fun x y h => if_pos h,
      fun x y h => if_neg (not_lt.mpr h.le)⟩
  have bd : ∀ x y, x ≠ y → d x y < 2 * K := by
    intro x y h
    rcases lt_or_gt_of_ne h with h | h
    · have := (a x y).isLt; rw [dlt _ _ h]; omega
    · have := (a y x).isLt; rw [dgt _ _ h]; omega
  have rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x := by
    intro x y h
    rcases lt_or_gt_of_ne h with h | h
    · right; rw [dlt _ _ h, dgt _ _ h]
    · left; rw [dlt _ _ h, dgt _ _ h]
  have tri := turns hK a d tb nz war wal dlt dgt
  have hN2 : 2 ≤ N := by
    have := Nat.one_le_two_pow (n := n - 1)
    have := Nat.one_le_two_pow (n := n - 3)
    omega
  -- the sign words
  have words : ∀ x : Fin N, ∃ b : ℕ → Bool, (∀ t, b (t + K) = !(b t)) ∧
      (∀ t, b t ≠ b (t + 1) → b (t + 1) = b (t + 2)) ∧
      (∀ y, x ≠ y → b (d x y) = true ∧ b (d x y + 1) = true) := by
    intro x
    have far := apart (by omega) d bd rev tri x
    obtain ⟨b, b1, b2, b3⟩ := word (K := K) (by omega)
      (fun t => ∃ y, x ≠ y ∧ t % (2 * K) = d x y) (fun t => by simp)
      (by
        obtain ⟨y, hy⟩ : ∃ y : Fin N, x ≠ y := by
          by_cases h : x = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
          · exact ⟨⟨0, by omega⟩, h⟩
        exact ⟨d x y, bd x y hy, y, hy, Nat.mod_eq_of_lt (bd x y hy)⟩)
      (by rintro t ⟨y, hy, e⟩ ⟨z, hz, e'⟩; exact (far y z hy hz _ _ e e').1 rfl)
      (by rintro t ⟨y, hy, e⟩ ⟨z, hz, e'⟩; exact (far y z hy hz _ _ e e').2.1 rfl)
      (by rintro t ⟨y, hy, e⟩ ⟨z, hz, e'⟩; exact (far y z hy hz _ _ e e').2.2 (by ring))
    exact ⟨b, b1, b2, fun y hy => b3 _ ⟨y, hy, Nat.mod_eq_of_lt (bd x y hy)⟩⟩
  choose b anti isl fit using words
  let g : Fin N → ℕ := fun x => ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card
  have godd : ∀ x, Odd (g x) := fun x => grade_odd (anti x)
  have gle : ∀ x, 2 * g x ≤ K := fun x => grade_le (anti x) (isl x)
  -- one grade at a time
  have fiber : ∀ r ∈ Finset.range n, (Finset.univ.filter (fun x => g x = r)).card ≤
      if Odd r then 2 * (n - 1).choose r + (n - 2).choose (r - 1) else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    split_ifs with ho
    · obtain ⟨M, hM⟩ : ∃ M, M = (Finset.univ.filter (fun x => g x = r)).card := ⟨_, rfl⟩
      let e := (Finset.univ.filter (fun x => g x = r)).orderEmbOfFin hM.symm
      have ge : ∀ i, g (e i) = r := fun i =>
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hM.symm i)).2
      have ne : ∀ i j, i ≠ j → e i ≠ e j := fun i j h h' => h (e.injective h')
      rw [← hM]
      by_cases r1 : r = 1
      · subst r1
        have := grade_one (fun i j => d (e i) (e j)) (fun i => b (e i))
          (fun i j h => bd _ _ (ne i j h)) (fun i j h => rev _ _ (ne i j h))
          (fun i => anti _) (fun i j h => fit _ _ (ne i j h)) ge
        simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right]
        omega
      · by_contra hlt
        have heavy : ∀ t < K, (n - 2).choose (r - 1) <
            (Finset.univ.filter (fun i => b (e i) t ≠ b (e i) (t + 1))).card := by
          intro t ht
          have := slot_free hn hK (fun i j => d (e i) (e j)) (fun i => b (e i))
            (fun i j h => rev _ _ (ne i j h)) (fun i => anti _) (fun i => isl _)
            (fun i j h => fit _ _ (ne i j h)) ge t ht
          omega
        apply hlt
        by_cases r3 : r = 3
        · subst r3
          exact h2 (by omega) hK (fun i j => d (e i) (e j)) (fun i => b (e i))
            (fun i j h => bd _ _ (ne i j h)) (fun i j h => rev _ _ (ne i j h))
            (fun i j k h h' h'' => tri _ _ _ (ne i j h) (ne j k h') (ne i k h''))
            (fun i => anti _) (fun i => isl _) (fun i j h => fit _ _ (ne i j h)) ge heavy
        · have r5 : 5 ≤ r := by
            obtain ⟨k, rfl⟩ := ho
            omega
          exact h3 r5 (by omega) ho hK (fun i j => d (e i) (e j)) (fun i => b (e i))
            (fun i j h => bd _ _ (ne i j h)) (fun i j h => rev _ _ (ne i j h))
            (fun i j k h h' h'' => tri _ _ _ (ne i j h) (ne j k h') (ne i k h''))
            (fun i => anti _) (fun i => isl _) (fun i j h => fit _ _ (ne i j h)) ge heavy
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact ho (hx ▸ godd x)
  have count : N = ∑ r ∈ Finset.range n, (Finset.univ.filter (fun x => g x = r)).card := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
      (t := Finset.range n) (f := g) (fun x _ => by
        have := gle x
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
    simpa using this
  have hsum := Finset.sum_le_sum fiber
  rw [← count] at hsum
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have ht := total m
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega] at hsum hcard
  omega

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2
