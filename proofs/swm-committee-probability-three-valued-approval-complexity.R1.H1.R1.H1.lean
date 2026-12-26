import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1_H1_R1

-- Step swm-committee-probability-three-valued-approval-complexity.R1.H1.R1.H1: hypothesis H1 of reduction swm-committee-probability-three-valued-approval-complexity.R1.H1.R1
-- Credit: @nlhoahiep

/-!
`beats t` is a strict total order: the lexicographic order of the odds `S/L` (compared by
cross-multiplication), with the index last. Transitivity of each comparison follows from the identity
`(S_d + L_d) · cmp(e, c) = (S_e + L_e) · cmp(d, c) + (S_c + L_c) · cmp(e, d)` and `S + L > 0`.
The number of candidates that beat `c` is then an injective rank below `m`, so exactly `k`
candidates have rank `< k`.
-/

open scoped Classical

namespace OMA.SwmH1

variable {m : ℕ}

def C (S L : Fin m → ℕ → ℚ) (u : ℕ) (d c : Fin m) : ℚ := S d u * L c u - S c u * L d u

def B (n t : ℕ) (S L : Fin m → ℕ → ℚ) (d c : Fin m) : Prop :=
  (∃ u, t ≤ u ∧ u ≤ n ∧ (∀ v, t ≤ v → v < u → C S L v d c = 0) ∧ 0 < C S L u d c) ∨
    ((∀ v, t ≤ v → v ≤ n → C S L v d c = 0) ∧ d < c)

lemma C_anti (S L : Fin m → ℕ → ℚ) (u : ℕ) (c d : Fin m) : C S L u c d = - C S L u d c := by
  unfold C; ring

lemma C_self (S L : Fin m → ℕ → ℚ) (u : ℕ) (c : Fin m) : C S L u c c = 0 := by
  unfold C; ring

lemma C_key (S L : Fin m → ℕ → ℚ) (u : ℕ) (c d e : Fin m) :
    (S d u + L d u) * C S L u e c =
      (S e u + L e u) * C S L u d c + (S c u + L c u) * C S L u e d := by
  unfold C; ring

lemma C_zero (S L : Fin m → ℕ → ℚ) (hP : ∀ c u, 0 < S c u + L c u) (u : ℕ) {c d e : Fin m}
    (h1 : C S L u d c = 0) (h2 : C S L u e d = 0) : C S L u e c = 0 := by
  have hk := C_key S L u c d e
  rw [h1, h2, mul_zero, mul_zero, add_zero] at hk
  rcases mul_eq_zero.1 hk with h | h
  · have := hP d u; linarith
  · exact h

lemma C_pos (S L : Fin m → ℕ → ℚ) (hP : ∀ c u, 0 < S c u + L c u) (u : ℕ) {c d e : Fin m}
    (h1 : 0 ≤ C S L u d c) (h2 : 0 ≤ C S L u e d) (h : 0 < C S L u d c ∨ 0 < C S L u e d) :
    0 < C S L u e c := by
  have hk := C_key S L u c d e
  have pd := hP d u
  have pe := hP e u
  have pc := hP c u
  have hpos : 0 < (S d u + L d u) * C S L u e c := by
    rw [hk]
    rcases h with h | h
    · have := mul_pos pe h; have := mul_nonneg pc.le h2; linarith
    · have := mul_nonneg pe.le h1; have := mul_pos pc h; linarith
  by_contra hz
  have hz' : C S L u e c ≤ 0 := le_of_not_gt hz
  nlinarith

lemma B_irrefl (S L : Fin m → ℕ → ℚ) (n t : ℕ) (c : Fin m) : ¬ B n t S L c c := by
  rintro (⟨u, -, -, -, h⟩ | ⟨-, h⟩)
  · rw [C_self] at h; exact lt_irrefl _ h
  · exact lt_irrefl _ h

lemma B_total (S L : Fin m → ℕ → ℚ) (n t : ℕ) {c d : Fin m} (hcd : c ≠ d) :
    B n t S L d c ∨ B n t S L c d := by
  by_cases hex : ∃ v, t ≤ v ∧ v ≤ n ∧ C S L v d c ≠ 0
  · obtain ⟨htu, hun, hne⟩ := Nat.find_spec hex
    have hmin : ∀ v, t ≤ v → v < Nat.find hex → C S L v d c = 0 := by
      intro v h1 h2
      by_contra h
      exact Nat.find_min hex h2 ⟨h1, by omega, h⟩
    rcases lt_or_gt_of_ne hne with h | h
    · right; left
      refine ⟨Nat.find hex, htu, hun, fun v h1 h2 => ?_, ?_⟩
      · rw [C_anti, hmin v h1 h2, neg_zero]
      · rw [C_anti]; linarith
    · left; left
      exact ⟨_, htu, hun, hmin, h⟩
  · have hall : ∀ v, t ≤ v → v ≤ n → C S L v d c = 0 := by
      intro v h1 h2
      by_contra h
      exact hex ⟨v, h1, h2, h⟩
    rcases lt_or_gt_of_ne hcd with h | h
    · right; right
      exact ⟨fun v h1 h2 => by rw [C_anti, hall v h1 h2, neg_zero], h⟩
    · left; right
      exact ⟨hall, h⟩

lemma B_trans (S L : Fin m → ℕ → ℚ) (hP : ∀ c u, 0 < S c u + L c u) (n t : ℕ) {c d e : Fin m}
    (h1 : B n t S L e d) (h2 : B n t S L d c) : B n t S L e c := by
  rcases h1 with ⟨u1, ht1, hn1, hz1, hp1⟩ | ⟨hz1, hlt1⟩ <;>
    rcases h2 with ⟨u2, ht2, hn2, hz2, hp2⟩ | ⟨hz2, hlt2⟩
  · left
    rcases lt_trichotomy u1 u2 with h | h | h
    · refine ⟨u1, ht1, hn1,
        fun v hv1 hv2 => C_zero S L hP v (hz2 v hv1 (by omega)) (hz1 v hv1 hv2), ?_⟩
      exact C_pos S L hP u1 (le_of_eq (hz2 u1 ht1 h).symm) hp1.le (Or.inr hp1)
    · subst h
      exact ⟨u1, ht1, hn1, fun v hv1 hv2 => C_zero S L hP v (hz2 v hv1 hv2) (hz1 v hv1 hv2),
        C_pos S L hP u1 hp2.le hp1.le (Or.inl hp2)⟩
    · refine ⟨u2, ht2, hn2,
        fun v hv1 hv2 => C_zero S L hP v (hz2 v hv1 hv2) (hz1 v hv1 (by omega)), ?_⟩
      exact C_pos S L hP u2 hp2.le (le_of_eq (hz1 u2 ht2 h).symm) (Or.inl hp2)
  · left
    exact ⟨u1, ht1, hn1, fun v hv1 hv2 => C_zero S L hP v (hz2 v hv1 (by omega)) (hz1 v hv1 hv2),
      C_pos S L hP u1 (le_of_eq (hz2 u1 ht1 hn1).symm) hp1.le (Or.inr hp1)⟩
  · left
    exact ⟨u2, ht2, hn2, fun v hv1 hv2 => C_zero S L hP v (hz2 v hv1 hv2) (hz1 v hv1 (by omega)),
      C_pos S L hP u2 hp2.le (le_of_eq (hz1 u2 ht2 hn2).symm) (Or.inl hp2)⟩
  · right
    exact ⟨fun v hv1 hv2 => C_zero S L hP v (hz2 v hv1 hv2) (hz1 v hv1 hv2), hlt1.trans hlt2⟩

lemma rank_card (R : Fin m → Fin m → Prop) (rk : Fin m → Finset (Fin m))
    (hrk : ∀ c d, d ∈ rk c ↔ R d c) (irr : ∀ c, ¬ R c c)
    (tr : ∀ {c d e : Fin m}, R e d → R d c → R e c)
    (tot : ∀ {c d : Fin m}, c ≠ d → R d c ∨ R c d) (k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun c => (rk c).card < k).card = k := by
  have mono : ∀ {c d : Fin m}, R d c → (rk d).card < (rk c).card := by
    intro c d h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨d, (hrk c d).2 h, fun h' => irr d ((hrk d d).1 h')⟩
    · intro e he
      exact (hrk c e).2 (tr ((hrk d e).1 he) h)
  have inj : Function.Injective fun c => (rk c).card := by
    intro c d hcd
    by_contra hne
    rcases tot hne with h | h
    · exact (mono h).ne hcd.symm
    · exact (mono h).ne hcd
  have hlt : ∀ c, (rk c).card < m := by
    intro c
    have hs : rk c ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨c, Finset.mem_univ _, fun h' => irr c ((hrk c c).1 h')⟩
    simpa using Finset.card_lt_card hs
  have himg : Finset.univ.image (fun c => (rk c).card) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      simpa using hlt c
    · rw [Finset.card_image_of_injective _ inj]
      simp
  conv_rhs => rw [← Finset.card_range k]
  apply Finset.card_bij (fun c _ => (rk c).card)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simpa using hc
  · intro c1 _ c2 _ h
    exact inj h
  · intro y hy
    have hy' : y ∈ Finset.univ.image (fun c => (rk c).card) := by
      rw [himg]
      simp only [Finset.mem_range] at hy ⊢
      omega
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hy'
    refine ⟨c, ?_, hc⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Finset.mem_range] at hy
    omega

def pm (a b j : ℕ) : ℚ := if a ≤ j then (b.choose (j - a) : ℚ) / 2 ^ b else 0

lemma pm_nonneg (a b j : ℕ) : 0 ≤ pm a b j := by
  unfold pm; split_ifs <;> positivity

lemma pos_sum (n a b u : ℕ) (ha : a ≤ n) :
    0 < (∑ j ∈ Finset.Icc u n, pm a b j) + ∑ j ∈ Finset.range (u + 1), pm a b j := by
  have hself : 0 < pm a b a := by unfold pm; simp
  have h1 := Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc u n) => pm_nonneg a b j
  have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.range (u + 1)) => pm_nonneg a b j
  by_cases hau : u ≤ a
  · have := Finset.single_le_sum (fun j (_ : j ∈ Finset.Icc u n) => pm_nonneg a b j)
      (Finset.mem_Icc.2 ⟨hau, ha⟩)
    linarith
  · have := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (u + 1)) => pm_nonneg a b j)
      (Finset.mem_range.2 (by omega : a < u + 1))
    linarith

end OMA.SwmH1

theorem OMA.solution :
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H1_R1.H1 := by
  intro x hkm t pmf S L cmp beats cand
  have hP : ∀ c u, 0 < S c u + L c u := fun c u =>
    OMA.SwmH1.pos_sum x.n (Finset.univ.filter fun i => x.p i c = 2).card
      (Finset.univ.filter fun i => x.p i c = 1).card u
      ((Finset.card_filter_le _ _).trans (by simp))
  exact OMA.SwmH1.rank_card (beats t) _ (fun c d => by simp)
    (OMA.SwmH1.B_irrefl S L x.n t) (fun h1 h2 => OMA.SwmH1.B_trans S L hP x.n t h1 h2)
    (fun h => OMA.SwmH1.B_total S L x.n t h) x.k hkm
