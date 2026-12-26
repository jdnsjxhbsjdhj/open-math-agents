import OMAStatements.S_oeis_a137678

-- Credit: @TheBeems
-- Uses: #756518
namespace OMA.R_oeis_a137678_R1

private theorem large_unique {n k i j p e f : ℕ}
    (hi : i < k) (hj : j < k)
    (he : k ≤ p ^ e) (hf : k ≤ p ^ f)
    (hd : p ^ e ∣ n + i + 1)
    (hg : p ^ f ∣ n + j + 1) : i = j := by
  have hmin : k ≤ p ^ (min e f) := by
    rcases le_total e f with h | h
    · simpa only [min_eq_left h] using he
    · simpa only [min_eq_right h] using hf
  have di : p ^ (min e f) ∣ n + i + 1 :=
    dvd_trans (pow_dvd_pow p (min_le_left e f)) hd
  have dj : p ^ (min e f) ∣ n + j + 1 :=
    dvd_trans (pow_dvd_pow p (min_le_right e f)) hg
  rcases lt_trichotomy i j with hij | hij | hij
  · have d : p ^ (min e f) ∣
        (n + j + 1) - (n + i + 1) :=
      Nat.dvd_sub dj di
    have hpos : 0 < (n + j + 1) - (n + i + 1) := by
      omega
    have hle := Nat.le_of_dvd hpos d
    omega
  · exact hij
  · have d : p ^ (min e f) ∣
        (n + i + 1) - (n + j + 1) :=
      Nat.dvd_sub di dj
    have hpos : 0 < (n + i + 1) - (n + j + 1) := by
      omega
    have hle := Nat.le_of_dvd hpos d
    omega

private theorem peel (G : ℕ → ℕ → Prop) (s : Finset ℕ)
    (h : ∀ t : Finset ℕ, t ⊆ s → t.Nonempty →
      ∃ i ∈ t, ∃ p, G i p ∧ ∀ j ∈ t, G j p → j = i) :
    ∃ f : ℕ → ℕ, (∀ i ∈ s, G i (f i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j := by
  revert h
  refine Finset.strongInductionOn s ?_
  intro t ih ht
  by_cases hn : t.Nonempty
  · obtain ⟨i, hi, p, hip, unique⟩ := ht t (by intro a ha; exact ha) hn
    have he : t.erase i ⊆ t := by
      intro a ha
      exact (Finset.mem_erase.mp ha).2
    obtain ⟨f, hf, hinj⟩ :=
      ih (t.erase i) (Finset.erase_ssubset hi)
        (fun u hu hne => ht u (hu.trans he) hne)
    have avoid : ∀ a ∈ t.erase i, f a ≠ p := by
      intro a ha hap
      have hag := hf a ha
      rw [hap] at hag
      exact (Finset.mem_erase.mp ha).1 (unique a (he ha) hag)
    refine ⟨fun a => if a = i then p else f a, ?_, ?_⟩
    · intro a ha
      by_cases hai : a = i
      · subst a
        simpa using hip
      · simpa only [if_neg hai] using hf a (Finset.mem_erase.mpr ⟨hai, ha⟩)
    · intro a ha b hb hab
      by_cases hai : a = i
      · by_cases hbi : b = i
        · exact hai.trans hbi.symm
        · simp only [if_pos hai, if_neg hbi] at hab
          exact (avoid b (Finset.mem_erase.mpr ⟨hbi, hb⟩) hab.symm).elim
      · have hae : a ∈ t.erase i := Finset.mem_erase.mpr ⟨hai, ha⟩
        by_cases hbi : b = i
        · simp only [if_neg hai, if_pos hbi] at hab
          exact (avoid a hae hab).elim
        · simp only [if_neg hai, if_neg hbi] at hab
          exact hinj a hae b (Finset.mem_erase.mpr ⟨hbi, hb⟩) hab
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro a ha
      exact (hn ⟨a, ha⟩).elim
    · intro a ha b hb hab
      exact (hn ⟨a, ha⟩).elim

-- At least one unreserved prime divisor at every exceptional row.
def H1 : Prop :=
  ∀ n k : ℕ, 0 < k →
    (∀ i : ℕ, i < k → 1 < n + i + 1 ∧ ¬ Nat.Prime (n + i + 1)) →
  let R (i p : ℕ) := p.Prime ∧ p ∣ n + i + 1 ∧
    (∃ e : ℕ, k ≤ p ^ e ∧ p ^ e ∣ n + i + 1) ∧
    (k ≤ p ∨ ∀ q : ℕ, q.Prime → q ∣ n + i + 1 → q < k)
  let F (i p : ℕ) := p.Prime ∧ p ∣ n + i + 1 ∧ ∀ j < k, ¬ R j p
  ∀ i < k, (∀ p, ¬ R i p) → ∃ p, F i p

-- Peel off a row by a private unreserved prime in any larger exceptional subset.
def H2 : Prop :=
  ∀ n k : ℕ, 0 < k →
    (∀ i : ℕ, i < k → 1 < n + i + 1 ∧ ¬ Nat.Prime (n + i + 1)) →
  let R (i p : ℕ) := p.Prime ∧ p ∣ n + i + 1 ∧
    (∃ e : ℕ, k ≤ p ^ e ∧ p ^ e ∣ n + i + 1) ∧
    (k ≤ p ∨ ∀ q : ℕ, q.Prime → q ∣ n + i + 1 → q < k)
  let F (i p : ℕ) := p.Prime ∧ p ∣ n + i + 1 ∧ ∀ j < k, ¬ R j p
  ∀ t : Finset ℕ, t ⊆ Finset.range k → 1 < t.card →
    (∀ i ∈ t, ∀ p, ¬ R i p) →
    ∃ i ∈ t, ∃ p, F i p ∧ ∀ j ∈ t, F j p → j = i

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137678.main := by
  intro h1 h2 n k hk hc
  let R (i p : ℕ) := p.Prime ∧ p ∣ n + i + 1 ∧
    (∃ e : ℕ, k ≤ p ^ e ∧ p ^ e ∣ n + i + 1) ∧
    (k ≤ p ∨ ∀ q : ℕ, q.Prime → q ∣ n + i + 1 → q < k)
  let F (i p : ℕ) := p.Prime ∧ p ∣ n + i + 1 ∧ ∀ j < k, ¬ R j p
  let G (i p : ℕ) := R i p ∨ F i p
  have hpick : ∀ t : Finset ℕ, t ⊆ Finset.range k → t.Nonempty →
      ∃ i ∈ t, ∃ p, G i p ∧ ∀ j ∈ t, G j p → j = i := by
    intro t hsub hne
    have lt (i : ℕ) (hi : i ∈ t) : i < k := Finset.mem_range.mp (hsub hi)
    by_cases h : ∃ i ∈ t, ∃ p, R i p
    · obtain ⟨i, hi, p, hr⟩ := h
      refine ⟨i, hi, p, Or.inl hr, ?_⟩
      intro j hj hg
      rcases hg with h' | h'
      · obtain ⟨e, he, hd⟩ := h'.2.2.1
        obtain ⟨f, hf, hg'⟩ := hr.2.2.1
        exact large_unique (lt j hj) (lt i hi) he hf hd hg'
      · exact (h'.2.2 i (lt i hi) hr).elim
    have hex : ∀ i ∈ t, ∀ p, ¬ R i p := by
      intro i hi p hr
      exact h ⟨i, hi, p, hr⟩
    have hfree : ∃ i ∈ t, ∃ p, F i p ∧ ∀ j ∈ t, F j p → j = i := by
      by_cases hmany : 1 < t.card
      · exact h2 n k hk hc t hsub hmany hex
      have hpos := Finset.card_pos.mpr hne
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      have hit : i ∈ t := by rw [hi]; exact Finset.mem_singleton_self i
      obtain ⟨p, hf⟩ := h1 n k hk hc i (lt i hit) (hex i hit)
      refine ⟨i, hit, p, hf, ?_⟩
      intro j hj _
      rw [hi] at hj
      exact Finset.mem_singleton.mp hj
    obtain ⟨i, hi, p, hf, hu⟩ := hfree
    refine ⟨i, hi, p, Or.inr hf, ?_⟩
    intro j hj hg
    exact hg.elim (fun hr => (hex j hj p hr).elim) (hu j hj)
  obtain ⟨f, hf, hinj⟩ := peel G (Finset.range k) hpick
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    exact (hf i (Finset.mem_range.mpr hi)).elim (fun h => h.1) (fun h => h.1)
  · intro i j hi hj
    exact hinj i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj)
  · intro i hi
    exact (hf i (Finset.mem_range.mpr hi)).elim (fun h => h.2.1) (fun h => h.2.1)

end OMA.R_oeis_a137678_R1
