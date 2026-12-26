import OMAStatements.S_extremal_square_free_four_letters

/-!
# Reduction of `extremal-square-free-four-letters` to squares of bounded half-length

Target: every square-free word over four letters stays square-free after inserting some letter at
some position (`OMA.S_extremal_square_free_four_letters.main`).

What is proved here (`tail`): in a square-free word of length `n`, at most `80 n / m` pairs
(gap, letter) are such that inserting the letter at the gap completes a square of half-length
`≥ m`. So if the pairs that complete no square of half-length `≤ L` are denser than `80 / (L + 1)`,
some pair completes no square at all.

* `H1` (long words): for some `L`, in every square-free word `w` with `|w| ≥ 100` more than
  `80 |w| / (L + 1)` pairs complete no square of half-length `≤ L`. Only squares of bounded length
  occur in it.
* `H2` (short words): no square-free word of length `< 100` is extremal.

The idea of counting square-completing insertions by half-length is due to L. Hong and S. Zhang
(arXiv 2107.13123) and E. K. Hng and S. Rathke (arXiv 2608.10591), who settle five or more letters.
Neither `H1` nor `H2` is proved here.
-/

namespace OMA.R_extremal_square_free_four_letters_R1

open OMA.S_extremal_square_free_four_letters

open Classical in
/-- Long words: many insertions complete no square of half-length at most `L`. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ w : List (Fin 4), SquareFree w → 100 ≤ w.length →
    80 * w.length < (L + 1) *
      ((Finset.range (w.length + 1) ×ˢ (Finset.univ : Finset (Fin 4))).filter
        (fun p : ℕ × Fin 4 => ∀ i ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → i + 2 * ℓ ≤ w.length + 1 →
          ((w.take p.1 ++ p.2 :: w.drop p.1).drop i).take ℓ ≠
            ((w.take p.1 ++ p.2 :: w.drop p.1).drop (i + ℓ)).take ℓ)).card

/-- Short words: no square-free word of length less than `100` is extremal. -/
def H2 : Prop :=
  ∀ w : List (Fin 4), SquareFree w → w.length < 100 →
    ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SquareFree (u ++ a :: v)

/-- A set of naturals whose elements are pairwise at least `m / 4` apart. -/
lemma spaced (m : ℕ) (A : Finset ℕ) :
    (∀ x ∈ A, ∀ y ∈ A, x < y → m + 4 * x ≤ 4 * y) →
      ∀ lo hi : ℕ, (∀ x ∈ A, lo ≤ x ∧ x ≤ hi) → A.Nonempty → m * A.card + 4 * lo ≤ 4 * hi + m := by
  induction A using Finset.induction_on_max with
  | empty => intro _ _ _ _ h; exact absurd h (by simp)
  | insert a s hs ih =>
    intro hsep lo hi hb _
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.card_insert_of_notMem ha]
    have hba := hb a (Finset.mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp; omega
    · obtain ⟨y, hy, hmax⟩ := s.exists_max_image id hne
      have h1 := ih (fun x hx z hz h => hsep x (Finset.mem_insert_of_mem hx) z
        (Finset.mem_insert_of_mem hz) h) lo y
        (fun x hx => ⟨(hb x (Finset.mem_insert_of_mem hx)).1, hmax x hx⟩) hne
      have h2 := hsep y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self _ _) (hs y hy)
      have : m * (s.card + 1) = m * s.card + m := by ring
      omega

/-- Geometric summation over the scales `[m, 5m/4]`. -/
lemma count (n : ℕ) (F : Finset (ℕ × ℕ)) (hb : ∀ x ∈ F, x.2 ≤ n)
    (hr : ∀ x ∈ F, ∀ y ∈ F, ∀ m, m ≤ x.2 → m ≤ y.2 → y.1 + m ≤ n + x.1)
    (hs : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x.1 ≤ y.1 → ∀ m, 1 ≤ m → m ≤ x.2 → m ≤ y.2 →
      x.2 ≤ m + m / 4 → y.2 ≤ m + m / 4 → m + 4 * x.1 ≤ 4 * y.1) :
    ∀ k m : ℕ, 1 ≤ m → n + 1 ≤ m + k → m * (F.filter (fun x => m ≤ x.2)).card ≤ 20 * n := by
  intro k
  induction k with
  | zero =>
    intro m _ hk
    have : F.filter (fun x => m ≤ x.2) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro x hx h
      have := hb x hx
      omega
    simp [this]
  | succ k ih =>
    intro m hm hk
    have h1 := ih (m + m / 4 + 1) (by omega) (by omega)
    set S := F.filter (fun x => m ≤ x.2 ∧ x.2 ≤ m + m / 4) with hS
    set R := F.filter (fun x => m + m / 4 + 1 ≤ x.2) with hR
    have hU : (F.filter (fun x => m ≤ x.2)).card ≤ S.card + R.card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le S R)
      intro x hx
      simp only [hS, hR, Finset.mem_union, Finset.mem_filter] at hx ⊢
      rcases Nat.lt_or_ge (m + m / 4) x.2 with h | h
      · exact Or.inr ⟨hx.1, h⟩
      · exact Or.inl ⟨hx.1, hx.2, h⟩
    have hSc : m * S.card ≤ 4 * n := by
      rcases S.eq_empty_or_nonempty with h0 | hne
      · simp [h0]
      have hmem : ∀ x ∈ S, x ∈ F ∧ m ≤ x.2 ∧ x.2 ≤ m + m / 4 := by
        intro x hx; simpa [hS] using hx
      have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
        intro x hx y hy hxy
        by_contra hne'
        obtain ⟨a1, a2, a3⟩ := hmem x hx
        obtain ⟨b1, b2, b3⟩ := hmem y hy
        have := hs x a1 y b1 hne' (le_of_eq hxy) m hm a2 b2 a3 b3
        have hxy' : x.1 = y.1 := hxy
        omega
      have hcard : (S.image Prod.fst).card = S.card := Finset.card_image_of_injOn hinj
      obtain ⟨x0, hx0, hmin⟩ := S.exists_min_image Prod.fst hne
      obtain ⟨x1, hx1, hmax⟩ := S.exists_max_image Prod.fst hne
      have := spaced m (S.image Prod.fst) (by
        intro x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨a1, a2, a3⟩ := hmem x' hx'
        obtain ⟨b1, b2, b3⟩ := hmem y' hy'
        exact hs x' a1 y' b1 (by rintro rfl; exact lt_irrefl _ hxy) hxy.le m hm a2 b2 a3 b3)
        x0.1 x1.1 (by
        intro x hx
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
        exact ⟨hmin x' hx', hmax x' hx'⟩) (hne.image _)
      rw [hcard] at this
      have h3 := hr x0 (hmem x0 hx0).1 x1 (hmem x1 hx1).1 m (hmem x0 hx0).2.1 (hmem x1 hx1).2.1
      omega
    have h4 : 5 * m * R.card ≤ 4 * (m + m / 4 + 1) * R.card :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : m * (F.filter (fun x => m ≤ x.2)).card ≤ m * (S.card + R.card) :=
      Nat.mul_le_mul_left _ hU
    have e1 : 5 * m * R.card = 5 * (m * R.card) := by ring
    have e2 : 4 * (m + m / 4 + 1) * R.card = 4 * ((m + m / 4 + 1) * R.card) := by ring
    have e3 : m * (S.card + R.card) = m * S.card + m * R.card := by ring
    omega

/-- Blocks of one class occur at most `20 n / m` times. -/
lemma class_bound (n m : ℕ) (hm : 1 ≤ m) (P : ℕ → ℕ → Prop) (col : ℕ → ℕ → Fin 4)
    (hb : ∀ b l, P b l → l ≤ n ∧ b ≤ n)
    (hr : ∀ b l b' l', P b l → P b' l' → ∀ m, m ≤ l → m ≤ l' → b' + m ≤ n + b)
    (hs : ∀ b l b' l', P b l → P b' l' → (b ≠ b' ∨ l ≠ l') → b ≤ b' → ∀ m, 1 ≤ m → m ≤ l →
      m ≤ l' → l ≤ m + m / 4 → l' ≤ m + m / 4 → m + 4 * b ≤ 4 * b') (T : Finset (ℕ × Fin 4))
    (hT : ∀ p ∈ T, ∃ l, m ≤ l ∧ P p.1 l ∧ col p.1 l = p.2) : m * T.card ≤ 20 * n := by
  classical
  set F := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun x : ℕ × ℕ => P x.1 x.2)
    with hF
  have hFP : ∀ x ∈ F, P x.1 x.2 := fun x hx => (Finset.mem_filter.1 hx).2
  have key := count n F (fun x hx => (hb _ _ (hFP x hx)).1)
    (fun x hx y hy => hr _ _ _ _ (hFP x hx) (hFP y hy))
    (fun x hx y hy hne => hs _ _ _ _ (hFP x hx) (hFP y hy) (by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2))) (n + 1) m hm (by omega)
  refine le_trans (Nat.mul_le_mul_left m ?_) key
  refine le_trans (Finset.card_le_card (t := (F.filter (fun x => m ≤ x.2)).image
    (fun x => (x.1, col x.1 x.2))) ?_) Finset.card_image_le
  intro p hp
  obtain ⟨l, h1, h2, h3⟩ := hT p hp
  have := hb _ _ h2
  refine Finset.mem_image.2 ⟨(p.1, l), ?_, Prod.ext rfl h3⟩
  simp only [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨⟨by omega, by omega⟩, h2⟩, h1⟩

section blocks
variable {α : Type} (f : ℕ → α) (n : ℕ)
  (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ n → ¬ ∀ j, i ≤ j → j < i + l → f j = f (j + l))
include hsq

lemma adj (i : ℕ) (hi : i + 2 ≤ n) (h : f i = f (i + 1)) : False :=
  hsq i 1 le_rfl (by omega) (fun j h1 h2 => by
    obtain rfl : j = i := by omega
    exact h)

lemma sepIr (a d b a' d' b' m : ℕ) (hd : 1 ≤ d) (_hd' : 1 ≤ d')
    (_h1 : a ≤ b) (h2 : b ≤ a + d) (_h3 : a + 2 * d + 1 ≤ n)
    (h5 : ∀ j, b ≤ j → j < a + d → f j = f (j + (d + 1))) (h6 : d ≤ 2 * (a + d - b))
    (h1' : a' ≤ b') (h2' : b' ≤ a' + d') (h3' : a' + 2 * d' + 1 ≤ n)
    (h4' : ∀ j, a' ≤ j → j < b' → f j = f (j + d'))
    (h5' : ∀ j, b' ≤ j → j < a' + d' → f j = f (j + (d' + 1))) (h6' : d' ≤ 2 * (a' + d' - b'))
    (hne : b ≠ b' ∨ d ≠ d') (hbb : b ≤ b') (hm1 : m ≤ d + 1) (hm2 : m ≤ d' + 1)
    (hm3 : d + 1 ≤ m + m / 4) (hm4 : d' + 1 ≤ m + m / 4) : m + 4 * b ≤ 4 * b' := by
  by_contra hcon
  rcases lt_trichotomy d d' with h | h | h
  · refine hsq (b' + (d + 1)) (d' - d) (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := h5 (j - (d + 1)) (by omega) (by omega)
    have e2 := h5' (j - (d + 1)) (by omega) (by omega)
    rw [show j - (d + 1) + (d + 1) = j by omega] at e1
    rw [show j - (d + 1) + (d' + 1) = j + (d' - d) by omega] at e2
    exact e1.symm.trans e2
  · subst h
    have hlt : b < b' := by omega
    rcases Nat.lt_or_ge a' b' with h7 | h7
    · have e1 := h5 (b' - 1) (by omega) (by omega)
      have e2 := h4' (b' - 1) (by omega) (by omega)
      refine adj f n hsq (b' - 1 + d) (by omega) ?_
      exact e2.symm.trans e1
    · refine hsq (b' - 1) (d + 1) (by omega) (by omega) (fun j hj1 hj2 => ?_)
      rcases Nat.lt_or_ge j b' with h8 | h8
      · exact h5 j (by omega) (by omega)
      · exact h5' j h8 (by omega)
  · refine hsq (b' + (d' + 1)) (d - d') (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := h5 (j - (d' + 1)) (by omega) (by omega)
    have e2 := h5' (j - (d' + 1)) (by omega) (by omega)
    rw [show j - (d' + 1) + (d' + 1) = j by omega] at e2
    rw [show j - (d' + 1) + (d + 1) = j + (d - d') by omega] at e1
    exact e2.symm.trans e1

lemma sepIl (a d b a' d' b' m : ℕ) (hd : 1 ≤ d) (_hd' : 1 ≤ d')
    (_h1 : a ≤ b) (h2 : b ≤ a + d) (h3 : a + 2 * d + 1 ≤ n)
    (h4 : ∀ j, a ≤ j → j < b → f j = f (j + d))
    (h5 : ∀ j, b ≤ j → j < a + d → f j = f (j + (d + 1))) (h6 : d ≤ 2 * (b - a))
    (_h1' : a' ≤ b') (h2' : b' ≤ a' + d') (h3' : a' + 2 * d' + 1 ≤ n)
    (h4' : ∀ j, a' ≤ j → j < b' → f j = f (j + d')) (h6' : d' ≤ 2 * (b' - a'))
    (hne : b ≠ b' ∨ d ≠ d') (hbb : b ≤ b') (hm1 : m ≤ d + 1) (hm2 : m ≤ d' + 1)
    (hm3 : d + 1 ≤ m + m / 4) (hm4 : d' + 1 ≤ m + m / 4) : m + 4 * b ≤ 4 * b' := by
  by_contra hcon
  rcases lt_trichotomy d d' with h | h | h
  · refine hsq (b - (d' - d) + d) (d' - d) (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := h4 (j - d) (by omega) (by omega)
    have e2 := h4' (j - d) (by omega) (by omega)
    rw [show j - d + d = j by omega] at e1
    rw [show j - d + d' = j + (d' - d) by omega] at e2
    exact e1.symm.trans e2
  · subst h
    have hlt : b < b' := by omega
    rcases Nat.lt_or_ge b (a + d) with h7 | h7
    · have e1 := h5 b le_rfl h7
      have e2 := h4' b (by omega) hlt
      exact adj f n hsq (b + d) (by omega) (e2.symm.trans e1)
    · exact hsq a d hd (by omega) (fun j hj1 hj2 => h4 j hj1 (by omega))
  · refine hsq (b - (d - d') + d') (d - d') (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := h4 (j - d') (by omega) (by omega)
    have e2 := h4' (j - d') (by omega) (by omega)
    rw [show j - d' + d' = j by omega] at e2
    rw [show j - d' + d = j + (d - d') by omega] at e1
    exact e2.symm.trans e1

lemma sepIIr (a d g a' d' g' m : ℕ) (hd : 1 ≤ d) (_hd' : 1 ≤ d')
    (_h1 : a ≤ g) (h2 : g ≤ a + d) (_h3 : a + 2 * d + 1 ≤ n)
    (h5 : ∀ j, g < j → j ≤ a + d → f j = f (j + d)) (h6 : d ≤ 2 * (a + d - g))
    (h1' : a' ≤ g') (h2' : g' ≤ a' + d') (h3' : a' + 2 * d' + 1 ≤ n)
    (h4' : ∀ j, a' ≤ j → j < g' → f j = f (j + (d' + 1)))
    (h5' : ∀ j, g' < j → j ≤ a' + d' → f j = f (j + d')) (h6' : d' ≤ 2 * (a' + d' - g'))
    (hne : g + (d + 1) ≠ g' + (d' + 1) ∨ d ≠ d') (hbb : g + (d + 1) ≤ g' + (d' + 1))
    (hm1 : m ≤ d + 1) (hm2 : m ≤ d' + 1)
    (hm3 : d + 1 ≤ m + m / 4) (hm4 : d' + 1 ≤ m + m / 4) :
    m + 4 * (g + (d + 1)) ≤ 4 * (g' + (d' + 1)) := by
  by_contra hcon
  rcases lt_trichotomy d d' with h | h | h
  · refine hsq (g' + 1) (d' - d) (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := h5' j (by omega) (by omega)
    have e2 := h5 (j + (d' - d)) (by omega) (by omega)
    rw [show j + (d' - d) + d = j + d' by omega] at e2
    exact e1.trans e2.symm
  · subst h
    have hlt : g < g' := by omega
    have e1 := h5 g' hlt (by omega)
    rcases Nat.lt_or_ge a' g' with h7 | h7
    · have e2 := h4' (g' - 1) (by omega) (by omega)
      rw [show g' - 1 + (d + 1) = g' + d by omega] at e2
      refine adj f n hsq (g' - 1) (by omega) ?_
      rw [show g' - 1 + 1 = g' by omega]
      exact e2.trans e1.symm
    · refine hsq g' d hd (by omega) (fun j hj1 hj2 => ?_)
      rcases Nat.eq_or_lt_of_le hj1 with h8 | h8
      · rw [← h8]; exact e1
      · exact h5' j h8 (by omega)
  · refine hsq (g' + d' + 1 - d) (d - d') (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have e1 := h5 j (by omega) (by omega)
    have e2 := h5' (j + (d - d')) (by omega) (by omega)
    rw [show j + (d - d') + d' = j + d by omega] at e2
    exact e1.trans e2.symm

lemma sepIIl (a d g a' d' g' m : ℕ) (_hd : 1 ≤ d) (_hd' : 1 ≤ d')
    (_h1 : a ≤ g) (h2 : g ≤ a + d) (h3 : a + 2 * d + 1 ≤ n)
    (h4 : ∀ j, a ≤ j → j < g → f j = f (j + (d + 1)))
    (h5 : ∀ j, g < j → j ≤ a + d → f j = f (j + d)) (h6 : d ≤ 2 * (g - a))
    (_h1' : a' ≤ g') (h2' : g' ≤ a' + d') (h3' : a' + 2 * d' + 1 ≤ n)
    (h4' : ∀ j, a' ≤ j → j < g' → f j = f (j + (d' + 1))) (h6' : d' ≤ 2 * (g' - a'))
    (hne : g + (d + 1) ≠ g' + (d' + 1) ∨ d ≠ d') (hbb : g + (d + 1) ≤ g' + (d' + 1))
    (hm1 : m ≤ d + 1) (hm2 : m ≤ d' + 1)
    (hm3 : d + 1 ≤ m + m / 4) (hm4 : d' + 1 ≤ m + m / 4) :
    m + 4 * (g + (d + 1)) ≤ 4 * (g' + (d' + 1)) := by
  by_contra hcon
  rcases lt_trichotomy d d' with h | h | h
  · refine hsq (g + (d + 1) - (d' - d) - (d' + 1)) (d' - d) (by omega) (by omega)
      (fun j hj1 hj2 => ?_)
    have e1 := h4' j (by omega) (by omega)
    have e2 := h4 (j + (d' - d)) (by omega) (by omega)
    rw [show j + (d' - d) + (d + 1) = j + (d' + 1) by omega] at e2
    exact e1.trans e2.symm
  · subst h
    have hlt : g < g' := by omega
    have e1 := h4' g (by omega) hlt
    rcases Nat.lt_or_ge g (a + d) with h7 | h7
    · have e2 := h5 (g + 1) (by omega) (by omega)
      rw [show g + 1 + d = g + (d + 1) by omega] at e2
      exact adj f n hsq g (by omega) (e1.trans e2.symm)
    · refine hsq a (d + 1) (by omega) (by omega) (fun j hj1 hj2 => ?_)
      rcases Nat.lt_or_ge j g with h8 | h8
      · exact h4 j hj1 h8
      · obtain rfl : j = g := by omega
        exact e1
  · refine hsq (g + (d + 1) - (d - d') - (d + 1)) (d - d') (by omega) (by omega)
      (fun j hj1 hj2 => ?_)
    have e1 := h4 j (by omega) (by omega)
    have e2 := h4' (j + (d - d')) (by omega) (by omega)
    rw [show j + (d - d') + (d' + 1) = j + (d + 1) by omega] at e2
    exact e1.trans e2.symm

end blocks
lemma sq_iff {α : Type} (v : List α) (i l : ℕ) :
    (v.drop i).take l = (v.drop (i + l)).take l ↔ ∀ t, t < l → v[i + t]? = v[i + l + t]? := by
  constructor
  · intro h t ht
    have := congrArg (fun x : List α => x[t]?) h
    simpa [List.getElem?_take, List.getElem?_drop, ht] using this
  · intro h
    apply List.ext_getElem?
    intro t
    by_cases ht : t < l
    · simpa [List.getElem?_take, List.getElem?_drop, ht] using h t ht
    · simp [ht]

lemma ins_get {α : Type} (w : List α) (b : ℕ) (c : α) (hb : b ≤ w.length) (j : ℕ) :
    (w.take b ++ c :: w.drop b)[j]? =
      if j < b then w[j]? else if j = b then some c else w[j - 1]? := by
  have hl : (w.take b).length = b := by simp [hb]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left (by omega), List.getElem?_take, if_pos h1]
  · subst h2
    rw [List.getElem?_append_right (by omega)]
    simp [hl]
  · rw [List.getElem?_append_right (by omega), hl]
    obtain ⟨k, rfl⟩ : ∃ k, j = b + k + 1 := ⟨j - b - 1, by omega⟩
    rw [show b + k + 1 - b = k + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
    congr 1

lemma extract (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (b : ℕ) (c : Fin 4) (hb : b ≤ w.length) (i l : ℕ) (hl : 2 ≤ l) (hi : i + 2 * l ≤ w.length + 1)
    (h : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?) :
    (∃ a d, l = d + 1 ∧ 1 ≤ d ∧ a ≤ b ∧ b ≤ a + d ∧ a + 2 * d + 1 ≤ w.length ∧
      (∀ j, a ≤ j → j < b → w[j]? = w[j + d]?) ∧
      (∀ j, b ≤ j → j < a + d → w[j]? = w[j + (d + 1)]?) ∧ (w[b + l - 1]?).getD 0 = c) ∨
    (∃ a d g, l = d + 1 ∧ b = g + (d + 1) ∧ 1 ≤ d ∧ a ≤ g ∧ g ≤ a + d ∧
      a + 2 * d + 1 ≤ w.length ∧ (∀ j, a ≤ j → j < g → w[j]? = w[j + (d + 1)]?) ∧
      (∀ j, g < j → j ≤ a + d → w[j]? = w[j + d]?) ∧ (w[b - l]?).getD 0 = c) := by
  have h' : ∀ j, i ≤ j → j < i + l → (if j < b then w[j]? else if j = b then some c else w[j - 1]?) =
      (if j + l < b then w[j + l]? else if j + l = b then some c else w[j + l - 1]?) := by
    intro j h1 h2
    have := h (j - i) (by omega)
    rwa [ins_get w b c hb, ins_get w b c hb, show i + (j - i) = j by omega,
      show i + l + (j - i) = j + l by omega] at this
  rcases Nat.lt_or_ge b i with h1 | h1
  · refine absurd (fun j hj1 hj2 => ?_) (hsq (i - 1) l (by omega) (by omega))
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  rcases Nat.lt_or_ge b (i + l) with h2 | h2
  · refine Or.inl ⟨i, l - 1, by omega, by omega, h1, by omega, by omega, ?_, ?_, ?_⟩
    · intro j hj1 hj2
      have := h' j hj1 (by omega)
      rw [if_pos hj2, if_neg (by omega), if_neg (by omega)] at this
      rwa [show j + (l - 1) = j + l - 1 by omega]
    · intro j hj1 hj2
      have := h' (j + 1) (by omega) (by omega)
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
      rw [show j + (l - 1 + 1) = j + 1 + l - 1 by omega]
      rwa [show j + 1 - 1 = j by omega] at this
    · have := h' b h1 h2
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)] at this
      rw [← this]; rfl
  rcases Nat.lt_or_ge b (i + 2 * l) with h3 | h3
  · refine Or.inr ⟨i, l - 1, b - l, by omega, by omega, by omega, by omega, by omega, by omega,
      ?_, ?_, ?_⟩
    · intro j hj1 hj2
      have := h' j hj1 (by omega)
      rw [if_pos (by omega), if_pos (by omega)] at this
      rwa [show j + (l - 1 + 1) = j + l by omega]
    · intro j hj1 hj2
      have := h' j (by omega) (by omega)
      rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)] at this
      rwa [show j + (l - 1) = j + l - 1 by omega]
    · have := h' (b - l) (by omega) (by omega)
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)] at this
      rw [this]; rfl
  · refine absurd (fun j hj1 hj2 => ?_) (hsq i l (by omega) (by omega))
    have := h' j hj1 (by omega)
    rwa [if_pos (by omega), if_pos (by omega)] at this

/-- Tail bound: at most `80 |w| / m` pairs (gap, letter) complete a square of half-length `≥ m`. -/
lemma tail (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (m : ℕ) (hm : 2 ≤ m) (T : Finset (ℕ × Fin 4))
    (hT : ∀ p ∈ T, p.1 ≤ w.length ∧ ∃ i l, m ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?) : m * T.card ≤ 80 * w.length := by
  classical
  have B1 := class_bound w.length m (by omega) (fun b l => ∃ a d, l = d + 1 ∧ 1 ≤ d ∧ a ≤ b ∧
      b ≤ a + d ∧ a + 2 * d + 1 ≤ w.length ∧ (∀ j, a ≤ j → j < b → w[j]? = w[j + d]?) ∧
      (∀ j, b ≤ j → j < a + d → w[j]? = w[j + (d + 1)]?) ∧ d ≤ 2 * (a + d - b))
    (fun b l => (w[b + l - 1]?).getD 0)
    (by rintro b l ⟨a, d, rfl, h⟩; omega)
    (by rintro b l b' l' ⟨a, d, rfl, h⟩ ⟨a', d', rfl, h'⟩ m; omega)
    (by
      rintro b l b' l' ⟨a, d, rfl, h0, h1, h2, h3, h4, h5, h6⟩
        ⟨a', d', rfl, h0', h1', h2', h3', h4', h5', h6'⟩ hne hbb m _ m1 m2 m3 m4
      exact sepIr (fun j => w[j]?) w.length hsq a d b a' d' b' m h0 h0' h1 h2 h3 h5 h6 h1' h2' h3'
        h4' h5' h6' (by omega) hbb m1 m2 m3 m4)
  have B2 := class_bound w.length m (by omega) (fun b l => ∃ a d, l = d + 1 ∧ 1 ≤ d ∧ a ≤ b ∧
      b ≤ a + d ∧ a + 2 * d + 1 ≤ w.length ∧ (∀ j, a ≤ j → j < b → w[j]? = w[j + d]?) ∧
      (∀ j, b ≤ j → j < a + d → w[j]? = w[j + (d + 1)]?) ∧ d ≤ 2 * (b - a))
    (fun b l => (w[b + l - 1]?).getD 0)
    (by rintro b l ⟨a, d, rfl, h⟩; omega)
    (by rintro b l b' l' ⟨a, d, rfl, h⟩ ⟨a', d', rfl, h'⟩ m; omega)
    (by
      rintro b l b' l' ⟨a, d, rfl, h0, h1, h2, h3, h4, h5, h6⟩
        ⟨a', d', rfl, h0', h1', h2', h3', h4', h5', h6'⟩ hne hbb m _ m1 m2 m3 m4
      exact sepIl (fun j => w[j]?) w.length hsq a d b a' d' b' m h0 h0' h1 h2 h3 h4 h5 h6 h1' h2'
        h3' h4' h6' (by omega) hbb m1 m2 m3 m4)
  have B3 := class_bound w.length m (by omega) (fun b l => ∃ a d g, l = d + 1 ∧ b = g + (d + 1) ∧
      1 ≤ d ∧ a ≤ g ∧ g ≤ a + d ∧ a + 2 * d + 1 ≤ w.length ∧
      (∀ j, a ≤ j → j < g → w[j]? = w[j + (d + 1)]?) ∧
      (∀ j, g < j → j ≤ a + d → w[j]? = w[j + d]?) ∧ d ≤ 2 * (a + d - g))
    (fun b l => (w[b - l]?).getD 0)
    (by rintro b l ⟨a, d, g, rfl, rfl, h⟩; omega)
    (by rintro b l b' l' ⟨a, d, g, rfl, rfl, h⟩ ⟨a', d', g', rfl, rfl, h'⟩ m; omega)
    (by
      rintro b l b' l' ⟨a, d, g, rfl, rfl, h0, h1, h2, h3, h4, h5, h6⟩
        ⟨a', d', g', rfl, rfl, h0', h1', h2', h3', h4', h5', h6'⟩ hne hbb m _ m1 m2 m3 m4
      exact sepIIr (fun j => w[j]?) w.length hsq a d g a' d' g' m h0 h0' h1 h2 h3 h5 h6 h1' h2' h3'
        h4' h5' h6' (by omega) hbb m1 m2 m3 m4)
  have B4 := class_bound w.length m (by omega) (fun b l => ∃ a d g, l = d + 1 ∧ b = g + (d + 1) ∧
      1 ≤ d ∧ a ≤ g ∧ g ≤ a + d ∧ a + 2 * d + 1 ≤ w.length ∧
      (∀ j, a ≤ j → j < g → w[j]? = w[j + (d + 1)]?) ∧
      (∀ j, g < j → j ≤ a + d → w[j]? = w[j + d]?) ∧ d ≤ 2 * (g - a))
    (fun b l => (w[b - l]?).getD 0)
    (by rintro b l ⟨a, d, g, rfl, rfl, h⟩; omega)
    (by rintro b l b' l' ⟨a, d, g, rfl, rfl, h⟩ ⟨a', d', g', rfl, rfl, h'⟩ m; omega)
    (by
      rintro b l b' l' ⟨a, d, g, rfl, rfl, h0, h1, h2, h3, h4, h5, h6⟩
        ⟨a', d', g', rfl, rfl, h0', h1', h2', h3', h4', h5', h6'⟩ hne hbb m _ m1 m2 m3 m4
      exact sepIIl (fun j => w[j]?) w.length hsq a d g a' d' g' m h0 h0' h1 h2 h3 h4 h5 h6 h1' h2'
        h3' h4' h6' (by omega) hbb m1 m2 m3 m4)
  have C1 := B1 (T.filter _) (fun p hp => (Finset.mem_filter.1 hp).2)
  have C2 := B2 (T.filter _) (fun p hp => (Finset.mem_filter.1 hp).2)
  have C3 := B3 (T.filter _) (fun p hp => (Finset.mem_filter.1 hp).2)
  have C4 := B4 (T.filter _) (fun p hp => (Finset.mem_filter.1 hp).2)
  have key : ∀ A B C D : Finset (ℕ × Fin 4), T ⊆ (A ∪ B) ∪ (C ∪ D) → m * A.card ≤ 20 * w.length →
      m * B.card ≤ 20 * w.length → m * C.card ≤ 20 * w.length → m * D.card ≤ 20 * w.length →
      m * T.card ≤ 80 * w.length := by
    intro A B C D hsub hA hB hC hD
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (A ∪ B) (C ∪ D)
    have h3 := Finset.card_union_le A B
    have h4 := Finset.card_union_le C D
    have h5 : m * T.card ≤ m * (A.card + B.card + (C.card + D.card)) :=
      Nat.mul_le_mul_left m (by omega)
    have h6 : m * (A.card + B.card + (C.card + D.card)) =
      m * A.card + m * B.card + (m * C.card + m * D.card) := by ring
    omega
  refine key _ _ _ _ ?_ C1 C2 C3 C4
  intro p hp
  obtain ⟨hb, i, l, hl, hi, h⟩ := hT p hp
  simp only [Finset.mem_union, Finset.mem_filter]
  rcases extract w hsq p.1 p.2 hb i l (by omega) hi h with
    ⟨a, d, e, h0, h1, h2, h3, h4, h5, hc⟩ | ⟨a, d, g, e, e', h0, h1, h2, h3, h4, h5, hc⟩
  · rcases Nat.le_total (p.1 - a) (a + d - p.1) with h6 | h6
    · exact Or.inl (Or.inl ⟨hp, l, hl, ⟨a, d, e, h0, h1, h2, h3, h4, h5, by omega⟩, hc⟩)
    · exact Or.inl (Or.inr ⟨hp, l, hl, ⟨a, d, e, h0, h1, h2, h3, h4, h5, by omega⟩, hc⟩)
  · rcases Nat.le_total (g - a) (a + d - g) with h6 | h6
    · exact Or.inr (Or.inl ⟨hp, l, hl, ⟨a, d, g, e, e', h0, h1, h2, h3, h4, h5, by omega⟩, hc⟩)
    · exact Or.inr (Or.inr ⟨hp, l, hl, ⟨a, d, g, e, e', h0, h1, h2, h3, h4, h5, by omega⟩, hc⟩)

theorem main : H1 → H2 → type_of% @OMA.S_extremal_square_free_four_letters.main := by
  classical
  rintro ⟨L, hL⟩ h2 w hw
  rcases Nat.lt_or_ge w.length 100 with hn | hn
  · exact h2 w hw hn
  by_contra hcon
  have hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]? := by
    intro i l h1 h3 h
    refine hw i (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨h1, by omega⟩) h3 ?_
    rw [sq_iff]
    intro t ht
    have := h (i + t) (by omega) (by omega)
    rwa [show i + t + l = i + l + t by omega] at this
  have key := hL w hw hn
  -- `L = 0` leaves too few pairs
  have hL1 : 1 ≤ L := by
    by_contra h0
    obtain rfl : L = 0 := by omega
    have := lt_of_lt_of_le key (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
    simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    omega
  refine absurd (tail w hsq (L + 1) (by omega) _ ?_) (not_le.2 key)
  intro p hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  have hb : p.1 ≤ w.length := by
    have := (Finset.mem_product.1 hp1).1
    have := Finset.mem_range.1 this
    omega
  refine ⟨hb, ?_⟩
  by_contra hno
  refine hcon ⟨w.take p.1, w.drop p.1, p.2, (List.take_append_drop _ _).symm, ?_⟩
  have hlen : (w.take p.1 ++ p.2 :: w.drop p.1).length = w.length + 1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  intro i hi l hl hil heq
  rw [hlen] at hi hl hil
  obtain ⟨hl1, _⟩ := Finset.mem_Icc.1 hl
  rcases Nat.lt_or_ge L l with h | h
  · exact hno ⟨i, l, h, hil, (sq_iff _ _ _).1 heq⟩
  · exact hp2 i l hl1 h hil heq

end OMA.R_extremal_square_free_four_letters_R1
