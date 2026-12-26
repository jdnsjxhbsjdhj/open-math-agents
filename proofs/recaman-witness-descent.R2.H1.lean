import OMAReductions.R_recaman_witness_descent_R2

-- Proof of recaman-witness-descent.R2.H1
-- Credit: @longvvy

open OMA.S_recaman_witness_descent
open OMA.R_recaman_witness_descent_R2

namespace H1Local

/-- A witness `s < t` whose interval `[s, t)` avoids the ordered pair `(u s + 2, u s - 2)`. -/
def GoodWit (u : ℕ → ℤ) (s t : ℕ) : Prop :=
  s < t ∧ WitnessCond u s t ∧
    ∀ i j : ℕ, s ≤ i → i ≤ j → j < t → u i = u s + 2 → u s - 1 ≤ u j

/-- Shifted partial sum on `[a, b)` relative to base level `p`. -/
def psum (u : ℕ → ℤ) (p : ℤ) (a b : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico a b, (u i - p)

lemma psum_self (u : ℕ → ℤ) (p : ℤ) (a : ℕ) : psum u p a a = 0 := by
  simp [psum]

lemma psum_add (u : ℕ → ℤ) (p : ℤ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    psum u p a b + psum u p b c = psum u p a c :=
  Finset.sum_Ico_consecutive (fun i => u i - p) hab hbc

lemma psum_step (u : ℕ → ℤ) (p : ℤ) {a b : ℕ} (hab : a ≤ b) :
    psum u p a (b + 1) = psum u p a b + (u b - p) := by
  unfold psum
  rw [Finset.sum_Ico_succ_top hab]

lemma psum_step2 (u : ℕ → ℤ) (p : ℤ) {a b : ℕ} (hab : a ≤ b) :
    psum u p a (b + 2) = psum u p a b + (u b - p) + (u (b + 1) - p) := by
  rw [show b + 2 = (b + 1) + 1 by omega, psum_step u p (by omega), psum_step u p hab]

lemma psum_step3 (u : ℕ → ℤ) (p : ℤ) {a b : ℕ} (hab : a ≤ b) :
    psum u p a (b + 3) = psum u p a (b + 2) + (u (b + 2) - p) := by
  rw [show b + 3 = (b + 2) + 1 by omega, psum_step u p (by omega)]

/-- Reset lemma: if a good witness `(s, t)` visits `u s + 2` at `i` and reaches partial sum
at least `1` at some `b` with `i < b < t`, then there is a strictly later good witness
`r` with `b < r < t`. -/
lemma reset {u : ℕ → ℤ} (hw : IsWalk u) {s t i b : ℕ}
    (hg : GoodWit u s t) (hsi : s ≤ i) (hib : i < b) (hbt : b < t)
    (hi : u i = u s + 2) (hb : 1 ≤ psum u (u s) s b) :
    ∃ r, b < r ∧ r < t ∧ GoodWit u r t := by
  classical
  have hlow : ∀ j, i ≤ j → j < t → u s - 1 ≤ u j := fun j hij hjt => hg.2.2 i j hsi hij hjt hi
  have htot : psum u (u s) s t = -1 := hg.2.1.2
  let Z := (Finset.Icc b t).filter (fun r => psum u (u s) s r ≤ 0)
  have htZ : t ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbt.le, le_rfl⟩, by omega⟩
  have hZne : Z.Nonempty := ⟨t, htZ⟩
  let r := Z.min' hZne
  have hrZ : r ∈ Z := Z.min'_mem hZne
  obtain ⟨hrIcc, hrle⟩ := Finset.mem_filter.mp hrZ
  obtain ⟨hbr, hrt⟩ := Finset.mem_Icc.mp hrIcc
  have hbr' : b < r := by
    by_contra h
    have hrb : r = b := by omega
    rw [hrb] at hrle
    omega
  have hr1_pos : 1 ≤ psum u (u s) s (r - 1) := by
    by_contra h
    have hlt : psum u (u s) s (r - 1) ≤ 0 := by omega
    have hmem : r - 1 ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlt⟩
    have := Z.min'_le _ hmem
    omega
  have hstep : psum u (u s) s r = psum u (u s) s (r - 1) + (u (r - 1) - u s) := by
    have := psum_step u (u s) (a := s) (b := r - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hlow_r1 : u s - 1 ≤ u (r - 1) := hlow (r - 1) (by omega) (by omega)
  have hr0 : psum u (u s) s r = 0 := by omega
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
  have hsum_rt : psum u (u s) r t = -1 := by
    have := psum_add u (u s) (a := s) (b := r) (c := t) (by omega) hrt'.le
    omega
  refine ⟨r, hbr', hrt', hrt', ?_, ?_⟩
  · exact ⟨by rw [hur]; exact hg.2.1.1, by rw [hur]; exact hsum_rt⟩
  · intro i' j' hi' hij' hj' heq
    rw [hur] at heq ⊢
    exact hg.2.2 i' j' (by omega) hij' hj' heq

/-- Existence of the maximal good witness `s < t` for any rise with a good witness. -/
lemma exists_max_wit {u : ℕ → ℤ} {t : ℕ} (h : ∃ s < t, GoodWit u s t) :
    ∃ s, GoodWit u s t ∧ ∀ s', GoodWit u s' t → s' ≤ s := by
  classical
  obtain ⟨s0, _, hs0⟩ := h
  let W := (Finset.range t).filter (fun s => GoodWit u s t)
  have hne : W.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs0.1, hs0⟩⟩
  let s := W.max' hne
  obtain ⟨_, hs⟩ := Finset.mem_filter.mp (W.max'_mem hne)
  refine ⟨s, hs, ?_⟩
  intro s' hs'
  exact W.le_max' s' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs'.1, hs'⟩)

/-- A maximal good witness uniquely determines its rise time `t`. -/
lemma max_wit_inj {u : ℕ → ℤ} (hw : IsWalk u) {s t1 t2 : ℕ}
    (up1 : u (t1 + 1) = u t1 + 1) (up2 : u (t2 + 1) = u t2 + 1)
    (hg1 : GoodWit u s t1) (hg2 : GoodWit u s t2)
    (hmax1 : ∀ s', GoodWit u s' t1 → s' ≤ s)
    (hmax2 : ∀ s', GoodWit u s' t2 → s' ≤ s) :
    t1 = t2 := by
  have aux : ∀ {a b : ℕ}, u (a + 1) = u a + 1 →
      GoodWit u s a → GoodWit u s b → (∀ s', GoodWit u s' b → s' ≤ s) → a < b → False := by
    intro a b upa hga hgb hmaxb hab
    have hua : u a = u s + 1 := hga.2.1.1
    have hub : u b = u s + 1 := hgb.2.1.1
    have ha1 : u (a + 1) = u s + 2 := by omega
    have ha1b : a + 1 < b := by
      by_contra h
      have heq : a + 1 = b := by omega
      rw [heq] at ha1; omega
    have hsum2 : psum u (u s) s (a + 2) = 2 := by
      have hst2 := psum_step2 u (u s) (a := s) (b := a) hga.1.le
      have hta : psum u (u s) s a = -1 := hga.2.1.2
      omega
    have ha2b : a + 2 < b := by
      by_contra h
      have heq : a + 2 = b := by omega
      have htb : psum u (u s) s b = -1 := hgb.2.1.2
      rw [heq] at hsum2; omega
    have hsi : s ≤ a + 1 := by have := hga.1; omega
    have hib : a + 1 < a + 2 := by omega
    obtain ⟨r, hr1, _, hgr⟩ := reset hw hgb hsi hib ha2b ha1 (by omega)
    have hle := hmaxb r hgr
    omega
  rcases lt_trichotomy t1 t2 with h | h | h
  · exact (aux up1 hg1 hg2 hmax2 h).elim
  · exact h
  · exact (aux up2 hg2 hg1 hmax1 h).elim

/-- Partial sum is nonnegative when `u j ≥ p` on `[s, b)`. -/
lemma psum_nonneg_of_ge {u : ℕ → ℤ} {p : ℤ} {s b : ℕ}
    (h : ∀ j, s ≤ j → j < b → p ≤ u j) :
    0 ≤ psum u p s b :=
  Finset.sum_nonneg (fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    have := h j h1 h2
    omega)

/-- Zigzag lemma: after a maximal good witness `s` of `t`, up to the first visit `k` to
`u s - 1`, the walk strictly alternates `u s, u s + 1, u s, u s + 1, ..., u s, u s - 1`. -/
lemma zigzag_of_max_wit {u : ℕ → ℤ} (hw : IsWalk u) {s t : ℕ}
    (hg : GoodWit u s t) (hmax : ∀ s', GoodWit u s' t → s' ≤ s) :
    ∃ m : ℕ, s + 2 * m + 1 < t ∧
      u (s + 2 * m + 1) = u s - 1 ∧
      (∀ j ≤ m, u (s + 2 * j) = u s) ∧
      (∀ j < m, u (s + 2 * j + 1) = u s + 1) := by
  classical
  have hneg_exists : ∃ j, s < j ∧ j < t ∧ u j = u s - 1 := by
    have hlt : ∃ j, s ≤ j ∧ j < t ∧ u j < u s := by
      by_contra h
      have hall : ∀ j, s ≤ j → j < t → u s ≤ u j := fun j h1 h2 => by
        by_contra h3; exact h ⟨j, h1, h2, by omega⟩
      have hnn := psum_nonneg_of_ge (u := u) (p := u s) (s := s) (b := t) hall
      have htot : psum u (u s) s t = -1 := hg.2.1.2
      omega
    let L := (Finset.Ico s t).filter (fun j => u j < u s)
    obtain ⟨j0, hj0s, hj0t, hj0lt⟩ := hlt
    have hne : L.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj0s, hj0t⟩, hj0lt⟩⟩
    let k := L.min' hne
    obtain ⟨hkIco, hklt⟩ := Finset.mem_filter.mp (L.min'_mem hne)
    obtain ⟨hsk, hkt⟩ := Finset.mem_Ico.mp hkIco
    have hsk' : s < k := by
      by_contra h
      have hks : k = s := by omega
      have : u k < u s := hklt
      rw [hks] at this
      omega
    have hk1_ge : u s ≤ u (k - 1) := by
      by_contra h
      have hmem : k - 1 ∈ L :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      have := L.min'_le _ hmem
      omega
    have hwk := hw (k - 1)
    rw [Nat.sub_add_cancel (by omega)] at hwk
    have hk_eq : u k = u s - 1 := by have : u k < u s := hklt; omega
    exact ⟨k, hsk', hkt, hk_eq⟩
  let N := (Finset.Ico (s + 1) t).filter (fun j => u j = u s - 1)
  obtain ⟨k0, hk0s, hk0t, hk0eq⟩ := hneg_exists
  have hNne : N.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hk0t⟩, hk0eq⟩⟩
  let k := N.min' hNne
  obtain ⟨hkIco, hkeq⟩ := Finset.mem_filter.mp (N.min'_mem hNne)
  obtain ⟨hsk1, hkt⟩ := Finset.mem_Ico.mp hkIco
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
    have hnn : 0 ≤ psum u (u s) s j := psum_nonneg_of_ge (fun r hsr hrj => hge r hsr (by omega))
    have hst : psum u (u s) s (j + 1) = psum u (u s) s j + (u j - u s) := psum_step u (u s) hsj
    have hj1t : j + 1 < t := by omega
    obtain ⟨r, hr1, _, hgr⟩ := reset hw hg (i := j) (b := j + 1) hsj (by omega) hj1t heq (by omega)
    have := hmax r hgr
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
      · have hprev : u (s + d) = u s := hd'.1 hp
        exact ⟨fun h => by omega, fun _ => by omega⟩
      · have hprev : u (s + d) = u s + 1 := hd'.2 (by omega)
        exact ⟨fun _ => by omega, fun h => by omega⟩
  have hk1_eq : u (k - 1) = u s := by
    have := hband (k - 1) (by omega) (by omega)
    have hwk := hw (k - 1)
    rw [Nat.sub_add_cancel (by omega)] at hwk
    have : u k = u s - 1 := hkeq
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
    have h := halt (2 * j) (by omega)
    exact h.1 (by omega)
  · intro j hjm
    have h := halt (2 * j + 1) (by omega)
    exact h.2 (by omega)

/-- Shifted partial sum across `c` alternating bumps `(p, p + 1)` equals `c`. -/
lemma psum_zigzag_pos {u : ℕ → ℤ} {p : ℤ} {s c : ℕ}
    (heven : ∀ j < c, u (s + 2 * j) = p)
    (hodd : ∀ j < c, u (s + 2 * j + 1) = p + 1) :
    psum u p s (s + 2 * c) = c := by
  induction c with
  | zero => simp [psum]
  | succ c ih =>
    have h1 := ih (fun j hj => heven j (by omega)) (fun j hj => hodd j (by omega))
    have h2 := psum_step2 u p (a := s) (b := s + 2 * c) (by omega)
    have he := heven c (by omega)
    have ho := hodd c (by omega)
    rw [show s + 2 * (c + 1) = s + 2 * c + 2 by omega]
    omega

/-- Spacing lemma (positive shift): if two maximal good witnesses `s1 < s2` share level,
have `s2 < t1`, and satisfy `psum u (u s1) s1 s2 = c` with `c ≥ 1`, then `c ≥ 3`. -/
lemma spacing_pos {u : ℕ → ℤ} (hw : IsWalk u) {s1 t1 s2 t2 c : ℕ}
    (up1 : u (t1 + 1) = u t1 + 1) (up2 : u (t2 + 1) = u t2 + 1)
    (hg1 : GoodWit u s1 t1) (hg2 : GoodWit u s2 t2)
    (hmax1 : ∀ s', GoodWit u s' t1 → s' ≤ s1)
    (hmax2 : ∀ s', GoodWit u s' t2 → s' ≤ s2)
    (hs12 : s1 < s2) (hs2t1 : s2 < t1) (hlev : u s1 = u s2)
    (hc : 1 ≤ c) (hsum : psum u (u s1) s1 s2 = c) :
    3 ≤ c := by
  have hu1 : u t1 = u s1 + 1 := hg1.2.1.1
  have hu2 : u t2 = u s1 + 1 := by rw [hg2.2.1.1, ← hlev]
  have hup1 : u (t1 + 1) = u s1 + 2 := by omega
  have hup2 : u (t2 + 1) = u s1 + 2 := by omega
  have htot1 : psum u (u s1) s1 t1 = -1 := hg1.2.1.2
  have htot2 : psum u (u s1) s2 t2 = -1 := by rw [hlev]; exact hg2.2.1.2
  -- First prove t1 < t2
  have ht12 : t1 < t2 := by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with heq | hlt
    · rw [heq] at hg2
      have := hmax1 s2 hg2
      omega
    · have hs2t2 : s2 < t2 := hg2.1
      have hst2 : psum u (u s1) s1 t2 = c - 1 := by
        have hadd := psum_add u (u s1) hs12.le hs2t2.le
        omega
      have hst2_2 : psum u (u s1) s1 (t2 + 2) = c + 2 := by
        have := psum_step2 u (u s1) (a := s1) (b := t2) (by omega)
        omega
      have ht21_1 : t2 + 1 < t1 := by
        by_contra hh
        have heq : t2 + 1 = t1 := by omega
        rw [heq] at hup2; omega
      have ht21_2 : t2 + 2 < t1 := by
        by_contra hh
        have heq : t2 + 2 = t1 := by omega
        rw [heq] at hst2_2; omega
      obtain ⟨r, hr1, _, hgr⟩ := reset hw hg1 (i := t2 + 1) (b := t2 + 2)
        (by omega) (by omega) ht21_2 hup2 (by omega)
      have := hmax1 r hgr
      omega
  -- Now prove c ≥ 3
  by_contra hc_lt
  have hst1 : psum u (u s1) s2 t1 = -1 - c := by
    have hadd := psum_add u (u s1) hs12.le hs2t1.le
    omega
  have hst1_2 : psum u (u s1) s2 (t1 + 2) = 2 - c := by
    have := psum_step2 u (u s1) (a := s2) (b := t1) hs2t1.le
    omega
  have ht12_1 : t1 + 1 < t2 := by
    by_contra hh
    have heq : t1 + 1 = t2 := by omega
    rw [heq] at hup1; omega
  have hup1' : u (t1 + 1) = u s2 + 2 := by rw [← hlev]; exact hup1
  by_cases hc1 : c = 1
  · have ht12_2 : t1 + 2 < t2 := by
      by_contra hh
      have heq : t1 + 2 = t2 := by omega
      rw [heq] at hst1_2; omega
    have hpos : 1 ≤ psum u (u s2) s2 (t1 + 2) := by rw [← hlev]; omega
    obtain ⟨r, hr1, _, hgr⟩ := reset hw hg2 (i := t1 + 1) (b := t1 + 2)
      (by omega) (by omega) ht12_2 hup1' hpos
    have := hmax2 r hgr
    omega
  · have hc2 : c = 2 := by omega
    have ht12_2 : t1 + 2 < t2 := by
      by_contra hh
      have heq : t1 + 2 = t2 := by omega
      rw [heq] at hst1_2; omega
    have hu_t12 : u s1 + 1 ≤ u (t1 + 2) := by
      have := hw (t1 + 1)
      rw [show t1 + 1 + 1 = t1 + 2 by omega] at this
      omega
    have hst1_3 : 1 ≤ psum u (u s1) s2 (t1 + 3) := by
      have := psum_step3 u (u s1) (a := s2) (b := t1) hs2t1.le
      omega
    have ht12_3 : t1 + 3 < t2 := by
      by_contra hh
      have heq : t1 + 3 = t2 := by omega
      rw [heq] at hst1_3; omega
    have hpos : 1 ≤ psum u (u s2) s2 (t1 + 3) := by rw [← hlev]; exact hst1_3
    obtain ⟨r, hr1, _, hgr⟩ := reset hw hg2 (i := t1 + 1) (b := t1 + 3)
      (by omega) (by omega) ht12_3 hup1' hpos
    have := hmax2 r hgr
    omega

/-- Spacing lemma (negative shift -1): if two maximal good witnesses `s1 < s2` share level,
have `s2 < t1`, and satisfy `psum u (u s1) s1 s2 = -1`, contradiction. -/
lemma spacing_neg_one {u : ℕ → ℤ} (hw : IsWalk u) {s1 t1 s2 t2 : ℕ}
    (up1 : u (t1 + 1) = u t1 + 1) (up2 : u (t2 + 1) = u t2 + 1)
    (hg1 : GoodWit u s1 t1) (hg2 : GoodWit u s2 t2)
    (hmax1 : ∀ s', GoodWit u s' t1 → s' ≤ s1)
    (hmax2 : ∀ s', GoodWit u s' t2 → s' ≤ s2)
    (hs12 : s1 < s2) (hs2t1 : s2 < t1) (hlev : u s1 = u s2)
    (hsum : psum u (u s1) s1 s2 = -1) :
    False := by
  have hu1 : u t1 = u s1 + 1 := hg1.2.1.1
  have hu2 : u t2 = u s1 + 1 := by rw [hg2.2.1.1, ← hlev]
  have hup1 : u (t1 + 1) = u s1 + 2 := by omega
  have hup2 : u (t2 + 1) = u s1 + 2 := by omega
  have htot1 : psum u (u s1) s1 t1 = -1 := hg1.2.1.2
  have htot2 : psum u (u s1) s2 t2 = -1 := by rw [hlev]; exact hg2.2.1.2
  rcases lt_trichotomy t1 t2 with ht12 | heq | ht21
  · have hst1 : psum u (u s1) s2 t1 = 0 := by
      have hadd := psum_add u (u s1) hs12.le hs2t1.le
      omega
    have hst1_2 : psum u (u s1) s2 (t1 + 2) = 3 := by
      have := psum_step2 u (u s1) (a := s2) (b := t1) hs2t1.le
      omega
    have ht12_1 : t1 + 1 < t2 := by
      by_contra hh
      have heq : t1 + 1 = t2 := by omega
      rw [heq] at hup1; omega
    have ht12_2 : t1 + 2 < t2 := by
      by_contra hh
      have heq : t1 + 2 = t2 := by omega
      rw [heq] at hst1_2; omega
    have hup1' : u (t1 + 1) = u s2 + 2 := by rw [← hlev]; exact hup1
    have hpos : 1 ≤ psum u (u s2) s2 (t1 + 2) := by rw [← hlev]; omega
    obtain ⟨r, hr1, _, hgr⟩ := reset hw hg2 (i := t1 + 1) (b := t1 + 2)
      (by omega) (by omega) ht12_2 hup1' hpos
    have := hmax2 r hgr
    omega
  · rw [← heq] at hg2
    have := hmax1 s2 hg2
    omega
  · have hs2t2 : s2 < t2 := hg2.1
    have hst2 : psum u (u s1) s1 t2 = -2 := by
      have hadd := psum_add u (u s1) hs12.le hs2t2.le
      omega
    have hst2_2 : psum u (u s1) s1 (t2 + 2) = 1 := by
      have := psum_step2 u (u s1) (a := s1) (b := t2) (by omega)
      omega
    have ht21_1 : t2 + 1 < t1 := by
      by_contra hh
      have heq : t2 + 1 = t1 := by omega
      rw [heq] at hup2; omega
    have ht21_2 : t2 + 2 < t1 := by
      by_contra hh
      have heq : t2 + 2 = t1 := by omega
      rw [heq] at hst2_2; omega
    obtain ⟨r, hr1, _, hgr⟩ := reset hw hg1 (i := t2 + 1) (b := t2 + 2)
      (by omega) (by omega) ht21_2 hup2 (by omega)
    have := hmax1 r hgr
    omega

end H1Local

open H1Local in
theorem OMA.solution : OMA.R_recaman_witness_descent_R2.H1 := by
  classical
  intro u hw T hT
  have hwit : ∀ t ∈ T, ∃ s, GoodWit u s t ∧ ∀ s', GoodWit u s' t → s' ≤ s := fun t ht => by
    obtain ⟨s0, hs0lt, hs0⟩ := (hT t ht).2
    exact exists_max_wit ⟨s0, hs0lt, hs0lt, hs0⟩
  let sw : ℕ → ℕ := fun t => if ht : t ∈ T then (hwit t ht).choose else 0
  have hsw_gw : ∀ t ∈ T, GoodWit u (sw t) t := fun t ht => by
    simp only [sw, dif_pos ht]; exact (hwit t ht).choose_spec.1
  have hsw_max : ∀ t ∈ T, ∀ s', GoodWit u s' t → s' ≤ sw t := fun t ht => by
    simp only [sw, dif_pos ht]; exact (hwit t ht).choose_spec.2
  have hsw_inj : Set.InjOn sw (T : Set ℕ) := fun t1 ht1 t2 ht2 heq => by
    have h1 := hsw_gw t1 ht1
    have h2 := hsw_gw t2 ht2
    rw [heq] at h1
    exact max_wit_inj hw (hT t1 ht1).1 (hT t2 ht2).1 h1 h2
      (fun s' hs' => by rw [← heq]; exact hsw_max t1 ht1 s' hs')
      (hsw_max t2 ht2)
  have hzz : ∀ t ∈ T, ∃ m : ℕ, sw t + 2 * m + 1 < t ∧
      u (sw t + 2 * m + 1) = u (sw t) - 1 ∧
      (∀ j ≤ m, u (sw t + 2 * j) = u (sw t)) ∧
      (∀ j < m, u (sw t + 2 * j + 1) = u (sw t) + 1) :=
    fun t ht => zigzag_of_max_wit hw (hsw_gw t ht) (hsw_max t ht)
  let mw : ℕ → ℕ := fun t => if ht : t ∈ T then (hzz t ht).choose else 0
  have hmw_lt : ∀ t ∈ T, sw t + 2 * mw t + 1 < t := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.1
  have hmw_end : ∀ t ∈ T, u (sw t + 2 * mw t + 1) = u (sw t) - 1 := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.2.1
  have hmw_even : ∀ t ∈ T, ∀ j ≤ mw t, u (sw t + 2 * j) = u (sw t) := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.2.2.1
  have hmw_odd : ∀ t ∈ T, ∀ j < mw t, u (sw t + 2 * j + 1) = u (sw t) + 1 := fun t ht => by
    simp only [mw, dif_pos ht]; exact (hzz t ht).choose_spec.2.2.2
  let TD : Finset ℕ := T.filter (fun t => mw t = 0)
  let sD : Finset ℕ := TD.image sw
  let f : ℕ → ℕ := fun t =>
    if mw t = 0 then sw t
    else if mw t ≤ 2 then sw t + 2 * mw t
    else if sw t + 1 ∈ sD then sw t + 3
    else sw t + 1
  have hf_not_sD : ∀ t ∈ T, mw t ≠ 0 → f t ∉ sD := by
    intro t ht hm0 hmem
    obtain ⟨t', ht'D, hsw_eq⟩ := Finset.mem_image.mp hmem
    obtain ⟨ht'T, hm'0⟩ := Finset.mem_filter.mp ht'D
    dsimp only [f] at hsw_eq
    rw [if_neg hm0] at hsw_eq
    by_cases hm2 : mw t ≤ 2
    · rw [if_pos hm2] at hsw_eq
      have hlev : u (sw t) = u (sw t') := by
        rw [hsw_eq]; exact (hmw_even t ht (mw t) le_rfl).symm
      have hsum : psum u (u (sw t)) (sw t) (sw t') = mw t := by
        rw [hsw_eq]
        exact psum_zigzag_pos
          (fun j hj => hmw_even t ht j hj.le)
          (fun j hj => hmw_odd t ht j hj)
      have hlt_t : sw t' < t := by have := hmw_lt t ht; omega
      have hge3 := spacing_pos hw (hT t ht).1 (hT t' ht'T).1
        (hsw_gw t ht) (hsw_gw t' ht'T) (hsw_max t ht) (hsw_max t' ht'T)
        (by omega) hlt_t hlev (by omega) hsum
      omega
    · rw [if_neg hm2] at hsw_eq
      by_cases h1 : sw t + 1 ∈ sD
      · rw [if_pos h1] at hsw_eq
        obtain ⟨t'', ht''D, hsw_eq''⟩ := Finset.mem_image.mp h1
        obtain ⟨ht''T, hm''0⟩ := Finset.mem_filter.mp ht''D
        have hlt12 : sw t'' < sw t' := by omega
        have hlev1 : u (sw t'') = u (sw t) + 1 := by
          rw [hsw_eq'']; exact hmw_odd t ht 0 (by omega)
        have hlev2 : u (sw t') = u (sw t) + 1 := by
          rw [hsw_eq]; exact hmw_odd t ht 1 (by omega)
        have hlev : u (sw t'') = u (sw t') := by omega
        have ht''_gt : sw t' < t'' := by
          have h1' : u (sw t'' + 1) = u (sw t'') - 1 := by
            have := hmw_end t'' ht''T; rw [hm''0] at this; simpa using this
          have h2' : u (sw t'' + 2) = u (sw t'') := by
            rw [show sw t'' + 2 = sw t' by omega, ← hlev]
          have h3' : u t'' = u (sw t'') + 1 := (hsw_gw t'' ht''T).2.1.1
          have h4' : sw t'' < t'' := (hsw_gw t'' ht''T).1
          have hne1 : t'' ≠ sw t'' + 1 := fun hh => by
            have he : u t'' = u (sw t'' + 1) := congrArg u hh
            omega
          have hne2 : t'' ≠ sw t'' + 2 := fun hh => by
            have he : u t'' = u (sw t'' + 2) := congrArg u hh
            omega
          omega
        have hsum : psum u (u (sw t'')) (sw t'') (sw t') = -1 := by
          rw [show sw t' = sw t'' + 2 by omega]
          have hs2 := psum_step2 u (u (sw t'')) (a := sw t'') (b := sw t'') le_rfl
          rw [psum_self] at hs2
          have hd : u (sw t'' + 1) = u (sw t'') - 1 := by
            have := hmw_end t'' ht''T; rw [hm''0] at this; simpa using this
          omega
        exact spacing_neg_one hw (hT t'' ht''T).1 (hT t' ht'T).1
          (hsw_gw t'' ht''T) (hsw_gw t' ht'T) (hsw_max t'' ht''T) (hsw_max t' ht'T)
          hlt12 ht''_gt hlev hsum
      · rw [if_neg h1] at hsw_eq
        exact h1 (hsw_eq ▸ Finset.mem_image.mpr ⟨t', ht'D, rfl⟩)
  have hf_mem_sD : ∀ t ∈ T, mw t = 0 → f t ∈ sD := by
    intro t ht hm0
    dsimp only [f]; rw [if_pos hm0]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hm0⟩, rfl⟩
  have hf_height_ge3 : ∀ t ∈ T, ¬ mw t ≤ 2 → u (f t) = u (sw t) + 1 := by
    intro t ht hm2
    dsimp only [f]; rw [if_neg (by omega), if_neg hm2]
    split_ifs
    · exact hmw_odd t ht 1 (by omega)
    · exact hmw_odd t ht 0 (by omega)
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    have hgw := hsw_gw t ht
    have hut : u t = u (sw t) + 1 := hgw.2.1.1
    have hlt := hmw_lt t ht
    have hend := hmw_end t ht
    have hev := hmw_even t ht
    have hodd := hmw_odd t ht
    dsimp only [f]
    by_cases hm0 : mw t = 0
    · rw [if_pos hm0]
      rw [hm0] at hend
      simp only [mul_zero, add_zero] at hend
      exact ⟨hgw.1, hend, by omega, by omega⟩
    · rw [if_neg hm0]
      by_cases hm2 : mw t ≤ 2
      · rw [if_pos hm2]
        have h1 := hev (mw t) le_rfl
        refine ⟨by omega, ?_, by omega, by omega⟩
        rw [hend, h1]
      · rw [if_neg hm2]
        by_cases h1 : sw t + 1 ∈ sD
        · rw [if_pos h1]
          have ho1 := hodd 1 (by omega)
          have he2 := hev 2 (by omega)
          change u (sw t + 3) = u (sw t) + 1 at ho1
          change u (sw t + 4) = u (sw t) at he2
          refine ⟨by omega, ?_, by omega, by omega⟩
          rw [show sw t + 3 + 1 = sw t + 4 by omega, he2, ho1]; omega
        · rw [if_neg h1]
          have ho0 := hodd 0 (by omega)
          have he1 := hev 1 (by omega)
          change u (sw t + 1) = u (sw t) + 1 at ho0
          change u (sw t + 2) = u (sw t) at he1
          refine ⟨by omega, ?_, by omega, by omega⟩
          rw [show sw t + 1 + 1 = sw t + 2 by omega, he1, ho0]; omega
  · intro t1 ht1 t2 ht2 hfeq
    by_cases hm1 : mw t1 = 0
    · by_cases hm2 : mw t2 = 0
      · dsimp only [f] at hfeq
        rw [if_pos hm1, if_pos hm2] at hfeq
        exact hsw_inj ht1 ht2 hfeq
      · exfalso
        exact hf_not_sD t2 ht2 hm2 (hfeq ▸ hf_mem_sD t1 ht1 hm1)
    · by_cases hm2 : mw t2 = 0
      · exfalso
        exact hf_not_sD t1 ht1 hm1 (hfeq.symm ▸ hf_mem_sD t2 ht2 hm2)
      · have aux_2_ge3 : ∀ {a b : ℕ}, a ∈ T → b ∈ T → mw a ≠ 0 → mw a ≤ 2 →
            ¬ mw b ≤ 2 → f a = f b → False := by
          intro a b ha hb hma0 hma2 hmb2 hab
          dsimp only [f] at hab
          rw [if_neg hma0, if_pos hma2, if_neg (by omega), if_neg hmb2] at hab
          have hd_a : u (sw a + 2 * mw a) = u (sw a) := hmw_even a ha (mw a) le_rfl
          have hda1 : u (sw a + 2 * mw a - 1) = u (sw a) + 1 := by
            have := hmw_odd a ha (mw a - 1) (by omega)
            rwa [show sw a + 2 * (mw a - 1) + 1 = sw a + 2 * mw a - 1 by omega] at this
          by_cases h1 : sw b + 1 ∈ sD
          · rw [if_pos h1] at hab
            have hd_b : u (sw b + 3) = u (sw b) + 1 := hmw_odd b hb 1 (by omega)
            have hdb1 : u (sw b + 2) = u (sw b) := hmw_even b hb 1 (by omega)
            have heq1 : sw a + 2 * mw a - 1 = sw b + 2 := by omega
            rw [heq1] at hda1
            rw [hab] at hd_a
            omega
          · rw [if_neg h1] at hab
            have hd_b : u (sw b + 1) = u (sw b) + 1 := hmw_odd b hb 0 (by omega)
            have heq1 : sw a + 2 * mw a - 1 = sw b := by omega
            rw [heq1] at hda1
            rw [hab] at hd_a
            omega
        by_cases ha2 : mw t1 ≤ 2
        · by_cases hb2 : mw t2 ≤ 2
          · dsimp only [f] at hfeq
            rw [if_neg hm1, if_pos ha2, if_neg hm2, if_pos hb2] at hfeq
            by_contra hne
            have hsne : sw t1 ≠ sw t2 := fun h => hne (hsw_inj ht1 ht2 h)
            have aux4 : ∀ {a b : ℕ}, a ∈ T → b ∈ T → mw a ≤ 2 → mw b ≤ 2 →
                sw a + 2 * mw a = sw b + 2 * mw b → sw a < sw b → False := by
              intro a b ha hb hma hmb heq hlt
              have hc_eq : sw b = sw a + 2 * (mw a - mw b) := by omega
              have hc_pos : 1 ≤ mw a - mw b := by omega
              have hlev : u (sw a) = u (sw b) := by
                have h1 := hmw_even a ha (mw a) le_rfl
                have h2 := hmw_even b hb (mw b) le_rfl
                rw [← heq] at h2; omega
              have hsum : psum u (u (sw a)) (sw a) (sw b) = (mw a - mw b : ℕ) := by
                rw [hc_eq]
                exact psum_zigzag_pos
                  (fun j hj => hmw_even a ha j (by omega))
                  (fun j hj => hmw_odd a ha j (by omega))
              have hsbt : sw b < a := by have := hmw_lt a ha; omega
              have hge3 := spacing_pos hw (hT a ha).1 (hT b hb).1
                (hsw_gw a ha) (hsw_gw b hb) (hsw_max a ha) (hsw_max b hb)
                hlt hsbt hlev hc_pos hsum
              omega
            rcases lt_or_gt_of_ne hsne with h | h
            · exact aux4 ht1 ht2 ha2 hb2 hfeq h
            · exact aux4 ht2 ht1 hb2 ha2 hfeq.symm h
          · exact (aux_2_ge3 ht1 ht2 hm1 ha2 hb2 hfeq).elim
        · by_cases hb2 : mw t2 ≤ 2
          · exact (aux_2_ge3 ht2 ht1 hm2 hb2 ha2 hfeq.symm).elim
          · by_contra hne
            have hsne : sw t1 ≠ sw t2 := fun h => hne (hsw_inj ht1 ht2 h)
            have hlev_eq : u (sw t1) = u (sw t2) := by
              have h1 := hf_height_ge3 t1 ht1 ha2
              have h2 := hf_height_ge3 t2 ht2 hb2
              rw [hfeq] at h1; omega
            dsimp only [f] at hfeq
            rw [if_neg hm1, if_neg ha2, if_neg hm2, if_neg hb2] at hfeq
            have aux5 : ∀ {a b : ℕ}, a ∈ T → b ∈ T → ¬ mw a ≤ 2 → ¬ mw b ≤ 2 →
                u (sw a) = u (sw b) → sw a < sw b → sw b ≤ sw a + 2 → False := by
              intro a b ha hb hma hmb hlev hlt hle
              have heven_d : (sw b - sw a) % 2 = 0 := by
                by_contra hodd
                have : sw b = sw a + 1 := by omega
                have := hmw_odd a ha 0 (by omega)
                rw [show sw a + 2 * 0 + 1 = sw b by omega] at this
                omega
              have hsb : sw b = sw a + 2 * 1 := by omega
              have hsum : psum u (u (sw a)) (sw a) (sw b) = (1 : ℕ) := by
                rw [hsb]
                exact psum_zigzag_pos
                  (fun j hj => hmw_even a ha j (by omega))
                  (fun j hj => hmw_odd a ha j (by omega))
              have hsbt : sw b < a := by have := hmw_lt a ha; omega
              have hge3 := spacing_pos hw (hT a ha).1 (hT b hb).1
                (hsw_gw a ha) (hsw_gw b hb) (hsw_max a ha) (hsw_max b hb)
                hlt hsbt hlev (le_refl 1) hsum
              omega
            rcases lt_or_gt_of_ne hsne with h | h
            · apply aux5 ht1 ht2 ha2 hb2 hlev_eq h
              split_ifs at hfeq <;> omega
            · apply aux5 ht2 ht1 hb2 ha2 hlev_eq.symm h
              split_ifs at hfeq <;> omega
