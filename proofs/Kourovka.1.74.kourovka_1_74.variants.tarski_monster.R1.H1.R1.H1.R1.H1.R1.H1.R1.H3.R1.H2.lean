import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The relators of rank one have short pieces.
Credit: @bigdegenenergy

A relator is a cyclic word with long blocks `a ^ (e + 2 k)`, `k = 0, ..., h - 1`, and short gaps. A
long maximal run of one letter is a block (`run`), so a window of length `L` that contains two
consecutive blocks determines the period, the gap word, and the position (`same`).
-/

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2

/-- Letters of the free group on two generators. -/
abbrev X := Fin 2 × Bool

/-- The periodic extension of a word. -/
def pf (l : List X) (y : ℤ) : X := l.getD (y % (l.length : ℤ)).toNat (0, true)

lemma pf_add (l : List X) (y W : ℤ) (hW : (l.length : ℤ) ∣ W) : pf l (y + W) = pf l y := by
  obtain ⟨c, rfl⟩ := hW
  unfold pf
  rw [Int.add_mul_emod_self_left]

lemma pf_get {l u v r : List X} (hl : l = u ++ (v ++ r)) (x : ℕ) (hx : x < v.length) (y W : ℤ)
    (hW : (l.length : ℤ) ∣ W) (hy : y = u.length + x + W) : pf l y = v.getD x (0, true) := by
  rw [hy, pf_add l _ W hW]
  have h1 : ((u.length : ℤ) + x) % (l.length : ℤ) = ((u.length + x : ℕ) : ℤ) := by
    rw [Int.emod_eq_of_lt (by positivity)]
    · push_cast; rfl
    · rw [hl]; simp only [List.length_append]; push_cast; omega
  unfold pf
  rw [h1, Int.toNat_natCast, hl, List.getD_append_right _ _ _ _ (by omega),
    List.getD_append _ _ _ _ (by omega)]
  congr 1
  omega

lemma pf_range (l : List X) : (List.range l.length).map (fun k : ℕ => pf l k) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 := pf_get (l := l) (u := []) (v := l) (r := []) (by simp) i h2 i 0 (dvd_zero _) (by simp)
    simp only [List.getElem_map, List.getElem_range]
    rw [h3, List.getD_eq_getElem _ _ h2]

/-- The word before the block number `k`. -/
def Pre (a : X) (e : ℕ) (l : List X) : ℕ → List X
  | 0 => [(a.1 + 1, true)]
  | k + 1 => Pre a e l k ++ (List.replicate (e + 2 * k) a ++ l)

/-- The relator of the second type of rank one, with blocks `0, ..., H`. -/
def RL (a : X) (e : ℕ) (l : List X) (H : ℕ) : List X :=
  Pre a e l H ++ List.replicate (e + 2 * H) a

lemma pre_prefix (a : X) (e : ℕ) (l : List X) (k t : ℕ) :
    ∃ r, Pre a e l (k + t) = Pre a e l k ++ r := by
  induction t with
  | zero => exact ⟨[], by simp⟩
  | succ t ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r ++ (List.replicate (e + 2 * (k + t)) a ++ l), by
      rw [← add_assoc, Pre, hr, List.append_assoc]⟩

variable {a : X} {e H : ℕ} {l : List X}

lemma beta_succ (k : ℕ) : (Pre a e l (k + 1)).length = (Pre a e l k).length + (e + 2 * k) + l.length := by
  simp [Pre]; omega

lemma len_RL : (RL a e l H).length = (Pre a e l H).length + (e + 2 * H) := by simp [RL]

lemma F_zero (y : ℤ) (hW : ((RL a e l H).length : ℤ) ∣ y) :
    pf (RL a e l H) y = (a.1 + 1, true) := by
  obtain ⟨r, hr⟩ := pre_prefix a e l 0 H
  rw [zero_add] at hr
  exact pf_get (u := []) (v := [(a.1 + 1, true)]) (r := r ++ List.replicate (e + 2 * H) a)
    (by rw [RL, hr]; simp [Pre]) 0 (by simp) y y hW (by simp)

lemma F_block (k : ℕ) (hk : k ≤ H) (x : ℕ) (hx : x < e + 2 * k) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W) (hy : y = (Pre a e l k).length + x + W) :
    pf (RL a e l H) y = a := by
  have h1 : ∃ r, RL a e l H = Pre a e l k ++ (List.replicate (e + 2 * k) a ++ r) := by
    rcases Nat.lt_or_ge k H with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      obtain ⟨r, hr⟩ := pre_prefix a e l (k + 1) t
      refine ⟨l ++ (r ++ List.replicate (e + 2 * (k + t + 1)) a), ?_⟩
      rw [RL, show k + t + 1 = k + 1 + t by omega, hr, Pre]
      simp only [List.append_assoc]
    · obtain rfl : k = H := by omega
      exact ⟨[], by simp [RL]⟩
  obtain ⟨r, hr⟩ := h1
  rw [pf_get hr x (by simpa using hx) y W hW hy, List.getD_eq_getElem _ _ (by simpa using hx)]
  simp

lemma F_gap (k : ℕ) (hk : k < H) (x : ℕ) (hx : x < l.length) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W)
    (hy : y = (Pre a e l k).length + (e + 2 * k : ℕ) + x + W) :
    pf (RL a e l H) y = l.getD x (0, true) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hk
  obtain ⟨r, hr⟩ := pre_prefix a e l (k + 1) t
  refine pf_get (u := Pre a e l k ++ List.replicate (e + 2 * k) a) (v := l)
    (r := r ++ List.replicate (e + 2 * (k + t + 1)) a) ?_ x hx y W hW ?_
  · rw [RL, show k + t + 1 = k + 1 + t by omega, hr, Pre]
    simp only [List.append_assoc]
  · rw [hy]; simp

lemma cover_nat (K y : ℕ) (hy : y < (Pre a e l K).length) :
    y = 0 ∨ (∃ k < K, ∃ x < e + 2 * k, y = (Pre a e l k).length + x) ∨
      ∃ k < K, ∃ x < l.length, y = (Pre a e l k).length + (e + 2 * k) + x := by
  induction K with
  | zero => left; simpa [Pre] using hy
  | succ K ih =>
    rw [beta_succ] at hy
    rcases Nat.lt_or_ge y (Pre a e l K).length with h | h
    · rcases ih h with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
      · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
    · rcases Nat.lt_or_ge y ((Pre a e l K).length + (e + 2 * K)) with h' | h'
      · exact Or.inr (Or.inl ⟨K, by omega, y - (Pre a e l K).length, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨K, by omega, y - ((Pre a e l K).length + (e + 2 * K)), by omega,
          by omega⟩)

lemma len_pos : 0 < (Pre a e l H).length := by
  obtain ⟨r, hr⟩ := pre_prefix a e l 0 H
  rw [zero_add] at hr
  rw [hr]; simp [Pre]

lemma cover (y : ℤ) : ∃ W : ℤ, ((RL a e l H).length : ℤ) ∣ W ∧ (y = W ∨
    (∃ k ≤ H, ∃ x : ℕ, x < e + 2 * k ∧ y = (Pre a e l k).length + x + W) ∨
      ∃ k < H, ∃ x : ℕ, x < l.length ∧ y = (Pre a e l k).length + (e + 2 * k : ℕ) + x + W) := by
  have hN : (0 : ℤ) < (RL a e l H).length := by
    have := len_pos (a := a) (e := e) (l := l) (H := H)
    rw [len_RL]; push_cast; omega
  refine ⟨(RL a e l H).length * (y / (RL a e l H).length), dvd_mul_right _ _, ?_⟩
  have h1 := Int.emod_add_mul_ediv y (RL a e l H).length
  have h2 := Int.emod_nonneg y hN.ne'
  have h3 := Int.emod_lt_of_pos y hN
  generalize ((RL a e l H).length : ℤ) * (y / (RL a e l H).length) = W at *
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le h2
  rw [hz] at h1 h3
  rw [len_RL] at h3
  rcases Nat.lt_or_ge z (Pre a e l H).length with h | h
  · rcases cover_nat H z h with h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩
    · left; omega
    · exact Or.inr (Or.inl ⟨k, by omega, x, hx, by omega⟩)
    · exact Or.inr (Or.inr ⟨k, by omega, x, hx, by omega⟩)
  · exact Or.inr (Or.inl ⟨H, le_rfl, z - (Pre a e l H).length, by push_cast at h3; omega, by omega⟩)

/-- Conditions on the gap word. -/
def Gap (a : X) (d : ℕ) (l : List X) : Prop :=
  l ≠ [] ∧ l.length ≤ d ∧ (l.getD 0 (0, true)).1 ≠ a.1 ∧
    (l.getD (l.length - 1) (0, true)).1 ≠ a.1

variable {d : ℕ}

/-- The letter before a block is not in the block. -/
lemma before (hg : Gap a d l) (k : ℕ) (hk : k ≤ H) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W) (hy : y + 1 = (Pre a e l k).length + W) :
    (pf (RL a e l H) y).1 ≠ a.1 := by
  have hl : 0 < l.length := List.length_pos_iff.mpr hg.1
  cases k with
  | zero =>
    have hy : y = W := by simp [Pre] at hy; omega
    rw [hy, F_zero W hW]
    revert hy; generalize a.1 = j; intro _; revert j; decide
  | succ k =>
    rw [beta_succ] at hy
    rw [F_gap k (by omega) (l.length - 1) (by omega) y W hW (by push_cast at hy ⊢; omega)]
    exact hg.2.2.2

/-- The letter after a block is not in the block. -/
lemma after (hg : Gap a d l) (k : ℕ) (hk : k ≤ H) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W) (hy : y = (Pre a e l k).length + (e + 2 * k : ℕ) + W) :
    (pf (RL a e l H) y).1 ≠ a.1 := by
  have hl : 0 < l.length := List.length_pos_iff.mpr hg.1
  rcases Nat.lt_or_ge k H with h | h
  · rw [F_gap k h 0 hl y W hW (by rw [hy]; simp)]
    exact hg.2.2.1
  · obtain rfl : k = H := by omega
    rw [F_zero y (by
      rw [hy, ← Nat.cast_add, ← len_RL]
      exact dvd_add dvd_rfl hW)]
    generalize a.1 = j; revert j; decide

/-- A long maximal run is a block. -/
lemma run (hg : Gap a d l) (hd : d < e) (hH : 0 < H) (c : X) (y : ℤ) (m : ℕ) (hm : d < m) (hm1 : 1 < m)
    (h1 : ∀ x : ℕ, x < m → pf (RL a e l H) (y + x) = c)
    (h0 : pf (RL a e l H) (y - 1) ≠ c) (h2 : pf (RL a e l H) (y + m) ≠ c) :
    c = a ∧ ∃ k ≤ H, ∃ W : ℤ, ((RL a e l H).length : ℤ) ∣ W ∧ y = (Pre a e l k).length + W ∧
      m = e + 2 * k := by
  have hld := hg.2.1
  obtain ⟨W, hW, h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩⟩ := cover (a := a) (e := e) (l := l) (H := H) y
  · exfalso
    have h3 := h1 0 (by omega)
    have h4 := h1 1 hm1
    rw [F_block 0 (by omega) 0 (by omega) _ W hW (by simp [Pre]; omega)] at h4
    have h5 := before hg 0 (by omega) y W hW (by simp [Pre]; omega)
    apply h5
    simp only [Nat.cast_zero, add_zero] at h3
    rw [h3, h4]
  · have h3 := h1 0 (by omega)
    rw [F_block k hk x hx _ W hW (by rw [h]; simp)] at h3
    obtain rfl : x = 0 := by
      by_contra hne
      apply h0
      rw [F_block k hk (x - 1) (by omega) _ W hW (by omega), h3]
    refine ⟨h3.symm, k, hk, W, hW, by omega, ?_⟩
    rcases Nat.lt_trichotomy m (e + 2 * k) with h4 | h4 | h4
    · exfalso; apply h2
      rw [F_block k hk m h4 _ W hW (by omega), h3]
    · exact h4
    · exfalso
      have h5 := h1 _ h4
      apply after hg k hk (y + (e + 2 * k : ℕ)) W hW (by omega)
      rw [h5, ← h3]
  · exfalso
    have h5 := h1 (l.length - x) (by omega)
    rw [F_block (k + 1) (by omega) 0 (by omega) _ W hW (by rw [beta_succ]; push_cast; omega)] at h5
    have h6 := h1 (l.length - x - 1) (by omega)
    apply before hg (k + 1) (by omega) (y + (l.length - x - 1 : ℕ)) W hW
      (by rw [beta_succ]; push_cast; omega)
    rw [h6, h5]

/-- Each long window contains two consecutive blocks and the gap between them. -/
lemma window (hg : Gap a d l) (hH : 2 < H) (s : ℤ) : ∃ k < H, ∃ W : ℤ,
    ((RL a e l H).length : ℤ) ∣ W ∧ s + 1 ≤ (Pre a e l k).length + W ∧
      ((Pre a e l (k + 1)).length : ℤ) + (e + 2 * (k + 1) : ℕ) + W + 1 ≤ s + 5 * (e + 2 * H + d + 2) := by
  have hld := hg.2.1
  have b := fun k => beta_succ (a := a) (e := e) (l := l) k
  have b0 : (Pre a e l 0).length = 1 := rfl
  have b1 := b 0
  have hN := len_RL (a := a) (e := e) (l := l) (H := H)
  obtain ⟨W, hW, h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩⟩ := cover (a := a) (e := e) (l := l) (H := H) s
  · refine ⟨0, by omega, W, hW, by omega, ?_⟩
    rw [zero_add, b1]; push_cast; omega
  · rcases Nat.lt_or_ge (k + 1) H with h1 | h1
    · have c1 := b k
      have c2 := b (k + 1)
      refine ⟨k + 1, h1, W, hW, by omega, ?_⟩
      rw [c2, c1]; push_cast; omega
    · refine ⟨0, by omega, W + (RL a e l H).length, dvd_add hW dvd_rfl, ?_, ?_⟩
      all_goals
        rcases Nat.lt_or_ge k H with h2 | h2
        · obtain rfl : H = k + 1 := by omega
          have c1 := b k
          rw [hN]
          first | (rw [zero_add, b1]; push_cast; omega) | (push_cast; omega)
        · obtain rfl : k = H := by omega
          rw [hN]
          first | (rw [zero_add, b1]; push_cast; omega) | (push_cast; omega)
  · rcases Nat.lt_or_ge (k + 1) H with h1 | h1
    · have c1 := b k
      have c2 := b (k + 1)
      refine ⟨k + 1, h1, W, hW, by omega, ?_⟩
      rw [c2, c1]; push_cast; omega
    · obtain rfl : H = k + 1 := by omega
      have c1 := b k
      refine ⟨0, by omega, W + (RL a e l (k + 1)).length, dvd_add hW dvd_rfl, ?_, ?_⟩
      · rw [hN]; push_cast; omega
      · rw [zero_add, b1, hN]; push_cast; omega

lemma RL_eq (a : X) (e : ℕ) (l : List X) (m : ℕ) : RL a e l m = (a.1 + 1, true) ::
    (List.replicate e a ++ (List.range m).flatMap
      (fun k => l ++ List.replicate (e + 2 * (k + 1)) a)) := by
  induction m with
  | zero => simp [RL, Pre]
  | succ m ih =>
    have h1 : RL a e l (m + 1) = RL a e l m ++ (l ++ List.replicate (e + 2 * (m + 1)) a) := by
      simp only [RL, Pre, List.append_assoc]
    rw [h1, ih, List.range_succ, List.flatMap_append]
    simp

lemma len_ge (k : ℕ) : k * e ≤ (Pre a e l k).length := by
  induction k with
  | zero => simp
  | succ k ih => rw [beta_succ, Nat.succ_mul]; omega

lemma inv_ne (z : X) : z ≠ (z.1, !z.2) := by
  intro h
  have := congrArg Prod.snd h
  simp at this

/-- The relators are cyclically reduced. -/
lemma RL_red (hg : Gap a d l) (hr : FreeGroup.IsReduced l) (he : 0 < e) (y : ℤ) :
    pf (RL a e l H) (y + 1) ≠ ((pf (RL a e l H) y).1, !(pf (RL a e l H) y).2) := by
  obtain ⟨W, hW, h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩⟩ :=
    cover (a := a) (e := e) (l := l) (H := H) y
  · have h1 := before hg 0 (Nat.zero_le H) y W hW (by simp [Pre]; omega)
    rw [F_block 0 (Nat.zero_le H) 0 (by omega) (y + 1) W hW (by simp [Pre]; omega)]
    intro h2
    exact h1 (congrArg Prod.fst h2).symm
  · rw [F_block k hk x hx y W hW h]
    rcases Nat.lt_or_ge (x + 1) (e + 2 * k) with h1 | h1
    · rw [F_block k hk (x + 1) h1 (y + 1) W hW (by push_cast; omega)]
      exact inv_ne a
    · intro h2
      exact after hg k hk (y + 1) W hW (by omega) (by rw [h2])
  · rcases Nat.lt_or_ge (x + 1) l.length with h1 | h1
    · rw [F_gap k hk x hx y W hW h, F_gap k hk (x + 1) h1 (y + 1) W hW (by push_cast; omega),
        List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ h1]
      have h3 := List.isChain_iff_getElem.mp hr x h1
      intro h4
      have h5 := h3 (congrArg Prod.fst h4).symm
      have h6 := congrArg Prod.snd h4
      simp only at h6
      rw [← h5] at h6
      simp at h6
    · have h2 := before hg (k + 1) (by omega) y W hW (by rw [beta_succ]; push_cast; omega)
      rw [F_block (k + 1) (by omega) 0 (by omega) (y + 1) W hW (by rw [beta_succ]; push_cast; omega)]
      intro h3
      exact h2 (congrArg Prod.fst h3).symm

/-- A long window determines the relator and the position. -/
lemma same {a' : X} {l' : List X} {ε : X → ℕ} (hg : Gap a d l) (hg' : Gap a' d l')
    (hd : ∀ z, d < ε z) (hd0 : 0 < d) (hH : 2 < H) (L : ℕ) (hL : ∀ z, 5 * (ε z + 2 * H + d + 2) ≤ L) (s t : ℤ)
    (hw : ∀ i : ℕ, i < L → pf (RL a (ε a) l H) (s + i) = pf (RL a' (ε a') l' H) (t + i)) :
    (RL a (ε a) l H).length = (RL a' (ε a') l' H).length ∧
      ∀ i : ℤ, pf (RL a (ε a) l H) (s + i) = pf (RL a' (ε a') l' H) (t + i) := by
  have hl := hg.2.1
  have hl' := hg'.2.1
  have hda := hd a
  have hda' := hd a'
  have hLa := hL a
  obtain ⟨k, hk, W, hW, w1, w2⟩ := window (e := ε a) hg hH s
  have b := beta_succ (a := a) (e := ε a) (l := l) k
  have tr : ∀ y y' : ℤ, s ≤ y → y < s + L → y' = y + (t - s) →
      pf (RL a' (ε a') l' H) y' = pf (RL a (ε a) l H) y := by
    intro y y' h1 h2 h3
    have h4 := hw (y - s).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at h4
    rw [show y' = t + (y - s) by omega, ← h4]
    congr 1; omega
  have fst_ne : ∀ z : X, z.1 ≠ a.1 → z ≠ a := fun z hz h => hz (by rw [h])
  obtain ⟨haa, k1, hk1, W1, hW1, e1, m1⟩ := run (H := H) hg' hda' (by omega) a
    ((Pre a (ε a) l k).length + W + (t - s)) (ε a + 2 * k) (by omega) (by omega)
    (fun x hx => by
      rw [tr ((Pre a (ε a) l k).length + x + W) _ (by omega) (by push_cast at *; omega) (by omega)]
      exact F_block k hk.le x hx _ W hW rfl)
    (by
      rw [tr ((Pre a (ε a) l k).length + W - 1) _ (by omega) (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (before hg k hk.le _ W hW (by omega)))
    (by
      rw [tr ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W) _ (by omega)
        (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (after hg k hk.le _ W hW rfl))
  subst haa
  obtain rfl : k1 = k := by omega
  obtain ⟨-, k2, hk2, W2, hW2, e2, m2⟩ := run (H := H) hg' hda' (by omega) a
    ((Pre a (ε a) l (k1 + 1)).length + W + (t - s)) (ε a + 2 * (k1 + 1)) (by omega) (by omega)
    (fun x hx => by
      rw [tr ((Pre a (ε a) l (k1 + 1)).length + x + W) _ (by push_cast at *; omega)
        (by push_cast at *; omega) (by omega)]
      exact F_block (k1 + 1) hk x hx _ W hW rfl)
    (by
      rw [tr ((Pre a (ε a) l (k1 + 1)).length + W - 1) _ (by push_cast at *; omega)
        (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (before hg (k1 + 1) hk _ W hW (by omega)))
    (by
      rw [tr ((Pre a (ε a) l (k1 + 1)).length + (ε a + 2 * (k1 + 1) : ℕ) + W) _
        (by push_cast at *; omega) (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (after hg (k1 + 1) hk _ W hW rfl))
  obtain rfl : k2 = k1 + 1 := by omega
  have b' := beta_succ (a := a) (e := ε a) (l := l') k1
  have hN' := len_RL (a := a) (e := ε a) (l := l') (H := H)
  have hWW : W2 - W1 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (dvd_sub hW2 hW1) ?_
    rw [abs_lt]
    push_cast at *
    constructor <;> omega
  have hll : l.length = l'.length := by push_cast at *; omega
  have hlist : l = l' := by
    apply List.ext_getElem hll
    intro x h1 h2
    have h3 := tr ((Pre a (ε a) l k1).length + (ε a + 2 * k1 : ℕ) + x + W)
      ((Pre a (ε a) l' k1).length + (ε a + 2 * k1 : ℕ) + x + W1) (by omega)
      (by push_cast at *; omega) (by omega)
    rw [F_gap k1 hk x h1 _ W hW rfl, F_gap k1 hk x h2 _ W1 hW1 rfl,
      List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h3
    exact h3.symm
  subst hlist
  refine ⟨rfl, fun i => ?_⟩
  rw [show t + i = s + i + (W1 - W) by omega, pf_add _ _ _ (dvd_sub hW1 hW)]

/-- A long window is not the inverse of a window. -/
lemma opp {a' : X} {l' : List X} {ε : X → ℕ} (hg : Gap a d l) (hg' : Gap a' d l')
    (hd : ∀ z, d < ε z) (hd0 : 0 < d) (hH : 2 < H) (L : ℕ) (hL : ∀ z, 5 * (ε z + 2 * H + d + 2) ≤ L) (s t : ℤ)
    (hw : ∀ i : ℕ, i < L → pf (RL a (ε a) l H) (s + i) =
      ((pf (RL a' (ε a') l' H) (t - i)).1, !(pf (RL a' (ε a') l' H) (t - i)).2)) :
    a' = (a.1, !a.2) := by
  have hda := hd a
  have hda' := hd a'
  have hLa := hL a
  obtain ⟨k, hk, W, hW, w1, w2⟩ := window (e := ε a) hg hH s
  have b := beta_succ (a := a) (e := ε a) (l := l) k
  have tr : ∀ y y' : ℤ, s ≤ y → y < s + L → y' = t + s - y →
      pf (RL a' (ε a') l' H) y' =
        ((pf (RL a (ε a) l H) y).1, !(pf (RL a (ε a) l H) y).2) := by
    intro y y' h1 h2 h3
    have h4 := hw (y - s).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at h4
    rw [show t - (y - s) = y' by omega, show s + (y - s) = y by omega] at h4
    rw [h4]
    simp
  obtain ⟨haa, -⟩ := run (H := H) hg' hda' (by omega) (a.1, !a.2)
    (t + s - ((Pre a (ε a) l k).length + W) - (ε a + 2 * k : ℕ) + 1) (ε a + 2 * k) (by omega) (by omega)
    (fun x hx => by
      rw [tr ((Pre a (ε a) l k).length + (ε a + 2 * k - 1 - x : ℕ) + W) _ (by omega)
        (by push_cast at *; omega) (by omega)]
      rw [F_block k hk.le (ε a + 2 * k - 1 - x) (by omega) _ W hW rfl])
    (by
      rw [tr ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W) _ (by omega)
        (by push_cast at *; omega) (by omega)]
      intro h
      have h' := congrArg Prod.fst h
      exact after hg k hk.le _ W hW rfl h')
    (by
      rw [tr ((Pre a (ε a) l k).length + W - 1) _ (by omega) (by push_cast at *; omega) (by omega)]
      intro h
      have h' := congrArg Prod.fst h
      exact before hg k hk.le ((Pre a (ε a) l k).length + W - 1) W hW (by omega) h')
  exact haa.symm

/-- A long window is not constant. -/
lemma nonconst {ε : X → ℕ} (hg : Gap a d l) (hH : 2 < H) (L : ℕ) (he : ∀ z, d < ε z)
    (hL : ∀ z, 5 * (ε z + 2 * H + d + 2) ≤ L) (s : ℤ) (c : X)
    (hw : ∀ i : ℕ, i < L → pf (RL a (ε a) l H) (s + i) = c) : False := by
  have hLa := hL a
  have hea := he a
  obtain ⟨k, hk, W, hW, w1, w2⟩ := window (e := ε a) hg hH s
  have b := beta_succ (a := a) (e := ε a) (l := l) k
  have h1 := hw ((Pre a (ε a) l k).length + W - s).toNat (by push_cast at *; omega)
  have h2 := hw ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W - s).toNat
    (by push_cast at *; omega)
  rw [Int.toNat_of_nonneg (by push_cast at *; omega)] at h1 h2
  rw [F_block k hk.le 0 (by omega) _ W hW (by push_cast; omega)] at h1
  apply after hg k hk.le ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W) W hW rfl
  rw [show s + ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W - s) =
    (Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W by omega] at h2
  rw [h2, h1]

lemma pf_const (p : ℕ) (hp : 0 < p) (a : X) (y : ℤ) : pf (List.replicate p a) y = a := by
  have h1 := Int.emod_nonneg y (show (p : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < p by omega)
  unfold pf
  rw [List.length_replicate, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega)]
  simp

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2

open Filter OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro c
  filter_upwards [eventually_ge_atTop (6 * c + 4)] with h hh
  filter_upwards [eventually_gt_atTop 0] with d hd0
  filter_upwards [eventually_ge_atTop (10 * h + 5 * d + 20)] with n hn
  filter_upwards [eventually_ge_atTop (c * (5 * (n + 1 + 2 * (h - 1) + d + 2) + 1) + 1)] with p hp
  intro f hf S hS e he R hR
  obtain rfl : f = pf := by funext r y; rw [hf]; rfl
  have hen : ∀ z, n ≤ e z ∧ e z ≤ n + 1 := by intro z; rw [he]; split_ifs <;> omega
  have hde : ∀ z, d < e z := fun z => by have := hen z; omega
  have hp0 : 0 < p := by omega
  have hLe : ∀ z, 5 * (e z + 2 * (h - 1) + d + 2) ≤ 5 * (n + 1 + 2 * (h - 1) + d + 2) :=
    fun z => by have := hen z; omega
  have hR' : ∀ r ∈ R, ∃ a ∈ S, r = List.replicate p a ∨
      ∃ l, Gap a d l ∧ FreeGroup.IsReduced l ∧ r = RL a (e a) l (h - 1) := by
    intro r hr
    rw [hR] at hr
    obtain ⟨a, ha, hr | ⟨l, g1, g2, g3, g4, -, g5, hr⟩⟩ := hr
    · exact ⟨a, ha, Or.inl hr⟩
    · exact ⟨a, ha, Or.inr ⟨l, ⟨g1, g2, g3, g4⟩, g5, by rw [hr, RL_eq]⟩⟩
  clear hR
  have hflip : ∀ z w : X, z = (w.1, !w.2) → w = (z.1, !z.2) := by
    rintro ⟨z1, z2⟩ ⟨w1, w2⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1.symm, by rw [h.2]; simp⟩
  refine ⟨5 * (n + 1 + 2 * (h - 1) + d + 2), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha, rfl | ⟨l, hg, hred, rfl⟩⟩ := hR' r hr
    · refine ⟨by rw [List.length_replicate]; omega, fun y => ?_⟩
      rw [pf_const p hp0, pf_const p hp0]
      exact inv_ne a
    · refine ⟨?_, RL_red hg hred (by have := hde a; omega)⟩
      have h1 := len_ge (a := a) (e := e a) (l := l) (h - 1)
      rw [len_RL]
      have h2 : (h - 1) * n ≤ (h - 1) * e a := Nat.mul_le_mul_left _ (hen a).1
      have h3 : (6 * c) * n ≤ (h - 1) * n := Nat.mul_le_mul_right _ (by omega)
      have h4 : c * (5 * (n + 1 + 2 * (h - 1) + d + 2) + 1) ≤ c * (6 * n) :=
        Nat.mul_le_mul_left _ (by omega)
      have h5 : c * (6 * n) = (6 * c) * n := by ring
      omega
  · intro r hr q hq s t hw
    obtain ⟨a, ha, rfl | ⟨l, hg, -, rfl⟩⟩ := hR' r hr <;>
    obtain ⟨a', ha', rfl | ⟨l', hg', -, rfl⟩⟩ := hR' q hq
    · have h1 := hw 0 (by omega)
      rw [pf_const p hp0, pf_const p hp0] at h1
      subst h1
      exact ⟨rfl, fun i => by rw [pf_const p hp0, pf_const p hp0]⟩
    · exact (nonconst hg' (by omega) _ hde hLe t a
        (fun i hi => by rw [← hw i hi, pf_const p hp0])).elim
    · exact (nonconst hg (by omega) _ hde hLe s a'
        (fun i hi => by rw [hw i hi, pf_const p hp0])).elim
    · exact same hg hg' hde hd0 (by omega) _ hLe s t hw
  · intro r hr q hq s t
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, rfl | ⟨l, hg, -, rfl⟩⟩ := hR' r hr <;>
    obtain ⟨a', ha', rfl | ⟨l', hg', -, rfl⟩⟩ := hR' q hq
    · have h1 := hcon 0 (by omega)
      rw [pf_const p hp0, pf_const p hp0] at h1
      exact hS a' ha' (h1 ▸ ha)
    · refine nonconst hg' (by omega) _ hde hLe
        (t - ((5 * (n + 1 + 2 * (h - 1) + d + 2) : ℕ) : ℤ) + 1) (a.1, !a.2) (fun i hi => ?_)
      have h1 := hcon (5 * (n + 1 + 2 * (h - 1) + d + 2) - 1 - i) (by omega)
      rw [pf_const p hp0] at h1
      rw [← hflip _ _ h1]
      congr 1
      omega
    · exact nonconst hg (by omega) _ hde hLe s (a'.1, !a'.2)
        (fun i hi => by rw [hcon i hi, pf_const p hp0])
    · have h1 := opp hg hg' hde hd0 (by omega) _ hLe s t hcon
      exact hS a ha (h1 ▸ ha')
