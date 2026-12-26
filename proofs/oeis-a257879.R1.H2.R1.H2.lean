import OMAReductions.R_oeis_a257879_R1_H2_R1
import Mathlib

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 OMA.R_oeis_a257879_R1_H2_R1

private lemma tri_mul_two (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have he : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
  exact Nat.mul_div_cancel' he

private lemma tri_mono {m n : ℕ} (h : m ≤ n) : m * (m + 1) / 2 ≤ n * (n + 1) / 2 := by
  have h1 : m * (m + 1) ≤ n * (n + 1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  have e1 := tri_mul_two m
  have e2 := tri_mul_two n
  omega

private lemma tri_succ (n : ℕ) : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have e1 := tri_mul_two n
  have e2 := tri_mul_two (n + 1)
  have : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

private lemma sum_Ico_one (b : ℕ) : ∑ u ∈ Finset.Ico 1 b, u = b * (b - 1) / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rcases b with _ | b
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1), ih]
      simp only [Nat.add_sub_cancel]
      have := tri_succ b
      have he : (b + 1) * b = b * (b + 1) := by ring
      have he2 : (b + 2) * (b + 1) = (b + 1) * (b + 2) := by ring
      rw [he, he2, this]

private lemma rise_nonempty (A : List ℕ) (D : List ℤ) (x : ℕ) :
    {u : ℕ | 0 < u ∧ (u : ℤ) ∉ D ∧ x + u ∉ A}.Nonempty :=
  firstRising A D x

private lemma tri_sub_add {b : ℕ} (hb : 1 ≤ b) :
    b * (b - 1) / 2 + b = b * (b + 1) / 2 := by
  have h := tri_succ (b - 1)
  rw [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega] at h
  rw [show b * (b - 1) = (b - 1) * b by ring]
  exact h.symm

private lemma initial_descent (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (K : ℕ)
    (hK : K * (K + 1) / 2 < a) :
    ∀ t ≤ K,
      let x := a - t * (t + 1) / 2
      (state a d t).1.getD 0 0 = x ∧
      (∀ w ∈ (state a d t).1, x ≤ w) ∧
      (∀ w ∈ (state a d t).1, w = x ∨ x + t ≤ w) ∧
      (∀ z ∈ (state a d t).2, z = d ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ z = -(i : ℤ)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ t → -(i : ℤ) ∈ (state a d t).2) := by
  intro t ht
  induction t with
  | zero =>
    simp [state]
    omega
  | succ t ih =>
    obtain ⟨hx, hmin, hgap, hDsub, hDsup⟩ := ih (by omega)
    set s := state a d t
    set A := s.1
    set D := s.2
    set x := a - t * (t + 1) / 2
    set x' := a - (t + 1) * (t + 2) / 2
    have htri := tri_succ t
    have htri_le : (t + 1) * (t + 2) / 2 ≤ K * (K + 1) / 2 := tri_mono ht
    have hx'_pos : 1 ≤ x' := by omega
    have hx'_eq : x' = x - (t + 1) := by omega
    have hx'_sub : (x' : ℤ) - (x : ℤ) = -((t + 1 : ℕ) : ℤ) := by omega
    have hg_eq : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ A) (x - 1) = x' := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨by omega, ?_, ?_⟩
      · intro _
        refine ⟨hx'_pos, ?_, ?_⟩
        · rw [hx'_sub]
          intro hmem
          rcases hDsub _ hmem with heq | ⟨i, hi1, hi2, hzi⟩ <;> omega
        · intro hmem
          have := hmin _ hmem
          omega
      · intro v hv1 hv2 hP
        have hmem : (v : ℤ) - (x : ℤ) ∈ D := hDsup (x - v) (by omega) (by omega) |> fun h => by
          convert h using 1
          omega
        exact hP.2.1 hmem
    have hstep : state a d (t + 1) = (x' :: A, ((x' : ℤ) - x) :: D) := by
      show step (A, D) = (x' :: A, ((x' : ℤ) - x) :: D)
      unfold step
      simp only [hx, hg_eq]
      rw [if_pos (by omega)]
    rw [hstep]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · have := hmin w hw; omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl rfl
      · right
        have := hmin w hw
        omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · right
        exact ⟨t + 1, by omega, le_rfl, hx'_sub⟩
      · rcases hDsub z hz with rfl | ⟨i, hi1, hi2, hzi⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, hi1, by omega, hzi⟩
    · intro i hi1 hi2
      by_cases hi : i = t + 1
      · subst hi
        exact List.mem_cons.mpr (Or.inl hx'_sub.symm)
      · exact List.mem_cons.mpr (Or.inr (hDsup i hi1 (by omega)))

private theorem phase3_reaches_b (a : ℕ) (d : ℤ) (b K x0 : ℕ)
    (hb_pos : 1 ≤ b)
    (hK_ge : b * (b + 1) / 2 + 1 ≤ K)
    (hx0_le : x0 ≤ K + 1)
    (t0 : ℕ) :
    ∀ rem : ℕ, ∀ m : ℕ, ∀ U : Finset ℕ,
      U ⊆ Finset.Ico 1 b →
      U.card + rem = b - 1 →
      (b : ℤ) ∉ (state a d (t0 + m)).2 →
      (∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d (t0 + m)).2) →
      (∀ u ∈ U, (u : ℤ) ∈ (state a d (t0 + m)).2) →
      let y := (state a d (t0 + m)).1.getD 0 0
      y + (b * (b - 1) / 2 - ∑ u ∈ U, u) + b < x0 →
      (∀ w ∈ (state a d (t0 + m)).1, w ≤ y ∨ x0 ≤ w) →
      ∃ n : ℕ, n ≤ rem + 1 ∧ (b : ℤ) ∈ (state a d (t0 + m + n)).2 := by
  intro rem
  induction rem with
  | zero =>
    intro m U hU hcard hb_not hneg hUmem y hy_bound hA
    have hUeq : U = Finset.Ico 1 b := by
      apply Finset.eq_of_subset_of_card_le hU
      rw [Nat.card_Ico]
      omega
    have hsum_U : ∑ u ∈ U, u = b * (b - 1) / 2 := by
      rw [hUeq, sum_Ico_one]
    have hy_lt : y + b < x0 := by omega
    have hg0 : Nat.findGreatest
        (fun v => 1 ≤ v ∧ ((v : ℤ) - y) ∉ (state a d (t0 + m)).2 ∧ v ∉ (state a d (t0 + m)).1)
        (y - 1) = 0 := by
      apply Nat.findGreatest_eq_zero_iff.mpr
      intro v hv1 hv2 hP
      have hmem : (v : ℤ) - (y : ℤ) ∈ (state a d (t0 + m)).2 := by
        have := hneg (y - v) (by omega) (by omega)
        convert this using 1
        omega
      exact hP.2.1 hmem
    let S := {u : ℕ | 0 < u ∧ (u : ℤ) ∉ (state a d (t0 + m)).2 ∧ y + u ∉ (state a d (t0 + m)).1}
    have hs : sInf S ∈ S := Nat.sInf_mem (rise_nonempty _ _ _)
    have hb_in_S : b ∈ S := by
      refine ⟨by omega, hb_not, ?_⟩
      intro hmem
      rcases hA _ hmem with h1 | h2 <;> omega
    have hle_b : sInf S ≤ b := Nat.sInf_le hb_in_S
    have heq_b : sInf S = b := by
      by_contra hne
      have : sInf S ∈ U := by
        rw [hUeq, Finset.mem_Ico]
        exact ⟨hs.1, by omega⟩
      exact hs.2.1 (hUmem _ this)
    refine ⟨1, le_rfl, ?_⟩
    show (b : ℤ) ∈ (step (state a d (t0 + m))).2
    unfold step
    simp only [y, hg0, ne_eq, not_true_eq_false, ↓reduceIte]
    change (b : ℤ) ∈ ((sInf S : ℕ) : ℤ) :: (state a d (t0 + m)).2
    rw [heq_b]
    exact List.mem_cons_self
  | succ rem ih =>
    intro m U hU hcard hb_not hneg hUmem y hy_bound hA
    have hsum_le : ∑ u ∈ U, u ≤ b * (b - 1) / 2 := by
      rw [← sum_Ico_one b]
      exact Finset.sum_le_sum_of_subset hU
    have hy_lt : y + b < x0 := by omega
    have hg0 : Nat.findGreatest
        (fun v => 1 ≤ v ∧ ((v : ℤ) - y) ∉ (state a d (t0 + m)).2 ∧ v ∉ (state a d (t0 + m)).1)
        (y - 1) = 0 := by
      apply Nat.findGreatest_eq_zero_iff.mpr
      intro v hv1 hv2 hP
      have hmem : (v : ℤ) - (y : ℤ) ∈ (state a d (t0 + m)).2 := by
        have := hneg (y - v) (by omega) (by omega)
        convert this using 1
        omega
      exact hP.2.1 hmem
    let S := {u : ℕ | 0 < u ∧ (u : ℤ) ∉ (state a d (t0 + m)).2 ∧ y + u ∉ (state a d (t0 + m)).1}
    set u := sInf S
    have hs : u ∈ S := Nat.sInf_mem (rise_nonempty _ _ _)
    have hb_in_S : b ∈ S := by
      refine ⟨by omega, hb_not, ?_⟩
      intro hmem
      rcases hA _ hmem with h1 | h2 <;> omega
    have hle_b : u ≤ b := Nat.sInf_le hb_in_S
    have hstep : state a d (t0 + (m + 1)) =
        ((y + u) :: (state a d (t0 + m)).1, (u : ℤ) :: (state a d (t0 + m)).2) := by
      show step (state a d (t0 + m)) = _
      unfold step
      simp only [y, hg0, ne_eq, not_true_eq_false, ↓reduceIte]
      rfl
    by_cases hu_eq : u = b
    · refine ⟨1, by omega, ?_⟩
      rw [show t0 + m + 1 = t0 + (m + 1) by omega, hstep, hu_eq]
      exact List.mem_cons_self
    · have hu_lt : u < b := by omega
      have hu_not_U : u ∉ U := fun hm => hs.2.1 (hUmem u hm)
      let U' := insert u U
      have hU' : U' ⊆ Finset.Ico 1 b := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Finset.mem_Ico.mpr ⟨hs.1, hu_lt⟩
        · exact hU hw
      have hcard' : U'.card + rem = b - 1 := by
        rw [Finset.card_insert_of_notMem hu_not_U]
        omega
      have hsum_U' : ∑ w ∈ U', w = u + ∑ w ∈ U, w := Finset.sum_insert hu_not_U
      have hsum_U'_le : ∑ w ∈ U', w ≤ b * (b - 1) / 2 := by
        rw [← sum_Ico_one b]
        exact Finset.sum_le_sum_of_subset hU'
      have hb_not' : (b : ℤ) ∉ (state a d (t0 + (m + 1))).2 := by
        rw [hstep]
        intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · omega
        · exact hb_not hm
      have hneg' : ∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d (t0 + (m + 1))).2 := by
        intro i hi1 hi2
        rw [hstep]
        exact List.mem_cons.mpr (Or.inr (hneg i hi1 hi2))
      have hUmem' : ∀ w ∈ U', (w : ℤ) ∈ (state a d (t0 + (m + 1))).2 := by
        intro w hw
        rw [hstep]
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_cons_self
        · exact List.mem_cons.mpr (Or.inr (hUmem w hw))
      have hy'_bound :
          (state a d (t0 + (m + 1))).1.getD 0 0 + (b * (b - 1) / 2 - ∑ w ∈ U', w) + b < x0 := by
        rw [hstep]
        change (y + u) + (b * (b - 1) / 2 - ∑ w ∈ U', w) + b < x0
        omega
      have hA' : ∀ w ∈ (state a d (t0 + (m + 1))).1,
          w ≤ (state a d (t0 + (m + 1))).1.getD 0 0 ∨ x0 ≤ w := by
        intro w hw
        rw [hstep] at hw ⊢
        change w ≤ y + u ∨ x0 ≤ w
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inl le_rfl
        · rcases hA w hw with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr h2
      obtain ⟨n, hn, hb_mem⟩ := ih (m + 1) U' hU' hcard' hb_not' hneg' hUmem' hy'_bound hA'
      refine ⟨n + 1, by omega, ?_⟩
      rwa [show t0 + m + (n + 1) = t0 + (m + 1) + n by omega]

private theorem phase2_reaches_b (a : ℕ) (d : ℤ) (b K x0 : ℕ)
    (hb_pos : 1 ≤ b)
    (hK_ge : b * (b + 1) / 2 + 1 ≤ K)
    (hx0_le : x0 ≤ K + 1) :
    ∀ rem : ℕ, ∀ m : ℕ, ∀ U : Finset ℕ,
      U ⊆ Finset.Ico 1 b →
      U.card + rem = b - 1 →
      (b : ℤ) ∉ (state a d (K + m)).2 →
      (∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d (K + m)).2) →
      (∀ u ∈ U, (u : ℤ) ∈ (state a d (K + m)).2) →
      (state a d (K + m)).1.getD 0 0 = x0 + ∑ u ∈ U, u →
      (∀ w ∈ (state a d (K + m)).1, x0 ≤ w) →
      (∀ w ∈ (state a d (K + m)).1, w ≤ x0 + ∑ u ∈ U, u ∨ x0 + K ≤ w) →
      ∃ n : ℕ, n ≤ rem + 2 ∧ (b : ℤ) ∈ (state a d (K + m + n)).2 := by
  intro rem
  induction rem with
  | zero =>
    intro m U hU hcard hb_not hneg hUmem hx hAmin hAgap
    have hUeq : U = Finset.Ico 1 b := by
      apply Finset.eq_of_subset_of_card_le hU
      rw [Nat.card_Ico]
      omega
    have hsum_U : ∑ u ∈ U, u = b * (b - 1) / 2 := by
      rw [hUeq, sum_Ico_one]
    have htri_b : b * (b - 1) / 2 + b = b * (b + 1) / 2 := tri_sub_add hb_pos
    set x := x0 + ∑ u ∈ U, u
    set g := Nat.findGreatest
      (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ (state a d (K + m)).2 ∧ v ∉ (state a d (K + m)).1)
      (x - 1) with hg_def
    by_cases hg0 : g ≠ 0
    · have hP := Nat.findGreatest_of_ne_zero hg_def.symm hg0
      have hgle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
      have hg_sub_le : g ≤ x - (K + 1) := by
        by_contra hlt
        have hmem : (g : ℤ) - (x : ℤ) ∈ (state a d (K + m)).2 := by
          have := hneg (x - g) (by omega) (by omega)
          convert this using 1
          omega
        exact hP.2.1 hmem
      have hstep : state a d (K + m + 1) =
          (g :: (state a d (K + m)).1, ((g : ℤ) - x) :: (state a d (K + m)).2) := by
        show step (state a d (K + m)) = _
        unfold step
        simp only [hx, ← hg_def]
        rw [if_pos hg0]
      have hb_not' : (b : ℤ) ∉ (state a d (K + m + 1)).2 := by
        rw [hstep]
        intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · omega
        · exact hb_not hm
      have hneg' : ∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d (K + m + 1)).2 := by
        intro i hi1 hi2
        rw [hstep]
        exact List.mem_cons.mpr (Or.inr (hneg i hi1 hi2))
      have hUmem' : ∀ u ∈ U, (u : ℤ) ∈ (state a d (K + m + 1)).2 := by
        intro u hu
        rw [hstep]
        exact List.mem_cons.mpr (Or.inr (hUmem u hu))
      have hg_bound :
          (state a d (K + m + 1)).1.getD 0 0 + (b * (b - 1) / 2 - ∑ u ∈ U, u) + b < x0 := by
        rw [hstep]
        change g + (b * (b - 1) / 2 - ∑ u ∈ U, u) + b < x0
        omega
      have hA' : ∀ w ∈ (state a d (K + m + 1)).1,
          w ≤ (state a d (K + m + 1)).1.getD 0 0 ∨ x0 ≤ w := by
        intro w hw
        rw [hstep] at hw ⊢
        change w ≤ g ∨ x0 ≤ w
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inl le_rfl
        · exact Or.inr (hAmin w hw)
      obtain ⟨n, hn, hb_mem⟩ := phase3_reaches_b a d b K x0 hb_pos hK_ge hx0_le (K + m + 1)
        0 0 U hU hcard hb_not' hneg' hUmem' hg_bound hA'
      refine ⟨n + 1, by omega, ?_⟩
      rwa [show K + m + (n + 1) = K + m + 1 + 0 + n by omega]
    · have hg0_eq : g = 0 := not_not.mp hg0
      let S := {u : ℕ | 0 < u ∧ (u : ℤ) ∉ (state a d (K + m)).2 ∧ x + u ∉ (state a d (K + m)).1}
      have hs : sInf S ∈ S := Nat.sInf_mem (rise_nonempty _ _ _)
      have hb_in_S : b ∈ S := by
        refine ⟨by omega, hb_not, ?_⟩
        intro hmem
        rcases hAgap _ hmem with h1 | h2 <;> omega
      have hle_b : sInf S ≤ b := Nat.sInf_le hb_in_S
      have heq_b : sInf S = b := by
        by_contra hne
        have : sInf S ∈ U := by
          rw [hUeq, Finset.mem_Ico]
          exact ⟨hs.1, by omega⟩
        exact hs.2.1 (hUmem _ this)
      refine ⟨1, by omega, ?_⟩
      show (b : ℤ) ∈ (step (state a d (K + m))).2
      unfold step
      simp only [hx, ← hg_def, hg0_eq, ne_eq, not_true_eq_false, ↓reduceIte]
      change (b : ℤ) ∈ ((sInf S : ℕ) : ℤ) :: (state a d (K + m)).2
      rw [heq_b]
      exact List.mem_cons_self
  | succ rem ih =>
    intro m U hU hcard hb_not hneg hUmem hx hAmin hAgap
    have hsum_le : ∑ u ∈ U, u ≤ b * (b - 1) / 2 := by
      rw [← sum_Ico_one b]
      exact Finset.sum_le_sum_of_subset hU
    have htri_b : b * (b - 1) / 2 + b = b * (b + 1) / 2 := tri_sub_add hb_pos
    set x := x0 + ∑ u ∈ U, u
    set g := Nat.findGreatest
      (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ (state a d (K + m)).2 ∧ v ∉ (state a d (K + m)).1)
      (x - 1) with hg_def
    by_cases hg0 : g ≠ 0
    · have hP := Nat.findGreatest_of_ne_zero hg_def.symm hg0
      have hgle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
      have hg_sub_le : g ≤ x - (K + 1) := by
        by_contra hlt
        have hmem : (g : ℤ) - (x : ℤ) ∈ (state a d (K + m)).2 := by
          have := hneg (x - g) (by omega) (by omega)
          convert this using 1
          omega
        exact hP.2.1 hmem
      have hstep : state a d (K + m + 1) =
          (g :: (state a d (K + m)).1, ((g : ℤ) - x) :: (state a d (K + m)).2) := by
        show step (state a d (K + m)) = _
        unfold step
        simp only [hx, ← hg_def]
        rw [if_pos hg0]
      have hb_not' : (b : ℤ) ∉ (state a d (K + m + 1)).2 := by
        rw [hstep]
        intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · omega
        · exact hb_not hm
      have hneg' : ∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d (K + m + 1)).2 := by
        intro i hi1 hi2
        rw [hstep]
        exact List.mem_cons.mpr (Or.inr (hneg i hi1 hi2))
      have hUmem' : ∀ u ∈ U, (u : ℤ) ∈ (state a d (K + m + 1)).2 := by
        intro u hu
        rw [hstep]
        exact List.mem_cons.mpr (Or.inr (hUmem u hu))
      have hg_bound :
          (state a d (K + m + 1)).1.getD 0 0 + (b * (b - 1) / 2 - ∑ u ∈ U, u) + b < x0 := by
        rw [hstep]
        change g + (b * (b - 1) / 2 - ∑ u ∈ U, u) + b < x0
        omega
      have hA' : ∀ w ∈ (state a d (K + m + 1)).1,
          w ≤ (state a d (K + m + 1)).1.getD 0 0 ∨ x0 ≤ w := by
        intro w hw
        rw [hstep] at hw ⊢
        change w ≤ g ∨ x0 ≤ w
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inl le_rfl
        · exact Or.inr (hAmin w hw)
      obtain ⟨n, hn, hb_mem⟩ := phase3_reaches_b a d b K x0 hb_pos hK_ge hx0_le (K + m + 1)
        (rem + 1) 0 U hU hcard hb_not' hneg' hUmem' hg_bound hA'
      refine ⟨n + 1, by omega, ?_⟩
      rwa [show K + m + (n + 1) = K + m + 1 + 0 + n by omega]
    · have hg0_eq : g = 0 := not_not.mp hg0
      let S := {u : ℕ | 0 < u ∧ (u : ℤ) ∉ (state a d (K + m)).2 ∧ x + u ∉ (state a d (K + m)).1}
      set u := sInf S
      have hs : u ∈ S := Nat.sInf_mem (rise_nonempty _ _ _)
      have hb_in_S : b ∈ S := by
        refine ⟨by omega, hb_not, ?_⟩
        intro hmem
        rcases hAgap _ hmem with h1 | h2 <;> omega
      have hle_b : u ≤ b := Nat.sInf_le hb_in_S
      have hstep : state a d (K + (m + 1)) =
          ((x + u) :: (state a d (K + m)).1, (u : ℤ) :: (state a d (K + m)).2) := by
        show step (state a d (K + m)) = _
        unfold step
        simp only [hx, ← hg_def, hg0_eq, ne_eq, not_true_eq_false, ↓reduceIte]
        rfl
      by_cases hu_eq : u = b
      · refine ⟨1, by omega, ?_⟩
        rw [show K + m + 1 = K + (m + 1) by omega, hstep, hu_eq]
        exact List.mem_cons_self
      · have hu_lt : u < b := by omega
        have hu_not_U : u ∉ U := fun hm => hs.2.1 (hUmem u hm)
        let U' := insert u U
        have hU' : U' ⊆ Finset.Ico 1 b := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Finset.mem_Ico.mpr ⟨hs.1, hu_lt⟩
          · exact hU hw
        have hcard' : U'.card + rem = b - 1 := by
          rw [Finset.card_insert_of_notMem hu_not_U]
          omega
        have hsum_U' : ∑ w ∈ U', w = u + ∑ w ∈ U, w := Finset.sum_insert hu_not_U
        have hb_not' : (b : ℤ) ∉ (state a d (K + (m + 1))).2 := by
          rw [hstep]
          intro hm
          rcases List.mem_cons.mp hm with heq | hm
          · omega
          · exact hb_not hm
        have hneg' : ∀ i : ℕ, 1 ≤ i → i ≤ K → -(i : ℤ) ∈ (state a d (K + (m + 1))).2 := by
          intro i hi1 hi2
          rw [hstep]
          exact List.mem_cons.mpr (Or.inr (hneg i hi1 hi2))
        have hUmem' : ∀ w ∈ U', (w : ℤ) ∈ (state a d (K + (m + 1))).2 := by
          intro w hw
          rw [hstep]
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_cons_self
          · exact List.mem_cons.mpr (Or.inr (hUmem w hw))
        have hx' : (state a d (K + (m + 1))).1.getD 0 0 = x0 + ∑ w ∈ U', w := by
          rw [hstep]
          change x + u = x0 + ∑ w ∈ U', w
          omega
        have hAmin' : ∀ w ∈ (state a d (K + (m + 1))).1, x0 ≤ w := by
          intro w hw
          rw [hstep] at hw
          rcases List.mem_cons.mp hw with rfl | hw
          · omega
          · exact hAmin w hw
        have hAgap' : ∀ w ∈ (state a d (K + (m + 1))).1,
            w ≤ x0 + ∑ w ∈ U', w ∨ x0 + K ≤ w := by
          intro w hw
          rw [hstep] at hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inl (by omega)
          · rcases hAgap w hw with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr h2
        obtain ⟨n, hn, hb_mem⟩ :=
          ih (m + 1) U' hU' hcard' hb_not' hneg' hUmem' hx' hAmin' hAgap'
        refine ⟨n + 1, by omega, ?_⟩
        rwa [show K + m + (n + 1) = K + (m + 1) + n by omega]

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1.H2 := by
  intro a d b hd hb
  dsimp only
  intro ha
  set k := b * (b + 1) / 2 + 1
  by_cases hdb : d = (b : ℤ)
  · obtain ⟨j, hj1, hj2, hdj⟩ := pointIndex a d (b : ℤ) 0 (hdb ▸ seedMem a d 0)
    exact ⟨j, hj1, by omega, hdj⟩
  have ha_pos : 1 ≤ a := by omega
  have hk_le_a : k ≤ a := by
    have e := tri_mul_two k
    have hmul : k * 2 ≤ k * (k + 1) := Nat.mul_le_mul_left k (show 2 ≤ k + 1 by omega)
    omega
  set K := Nat.findGreatest (fun m => m * (m + 1) / 2 < a) a with hK_def
  have hK_lt : K * (K + 1) / 2 < a :=
    Nat.findGreatest_spec (P := fun m => m * (m + 1) / 2 < a) (Nat.zero_le a) (by simp; omega)
  have hk_le_K : k ≤ K := Nat.le_findGreatest hk_le_a ha
  have hK_le_a : K ≤ a := Nat.findGreatest_le a
  have hK_succ : a ≤ (K + 1) * (K + 2) / 2 := by
    by_contra hlt
    have hlt' : (K + 1) * (K + 2) / 2 < a := lt_of_not_ge hlt
    by_cases hKa : K = a
    · rw [hKa] at hK_lt
      have e := tri_mul_two a
      have hmul : a * 2 ≤ a * (a + 1) := Nat.mul_le_mul_left a (by omega)
      omega
    · have hnot := Nat.findGreatest_is_greatest (P := fun m => m * (m + 1) / 2 < a)
        (k := K + 1) (n := a) (by omega) (by omega)
      exact hnot hlt'
  have hK_sqrt : K ≤ Nat.sqrt (2 * a) := by
    apply Nat.le_sqrt.mpr
    have e := tri_mul_two K
    have : K * K ≤ K * (K + 1) := Nat.mul_le_mul_left K (by omega)
    omega
  obtain ⟨hx0, hmin0, hgap0, hDsub0, hDsup0⟩ := initial_descent a d hd K hK_lt K le_rfl
  set x0 := a - K * (K + 1) / 2
  have hx0_le : x0 ≤ K + 1 := by
    have := tri_succ K
    omega
  have hb_not0 : (b : ℤ) ∉ (state a d K).2 := by
    intro hm
    rcases hDsub0 _ hm with heq | ⟨i, hi1, hi2, hzi⟩
    · exact hdb heq.symm
    · omega
  obtain ⟨n, hn, hb_mem⟩ := phase2_reaches_b a d b K x0 (by omega) hk_le_K hx0_le
    (b - 1) 0 ∅ (Finset.empty_subset _) (by simp) hb_not0 hDsup0 (by simp)
    (by simpa using hx0) hmin0 (by simpa using fun w hw => (hgap0 w hw).imp le_of_eq id)
  obtain ⟨j, hj1, hj2, hdj⟩ := pointIndex a d (b : ℤ) (K + 0 + n) hb_mem
  exact ⟨j, hj1, by omega, hdj⟩
