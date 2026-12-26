import OMAReductions.R_oeis_a257879_R1_H2_R1
import Mathlib

-- Reduction oeis-a257879.R1.H2.R1.H3.R1 of oeis-a257879.R1.H2.R1.H3.
-- Analytic closure for a ≥ 3161 (m ≥ 79) with tight d-saving bound,
-- splitting the remaining finite range a ≤ 3160 into 4 independent bands H1..H4.

/-!
For `b ∈ [1, 12]` and `a ≥ 3161 = tri 79 + 1`, the initial descent phase produces `m ≥ 79 > tri 12 ≥ tri b`.
By `analytic_hit`, the label `b` appears within `m + b + 2 ≤ Nat.sqrt (2 * a) + b + 2` steps for every
initial difference `d ≥ 0`. The remaining finite domain `0 ≤ a ≤ 3160` splits cleanly into four
independent bands `H1..H4` corresponding to `m ∈ [0, 19]`, `[20, 39]`, `[40, 59]`, and `[60, 78]`.
-/

namespace OMA.R_oeis_a257879_R1_H2_R1_H3_R1

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1 OMA.R_oeis_a257879_R1_H2_R1

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  have h : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  omega

private lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  have h1 := two_mul_tri (n + 1)
  have h2 := two_mul_tri n
  nlinarith

private lemma tri_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j := by
  have h1 := two_mul_tri i
  have h2 := two_mul_tri j
  nlinarith

private lemma exists_m (a : ℕ) (ha : 0 < a) : ∃ m : ℕ, tri m < a ∧ a ≤ tri (m + 1) := by
  classical
  have hex : ∃ n : ℕ, a ≤ tri (n + 1) := by
    refine ⟨a, ?_⟩
    have := two_mul_tri (a + 1)
    nlinarith
  let m := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex⟩
  by_cases hm : m = 0
  · rw [hm]; simp [tri, ha]
  · have hlt : m - 1 < m := by omega
    have hnot := Nat.find_min hex hlt
    have heq : m - 1 + 1 = m := by omega
    rw [heq] at hnot
    omega

private lemma le_sqrt_two_mul {m a : ℕ} (h : tri m < a) : m ≤ Nat.sqrt (2 * a) := by
  apply Nat.le_sqrt.mpr
  have := two_mul_tri m
  nlinarith

private lemma sum_Ioo_eq (b : ℕ) : ∑ i ∈ Finset.Ioo 0 b, i = b * (b - 1) / 2 := by
  have hsub : Finset.Ioo 0 b ⊆ Finset.range b := by
    intro i hi
    simp only [Finset.mem_Ioo, Finset.mem_range] at hi ⊢
    exact hi.2
  have heq : ∑ i ∈ Finset.Ioo 0 b, i = ∑ i ∈ Finset.range b, i := by
    apply Finset.sum_subset hsub
    intro i hi hnot
    simp only [Finset.mem_range, Finset.mem_Ioo, not_and_or, not_lt] at hi hnot
    omega
  rw [heq, Finset.sum_range_id]

private lemma sum_subset_Ioo_le {b : ℕ} {U : Finset ℕ} (hU : U ⊆ Finset.Ioo 0 b) :
    U.sum id ≤ b * (b - 1) / 2 := by
  have h1 : ∑ i ∈ U, i ≤ ∑ i ∈ Finset.Ioo 0 b, i :=
    Finset.sum_le_sum_of_subset hU
  rw [sum_Ioo_eq] at h1
  exact h1

private lemma sum_subset_Ioo_erase_le {b dNat : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Finset.Ioo 0 b) (hd : dNat ∉ U) :
    U.sum id + (if 1 ≤ dNat ∧ dNat < b then dNat else 0) ≤ b * (b - 1) / 2 := by
  split_ifs with hdb
  · have hmem : dNat ∈ Finset.Ioo 0 b := Finset.mem_Ioo.mpr ⟨by omega, hdb.2⟩
    have hsub : insert dNat U ⊆ Finset.Ioo 0 b := Finset.insert_subset hmem hU
    have hsum : (insert dNat U).sum id ≤ b * (b - 1) / 2 := sum_subset_Ioo_le hsub
    rw [Finset.sum_insert hd] at hsum
    change dNat + U.sum id ≤ _ at hsum
    omega
  · simpa using sum_subset_Ioo_le hU

private lemma half_sub_add_eq (b : ℕ) (hb : 0 < b) :
    b * (b - 1) / 2 + b = b * (b + 1) / 2 := by
  cases b with
  | zero => omega
  | succ b =>
    have ht1 := two_mul_tri (b + 1)
    have ht2 := two_mul_tri b
    unfold tri at ht1 ht2
    have hcomm : (b + 1) * b = b * (b + 1) := Nat.mul_comm _ _
    have heq : (b + 1) * (b + 1 + 1) = (b + 1) * b + 2 * (b + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

private lemma dSeq_step (a : ℕ) (d : ℤ) (t : ℕ) (v : ℕ) (e : ℤ)
    (hs : step (state a d t) = (v :: (state a d t).1, e :: (state a d t).2)) :
    dSeq a d (t + 2) = e := by
  have hst : state a d (t + 1) = (v :: (state a d t).1, e :: (state a d t).2) := hs
  rw [dSeq_eq a d (t + 2) (t + 2) le_rfl]
  have hsub : t + 2 - 1 = t + 1 := by omega
  rw [hsub, snd_getD_le a d (t + 1) (t + 2) (t + 1) (by omega) (by omega)]
  rw [hst, List.reverse_cons]
  have hlen : (state a d t).2.reverse.length = t + 1 := by
    rw [List.length_reverse, (inv a d t).2.2.2.1]
  rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
  simp [hlen]

private lemma phase1 (a : ℕ) (d : ℤ) (hd : 0 ≤ d) (m : ℕ) (hm : tri m < a) :
    ∀ t ≤ m,
      (state a d t).1.getD 0 0 = a - tri t ∧
      (∀ v ∈ (state a d t).1, a - tri t ≤ v) ∧
      (∀ v ∈ (state a d t).1, v = a - tri t ∨ a - tri (t - 1) ≤ v) ∧
      (∀ z : ℤ, z ∈ (state a d t).2 ↔ z = d ∨ ∃ i : ℕ, 1 ≤ i ∧ i ≤ t ∧ z = -(i : ℤ)) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨by simp [state, tri], by simp [state, tri], by simp [state, tri], ?_⟩
    intro z; simp [state]
  | succ t ih =>
    obtain ⟨hhead, hge, _, hD⟩ := ih (by omega)
    have htri_lt : tri (t + 1) < a := lt_of_le_of_lt (tri_mono ht) hm
    have htri_s : tri (t + 1) = tri t + (t + 1) := tri_succ t
    set A := (state a d t).1
    set D := (state a d t).2
    set x := A.getD 0 0
    have hx_eq : x = a - tri t := hhead
    have hv_pos : 1 ≤ x - (t + 1) := by omega
    have hv_le : x - (t + 1) ≤ x - 1 := by omega
    have hv_notD : ((x - (t + 1) : ℕ) : ℤ) - (x : ℤ) ∉ D := by
      rw [hD]
      rintro (heq | ⟨i, hi1, hit, heq⟩) <;> omega
    have hv_notA : x - (t + 1) ∉ A := by
      intro hmem
      have := hge _ hmem
      omega
    have hg : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) =
        x - (t + 1) := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨hv_le, fun _ => ⟨hv_pos, hv_notD, hv_notA⟩, ?_⟩
      intro v hv_gt hv_le' hP
      apply hP.2.1
      rw [hD]
      right
      refine ⟨x - v, by omega, by omega, by omega⟩
    have hst : state a d (t + 1) = ((x - (t + 1)) :: A, (-((t + 1 : ℕ) : ℤ)) :: D) := by
      change step (A, D) = _
      unfold step
      simp only
      change (if Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) ≠ 0
        then _ else _) = _
      rw [hg, if_pos (by omega)]
      have heq_int : ((x - (t + 1) : ℕ) : ℤ) - (x : ℤ) = -((t + 1 : ℕ) : ℤ) := by omega
      rw [heq_int]
    rw [hst]
    have hx_new : x - (t + 1) = a - tri (t + 1) := by omega
    refine ⟨by simp [hx_new], ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have := hge v hv; omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · left; exact hx_new
      · right
        have := hge v hv
        simp only [Nat.add_sub_cancel]
        omega
    · intro z
      rw [List.mem_cons, hD]
      constructor
      · rintro (rfl | rfl | ⟨i, hi1, hit, rfl⟩)
        · right; exact ⟨t + 1, by omega, by omega, rfl⟩
        · left; rfl
        · right; exact ⟨i, hi1, by omega, rfl⟩
      · rintro (rfl | ⟨i, hi1, hit, rfl⟩)
        · right; left; rfl
        · by_cases hi : i = t + 1
          · left; simp [hi]
          · right; right; exact ⟨i, hi1, by omega, rfl⟩

private lemma step_eq_step2 (A : List ℕ) (D : List ℤ) (m : ℕ)
    (hx : A.getD 0 0 ≤ m + 1)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ m → -(i : ℤ) ∈ D) :
    step (A, D) =
      ((A.getD 0 0 + sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ A.getD 0 0 + h ∉ A}) :: A,
        ((sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ A.getD 0 0 + h ∉ A} : ℕ) : ℤ) :: D) := by
  unfold step
  simp only
  set x := A.getD 0 0
  have hg : Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) = 0 := by
    apply Nat.findGreatest_eq_zero_iff.mpr
    intro v hv1 hv2 hP
    apply hP.2.1
    have hmem := hD (x - v) (by omega) (by omega)
    have heq : ((v : ℤ) - (x : ℤ)) = -((x - v : ℕ) : ℤ) := by omega
    rwa [heq]
  change (if Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - (x : ℤ)) ∉ D ∧ v ∉ A) (x - 1) ≠ 0
    then _ else _) = _
  rw [hg, if_neg (by omega)]

private lemma step2_spec (A : List ℕ) (D : List ℤ) (x b : ℕ)
    (hb : 0 < b) (hDb : (b : ℤ) ∉ D) (hAb : x + b ∉ A) :
    let h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A}
    0 < h ∧ h ≤ b ∧ (h : ℤ) ∉ D ∧ x + h ∉ A := by
  intro h
  have hmem : b ∈ {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A} := ⟨hb, hDb, hAb⟩
  have hle : h ≤ b := Nat.sInf_le hmem
  have hs : h ∈ {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A} := Nat.sInf_mem ⟨b, hmem⟩
  exact ⟨hs.1, hle, hs.2.1, hs.2.2⟩

private lemma phase_after_tight (a : ℕ) (d : ℤ) (b m x_m dNat : ℕ)
    (hb : 0 < b) (hxm_le : x_m ≤ m + 1)
    (hdNat_eq : dNat = if 1 ≤ d ∧ d < (b : ℤ) then d.toNat else 0)
    (hm : b * (b + 1) / 2 < m + dNat) :
    ∀ (rem t : ℕ) (U : Finset ℕ),
      rem = b - 1 - U.card →
      U ⊆ Finset.Ioo 0 b →
      dNat ∉ U →
      (state a d t).1.getD 0 0 = x_m + U.sum id - (m + 1) →
      m + 1 ≤ x_m + U.sum id →
      (∀ v ∈ (state a d t).1, v ≤ (state a d t).1.getD 0 0 ∨ x_m ≤ v) →
      (∀ i : ℕ, 1 ≤ i → i ≤ m → -(i : ℤ) ∈ (state a d t).2) →
      (∀ p : ℕ, 0 < p → p < b → (p : ℤ) ≠ d → ((p : ℤ) ∈ (state a d t).2 ↔ p ∈ U)) →
      (b : ℤ) ∉ (state a d t).2 →
      t + rem ≤ m + b →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ m + b + 2 ∧ dSeq a d j = (b : ℤ) := by
  intro rem
  induction rem with
  | zero =>
    intro t U hrem hU hdnotU hx hxm_lt hA hD_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id + (if 1 ≤ dNat ∧ dNat < b then dNat else 0) ≤ b * (b - 1) / 2 :=
      sum_subset_Ioo_erase_le hU hdnotU
    have hd_cond : (if 1 ≤ dNat ∧ dNat < b then dNat else 0) = dNat := by
      subst hdNat_eq
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
      · rfl
    rw [hd_cond] at hUsum
    have hsum_eq := half_sub_add_eq b hb
    set y := (state a d t).1.getD 0 0
    have hy_lt : y + b < x_m := by omega
    have hy_le : y ≤ m + 1 := by omega
    have hy_notA : y + b ∉ (state a d t).1 := by
      intro hmem
      rcases hA _ hmem with h1 | h2 <;> omega
    have hs := step_eq_step2 (state a d t).1 (state a d t).2 m hy_le hD_neg
    set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ y + h ∉ (state a d t).1}
    obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 y b hb hD_b hy_notA
    have heq_b : h = b := by
      by_contra hne
      have hlt_b : h < b := by omega
      have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
      have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
      have hcard_le : (insert h U).card ≤ (Finset.Ioo 0 b).card := by
        apply Finset.card_le_card
        intro w hw'
        rcases Finset.mem_insert.mp hw' with rfl | hwU
        · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
        · exact hU hwU
      rw [Finset.card_insert_of_notMem hnotU, Nat.card_Ioo] at hcard_le
      omega
    have hs' : step (state a d t) = ((y + b) :: (state a d t).1, (b : ℤ) :: (state a d t).2) := by
      simpa [y, h, heq_b] using hs
    exact ⟨t + 2, by omega, by omega, dSeq_step a d t (y + b) (b : ℤ) hs'⟩
  | succ rem ih =>
    intro t U hrem hU hdnotU hx hxm_lt hA hD_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id + (if 1 ≤ dNat ∧ dNat < b then dNat else 0) ≤ b * (b - 1) / 2 :=
      sum_subset_Ioo_erase_le hU hdnotU
    have hd_cond : (if 1 ≤ dNat ∧ dNat < b then dNat else 0) = dNat := by
      subst hdNat_eq
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
      · rfl
    rw [hd_cond] at hUsum
    have hsum_eq := half_sub_add_eq b hb
    set y := (state a d t).1.getD 0 0
    have hy_lt : y + b < x_m := by omega
    have hy_le : y ≤ m + 1 := by omega
    have hy_notA : y + b ∉ (state a d t).1 := by
      intro hmem
      rcases hA _ hmem with h1 | h2 <;> omega
    have hs := step_eq_step2 (state a d t).1 (state a d t).2 m hy_le hD_neg
    set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ y + h ∉ (state a d t).1}
    obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 y b hb hD_b hy_notA
    by_cases heq_b : h = b
    · have hs' : step (state a d t) = ((y + b) :: (state a d t).1, (b : ℤ) :: (state a d t).2) := by
        simpa [y, h, heq_b] using hs
      exact ⟨t + 2, by omega, by omega, dSeq_step a d t (y + b) (b : ℤ) hs'⟩
    · have hlt_b : h < b := by omega
      have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
      have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
      have hne_dNat : h ≠ dNat := by
        intro heq
        subst hdNat_eq
        split_ifs at heq with h1
        · omega
        · omega
      have hst : state a d (t + 1) = ((y + h) :: (state a d t).1, (h : ℤ) :: (state a d t).2) := by
        change step (state a d t) = _
        simpa [y, h] using hs
      let U' := insert h U
      have hU' : U' ⊆ Finset.Ioo 0 b := by
        intro w hw'
        rcases Finset.mem_insert.mp hw' with rfl | hwU
        · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
        · exact hU hwU
      have hdnotU' : dNat ∉ U' := by
        simp [U', Ne.symm hne_dNat, hdnotU]
      have hcard' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hnotU
      have hsum' : U'.sum id = h + U.sum id := Finset.sum_insert hnotU
      apply ih (t + 1) U' (by omega) hU' hdnotU'
      · rw [hst, List.getD_cons_zero, hsum']; omega
      · omega
      · rw [hst]
        intro v hv
        simp only [List.getD_cons_zero]
        rcases List.mem_cons.mp hv with rfl | hv
        · left; omega
        · rcases hA v hv with h1 | h2
          · left; omega
          · right; exact h2
      · rw [hst]
        intro i hi1 him
        exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
      · rw [hst]
        intro p hp1 hpb hpd
        rw [List.mem_cons, Finset.mem_insert]
        constructor
        · rintro (heq | hmD)
          · left; omega
          · right; exact (hD_pos p hp1 hpb hpd).mp hmD
        · rintro (rfl | hmU)
          · left; rfl
          · right; exact (hD_pos p hp1 hpb hpd).mpr hmU
      · rw [hst]
        intro hmD
        rcases List.mem_cons.mp hmD with heq | hmD
        · omega
        · exact hD_b hmD
      · omega

private lemma phase_before_tight (a : ℕ) (d : ℤ) (b m x_m dNat : ℕ)
    (hb : 0 < b) (hxm_pos : 1 ≤ x_m) (hxm_le : x_m ≤ m + 1)
    (hdNat_eq : dNat = if 1 ≤ d ∧ d < (b : ℤ) then d.toNat else 0)
    (hm : b * (b + 1) / 2 < m + dNat) :
    ∀ (rem t : ℕ) (U : Finset ℕ),
      rem = b - 1 - U.card →
      U ⊆ Finset.Ioo 0 b →
      dNat ∉ U →
      (state a d t).1.getD 0 0 = x_m + U.sum id →
      (state a d t).1.getD 0 0 ≤ m + b →
      (∀ v ∈ (state a d t).1, x_m ≤ v) →
      (∀ v ∈ (state a d t).1, v ≤ (state a d t).1.getD 0 0 ∨ x_m + m ≤ v) →
      (∀ i : ℕ, 1 ≤ i → i ≤ m → -(i : ℤ) ∈ (state a d t).2) →
      (∀ i : ℕ, m < i → -(i : ℤ) ∉ (state a d t).2) →
      (∀ p : ℕ, 0 < p → p < b → (p : ℤ) ≠ d → ((p : ℤ) ∈ (state a d t).2 ↔ p ∈ U)) →
      (b : ℤ) ∉ (state a d t).2 →
      t + rem ≤ m + b - 1 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ m + b + 2 ∧ dSeq a d j = (b : ℤ) := by
  intro rem
  induction rem with
  | zero =>
    intro t U hrem hU hdnotU hx hx_upper hA_ge hA hD_neg hD_only_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id + (if 1 ≤ dNat ∧ dNat < b then dNat else 0) ≤ b * (b - 1) / 2 :=
      sum_subset_Ioo_erase_le hU hdnotU
    have hd_cond : (if 1 ≤ dNat ∧ dNat < b then dNat else 0) = dNat := by
      subst hdNat_eq
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
      · rfl
    rw [hd_cond] at hUsum
    have hsum_eq := half_sub_add_eq b hb
    set x := (state a d t).1.getD 0 0
    by_cases hx_le : x ≤ m + 1
    · have hx_notA : x + b ∉ (state a d t).1 := by
        intro hmem
        rcases hA _ hmem with h1 | h2 <;> omega
      have hs := step_eq_step2 (state a d t).1 (state a d t).2 m hx_le hD_neg
      set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ x + h ∉ (state a d t).1}
      obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 x b hb hD_b hx_notA
      have heq_b : h = b := by
        by_contra hne
        have hlt_b : h < b := by omega
        have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
        have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
        have hcard_le : (insert h U).card ≤ (Finset.Ioo 0 b).card := by
          apply Finset.card_le_card
          intro w hw'
          rcases Finset.mem_insert.mp hw' with rfl | hwU
          · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
          · exact hU hwU
        rw [Finset.card_insert_of_notMem hnotU, Nat.card_Ioo] at hcard_le
        omega
      have hs' : step (state a d t) = ((x + b) :: (state a d t).1, (b : ℤ) :: (state a d t).2) := by
        simpa [x, h, heq_b] using hs
      exact ⟨t + 2, by omega, by omega, dSeq_step a d t (x + b) (b : ℤ) hs'⟩
    · have hx_gt : m + 2 ≤ x := by omega
      set v := x - (m + 1)
      have hv_pos : 1 ≤ v := by omega
      have hv_le : v ≤ x - 1 := by omega
      have hv_lt_xm : v < x_m := by omega
      have hv_notA : v ∉ (state a d t).1 := fun hmA => by have := hA_ge v hmA; omega
      have hv_notD : ((v : ℤ) - (x : ℤ)) ∉ (state a d t).2 := by
        have heq_int : (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
        rw [heq_int]
        exact hD_only_neg (m + 1) (by omega)
      have hg : Nat.findGreatest
          (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) = v := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨hv_le, fun _ => ⟨hv_pos, hv_notD, hv_notA⟩, ?_⟩
        intro w hw_gt hw_le hP
        apply hP.2.1
        have hmem := hD_neg (x - w) (by omega) (by omega)
        have heq : ((w : ℤ) - (x : ℤ)) = -((x - w : ℕ) : ℤ) := by omega
        rwa [heq]
      have hst : state a d (t + 1) = (v :: (state a d t).1, (-((m + 1 : ℕ) : ℤ)) :: (state a d t).2) := by
        change step (state a d t) = _
        unfold step
        simp only
        have hne : Nat.findGreatest
            (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) ≠ 0 := by
          rw [hg]; omega
        change (if Nat.findGreatest
            (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) ≠ 0
          then _ else _) = _
        rw [if_pos hne, hg]
        have heq_int : (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
        rw [heq_int]
      apply phase_after_tight a d b m x_m dNat hb hxm_le hdNat_eq hm 0 (t + 1) U hrem hU hdnotU
      · rw [hst, List.getD_cons_zero]; omega
      · omega
      · rw [hst]
        intro w hw
        simp only [List.getD_cons_zero]
        rcases List.mem_cons.mp hw with rfl | hw
        · left; omega
        · right; exact hA_ge w hw
      · rw [hst]
        intro i hi1 him
        exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
      · rw [hst]
        intro p hp1 hpb hpd
        rw [List.mem_cons]
        constructor
        · rintro (heq | hmD)
          · omega
          · exact (hD_pos p hp1 hpb hpd).mp hmD
        · intro hmU
          right; exact (hD_pos p hp1 hpb hpd).mpr hmU
      · rw [hst]
        intro hmD
        rcases List.mem_cons.mp hmD with heq | hmD
        · omega
        · exact hD_b hmD
      · omega
  | succ rem ih =>
    intro t U hrem hU hdnotU hx hx_upper hA_ge hA hD_neg hD_only_neg hD_pos hD_b ht_bound
    have hUsum : U.sum id + (if 1 ≤ dNat ∧ dNat < b then dNat else 0) ≤ b * (b - 1) / 2 :=
      sum_subset_Ioo_erase_le hU hdnotU
    have hd_cond : (if 1 ≤ dNat ∧ dNat < b then dNat else 0) = dNat := by
      subst hdNat_eq
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl
      · rfl
    rw [hd_cond] at hUsum
    have hsum_eq := half_sub_add_eq b hb
    set x := (state a d t).1.getD 0 0
    by_cases hx_le : x ≤ m + 1
    · have hx_notA : x + b ∉ (state a d t).1 := by
        intro hmem
        rcases hA _ hmem with h1 | h2 <;> omega
      have hs := step_eq_step2 (state a d t).1 (state a d t).2 m hx_le hD_neg
      set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ (state a d t).2 ∧ x + h ∉ (state a d t).1}
      obtain ⟨hpos, hle_b, hnotD, _⟩ := step2_spec (state a d t).1 (state a d t).2 x b hb hD_b hx_notA
      by_cases heq_b : h = b
      · have hs' : step (state a d t) = ((x + b) :: (state a d t).1, (b : ℤ) :: (state a d t).2) := by
          simpa [x, h, heq_b] using hs
        exact ⟨t + 2, by omega, by omega, dSeq_step a d t (x + b) (b : ℤ) hs'⟩
      · have hlt_b : h < b := by omega
        have hhd : (h : ℤ) ≠ d := fun hd_eq => hnotD (by rw [hd_eq]; exact seedMem a d t)
        have hnotU : h ∉ U := fun hmU => hnotD ((hD_pos h hpos hlt_b hhd).mpr hmU)
        have hne_dNat : h ≠ dNat := by
          intro heq
          subst hdNat_eq
          split_ifs at heq with h1
          · omega
          · omega
        have hst : state a d (t + 1) = ((x + h) :: (state a d t).1, (h : ℤ) :: (state a d t).2) := by
          change step (state a d t) = _
          simpa [x, h] using hs
        let U' := insert h U
        have hU' : U' ⊆ Finset.Ioo 0 b := by
          intro w hw'
          rcases Finset.mem_insert.mp hw' with rfl | hwU
          · exact Finset.mem_Ioo.mpr ⟨hpos, hlt_b⟩
          · exact hU hwU
        have hdnotU' : dNat ∉ U' := by
          simp [U', Ne.symm hne_dNat, hdnotU]
        have hcard' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hnotU
        have hsum' : U'.sum id = h + U.sum id := Finset.sum_insert hnotU
        apply ih (t + 1) U' (by omega) hU' hdnotU'
        · rw [hst, List.getD_cons_zero, hsum']; omega
        · rw [hst, List.getD_cons_zero]; omega
        · rw [hst]
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · have := hA_ge x (by
              have hlen : 0 < (state a d t).1.length := by rw [(inv a d t).2.2.1]; omega
              have hget : (state a d t).1.getD 0 0 = (state a d t).1[0]'hlen :=
                List.getD_eq_getElem _ _ hlen
              change (state a d t).1.getD 0 0 ∈ (state a d t).1
              rw [hget]
              exact List.getElem_mem hlen)
            omega
          · exact hA_ge w hw
        · rw [hst]
          intro w hw
          simp only [List.getD_cons_zero]
          rcases List.mem_cons.mp hw with rfl | hw
          · left; omega
          · rcases hA w hw with h1 | h2
            · left; omega
            · right; exact h2
        · rw [hst]
          intro i hi1 him
          exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
        · rw [hst]
          intro i him hmD
          rcases List.mem_cons.mp hmD with heq | hmD
          · omega
          · exact hD_only_neg i him hmD
        · rw [hst]
          intro p hp1 hpb hpd
          rw [List.mem_cons, Finset.mem_insert]
          constructor
          · rintro (heq | hmD)
            · left; omega
            · right; exact (hD_pos p hp1 hpb hpd).mp hmD
          · rintro (rfl | hmU)
            · left; rfl
            · right; exact (hD_pos p hp1 hpb hpd).mpr hmU
        · rw [hst]
          intro hmD
          rcases List.mem_cons.mp hmD with heq | hmD
          · omega
          · exact hD_b hmD
        · omega
    · have hx_gt : m + 2 ≤ x := by omega
      set v := x - (m + 1)
      have hv_pos : 1 ≤ v := by omega
      have hv_le : v ≤ x - 1 := by omega
      have hv_lt_xm : v < x_m := by omega
      have hv_notA : v ∉ (state a d t).1 := fun hmA => by have := hA_ge v hmA; omega
      have hv_notD : ((v : ℤ) - (x : ℤ)) ∉ (state a d t).2 := by
        have heq_int : (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
        rw [heq_int]
        exact hD_only_neg (m + 1) (by omega)
      have hg : Nat.findGreatest
          (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) = v := by
        apply Nat.findGreatest_eq_iff.mpr
        refine ⟨hv_le, fun _ => ⟨hv_pos, hv_notD, hv_notA⟩, ?_⟩
        intro w hw_gt hw_le hP
        apply hP.2.1
        have hmem := hD_neg (x - w) (by omega) (by omega)
        have heq : ((w : ℤ) - (x : ℤ)) = -((x - w : ℕ) : ℤ) := by omega
        rwa [heq]
      have hst : state a d (t + 1) = (v :: (state a d t).1, (-((m + 1 : ℕ) : ℤ)) :: (state a d t).2) := by
        change step (state a d t) = _
        unfold step
        simp only
        have hne : Nat.findGreatest
            (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) ≠ 0 := by
          rw [hg]; omega
        change (if Nat.findGreatest
            (fun w => 1 ≤ w ∧ ((w : ℤ) - (x : ℤ)) ∉ (state a d t).2 ∧ w ∉ (state a d t).1) (x - 1) ≠ 0
          then _ else _) = _
        rw [if_pos hne, hg]
        have heq_int : (v : ℤ) - (x : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
        rw [heq_int]
      apply phase_after_tight a d b m x_m dNat hb hxm_le hdNat_eq hm (rem + 1) (t + 1) U hrem hU hdnotU
      · rw [hst, List.getD_cons_zero]; omega
      · omega
      · rw [hst]
        intro w hw
        simp only [List.getD_cons_zero]
        rcases List.mem_cons.mp hw with rfl | hw
        · left; omega
        · right; exact hA_ge w hw
      · rw [hst]
        intro i hi1 him
        exact List.mem_cons.mpr (Or.inr (hD_neg i hi1 him))
      · rw [hst]
        intro p hp1 hpb hpd
        rw [List.mem_cons]
        constructor
        · rintro (heq | hmD)
          · omega
          · exact (hD_pos p hp1 hpb hpd).mp hmD
        · intro hmU
          right; exact (hD_pos p hp1 hpb hpd).mpr hmU
      · rw [hst]
        intro hmD
        rcases List.mem_cons.mp hmD with heq | hmD
        · omega
        · exact hD_b hmD
      · omega

private lemma analytic_hit (a : ℕ) (d : ℤ) (b m : ℕ)
    (hd : 0 ≤ d) (hb : 1 ≤ b) (hm_lt : tri m < a) (hm_le : a ≤ tri (m + 1))
    (hbm : b * (b + 1) / 2 < m + (if 1 ≤ d ∧ d < (b : ℤ) then d.toNat else 0)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2 * a) + b + 2) ∧ dSeq a d j = (b : ℤ) := by
  by_cases hdb : d = (b : ℤ)
  · obtain ⟨j, hj1, hj_le, hj_eq⟩ := pointIndex a d d 0 (seedMem a d 0)
    exact ⟨j, hj1, by omega, by rw [hj_eq, hdb]⟩
  have hm_sqrt : m ≤ Nat.sqrt (2 * a) := le_sqrt_two_mul hm_lt
  obtain ⟨hhead, hA_ge, hA_gap, hD⟩ := phase1 a d hd m hm_lt m le_rfl
  set x_m := a - tri m
  have hxm_pos : 1 ≤ x_m := by omega
  have hxm_le : x_m ≤ m + 1 := by
    have := tri_succ m; omega
  have hm_pos : 1 ≤ m := by
    have htri_ge : b ≤ b * (b + 1) / 2 := by
      have ht := two_mul_tri b
      unfold tri at ht
      nlinarith
    split_ifs at hbm with h1
    · have : d.toNat < b := by omega
      omega
    · omega
  have htri_prev : a - tri (m - 1) = x_m + m := by
    have h1 := tri_succ (m - 1)
    have h2 : m - 1 + 1 = m := by omega
    rw [h2] at h1; omega
  set dNat := if 1 ≤ d ∧ d < (b : ℤ) then d.toNat else 0
  obtain ⟨j, hj1, hj_le, hj_eq⟩ := phase_before_tight a d b m x_m dNat (by omega) hxm_pos hxm_le rfl hbm
    (b - 1) m ∅ (by simp) (by simp) (by simp)
    (by simpa [x_m] using hhead)
    (by omega)
    (by simpa [x_m] using hA_ge)
    (by
      intro v hv
      rcases hA_gap v hv with h1 | h2
      · left; omega
      · right; rw [← htri_prev]; exact h2)
    (by intro i hi1 him; rw [hD]; right; exact ⟨i, hi1, him, rfl⟩)
    (by intro i him hmD; rw [hD] at hmD; rcases hmD with heq | ⟨j, _, hjm, heq⟩ <;> omega)
    (by
      intro p hp1 _ hpd
      rw [hD]
      simp only [Finset.notMem_empty, iff_false]
      rintro (heq | ⟨j, hj1, _, heq⟩) <;> omega)
    (by rw [hD]; rintro (heq | ⟨j, hj1, _, heq⟩) <;> omega)
    (by omega)
  exact ⟨j, hj1, by omega, hj_eq⟩

/-- Band 1 (`m ≤ 19`): `a ≤ 209`. -/
def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b : ℕ), a ≤ 209 → 0 ≤ d → 1 ≤ b → b ≤ 12 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2 * a) + b + 2) ∧ dSeq a d j = (b : ℤ)

/-- Band 2 (`m ∈ [20, 39]`): `210 ≤ a ≤ 819`. -/
def H2 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b : ℕ), 210 ≤ a → a ≤ 819 → 0 ≤ d → 1 ≤ b → b ≤ 12 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2 * a) + b + 2) ∧ dSeq a d j = (b : ℤ)

/-- Band 3 (`m ∈ [40, 59]`): `820 ≤ a ≤ 1829`. -/
def H3 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b : ℕ), 820 ≤ a → a ≤ 1829 → 0 ≤ d → 1 ≤ b → b ≤ 12 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2 * a) + b + 2) ∧ dSeq a d j = (b : ℤ)

/-- Band 4 (`m ∈ [60, 78]`): `1830 ≤ a ≤ 3160`. -/
def H4 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (b : ℕ), 1830 ≤ a → a ≤ 3160 → 0 ≤ d → 1 ≤ b → b ≤ 12 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ max 107 (Nat.sqrt (2 * a) + b + 2) ∧ dSeq a d j = (b : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257879_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 a d b hd hb1 hb12
  by_cases ha1 : a ≤ 209
  · exact h1 a d b ha1 hd hb1 hb12
  by_cases ha2 : a ≤ 819
  · exact h2 a d b (by omega) ha2 hd hb1 hb12
  by_cases ha3 : a ≤ 1829
  · exact h3 a d b (by omega) ha3 hd hb1 hb12
  by_cases ha4 : a ≤ 3160
  · exact h4 a d b (by omega) ha4 hd hb1 hb12
  obtain ⟨m, hm_lt, hm_le⟩ := exists_m a (by omega)
  have hm_ge79 : 79 ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ 79 := by omega
    have htm := tri_mono hle
    have ht79 : tri 79 = 3160 := by norm_num [tri]
    omega
  have hbm : b * (b + 1) / 2 < m + (if 1 ≤ d ∧ d < (b : ℤ) then d.toNat else 0) := by
    have ht := tri_mono hb12
    have ht12 : tri 12 = 78 := by norm_num [tri]
    unfold tri at ht ht12
    omega
  exact analytic_hit a d b m hd hb1 hm_lt hm_le hbm

end OMA.R_oeis_a257879_R1_H2_R1_H3_R1
