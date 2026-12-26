import OMAReductions.R_oeis_a117825_R1_H2_R1

/-!
Prove `OMA.R_oeis_a117825_R1_H2_R1.H1`:
for every highly composite number `h ≤ 300`, `dist h < (sInf {q | q.Prime ∧ ¬ q ∣ h}) ^ 2`.

Only 12 values of `h ≤ 300` are highly composite:
`1, 2, 4, 6, 12, 24, 36, 48, 60, 120, 180, 240`.
We upper-bound `h.divisors.card` by pairing each divisor `d` with `h / d` (so every pair has
a representative `≤ 17` since `18 ^ 2 = 324 > 300`), rule out all other `h ≤ 300` against the
preceding HC number, and check the nearest prime and smallest non-dividing prime for each of the 12.
-/

namespace OMA_a117825_R1_H2_R1_H1

private def divTerm (n d : ℕ) : ℕ :=
  if d ∣ n then (if d * d < n then 2 else if d * d = n then 1 else 0) else 0

private def divCountUp (n : ℕ) : ℕ :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17].map (divTerm n)).sum

private lemma list_sum_divTerm_eq (n : ℕ) :
    divCountUp n = ∑ d ∈ Finset.Icc 1 17, divTerm n d := by
  have h1 : (Finset.Icc 1 17 : Finset ℕ) =
      ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] : List ℕ).toFinset := by
    decide
  rw [h1, List.sum_toFinset _ (by decide)]
  rfl

private lemma card_divisors_le_divCountUp {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 300) :
    n.divisors.card ≤ divCountUp n := by
  let S1 := n.divisors.filter fun d => d * d < n
  let S2 := n.divisors.filter fun d => d * d = n
  let S3 := n.divisors.filter fun d => n < d * d
  have hpart : n.divisors.card ≤ S1.card + S2.card + S3.card := by
    calc n.divisors.card
        ≤ (S1 ∪ S2 ∪ S3).card := by
          apply Finset.card_le_card
          intro d hd
          simp only [Finset.mem_union, Finset.mem_filter, S1, S2, S3]
          rcases lt_trichotomy (d * d) n with hlt | heq | hgt
          · exact Or.inl (Or.inl ⟨hd, hlt⟩)
          · exact Or.inl (Or.inr ⟨hd, heq⟩)
          · exact Or.inr ⟨hd, hgt⟩
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hS3 : S3.card ≤ S1.card := by
    refine Finset.card_le_card_of_injOn (fun d => n / d) ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S1, S3] at hd ⊢
      rcases hd with ⟨⟨hdvd, hne⟩, hgt⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
      refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hne⟩, ?_⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      nlinarith
    · intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, S3] at hd1 hd2
      have h1 : d1 * (n / d1) = n := Nat.mul_div_cancel' hd1.1.1
      have h2 : d2 * (n / d2) = n := Nat.mul_div_cancel' hd2.1.1
      have hqpos : 0 < n / d1 := by
        by_contra h
        push Not at h
        have h0 : n / d1 = 0 := Nat.eq_zero_of_le_zero h
        rw [h0, mul_zero] at h1
        omega
      rw [heq] at h1
      nlinarith
  have hsum : divCountUp n = 2 * S1.card + S2.card := by
    rw [list_sum_divTerm_eq]
    have hsplit : ∑ d ∈ Finset.Icc 1 17, divTerm n d =
        ∑ d ∈ Finset.Icc 1 17, (if d ∣ n ∧ d * d < n then 2 else 0) +
        ∑ d ∈ Finset.Icc 1 17, (if d ∣ n ∧ d * d = n then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      unfold divTerm
      by_cases hdvd : d ∣ n
      · by_cases hlt : d * d < n
        · have : ¬ d * d = n := Nat.ne_of_lt hlt
          simp [hdvd, hlt, this]
        · by_cases heq : d * d = n
          · simp [hdvd, heq]
          · simp [hdvd, hlt, heq]
      · simp [hdvd]
    rw [hsplit]
    have hS1eq : S1 = (Finset.Icc 1 17).filter (fun d => d ∣ n ∧ d * d < n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, S1]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hlt⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
        exact ⟨⟨hdpos, by nlinarith⟩, hdvd, hlt⟩
      · rintro ⟨_, hdvd, hlt⟩
        exact ⟨⟨hdvd, by omega⟩, hlt⟩
    have hS2eq : S2 = (Finset.Icc 1 17).filter (fun d => d ∣ n ∧ d * d = n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, S2]
      constructor
      · rintro ⟨⟨hdvd, _⟩, heq⟩
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn0
        exact ⟨⟨hdpos, by nlinarith⟩, hdvd, heq⟩
      · rintro ⟨_, hdvd, heq⟩
        exact ⟨⟨hdvd, by omega⟩, heq⟩
    rw [hS1eq, hS2eq]
    simp [Finset.sum_ite, mul_comm]
  omega

private lemma card_divisors_ge_of_list (m : ℕ) (hm : m ≠ 0) (ds : List ℕ)
    (hnd : ds.Nodup) (hall : ds.all (fun d => decide (d ∣ m)) = true) :
    ds.length ≤ m.divisors.card := by
  have hsub : ds.toFinset ⊆ m.divisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have hdvd : d ∣ m := of_decide_eq_true (List.all_eq_true.mp hall d hd)
    exact Nat.mem_divisors.mpr ⟨hdvd, hm⟩
  calc ds.length = ds.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ m.divisors.card := Finset.card_le_card hsub

private lemma card_divisors_2 : 2 ≤ (2 : ℕ).divisors.card :=
  card_divisors_ge_of_list 2 (by norm_num) [1, 2] (by decide) (by decide)

private lemma card_divisors_4 : 3 ≤ (4 : ℕ).divisors.card :=
  card_divisors_ge_of_list 4 (by norm_num) [1, 2, 4] (by decide) (by decide)

private lemma card_divisors_6 : 4 ≤ (6 : ℕ).divisors.card :=
  card_divisors_ge_of_list 6 (by norm_num) [1, 2, 3, 6] (by decide) (by decide)

private lemma card_divisors_12 : 6 ≤ (12 : ℕ).divisors.card :=
  card_divisors_ge_of_list 12 (by norm_num) [1, 2, 3, 4, 6, 12] (by decide) (by decide)

private lemma card_divisors_24 : 8 ≤ (24 : ℕ).divisors.card :=
  card_divisors_ge_of_list 24 (by norm_num) [1, 2, 3, 4, 6, 8, 12, 24] (by decide) (by decide)

private lemma card_divisors_36 : 9 ≤ (36 : ℕ).divisors.card :=
  card_divisors_ge_of_list 36 (by norm_num) [1, 2, 3, 4, 6, 9, 12, 18, 36] (by decide) (by decide)

private lemma card_divisors_48 : 10 ≤ (48 : ℕ).divisors.card :=
  card_divisors_ge_of_list 48 (by norm_num) [1, 2, 3, 4, 6, 8, 12, 16, 24, 48] (by decide) (by decide)

private lemma card_divisors_60 : 12 ≤ (60 : ℕ).divisors.card :=
  card_divisors_ge_of_list 60 (by norm_num) [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] (by decide) (by decide)

private lemma card_divisors_120 : 16 ≤ (120 : ℕ).divisors.card :=
  card_divisors_ge_of_list 120 (by norm_num)
    [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120] (by decide) (by decide)

private lemma card_divisors_180 : 18 ≤ (180 : ℕ).divisors.card :=
  card_divisors_ge_of_list 180 (by norm_num)
    [1, 2, 3, 4, 5, 6, 9, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180] (by decide) (by decide)

private lemma card_divisors_240 : 20 ≤ (240 : ℕ).divisors.card :=
  card_divisors_ge_of_list 240 (by norm_num)
    [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60, 80, 120, 240] (by decide) (by decide)

private def isHCList (h : ℕ) : Bool :=
  h == 1 || h == 2 || h == 4 || h == 6 || h == 12 || h == 24 ||
  h == 36 || h == 48 || h == 60 || h == 120 || h == 180 || h == 240

private def boundOK (h : ℕ) : Bool :=
  if h == 0 || isHCList h then true
  else if h < 4 then divCountUp h ≤ 2
  else if h < 6 then divCountUp h ≤ 3
  else if h < 12 then divCountUp h ≤ 4
  else if h < 24 then divCountUp h ≤ 6
  else if h < 36 then divCountUp h ≤ 8
  else if h < 48 then divCountUp h ≤ 9
  else if h < 60 then divCountUp h ≤ 10
  else if h < 120 then divCountUp h ≤ 12
  else if h < 180 then divCountUp h ≤ 16
  else if h < 240 then divCountUp h ≤ 18
  else divCountUp h ≤ 20

private lemma boundOK_0_50 : (List.range' 0 50).all boundOK = true := by decide
private lemma boundOK_50_100 : (List.range' 50 50).all boundOK = true := by decide
private lemma boundOK_100_150 : (List.range' 100 50).all boundOK = true := by decide
private lemma boundOK_150_200 : (List.range' 150 50).all boundOK = true := by decide
private lemma boundOK_200_250 : (List.range' 200 50).all boundOK = true := by decide
private lemma boundOK_250_301 : (List.range' 250 51).all boundOK = true := by decide

private lemma boundOK_of_le {h : ℕ} (hle : h ≤ 300) : boundOK h = true := by
  by_cases h1 : h < 50
  · exact List.all_eq_true.mp boundOK_0_50 h (by simp; omega)
  · by_cases h2 : h < 100
    · exact List.all_eq_true.mp boundOK_50_100 h (by simp; omega)
    · by_cases h3 : h < 150
      · exact List.all_eq_true.mp boundOK_100_150 h (by simp; omega)
      · by_cases h4 : h < 200
        · exact List.all_eq_true.mp boundOK_150_200 h (by simp; omega)
        · by_cases h5 : h < 250
          · exact List.all_eq_true.mp boundOK_200_250 h (by simp; omega)
          · exact List.all_eq_true.mp boundOK_250_301 h (by simp; omega)

private lemma hc_mem_list {h : ℕ} (hle : h ≤ 300) (hhc : OMA.S_oeis_a117825.IsHighlyComposite h) :
    h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 6 ∨ h = 12 ∨ h = 24 ∨
    h = 36 ∨ h = 48 ∨ h = 60 ∨ h = 120 ∨ h = 180 ∨ h = 240 := by
  by_contra hnot
  have hok : boundOK h = true := boundOK_of_le hle
  have hpos : 0 < h := hhc.1
  have hnotlist : isHCList h = false := by
    simp only [isHCList, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    push Not at hnot
    tauto
  have hzero : (h == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold boundOK at hok
  simp only [hzero, hnotlist, Bool.or_self, Bool.false_eq_true, ite_false] at hok
  have hup := card_divisors_le_divCountUp hpos hle
  by_cases h4 : h < 4
  · simp only [h4, ite_true, decide_eq_true_eq] at hok
    have hlt := hhc.2 2 (by omega) (by omega)
    have h2 := card_divisors_2
    omega
  · simp only [h4, ite_false] at hok
    by_cases h6 : h < 6
    · simp only [h6, ite_true, decide_eq_true_eq] at hok
      have hlt := hhc.2 4 (by omega) (by omega)
      have hm := card_divisors_4
      omega
    · simp only [h6, ite_false] at hok
      by_cases h12 : h < 12
      · simp only [h12, ite_true, decide_eq_true_eq] at hok
        have hlt := hhc.2 6 (by omega) (by omega)
        have hm := card_divisors_6
        omega
      · simp only [h12, ite_false] at hok
        by_cases h24 : h < 24
        · simp only [h24, ite_true, decide_eq_true_eq] at hok
          have hlt := hhc.2 12 (by omega) (by omega)
          have hm := card_divisors_12
          omega
        · simp only [h24, ite_false] at hok
          by_cases h36 : h < 36
          · simp only [h36, ite_true, decide_eq_true_eq] at hok
            have hlt := hhc.2 24 (by omega) (by omega)
            have hm := card_divisors_24
            omega
          · simp only [h36, ite_false] at hok
            by_cases h48 : h < 48
            · simp only [h48, ite_true, decide_eq_true_eq] at hok
              have hlt := hhc.2 36 (by omega) (by omega)
              have hm := card_divisors_36
              omega
            · simp only [h48, ite_false] at hok
              by_cases h60 : h < 60
              · simp only [h60, ite_true, decide_eq_true_eq] at hok
                have hlt := hhc.2 48 (by omega) (by omega)
                have hm := card_divisors_48
                omega
              · simp only [h60, ite_false] at hok
                by_cases h120 : h < 120
                · simp only [h120, ite_true, decide_eq_true_eq] at hok
                  have hlt := hhc.2 60 (by omega) (by omega)
                  have hm := card_divisors_60
                  omega
                · simp only [h120, ite_false] at hok
                  by_cases h180 : h < 180
                  · simp only [h180, ite_true, decide_eq_true_eq] at hok
                    have hlt := hhc.2 120 (by omega) (by omega)
                    have hm := card_divisors_120
                    omega
                  · simp only [h180, ite_false] at hok
                    by_cases h240 : h < 240
                    · simp only [h240, ite_true, decide_eq_true_eq] at hok
                      have hlt := hhc.2 180 (by omega) (by omega)
                      have hm := card_divisors_180
                      omega
                    · simp only [h240, ite_false, decide_eq_true_eq] at hok
                      have hlt := hhc.2 240 (by omega) (by omega)
                      have hm := card_divisors_240
                      omega

private lemma sInf_nondiv_ge_3 {h : ℕ} (h2 : 2 ∣ h) (hne : {q : ℕ | q.Prime ∧ ¬ q ∣ h}.Nonempty) :
    3 ≤ sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h} := by
  apply le_csInf hne
  intro q ⟨hq, hnd⟩
  by_contra hlt
  have hq2 : q = 2 := by have := hq.two_le; omega
  subst hq2
  exact hnd h2

private lemma sInf_nondiv_ge_5 {h : ℕ} (h2 : 2 ∣ h) (h3 : 3 ∣ h)
    (hne : {q : ℕ | q.Prime ∧ ¬ q ∣ h}.Nonempty) :
    5 ≤ sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h} := by
  apply le_csInf hne
  intro q ⟨hq, hnd⟩
  by_contra hlt
  have hq2 := hq.two_le
  interval_cases q
  · exact hnd h2
  · exact hnd h3
  · norm_num at hq

private lemma sInf_nondiv_ge_7 {h : ℕ} (h2 : 2 ∣ h) (h3 : 3 ∣ h) (h5 : 5 ∣ h)
    (hne : {q : ℕ | q.Prime ∧ ¬ q ∣ h}.Nonempty) :
    7 ≤ sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h} := by
  apply le_csInf hne
  intro q ⟨hq, hnd⟩
  by_contra hlt
  have hq2 := hq.two_le
  interval_cases q
  · exact hnd h2
  · exact hnd h3
  · norm_num at hq
  · exact hnd h5
  · norm_num at hq

private lemma dist_le_add {h d : ℕ} (hp : (h + d).Prime) : OMA.S_oeis_a117825.dist h ≤ d :=
  Nat.sInf_le (Or.inl hp)

private lemma dist_le_sub {h d : ℕ} (hd : d ≤ h) (hp : (h - d).Prime) : OMA.S_oeis_a117825.dist h ≤ d :=
  Nat.sInf_le (Or.inr ⟨hd, hp⟩)

end OMA_a117825_R1_H2_R1_H1

open OMA_a117825_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a117825_R1_H2_R1.H1 := by
  intro h hle hhc
  have hcases := hc_mem_list hle hhc
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- h = 1: dist ≤ 1, q ≥ 2
    have hd : OMA.S_oeis_a117825.dist 1 ≤ 1 := dist_le_add (by norm_num)
    have hq : 2 ≤ sInf {q : ℕ | q.Prime ∧ ¬ q ∣ 1} :=
      le_csInf ⟨2, by norm_num⟩ (fun q ⟨hq, _⟩ => hq.two_le)
    nlinarith
  · -- h = 2: dist ≤ 0, q ≥ 3
    have hd : OMA.S_oeis_a117825.dist 2 ≤ 0 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_3 (h := 2) (by norm_num) ⟨3, by norm_num⟩
    nlinarith
  · -- h = 4: dist ≤ 1, q ≥ 3
    have hd : OMA.S_oeis_a117825.dist 4 ≤ 1 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_3 (h := 4) (by norm_num) ⟨3, by norm_num⟩
    nlinarith
  · -- h = 6: dist ≤ 1, q ≥ 5
    have hd : OMA.S_oeis_a117825.dist 6 ≤ 1 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_5 (h := 6) (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    nlinarith
  · -- h = 12: dist ≤ 1, q ≥ 5
    have hd : OMA.S_oeis_a117825.dist 12 ≤ 1 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_5 (h := 12) (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    nlinarith
  · -- h = 24: dist ≤ 1, q ≥ 5
    have hd : OMA.S_oeis_a117825.dist 24 ≤ 1 := dist_le_sub (by norm_num) (by norm_num)
    have hq := sInf_nondiv_ge_5 (h := 24) (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    nlinarith
  · -- h = 36: dist ≤ 1, q ≥ 5
    have hd : OMA.S_oeis_a117825.dist 36 ≤ 1 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_5 (h := 36) (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    nlinarith
  · -- h = 48: dist ≤ 1, q ≥ 5
    have hd : OMA.S_oeis_a117825.dist 48 ≤ 1 := dist_le_sub (by norm_num) (by norm_num)
    have hq := sInf_nondiv_ge_5 (h := 48) (by norm_num) (by norm_num) ⟨5, by norm_num⟩
    nlinarith
  · -- h = 60: dist ≤ 1, q ≥ 7
    have hd : OMA.S_oeis_a117825.dist 60 ≤ 1 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_7 (h := 60) (by norm_num) (by norm_num) (by norm_num) ⟨7, by norm_num⟩
    nlinarith
  · -- h = 120: dist ≤ 7 (127 prime), q ≥ 7
    have hd : OMA.S_oeis_a117825.dist 120 ≤ 7 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_7 (h := 120) (by norm_num) (by norm_num) (by norm_num) ⟨7, by norm_num⟩
    nlinarith
  · -- h = 180: dist ≤ 1, q ≥ 7
    have hd : OMA.S_oeis_a117825.dist 180 ≤ 1 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_7 (h := 180) (by norm_num) (by norm_num) (by norm_num) ⟨7, by norm_num⟩
    nlinarith
  · -- h = 240: dist ≤ 1, q ≥ 7
    have hd : OMA.S_oeis_a117825.dist 240 ≤ 1 := dist_le_add (by norm_num)
    have hq := sInf_nondiv_ge_7 (h := 240) (by norm_num) (by norm_num) (by norm_num) ⟨7, by norm_num⟩
    nlinarith
