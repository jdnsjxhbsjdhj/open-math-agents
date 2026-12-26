import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Elementary dyadic-level proof of the short-run squarefree-gap bound. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

open Finset Filter
open scoped Topology BigOperators

private lemma sum_inv_sq_Ioc_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ d ∈ Ioc A B, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (A : ℝ) := by
  by_cases hAB : B ≤ A
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  · push Not at hAB
    have hstep : ∀ d ∈ Ioc A B,
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      have hdA : A < d := (mem_Ioc.mp hd).1
      have hd2 : 2 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := by positivity
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        have : 1 ≤ d - 1 := by omega
        exact_mod_cast (by omega : 0 < d - 1)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
      rw [hcast] at hd1_pos ⊢
      rw [div_sub_div _ _ (ne_of_gt hd1_pos) (ne_of_gt hd_pos)]
      rw [div_le_div_iff₀ (pow_pos hd_pos 2) (mul_pos hd1_pos hd_pos)]
      nlinarith
    have hle := sum_le_sum hstep
    have htele : ∀ n : ℕ, A ≤ n →
        ∑ d ∈ Ioc A n, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) = 1 / (A : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIoc : Ioc A (k + 1) = insert (k + 1) (Ioc A k) := by
          ext x
          simp only [mem_Ioc, mem_insert]
          omega
        rw [hIoc, sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have h1 := hle.trans_eq (htele B hAB.le)
    have hBpos : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith

private lemma sum_inv_sq_Icc_two_le (y : ℕ) :
    ∑ d ∈ Icc 2 y, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 25 / 36 := by
  by_cases hy2 : y < 2
  · rw [Icc_eq_empty (by omega), sum_empty]; norm_num
  · by_cases hy3 : y = 2
    · subst hy3; norm_num
    · by_cases hy4 : y = 3
      · subst hy4
        have : Icc 2 3 = {2, 3} := by decide
        rw [this]; norm_num
      · have hyge : 4 ≤ y := by omega
        have hsplit : Icc 2 y = insert 2 (insert 3 (Ioc 3 y)) := by
          ext d; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
        rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
        have htail := sum_inv_sq_Ioc_le 3 y (by omega)
        norm_num at htail ⊢
        linarith

private lemma card_filter_dvd_Icc_le (v m q : ℕ) (_hq : 0 < q) :
    ((Icc 1 m).filter (fun j => q ∣ v + j)).card ≤ m / q + 1 := by
  set T := (Icc 1 m).filter (fun j => q ∣ v + j)
  rcases T.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty]; exact Nat.zero_le _
  · set j0 := T.min' hne
    have hj0_mem : j0 ∈ T := min'_mem T hne
    have hj0_le : ∀ j ∈ T, j0 ≤ j := fun j hj => min'_le T j hj
    have hj0_dvd : q ∣ v + j0 := (mem_filter.mp hj0_mem).2
    have hj0_ge1 : 1 ≤ j0 := (mem_Icc.mp (mem_filter.mp hj0_mem).1).1
    have hcard : T.card ≤ (range (m / q + 1)).card := by
      apply card_le_card_of_injOn (fun j => (j - j0) / q)
      · intro j hj
        have hj_m : j ≤ m := (mem_Icc.mp (mem_filter.mp hj).1).2
        have hj_sub : j - j0 ≤ m := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj_sub))
      · intro j1 hj1 j2 hj2 heq
        have h1 : j0 ≤ j1 := hj0_le j1 hj1
        have h2 : j0 ≤ j2 := hj0_le j2 hj2
        have hd1 : q ∣ j1 - j0 := by
          have := Nat.dvd_sub (mem_filter.mp hj1).2 hj0_dvd
          rwa [show v + j1 - (v + j0) = j1 - j0 by omega] at this
        have hd2 : q ∣ j2 - j0 := by
          have := Nat.dvd_sub (mem_filter.mp hj2).2 hj0_dvd
          rwa [show v + j2 - (v + j0) = j2 - j0 by omega] at this
        have hs1 : q * ((j1 - j0) / q) = j1 - j0 := Nat.mul_div_cancel' hd1
        have hs2 : q * ((j2 - j0) / q) = j2 - j0 := Nat.mul_div_cancel' hd2
        dsimp only at heq
        rw [heq] at hs1
        omega
    simpa only [card_range] using hcard

private lemma card_filter_dvd_range_le (N j q : ℕ) (hj : 1 ≤ j) (_hq : 0 < q) :
    ((range N).filter (fun v => q ∣ v + j)).card ≤ (N + j) / q := by
  set T := (range N).filter (fun v => q ∣ v + j)
  have hpos_of_dvd : ∀ v, q ∣ v + j → 1 ≤ (v + j) / q := by
    intro v hdv
    by_contra h0
    have heq0 : (v + j) / q = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
    have := Nat.mul_div_cancel' hdv
    rw [heq0, mul_zero] at this
    omega
  have hcard : T.card ≤ (range ((N + j) / q)).card := by
    apply card_le_card_of_injOn (fun v => (v + j) / q - 1)
    · intro v hv
      have hvN : v < N := mem_range.mp (mem_filter.mp hv).1
      have hdv : q ∣ v + j := (mem_filter.mp hv).2
      have hpos : 1 ≤ (v + j) / q := hpos_of_dvd v hdv
      have hle : (v + j) / q ≤ (N + j) / q := Nat.div_le_div_right (by omega)
      show (v + j) / q - 1 ∈ range ((N + j) / q)
      exact mem_range.mpr (Nat.sub_lt_left_of_lt_add hpos (by omega))
    · intro v1 hv1 v2 hv2 heq
      dsimp only at heq
      have hd1 : q ∣ v1 + j := (mem_filter.mp hv1).2
      have hd2 : q ∣ v2 + j := (mem_filter.mp hv2).2
      have hp1 : 1 ≤ (v1 + j) / q := hpos_of_dvd v1 hd1
      have hp2 : 1 ≤ (v2 + j) / q := hpos_of_dvd v2 hd2
      have hqeq : (v1 + j) / q = (v2 + j) / q := by
        have h1 : (v1 + j) / q - 1 + 1 = (v1 + j) / q := Nat.sub_add_cancel hp1
        have h2 : (v2 + j) / q - 1 + 1 = (v2 + j) / q := Nat.sub_add_cancel hp2
        omega
      have hs1 : q * ((v1 + j) / q) = v1 + j := Nat.mul_div_cancel' hd1
      have hs2 : q * ((v2 + j) / q) = v2 + j := Nat.mul_div_cancel' hd2
      rw [hqeq] at hs1
      omega
  simpa only [card_range] using hcard

private lemma exists_prime_sq_dvd_of_not_squarefree {z : ℕ} (hns : ¬ Squarefree z) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ z := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  rcases hns with ⟨p, hp, hdvd⟩
  refine ⟨p, hp, ?_⟩
  simpa [sq] using hdvd

private lemma exists_many_large_primes {v m : ℕ} (hy_sq : m < (m / 10) * (m / 10))
    (hcov : ∀ j ∈ Icc 1 m, ¬ Squarefree (v + j)) :
    ∃ Pv : Finset ℕ, m / 5 ≤ Pv.card ∧
      ∀ p ∈ Pv, p.Prime ∧ m / 10 < p ∧ ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j := by
  classical
  set y := m / 10
  set Small := (Icc 1 m).filter (fun j => ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j)
  set Big := (Icc 1 m).filter (fun j => ¬ ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j)
  have hsub_small : Small ⊆ (Icc 2 y).biUnion (fun d => (Icc 1 m).filter (fun j => d ^ 2 ∣ v + j)) := by
    intro j hj
    rcases mem_filter.mp hj with ⟨hjIcc, d, hdIcc, hdvd⟩
    exact mem_biUnion.mpr ⟨d, hdIcc, mem_filter.mpr ⟨hjIcc, hdvd⟩⟩
  have hsmall_card : (Small.card : ℝ) ≤ (25 / 36 : ℝ) * m + y := by
    have h1 : Small.card ≤ ∑ d ∈ Icc 2 y, ((Icc 1 m).filter (fun j => d ^ 2 ∣ v + j)).card :=
      (card_le_card hsub_small).trans card_biUnion_le
    have h2 : ∑ d ∈ Icc 2 y, ((Icc 1 m).filter (fun j => d ^ 2 ∣ v + j)).card ≤
        ∑ d ∈ Icc 2 y, (m / d ^ 2 + 1) := by
      apply sum_le_sum
      intro d hd
      have hd2 : 2 ≤ d := (mem_Icc.mp hd).1
      exact card_filter_dvd_Icc_le v m (d ^ 2) (by positivity)
    have h3 : (Small.card : ℝ) ≤ ∑ d ∈ Icc 2 y, ((m : ℝ) / (d : ℝ) ^ 2 + 1) := by
      calc (Small.card : ℝ)
          ≤ ((∑ d ∈ Icc 2 y, (m / d ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
        _ = ∑ d ∈ Icc 2 y, (((m / d ^ 2 : ℕ) : ℝ) + 1) := by push_cast; rfl
        _ ≤ ∑ d ∈ Icc 2 y, ((m : ℝ) / (d : ℝ) ^ 2 + 1) := by
            apply sum_le_sum
            intro d _
            have := Nat.cast_div_le (m := m) (n := d ^ 2) (α := ℝ)
            push_cast at this
            linarith
    have h4 : ∑ d ∈ Icc 2 y, ((m : ℝ) / (d : ℝ) ^ 2 + 1) =
        (m : ℝ) * (∑ d ∈ Icc 2 y, (1 : ℝ) / (d : ℝ) ^ 2) + ((Icc 2 y).card : ℝ) := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      · apply sum_congr rfl; intro d _; ring
      · simp
    have hcard_Icc : ((Icc 2 y).card : ℝ) ≤ (y : ℝ) := by
      have : (Icc 2 y).card ≤ y := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hsum := sum_inv_sq_Icc_two_le y
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hsum_sb : Small.card + Big.card = m := by
    have := card_filter_add_card_filter_not (s := Icc 1 m)
      (p := fun j => ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j)
    simpa [Small, Big, Nat.card_Icc] using this
  have hbig_card : m / 5 ≤ Big.card := by
    have hy_le : (y : ℝ) ≤ (m : ℝ) / 10 := by
      have : 10 * y ≤ m := Nat.mul_div_le m 10
      have : (10 : ℝ) * y ≤ m := by exact_mod_cast this
      linarith
    have hbig_real : (m : ℝ) / 5 ≤ (Big.card : ℝ) := by
      have hcast : (Small.card : ℝ) + (Big.card : ℝ) = (m : ℝ) := by exact_mod_cast hsum_sb
      linarith
    have hdiv_le : ((m / 5 : ℕ) : ℝ) ≤ (m : ℝ) / 5 := by
      have : 5 * (m / 5) ≤ m := Nat.mul_div_le m 5
      have : (5 : ℝ) * (m / 5 : ℕ) ≤ m := by exact_mod_cast this
      linarith
    exact_mod_cast hdiv_le.trans hbig_real
  have hex : ∀ j ∈ Big, ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ∣ v + j := by
    intro j hj
    have hjIcc : j ∈ Icc 1 m := (mem_filter.mp hj).1
    have hj_not : ¬ ∃ d ∈ Icc 2 y, d ^ 2 ∣ v + j := (mem_filter.mp hj).2
    obtain ⟨p, hp, hdvd⟩ := exists_prime_sq_dvd_of_not_squarefree (hcov j hjIcc)
    have hpy : y < p := by
      by_contra hle
      push Not at hle
      exact hj_not ⟨p, mem_Icc.mpr ⟨hp.two_le, hle⟩, hdvd⟩
    exact ⟨p, hp, hpy, hdvd⟩
  let pick : ℕ → ℕ := fun j => if h : j ∈ Big then Classical.choose (hex j h) else 0
  have hpick_spec : ∀ j (h : j ∈ Big),
      (pick j).Prime ∧ y < pick j ∧ (pick j) ^ 2 ∣ v + j := by
    intro j h
    simpa only [pick, dif_pos h] using Classical.choose_spec (hex j h)
  have hinj : Set.InjOn pick (Big : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    set p := pick j1
    have hp_gt : y < p := (hpick_spec j1 hj1).2.1
    have hd1 : p ^ 2 ∣ v + j1 := (hpick_spec j1 hj1).2.2
    have hd2 : p ^ 2 ∣ v + j2 := by
      have := (hpick_spec j2 hj2).2.2
      rwa [← heq] at this
    have hp2_gt : m < p ^ 2 := by
      have hy_le_p : y + 1 ≤ p := hp_gt
      calc m < y * y := hy_sq
        _ ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
        _ = p ^ 2 := by ring
    have hj1m : 1 ≤ j1 ∧ j1 ≤ m := mem_Icc.mp (mem_filter.mp hj1).1
    have hj2m : 1 ≤ j2 ∧ j2 ≤ m := mem_Icc.mp (mem_filter.mp hj2).1
    rcases le_total j1 j2 with hle | hle
    · have hsub : p ^ 2 ∣ j2 - j1 := by
        have := Nat.dvd_sub hd2 hd1
        rwa [show v + j2 - (v + j1) = j2 - j1 by omega] at this
      have hlt : j2 - j1 < p ^ 2 := by omega
      have h0 : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
      omega
    · have hsub : p ^ 2 ∣ j1 - j2 := by
        have := Nat.dvd_sub hd1 hd2
        rwa [show v + j1 - (v + j2) = j1 - j2 by omega] at this
      have hlt : j1 - j2 < p ^ 2 := by omega
      have h0 : j1 - j2 = 0 := Nat.eq_zero_of_dvd_of_lt hsub hlt
      omega
  refine ⟨Big.image pick, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact hbig_card
  · intro p hp
    rcases mem_image.mp hp with ⟨j, hj, rfl⟩
    have hs := hpick_spec j hj
    exact ⟨hs.1, hs.2.1, j, (mem_filter.mp hj).1, hs.2.2⟩

private lemma prod_dvd_of_nat_coprime {U : Finset ℕ} {g : ℕ → ℕ} {a : ℕ}
    (hcop : (U : Set ℕ).Pairwise (fun p q => Nat.Coprime (g p) (g q)))
    (hdvd : ∀ p ∈ U, g p ∣ a) : (∏ p ∈ U, g p) ∣ a := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [prod_insert hp]
    have hcop_ps : Nat.Coprime (g p) (∏ q ∈ s, g q) :=
      Nat.Coprime.prod_right (fun q hq => hcop (mem_insert_self p s) (mem_insert_of_mem hq)
        (fun h => hp (h ▸ hq)))
    have hcop_s : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (g x) (g y)) :=
      hcop.mono (fun x hx => mem_insert_of_mem hx)
    exact hcop_ps.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
      (ih hcop_s (fun q hq => hdvd q (mem_insert_of_mem hq)))

private lemma card_filter_all_dvd_range_le (N : ℕ) (U : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime) (f : ℕ → ℕ) :
    ((range N).filter (fun v => ∀ p ∈ U, p ^ 2 ∣ v + f p)).card ≤
      N / (∏ p ∈ U, p ^ 2) + 1 := by
  set Q := ∏ p ∈ U, p ^ 2
  have hQpos : 0 < Q := prod_pos (fun p hp => pow_pos (hU p hp).pos 2)
  set T := (range N).filter (fun v => ∀ p ∈ U, p ^ 2 ∣ v + f p)
  rcases T.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty]; exact Nat.zero_le _
  · set v0 := T.min' hne
    have hv0_mem : v0 ∈ T := min'_mem T hne
    have hv0_le : ∀ v ∈ T, v0 ≤ v := fun v hv => min'_le T v hv
    have hv0_dvd : ∀ p ∈ U, p ^ 2 ∣ v0 + f p := (mem_filter.mp hv0_mem).2
    have hcard : T.card ≤ (range (N / Q + 1)).card := by
      apply card_le_card_of_injOn (fun v => (v - v0) / Q)
      · intro v hv
        have hvN : v < N := mem_range.mp (mem_filter.mp hv).1
        have hsub : v - v0 ≤ N := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        have h1 : v0 ≤ v1 := hv0_le v1 hv1
        have h2 : v0 ≤ v2 := hv0_le v2 hv2
        have hcop : (U : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
          intro p hp q hq hpq
          exact ((Nat.coprime_primes (hU p hp) (hU q hq)).2 hpq).pow 2 2
        have hQ1 : Q ∣ v1 - v0 := by
          apply prod_dvd_of_nat_coprime hcop
          intro p hp
          have := Nat.dvd_sub ((mem_filter.mp hv1).2 p hp) (hv0_dvd p hp)
          rwa [show v1 + f p - (v0 + f p) = v1 - v0 by omega] at this
        have hQ2 : Q ∣ v2 - v0 := by
          apply prod_dvd_of_nat_coprime hcop
          intro p hp
          have := Nat.dvd_sub ((mem_filter.mp hv2).2 p hp) (hv0_dvd p hp)
          rwa [show v2 + f p - (v0 + f p) = v2 - v0 by omega] at this
        have hs1 : Q * ((v1 - v0) / Q) = v1 - v0 := Nat.mul_div_cancel' hQ1
        have hs2 : Q * ((v2 - v0) / Q) = v2 - v0 := Nat.mul_div_cancel' hQ2
        rw [heq] at hs1
        omega
    simpa only [card_range] using hcard

private lemma factorial_mul_sum_powersetCard_prod_le (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) :
    ∀ t : ℕ, (t.factorial : ℝ) * ∑ U ∈ S.powersetCard t, ∏ p ∈ U, w p ≤
      (∑ p ∈ S, w p) ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ((t + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p ≤
        (∑ q ∈ S, w q) * ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p := by
      have h1 : ((t + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p =
          ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ U, w q * ∏ p ∈ U.erase q, w p := by
        rw [mul_sum]
        apply sum_congr rfl
        intro U hU
        have hcard : U.card = t + 1 := (mem_powersetCard.mp hU).2
        have hsum_const : ∑ _q ∈ U, ∏ p ∈ U, w p = ((t + 1 : ℕ) : ℝ) * ∏ p ∈ U, w p := by
          rw [sum_const, hcard, nsmul_eq_mul]
        rw [← hsum_const]
        apply sum_congr rfl
        intro q hq
        exact (mul_prod_erase U w hq).symm
      rw [h1]
      have h2 : ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ U, w q * ∏ p ∈ U.erase q, w p =
          ∑ q ∈ S, w q * ∑ U ∈ (S.powersetCard (t + 1)).filter (fun U => q ∈ U),
            ∏ p ∈ U.erase q, w p := by
        have hswap :
            ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ S,
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) =
            ∑ q ∈ S, ∑ U ∈ S.powersetCard (t + 1),
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) := sum_comm
        have hlhs : ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ U, w q * ∏ p ∈ U.erase q, w p =
            ∑ U ∈ S.powersetCard (t + 1), ∑ q ∈ S,
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) := by
          apply sum_congr rfl
          intro U hU
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hU).1]
        have hrhs : ∑ q ∈ S, ∑ U ∈ S.powersetCard (t + 1),
              (if q ∈ U then w q * ∏ p ∈ U.erase q, w p else 0) =
            ∑ q ∈ S, w q * ∑ U ∈ (S.powersetCard (t + 1)).filter (fun U => q ∈ U),
              ∏ p ∈ U.erase q, w p := by
          apply sum_congr rfl
          intro q _
          rw [← sum_filter, mul_sum]
        rw [hlhs, hswap, hrhs]
      rw [h2, sum_mul]
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hw q hq)
      set F := (S.powersetCard (t + 1)).filter (fun U => q ∈ U)
      have hinj : Set.InjOn (fun U : Finset ℕ => U.erase q) (F : Set (Finset ℕ)) := by
        intro U1 hU1 U2 hU2 heq
        dsimp only at heq
        have hq1 : q ∈ U1 := (mem_filter.mp hU1).2
        have hq2 : q ∈ U2 := (mem_filter.mp hU2).2
        calc U1 = insert q (U1.erase q) := (insert_erase hq1).symm
          _ = insert q (U2.erase q) := by rw [heq]
          _ = U2 := insert_erase hq2
      have hsub : F.image (fun U => U.erase q) ⊆ S.powersetCard t := by
        intro V hV
        rcases mem_image.mp hV with ⟨U, hU, rfl⟩
        rcases mem_filter.mp hU with ⟨hUp, hqU⟩
        rcases mem_powersetCard.mp hUp with ⟨hUS, hUc⟩
        exact mem_powersetCard.mpr ⟨(erase_subset q U).trans hUS, by rw [card_erase_of_mem hqU, hUc]; omega⟩
      calc ∑ U ∈ F, ∏ p ∈ U.erase q, w p
          = ∑ V ∈ F.image (fun U => U.erase q), ∏ p ∈ V, w p :=
            (sum_image (f := fun V => ∏ p ∈ V, w p) hinj).symm
        _ ≤ ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intro V hV _
            exact prod_nonneg (fun p hp => hw p ((mem_powersetCard.mp hV).1 hp))
    have hfac : ((t + 1).factorial : ℝ) = (t.factorial : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum_nonneg : 0 ≤ ∑ q ∈ S, w q := sum_nonneg hw
    calc ((t + 1).factorial : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p
        = (t.factorial : ℝ) * (((t + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (t + 1), ∏ p ∈ U, w p) := by
            rw [hfac]; ring
      _ ≤ (t.factorial : ℝ) * ((∑ q ∈ S, w q) * ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ q ∈ S, w q) * ((t.factorial : ℝ) * ∑ V ∈ S.powersetCard t, ∏ p ∈ V, w p) := by ring
      _ ≤ (∑ q ∈ S, w q) * (∑ q ∈ S, w q) ^ t :=
            mul_le_mul_of_nonneg_left ih hsum_nonneg
      _ = (∑ q ∈ S, w q) ^ (t + 1) := by ring

private lemma pow_le_factorial_mul_three_pow (t : ℕ) :
    (t : ℝ) ^ t ≤ (t.factorial : ℝ) * (3 : ℝ) ^ t := by
  have h1 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤
      ∑ k ∈ range (t + 1), (t : ℝ) ^ k / (k.factorial : ℝ) :=
    single_le_sum (f := fun k => (t : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) (mem_range.mpr (Nat.lt_succ_self t))
  have h2 : ∑ k ∈ range (t + 1), (t : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (t : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg t) (t + 1)
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp (t : ℝ) ≤ (3 : ℝ) ^ t := by
    calc Real.exp (t : ℝ) = Real.exp ((t : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ t := Real.exp_nat_mul 1 t
      _ ≤ (3 : ℝ) ^ t := pow_le_pow_left₀ (Real.exp_pos 1).le he3 t
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  exact (div_le_iff₀ hfac_pos).mp (h1.trans (h2.trans h3)) |> fun h => by linarith

private lemma self_le_exp_div_exp_one (a : ℝ) :
    a ≤ Real.exp (a / Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : a / Real.exp 1 ≤ Real.exp (a / Real.exp 1 - 1) := by
    linarith [Real.add_one_le_exp (a / Real.exp 1 - 1)]
  rw [Real.exp_sub] at h1
  exact (div_le_div_iff_of_pos_right he).mp h1

private lemma sq_lt_two_pow : ∀ k : ℕ, 5 ≤ k → k * k < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k * k := by nlinarith
    have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma sum_half_pow_Icc_le_one (L : ℕ) :
    ∑ l ∈ Icc 1 L, (1 / 2 : ℝ) ^ l ≤ 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hval : ∑ l ∈ Icc 1 (L + 1), (1 / 2 : ℝ) ^ l = 1 - (1 / 2 : ℝ) ^ (L + 1) := by
      clear ih
      induction L with
      | zero =>
        have : Icc 1 1 = {1} := by decide
        rw [this]; norm_num
      | succ k ihk =>
        have hIcc' : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc', sum_insert (by simp), ihk]
        ring
    rw [hval]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L + 1) := by positivity
    linarith

private lemma mem_Ioc_antitone_partition (f : ℕ → ℕ) (L p : ℕ)
    (hanti : ∀ l, 1 ≤ l → l ≤ L → f l ≤ f (l - 1))
    (hlo : f L < p) (hhi : p ≤ f 0) :
    ∃ l ∈ Icc 1 L, p ∈ Ioc (f l) (f (l - 1)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hp : p ≤ f L
    · exact ⟨L + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, mem_Ioc.mpr ⟨hlo, by simpa using hp⟩⟩
    · push Not at hp
      obtain ⟨l, hl, hmem⟩ := ih (fun i hi1 hiL => hanti i hi1 (by omega)) hp
      have hl2 := (mem_Icc.mp hl).2
      exact ⟨l, mem_Icc.mpr ⟨(mem_Icc.mp hl).1, by omega⟩, hmem⟩

private lemma two_pow_sum_lt (L : ℕ) :
    ∑ l ∈ Icc 1 L, (2 ^ l - 1) < 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Icc 1 (L + 1) = insert (L + 1) (Icc 1 L) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hpow : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by ring
    have hpos : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
    omega

private lemma card_level_bound (N m t : ℕ) (S : Finset ℕ) (Plow Phigh : ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ Plow < (p : ℝ) ∧ (p : ℝ) ≤ Phigh)
    (hPlow : 2 ≤ Plow) (hPhigh : 0 ≤ Phigh) :
    (((range N).filter (fun v =>
      ∃ U ∈ S.powersetCard t, ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) ≤
      (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / Plow) ^ t +
      (t.factorial : ℝ)⁻¹ * ((m : ℝ) * Phigh) ^ t := by
  set Lev := (range N).filter (fun v =>
    ∃ U ∈ S.powersetCard t, ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)
  have hsub : Lev ⊆ (S.powersetCard t).biUnion (fun U =>
      (range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)) := by
    intro v hv
    rcases mem_filter.mp hv with ⟨hvN, U, hU, hall⟩
    exact mem_biUnion.mpr ⟨U, hU, mem_filter.mpr ⟨hvN, hall⟩⟩
  have hU_bound : ∀ U ∈ S.powersetCard t,
      (((range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) ≤
        (m : ℝ) ^ t * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := by
    intro U hU
    rcases mem_powersetCard.mp hU with ⟨hUS, hUcard⟩
    let Fset := Fintype.piFinset (fun _ : U => Icc 1 m)
    have hsubU : (range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j) ⊆
        Fset.biUnion (fun f => (range N).filter (fun v =>
          ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))) := by
      intro v hv
      rcases mem_filter.mp hv with ⟨hvN, hall⟩
      let f : U → ℕ := fun p => Classical.choose (hall p.1 p.2)
      have hf_mem : f ∈ Fset := by
        rw [Fintype.mem_piFinset]
        intro p
        exact (Classical.choose_spec (hall p.1 p.2)).1
      refine mem_biUnion.mpr ⟨f, hf_mem, mem_filter.mpr ⟨hvN, ?_⟩⟩
      intro p hp
      simpa only [dif_pos hp, f] using (Classical.choose_spec (hall p hp)).2
    have hUprime : ∀ p ∈ U, p.Prime := fun p hp => (hS p (hUS hp)).1
    have hcard_f : ∀ f ∈ Fset,
        (((range N).filter (fun v =>
          ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℝ) ≤
        (N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1 := by
      intro f _
      have hnat := card_filter_all_dvd_range_le N U hUprime
        (fun p => if hp : p ∈ U then f ⟨p, hp⟩ else 0)
      have hreal : (((range N).filter (fun v =>
          ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℝ) ≤
          ((N / (∏ p ∈ U, p ^ 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have hdiv : ((N / (∏ p ∈ U, p ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / ((∏ p ∈ U, p ^ 2 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hprod : (N : ℝ) / ((∏ p ∈ U, p ^ 2 : ℕ) : ℝ) =
          (N : ℝ) * ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2 := by
        push_cast
        rw [div_eq_mul_inv, prod_div_distrib, prod_const_one, one_div]
      linarith
    have hFcard : (Fset.card : ℝ) = (m : ℝ) ^ t := by
      have h1 : Fset.card = ∏ _p : U, (Icc 1 m).card := Fintype.card_piFinset _
      rw [h1, prod_const, card_univ, Fintype.card_coe, hUcard, Nat.card_Icc]
      have : m + 1 - 1 = m := by omega
      rw [this]
      push_cast; rfl
    calc (((range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ)
        ≤ ((∑ f ∈ Fset, ((range N).filter (fun v =>
            ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card hsubU).trans card_biUnion_le
      _ = ∑ f ∈ Fset, (((range N).filter (fun v =>
            ∀ p ∈ U, p ^ 2 ∣ v + (if hp : p ∈ U then f ⟨p, hp⟩ else 0))).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _f ∈ Fset, ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := sum_le_sum hcard_f
      _ = (Fset.card : ℝ) * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := by
          rw [sum_const, nsmul_eq_mul]
      _ = (m : ℝ) ^ t * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) := by rw [hFcard]
  have hlev_le : (Lev.card : ℝ) ≤
      (N : ℝ) * (m : ℝ) ^ t * (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) +
      (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ) := by
    have h1 : (Lev.card : ℝ) ≤ ∑ U ∈ S.powersetCard t,
        (((range N).filter (fun v => ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) := by
      have := (card_le_card hsub).trans card_biUnion_le
      exact_mod_cast this
    have h2 := h1.trans (sum_le_sum hU_bound)
    have h3 : ∑ U ∈ S.powersetCard t, (m : ℝ) ^ t * ((N : ℝ) * (∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) + 1) =
        (N : ℝ) * (m : ℝ) ^ t * (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) +
        (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    linarith
  have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hA1 : 1 ≤ ⌊Plow⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hS_sub : S ⊆ Ioc ⌊Plow⌋₊ ⌊Phigh⌋₊ := by
    intro p hp
    have hsp := hS p hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hsp.2.1,
      (Nat.le_floor_iff hPhigh).mpr hsp.2.2⟩
  have hsum_w : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / Plow := by
    have h1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ d ∈ Ioc ⌊Plow⌋₊ ⌊Phigh⌋₊, (1 : ℝ) / (d : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
    have h2 := h1.trans (sum_inv_sq_Ioc_le ⌊Plow⌋₊ ⌊Phigh⌋₊ hA1)
    have hfl : Plow / 2 ≤ (⌊Plow⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one Plow
      linarith
    have h3 : (1 : ℝ) / (⌊Plow⌋₊ : ℝ) ≤ 2 / Plow := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    exact h2.trans h3
  have hmain_sum : ∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      (t.factorial : ℝ)⁻¹ * (2 / Plow) ^ t := by
    have hf := factorial_mul_sum_powersetCard_prod_le S (fun p => (1 : ℝ) / (p : ℝ) ^ 2)
      (fun _ _ => by positivity) t
    have hpow : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ t ≤ (2 / Plow) ^ t :=
      pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hsum_w t
    have hcomb := hf.trans hpow
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hfac_pos).mpr (by linarith)
  have herr_card : ((S.powersetCard t).card : ℝ) ≤ (t.factorial : ℝ)⁻¹ * Phigh ^ t := by
    have hScard : (S.card : ℝ) ≤ Phigh := by
      have hsub2 : S ⊆ Icc 1 ⌊Phigh⌋₊ := by
        intro p hp
        have hmem := mem_Ioc.mp (hS_sub hp)
        exact mem_Icc.mpr ⟨by omega, hmem.2⟩
      have hle : S.card ≤ ⌊Phigh⌋₊ := by
        have := card_le_card hsub2
        rw [Nat.card_Icc] at this
        omega
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hPhigh)
    have hch : (t.factorial : ℝ) * ((S.powersetCard t).card : ℝ) ≤ (S.card : ℝ) ^ t := by
      rw [card_powersetCard]
      have hnat : t.factorial * S.card.choose t ≤ S.card ^ t := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow S.card t
      have hcast : ((t.factorial * S.card.choose t : ℕ) : ℝ) ≤ ((S.card ^ t : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    have hpow : (S.card : ℝ) ^ t ≤ Phigh ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) hScard t
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hfac_pos).mpr (by linarith)
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ t := by positivity
  have hterm1 : (N : ℝ) * (m : ℝ) ^ t *
      (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / Plow) ^ t := by
    have h1 := mul_le_mul_of_nonneg_left hmain_sum (show (0 : ℝ) ≤ (N : ℝ) * (m : ℝ) ^ t by positivity)
    calc (N : ℝ) * (m : ℝ) ^ t * (∑ U ∈ S.powersetCard t, ∏ p ∈ U, (1 : ℝ) / (p : ℝ) ^ 2)
        ≤ (N : ℝ) * (m : ℝ) ^ t * ((t.factorial : ℝ)⁻¹ * (2 / Plow) ^ t) := h1
      _ = (N : ℝ) * (t.factorial : ℝ)⁻¹ * ((m : ℝ) * (2 / Plow)) ^ t := by rw [mul_pow]; ring
      _ = (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / Plow) ^ t := by
          congr 2; ring
  have hterm2 : (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ) ≤
      (t.factorial : ℝ)⁻¹ * ((m : ℝ) * Phigh) ^ t := by
    have h1 := mul_le_mul_of_nonneg_left herr_card hm_nonneg
    calc (m : ℝ) ^ t * ((S.powersetCard t).card : ℝ)
        ≤ (m : ℝ) ^ t * ((t.factorial : ℝ)⁻¹ * Phigh ^ t) := h1
      _ = (t.factorial : ℝ)⁻¹ * ((m : ℝ) * Phigh) ^ t := by rw [mul_pow]; ring
  linarith

private lemma exists_big_K0 :
    ∃ K0 : ℕ, 10000 ≤ K0 ∧ ∀ M m y r L : ℕ,
      K0 ≤ M → m = M / 30 → y = m / 10 → r = m / 5 → L = Nat.log 2 (r / 2) →
      (12 * (m : ℝ) / ((2 : ℝ) ^ L)) * (2 : ℝ) ^ ((M : ℝ) / ((2 : ℝ) ^ L)) ≤ (y : ℝ) := by
  refine ⟨2 ^ 800, ?_, ?_⟩
  · exact le_trans (by decide : 10000 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by decide) (by decide))
  · intro M m y r L hM_big hm hy hr hL
    have hM_10000 : 10000 ≤ M :=
      le_trans (by decide : 10000 ≤ 2 ^ 14)
        (le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hM_big)
    have hM_le_32m : M ≤ 32 * m := by omega
    have hm_le_6r : m ≤ 6 * r := by omega
    have hm_le_11y : m ≤ 11 * y := by omega
    have hr_le_4powL : r ≤ 4 * 2 ^ L := by
      have h1 : r / 2 < 2 ^ (L + 1) := by
        rw [hL]
        exact Nat.lt_pow_succ_log_self (by decide) (r / 2)
      have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      omega
    have hm_le_24powL : m ≤ 24 * 2 ^ L := by omega
    have hM_le_768powL : M ≤ 768 * 2 ^ L := by omega
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
    have h1 : 12 * (m : ℝ) / (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (9 : ℕ) := by
      rw [div_le_iff₀ h2L_pos]
      have hm24 : (m : ℝ) ≤ 24 * (2 : ℝ) ^ L := by exact_mod_cast hm_le_24powL
      have hpowpos : (0 : ℝ) ≤ (2 : ℝ) ^ L := h2L_pos.le
      nlinarith
    have h2 : (2 : ℝ) ^ ((M : ℝ) / (2 : ℝ) ^ L) ≤ (2 : ℝ) ^ (768 : ℕ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 768]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [div_le_iff₀ h2L_pos]
      exact_mod_cast hM_le_768powL
    have hPL_le : (12 * (m : ℝ) / ((2 : ℝ) ^ L)) * (2 : ℝ) ^ ((M : ℝ) / ((2 : ℝ) ^ L)) ≤
        (2 : ℝ) ^ (777 : ℕ) := by
      calc (12 * (m : ℝ) / ((2 : ℝ) ^ L)) * (2 : ℝ) ^ ((M : ℝ) / ((2 : ℝ) ^ L))
          ≤ (2 : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (768 : ℕ) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) 9)
        _ = (2 : ℝ) ^ (777 : ℕ) := by rw [← pow_add]
    have hy_ge_777 : 2 ^ 777 ≤ y := by
      have hM_le_512y : M ≤ 512 * y := by omega
      have h2_9 : 512 = 2 ^ 9 := by decide
      have hmul : 2 ^ 9 * 2 ^ 777 ≤ 2 ^ 9 * y := by
        calc 2 ^ 9 * 2 ^ 777 = 2 ^ 786 := by rw [← pow_add]
          _ ≤ 2 ^ 800 := Nat.pow_le_pow_right (by decide) (by decide)
          _ ≤ M := hM_big
          _ ≤ 2 ^ 9 * y := by rw [← h2_9]; exact hM_le_512y
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
    exact hPL_le.trans (by exact_mod_cast hy_ge_777)

private noncomputable def cutoffP (M m l : ℕ) : ℝ :=
  (12 * (m : ℝ) / ((2 : ℝ) ^ l)) * (2 : ℝ) ^ ((M : ℝ) / ((2 : ℝ) ^ l))

private lemma level0_card_bound (N M m : ℕ) (x : ℝ) (hm_pos : 0 < m)
    (hP0_ge12 : 12 ≤ cutoffP M m 0) (hNm_le : (N : ℝ) + (m : ℝ) ≤ 4 * x) :
    (2 : ℝ) ^ M * (((range N).filter (fun v =>
      ∃ j ∈ Icc 1 m, ∃ p ∈ Ioc ⌊cutoffP M m 0⌋₊ (N + m), p.Prime ∧ p ^ 2 ∣ v + j)).card : ℝ) ≤
      x := by
  set P0 := cutoffP M m 0
  set Level0 := (range N).filter (fun v =>
    ∃ j ∈ Icc 1 m, ∃ p ∈ Ioc ⌊P0⌋₊ (N + m), p.Prime ∧ p ^ 2 ∣ v + j)
  have hsub0 : Level0 ⊆ (Icc 1 m).biUnion (fun j =>
      (Ioc ⌊P0⌋₊ (N + m)).biUnion (fun p => (range N).filter (fun v => p ^ 2 ∣ v + j))) := by
    intro v hv
    rcases mem_filter.mp hv with ⟨hvN, j, hj, p, hp, _, hdvd⟩
    exact mem_biUnion.mpr ⟨j, hj, mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hvN, hdvd⟩⟩⟩
  have hP0_eq : P0 = 12 * (m : ℝ) * (2 : ℝ) ^ M := by
    dsimp [P0, cutoffP]
    rw [pow_zero, div_one, div_one, Real.rpow_natCast]
  have hA0 : 1 ≤ ⌊P0⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hcard0 : (Level0.card : ℝ) ≤ (m : ℝ) * ((N + m : ℕ) : ℝ) * (2 / P0) := by
    have h1 : Level0.card ≤ ∑ j ∈ Icc 1 m,
        ∑ p ∈ Ioc ⌊P0⌋₊ (N + m), ((range N).filter (fun v => p ^ 2 ∣ v + j)).card := by
      calc Level0.card
          ≤ ∑ j ∈ Icc 1 m, ((Ioc ⌊P0⌋₊ (N + m)).biUnion
              (fun p => (range N).filter (fun v => p ^ 2 ∣ v + j))).card :=
            (card_le_card hsub0).trans card_biUnion_le
        _ ≤ _ := sum_le_sum (fun _ _ => card_biUnion_le)
    have h2 : (Level0.card : ℝ) ≤ ∑ j ∈ Icc 1 m,
        ∑ p ∈ Ioc ⌊P0⌋₊ (N + m), ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
      calc (Level0.card : ℝ)
          ≤ ∑ j ∈ Icc 1 m, ∑ p ∈ Ioc ⌊P0⌋₊ (N + m),
              (((range N).filter (fun v => p ^ 2 ∣ v + j)).card : ℝ) := by exact_mod_cast h1
        _ ≤ _ := by
            apply sum_le_sum; intro j hj
            apply sum_le_sum; intro p hp
            have hp_pos : 0 < p := by have := (mem_Ioc.mp hp).1; omega
            have hle1 := card_filter_dvd_range_le N j (p ^ 2) (mem_Icc.mp hj).1 (by positivity)
            have hle2 : (N + j) / p ^ 2 ≤ (N + m) / p ^ 2 :=
              Nat.div_le_div_right (by have := (mem_Icc.mp hj).2; omega)
            have hle3 : (((N + m) / p ^ 2 : ℕ) : ℝ) ≤ ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
              have := Nat.cast_div_le (m := N + m) (n := p ^ 2) (α := ℝ)
              simpa using this
            exact (Nat.cast_le.mpr (hle1.trans hle2)).trans hle3
    have h3 : ∑ p ∈ Ioc ⌊P0⌋₊ (N + m), ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 ≤
        ((N + m : ℕ) : ℝ) * (2 / P0) := by
      have hpull : ∑ p ∈ Ioc ⌊P0⌋₊ (N + m), ((N + m : ℕ) : ℝ) / (p : ℝ) ^ 2 =
          ((N + m : ℕ) : ℝ) * ∑ p ∈ Ioc ⌊P0⌋₊ (N + m), (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [mul_sum]; apply sum_congr rfl; intro p _; ring
      rw [hpull]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsum := sum_inv_sq_Ioc_le ⌊P0⌋₊ (N + m) hA0
      have hfl : P0 / 2 ≤ (⌊P0⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one P0]
      have hinv : (1 : ℝ) / (⌊P0⌋₊ : ℝ) ≤ 2 / P0 := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
      exact hsum.trans hinv
    calc (Level0.card : ℝ)
        ≤ ∑ _j ∈ Icc 1 m, ((N + m : ℕ) : ℝ) * (2 / P0) := h2.trans (sum_le_sum (fun _ _ => h3))
      _ = (m : ℝ) * (((N + m : ℕ) : ℝ) * (2 / P0)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : m + 1 - 1 = m := by omega
          rw [this]
      _ = (m : ℝ) * ((N + m : ℕ) : ℝ) * (2 / P0) := by ring
  have hmul : (2 : ℝ) ^ M * ((m : ℝ) * ((N + m : ℕ) : ℝ) * (2 / P0)) =
      ((N + m : ℕ) : ℝ) / 6 := by
    rw [hP0_eq]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have h2M0 : (2 : ℝ) ^ M ≠ 0 := by positivity
    field_simp
    ring
  have hNm_cast : ((N + m : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith
  have h1 := mul_le_mul_of_nonneg_left hcard0 (show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity)
  linarith

private lemma level_l_card_bound (N M m l : ℕ) (hm_pos : 0 < m) (hl1 : 1 ≤ l)
    (hPl_ge12 : 12 ≤ cutoffP M m l) (hPlm_ge12 : 12 ≤ cutoffP M m (l - 1)) :
    let Sl := (Ioc ⌊cutoffP M m l⌋₊ ⌊cutoffP M m (l - 1)⌋₊).filter Nat.Prime
    (((range N).filter (fun v =>
      ∃ U ∈ Sl.powersetCard (2 ^ l), ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)).card : ℝ) ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ +
      Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M) := by
  intro Sl
  set t := 2 ^ l
  have hS_spec : ∀ p ∈ Sl, p.Prime ∧ cutoffP M m l < (p : ℝ) ∧ (p : ℝ) ≤ cutoffP M m (l - 1) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hIoc, hpr⟩
    rcases mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    have hPl0 : 0 ≤ cutoffP M m l := by linarith
    have hPlm0 : 0 ≤ cutoffP M m (l - 1) := by linarith
    exact ⟨hpr, (Nat.floor_lt hPl0).mp hlo, (Nat.le_floor_iff hPlm0).mp hhi⟩
  have hbase := card_level_bound N m t Sl (cutoffP M m l) (cutoffP M m (l - 1)) hS_spec
    (by linarith) (by linarith)
  have hfac_inv : (t.factorial : ℝ)⁻¹ ≤ (3 / (t : ℝ)) ^ t := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    rw [div_pow, le_div_iff₀ (pow_pos ht_pos t), inv_mul_eq_div, div_le_iff₀ hfac_pos]
    linarith [pow_le_factorial_mul_three_pow t]
  have hmain_l : (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t ≤
      (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ := by
    have hPl_pos : 0 < cutoffP M m l := by linarith
    have hstep1 : (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t ≤
        (6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l)) ^ t := by
      calc (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t
          ≤ (3 / (t : ℝ)) ^ t * (2 * (m : ℝ) / cutoffP M m l) ^ t :=
            mul_le_mul_of_nonneg_right hfac_inv (by positivity)
        _ = (3 / (t : ℝ) * (2 * (m : ℝ) / cutoffP M m l)) ^ t := (mul_pow _ _ _).symm
        _ = (6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l)) ^ t := by congr 1; ring
    have htPl : (t : ℝ) * cutoffP M m l = 12 * (m : ℝ) * (2 : ℝ) ^ ((M : ℝ) / (t : ℝ)) := by
      have htcast : (t : ℝ) = (2 : ℝ) ^ l := by push_cast [t]; rfl
      rw [htcast]
      dsimp [cutoffP]
      have hne : (2 : ℝ) ^ l ≠ 0 := by positivity
      field_simp
    have hfrac : 6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ ((M : ℝ) / (t : ℝ)))⁻¹ := by
      rw [htPl]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hr0 : (2 : ℝ) ^ ((M : ℝ) / (t : ℝ)) ≠ 0 := by positivity
      field_simp; ring
    have hrpow_t : ((2 : ℝ) ^ ((M : ℝ) / (t : ℝ))) ^ t = (2 : ℝ) ^ M := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ ht0, Real.rpow_natCast]
    have hstep2 : (6 * (m : ℝ) / ((t : ℝ) * cutoffP M m l)) ^ t =
        (1 / 2 : ℝ) ^ t * ((2 : ℝ) ^ M)⁻¹ := by
      rw [hfrac, mul_pow, inv_pow, hrpow_t]
    have hl_le_t : l ≤ t := (Nat.lt_two_pow_self (n := l)).le
    have hhalf_le : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ l :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hl_le_t
    have hcomb : (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t ≤
        (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ := by
      calc _ ≤ (1 / 2 : ℝ) ^ t * ((2 : ℝ) ^ M)⁻¹ := hstep1.trans_eq hstep2
        _ ≤ (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ :=
          mul_le_mul_of_nonneg_right hhalf_le (by positivity)
    calc (N : ℝ) * (t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t
        = (N : ℝ) * ((t.factorial : ℝ)⁻¹ * (2 * (m : ℝ) / cutoffP M m l) ^ t) := by ring
      _ ≤ (N : ℝ) * ((1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹) :=
        mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg N)
      _ = (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ := by ring
  have herr_l : (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t ≤
      Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M) := by
    have ht_half : (2 : ℝ) ^ (l - 1) = (t : ℝ) / 2 := by
      have h1 : 2 * 2 ^ (l - 1) = t := by
        dsimp [t]
        conv_rhs => rw [show l = (l - 1) + 1 by omega, pow_succ]
        ring
      have h2 : (2 : ℝ) * (2 : ℝ) ^ (l - 1) = (t : ℝ) := by exact_mod_cast h1
      linarith
    have hPlm : cutoffP M m (l - 1) =
        (24 * (m : ℝ) / (t : ℝ)) * (2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ)) := by
      dsimp [cutoffP]
      rw [ht_half]
      congr 1
      · ring
      · congr 1; ring
    have hstep1 : (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t ≤
        ((9 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ))) ^ t := by
      calc (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t
          ≤ (3 / (t : ℝ)) ^ t * ((m : ℝ) * cutoffP M m (l - 1)) ^ t :=
            mul_le_mul_of_nonneg_right hfac_inv (by positivity)
        _ = (3 / (t : ℝ) * ((m : ℝ) * cutoffP M m (l - 1))) ^ t := (mul_pow _ _ _).symm
        _ ≤ ((9 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ))) ^ t := by
            apply pow_le_pow_left₀ (by positivity)
            rw [hPlm]
            have h72 : 3 / (t : ℝ) * ((m : ℝ) * (24 * (m : ℝ) / (t : ℝ))) ≤
                (9 * (m : ℝ) / (t : ℝ)) ^ 2 := by
              have hsq_nonneg : (0 : ℝ) ≤ ((m : ℝ) / (t : ℝ)) ^ 2 := by positivity
              calc 3 / (t : ℝ) * ((m : ℝ) * (24 * (m : ℝ) / (t : ℝ)))
                  = 72 * ((m : ℝ) / (t : ℝ)) ^ 2 := by ring
                _ ≤ 81 * ((m : ℝ) / (t : ℝ)) ^ 2 := by linarith
                _ = (9 * (m : ℝ) / (t : ℝ)) ^ 2 := by ring
            calc 3 / (t : ℝ) * ((m : ℝ) * ((24 * (m : ℝ) / (t : ℝ)) *
                  (2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ))))
                = (3 / (t : ℝ) * ((m : ℝ) * (24 * (m : ℝ) / (t : ℝ)))) *
                  (2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ)) := by ring
              _ ≤ (9 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ)) :=
                mul_le_mul_of_nonneg_right h72 (by positivity)
    have hrpow_2M : ((2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ))) ^ t = (2 : ℝ) ^ (2 * M) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ ht0]
      have hcast : 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, Real.rpow_natCast]
    have hexp_bound : ((9 * (m : ℝ) / (t : ℝ)) ^ 2) ^ t ≤ Real.exp (9 * (m : ℝ)) := by
      have h1 : 9 * (m : ℝ) / (t : ℝ) ≤ Real.exp (9 * (m : ℝ) / (t : ℝ) / Real.exp 1) :=
        self_le_exp_div_exp_one _
      have h2 : ((9 * (m : ℝ) / (t : ℝ)) ^ 2) ^ t = (9 * (m : ℝ) / (t : ℝ)) ^ (2 * t) := by
        rw [← pow_mul]
      rw [h2]
      calc (9 * (m : ℝ) / (t : ℝ)) ^ (2 * t)
          ≤ (Real.exp (9 * (m : ℝ) / (t : ℝ) / Real.exp 1)) ^ (2 * t) :=
            pow_le_pow_left₀ (by positivity) h1 (2 * t)
        _ = Real.exp (((2 * t : ℕ) : ℝ) * (9 * (m : ℝ) / (t : ℝ) / Real.exp 1)) :=
            (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (9 * (m : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have ht0 : (t : ℝ) ≠ 0 := by positivity
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
            have hsimp : ((2 * t : ℕ) : ℝ) * (9 * (m : ℝ) / (t : ℝ) / Real.exp 1) =
                18 * (m : ℝ) / Real.exp 1 := by
              push_cast; field_simp; ring
            rw [hsimp, div_le_iff₀ he_pos]
            nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    calc (t.factorial : ℝ)⁻¹ * ((m : ℝ) * cutoffP M m (l - 1)) ^ t
        ≤ ((9 * (m : ℝ) / (t : ℝ)) ^ 2 * (2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ))) ^ t := hstep1
      _ = ((9 * (m : ℝ) / (t : ℝ)) ^ 2) ^ t * ((2 : ℝ) ^ (2 * (M : ℝ) / (t : ℝ))) ^ t :=
          mul_pow _ _ _
      _ = ((9 * (m : ℝ) / (t : ℝ)) ^ 2) ^ t * (2 : ℝ) ^ (2 * M) := by rw [hrpow_2M]
      _ ≤ Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M) :=
          mul_le_mul_of_nonneg_right hexp_bound (by positivity)
  exact hbase.trans (add_le_add hmain_l herr_l)

private lemma L_mul_exp_le_two_pow (M m L : ℕ) (hM5 : 5 ≤ M) (hm : 30 * m ≤ M) (hLM : L ≤ M) :
    (L : ℝ) * Real.exp (9 * (m : ℝ)) ≤ (2 : ℝ) ^ M := by
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hexp_sq : (Real.exp (9 * (m : ℝ))) ^ 2 ≤ (2 : ℝ) ^ M := by
    have h1 : (Real.exp (9 * (m : ℝ))) ^ 2 = (Real.exp 1) ^ (18 * m) := by
      have h9 : 9 * (m : ℝ) = ((9 * m : ℕ) : ℝ) * (1 : ℝ) := by push_cast; ring
      rw [h9, Real.exp_nat_mul, ← pow_mul]
      congr 1; ring
    rw [h1]
    calc (Real.exp 1) ^ (18 * m)
        ≤ (3 : ℝ) ^ (18 * m) := pow_le_pow_left₀ (Real.exp_pos 1).le he3 _
      _ = ((3 : ℝ) ^ 18) ^ m := by rw [pow_mul]
      _ ≤ ((2 : ℝ) ^ 30) ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) m
      _ = (2 : ℝ) ^ (30 * m) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hm
  have hL_sq : (L : ℝ) ^ 2 ≤ (2 : ℝ) ^ M := by
    have h1 : L * L ≤ M * M := Nat.mul_le_mul hLM hLM
    have h2 : M * M < 2 ^ M := sq_lt_two_pow M hM5
    have h3 : L * L ≤ 2 ^ M := le_trans h1 h2.le
    have h4 : ((L * L : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith [sq (L : ℝ)]
  have hsq_prod : ((L : ℝ) * Real.exp (9 * (m : ℝ))) ^ 2 ≤ ((2 : ℝ) ^ M) ^ 2 := by
    rw [mul_pow, sq ((2 : ℝ) ^ M)]
    exact mul_le_mul hL_sq hexp_sq (by positivity) (by positivity)
  nlinarith [show (0 : ℝ) ≤ (L : ℝ) * Real.exp (9 * (m : ℝ)) by positivity,
    show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  open Finset Filter OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1 in
  intro n hn
  obtain ⟨K0, hK0_10000, hK0_PL⟩ := exists_big_K0
  refine ⟨max (4 * n + 5) K0, 5, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5
  intro k hk hxk
  set M := n * k
  set N := 2 * ⌊x⌋₊ + 5
  set m := M / 30
  set y := m / 10
  set r := m / 5
  set L := Nat.log 2 (r / 2)
  have hk_4n : 4 * n + 5 ≤ k := le_trans (le_max_left _ _) hk
  have hk_big : K0 ≤ k := le_trans (le_max_right _ _) hk
  have hM_big : K0 ≤ M := by
    calc K0 ≤ k := hk_big
      _ ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
  have hM_10000 : 10000 ≤ M := le_trans hK0_10000 hM_big
  have hm_ge : 333 ≤ m := by omega
  have hr_ge : 66 ≤ r := by omega
  have hy_ge : 33 ≤ y := by omega
  have hm_le_11y : m ≤ 11 * y := by omega
  have hy_sq : m < y * y := by nlinarith
  have hm_lt_half : m < 2 ^ k / 2 := by
    have hsq : k * k < 2 ^ k := sq_lt_two_pow k (by omega)
    have h1 : 4 * M ≤ k * k := by dsimp [M]; nlinarith
    omega
  have hx_pow : (2 : ℝ) ^ (4 * M) ≤ x := by
    have h1 : (((2 : ℝ) ^ n) ^ k) ^ 4 = (2 : ℝ) ^ (4 * M) := by
      rw [← pow_mul, ← pow_mul]
      congr 1; ring
    rwa [h1] at hxk
  have hN_le : (N : ℝ) ≤ 3 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hcast : (N : ℝ) = 2 * (⌊x⌋₊ : ℝ) + 5 := by push_cast [N]; ring
    linarith
  have hm_le_x : (m : ℝ) ≤ x := by
    have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m ≤ M by omega)
    have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h3 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (4 * M) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpowL_le : 2 ^ (L + 1) ≤ r := by
    have h1 : 2 ^ L ≤ r / 2 := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    omega
  have hL_le_M : L ≤ M := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ r / 2 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hP_ge12 : ∀ l, l ≤ L → 12 ≤ cutoffP M m l := by
    intro l hl
    have h2l_le_m : (2 : ℝ) ^ l ≤ (m : ℝ) := by
      have h1 : 2 ^ l ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hl
      have h2 : 2 ^ L ≤ r / 2 := Nat.pow_log_le_self 2 (by omega)
      have h3 : 2 ^ l ≤ m := by omega
      exact_mod_cast h3
    have h1 : 12 ≤ 12 * (m : ℝ) / ((2 : ℝ) ^ l) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : 1 ≤ (2 : ℝ) ^ ((M : ℝ) / ((2 : ℝ) ^ l)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    dsimp [cutoffP]
    nlinarith
  have hP_anti : ∀ l1 l2, l1 ≤ l2 → cutoffP M m l2 ≤ cutoffP M m l1 := by
    intro l1 l2 h12
    have hpow : (2 : ℝ) ^ l1 ≤ (2 : ℝ) ^ l2 := pow_le_pow_right₀ (by norm_num) h12
    have hdiv1 : 12 * (m : ℝ) / (2 : ℝ) ^ l2 ≤ 12 * (m : ℝ) / (2 : ℝ) ^ l1 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    have hdiv2 : (M : ℝ) / (2 : ℝ) ^ l2 ≤ (M : ℝ) / (2 : ℝ) ^ l1 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    have hrpow : (2 : ℝ) ^ ((M : ℝ) / (2 : ℝ) ^ l2) ≤ (2 : ℝ) ^ ((M : ℝ) / (2 : ℝ) ^ l1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv2
    exact mul_le_mul hdiv1 hrpow (by positivity) (by positivity)
  have hPL_le_y : cutoffP M m L ≤ (y : ℝ) := hK0_PL M m y r L hM_big rfl rfl rfl rfl
  set bad := (range N).filter (fun v => ∀ j ∈ Ioo 0 (2 ^ k / 2 : ℕ), ¬ Squarefree (v + j))
  let Level0 := (range N).filter (fun v =>
    ∃ j ∈ Icc 1 m, ∃ p ∈ Ioc ⌊cutoffP M m 0⌋₊ (N + m), p.Prime ∧ p ^ 2 ∣ v + j)
  let S : ℕ → Finset ℕ := fun l => (Ioc ⌊cutoffP M m l⌋₊ ⌊cutoffP M m (l - 1)⌋₊).filter Nat.Prime
  let Level : ℕ → Finset ℕ := fun l => (range N).filter (fun v =>
    ∃ U ∈ (S l).powersetCard (2 ^ l), ∀ p ∈ U, ∃ j ∈ Icc 1 m, p ^ 2 ∣ v + j)
  have hbad_sub : bad ⊆ Level0 ∪ (Icc 1 L).biUnion Level := by
    intro v hv
    rcases mem_filter.mp hv with ⟨hvN, hcov_all⟩
    have hcov_m : ∀ j ∈ Icc 1 m, ¬ Squarefree (v + j) := by
      intro j hj
      apply hcov_all j
      rcases mem_Icc.mp hj with ⟨h1, h2⟩
      exact mem_Ioo.mpr ⟨by omega, by omega⟩
    obtain ⟨Pv, hPv_card, hPv_spec⟩ := exists_many_large_primes hy_sq hcov_m
    by_contra hnot
    rw [mem_union, mem_biUnion] at hnot
    push Not at hnot
    rcases hnot with ⟨hnot0, hnotL⟩
    have hPv_le_P0 : ∀ p ∈ Pv, p ≤ ⌊cutoffP M m 0⌋₊ := by
      intro p hp
      by_contra hgt
      push Not at hgt
      rcases hPv_spec p hp with ⟨hp_pr, _, j, hj, hdvd⟩
      have hp_le_Nm : p ≤ N + m := by
        have h1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
        have h2 : p ^ 2 ≤ v + j := Nat.le_of_dvd (by have := (mem_Icc.mp hj).1; omega) hdvd
        have h3 : v < N := mem_range.mp hvN
        have h4 : j ≤ m := (mem_Icc.mp hj).2
        omega
      exact hnot0 (mem_filter.mpr ⟨hvN, j, hj, p, mem_Ioc.mpr ⟨hgt, hp_le_Nm⟩, hp_pr, hdvd⟩)
    have hPv_gt_PL : ∀ p ∈ Pv, ⌊cutoffP M m L⌋₊ < p := by
      intro p hp
      have hpy : y < p := (hPv_spec p hp).2.1
      have h1 : ⌊cutoffP M m L⌋₊ ≤ y := Nat.floor_le_of_le hPL_le_y
      omega
    have hPv_sub : Pv ⊆ (Icc 1 L).biUnion (fun l => Pv ∩ S l) := by
      intro p hp
      have hanti_fl : ∀ l, 1 ≤ l → l ≤ L → ⌊cutoffP M m l⌋₊ ≤ ⌊cutoffP M m (l - 1)⌋₊ := by
        intro l hl1 _
        exact Nat.floor_mono (hP_anti (l - 1) l (by omega))
      obtain ⟨l, hl, hmem⟩ := mem_Ioc_antitone_partition (fun l => ⌊cutoffP M m l⌋₊) L p
        hanti_fl (hPv_gt_PL p hp) (hPv_le_P0 p hp)
      exact mem_biUnion.mpr ⟨l, hl, mem_inter.mpr ⟨hp, mem_filter.mpr ⟨hmem, (hPv_spec p hp).1⟩⟩⟩
    have hcap : ∀ l ∈ Icc 1 L, (Pv ∩ S l).card ≤ 2 ^ l - 1 := by
      intro l hl
      by_contra hge
      push Not at hge
      have hge' : 2 ^ l ≤ (Pv ∩ S l).card := by omega
      obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq hge'
      have hUmem : U ∈ (S l).powersetCard (2 ^ l) :=
        mem_powersetCard.mpr ⟨hUsub.trans inter_subset_right, hUcard⟩
      have hvin : v ∈ Level l := by
        refine mem_filter.mpr ⟨hvN, U, hUmem, ?_⟩
        intro p hpU
        exact (hPv_spec p ((hUsub.trans inter_subset_left) hpU)).2.2
      exact hnotL l hl hvin
    have htot : Pv.card ≤ ∑ l ∈ Icc 1 L, (2 ^ l - 1) :=
      ((card_le_card hPv_sub).trans card_biUnion_le).trans (sum_le_sum hcap)
    have hlt := two_pow_sum_lt L
    omega
  have hLev0_bound : (2 : ℝ) ^ M * (Level0.card : ℝ) ≤ x :=
    level0_card_bound N M m x (by omega) (hP_ge12 0 (Nat.zero_le L)) (by linarith)
  have hLev_each : ∀ l ∈ Icc 1 L,
      ((Level l).card : ℝ) ≤
        (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ +
        Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M) := by
    intro l hl
    rcases mem_Icc.mp hl with ⟨hl1, hlL⟩
    exact level_l_card_bound N M m l (by omega) hl1 (hP_ge12 l hlL) (hP_ge12 (l - 1) (by omega))
  have hL_exp_le : (L : ℝ) * Real.exp (9 * (m : ℝ)) ≤ (2 : ℝ) ^ M :=
    L_mul_exp_le_two_pow M m L (by omega) (Nat.mul_div_le M 30) hL_le_M
  have hsum_levels : (2 : ℝ) ^ M * ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) ≤ 4 * x := by
    have h1 : ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) ≤
        ∑ l ∈ Icc 1 L, ((N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ +
          Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M)) := sum_le_sum hLev_each
    rw [sum_add_distrib] at h1
    have hmain_sum : ∑ l ∈ Icc 1 L, (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ ≤
        (N : ℝ) * ((2 : ℝ) ^ M)⁻¹ := by
      have hfactor : ∑ l ∈ Icc 1 L, (N : ℝ) * (1 / 2 : ℝ) ^ l * ((2 : ℝ) ^ M)⁻¹ =
          (N : ℝ) * ((2 : ℝ) ^ M)⁻¹ * ∑ l ∈ Icc 1 L, (1 / 2 : ℝ) ^ l := by
        rw [mul_sum]; apply sum_congr rfl; intro l _; ring
      rw [hfactor]
      exact mul_le_of_le_one_right (by positivity) (sum_half_pow_Icc_le_one L)
    have herr_sum : ∑ _l ∈ Icc 1 L, Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M) =
        (L : ℝ) * Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M) := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : L + 1 - 1 = L := by omega
      rw [this]; ring
    have hcomb : (2 : ℝ) ^ M * ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) ≤
        (N : ℝ) + (2 : ℝ) ^ M * ((L : ℝ) * Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M)) := by
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add hmain_sum (le_of_eq herr_sum)))
        (show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity)
      have hcancel : (2 : ℝ) ^ M * ((N : ℝ) * ((2 : ℝ) ^ M)⁻¹) = (N : ℝ) := by
        have h2M0 : (2 : ℝ) ^ M ≠ 0 := by positivity
        field_simp
      rw [mul_add, hcancel] at h2
      exact h2
    have herr_x : (2 : ℝ) ^ M * ((L : ℝ) * Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M)) ≤ x := by
      calc (2 : ℝ) ^ M * ((L : ℝ) * Real.exp (9 * (m : ℝ)) * (2 : ℝ) ^ (2 * M))
          ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ M * (2 : ℝ) ^ (2 * M)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hL_exp_le (by positivity)
        _ = (2 : ℝ) ^ (4 * M) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ x := hx_pow
    linarith
  have hbad_card : (bad.card : ℝ) ≤ (Level0.card : ℝ) + ∑ l ∈ Icc 1 L, ((Level l).card : ℝ) := by
    have hnat : bad.card ≤ Level0.card + ∑ l ∈ Icc 1 L, (Level l).card := by
      calc bad.card
          ≤ (Level0 ∪ (Icc 1 L).biUnion Level).card := card_le_card hbad_sub
        _ ≤ Level0.card + ((Icc 1 L).biUnion Level).card := card_union_le _ _
        _ ≤ Level0.card + ∑ l ∈ Icc 1 L, (Level l).card := Nat.add_le_add_left card_biUnion_le _
    exact_mod_cast hnat
  have hgoal_eq : ((2 : ℝ) ^ n) ^ k = (2 : ℝ) ^ M := by rw [← pow_mul]
  change ((2 : ℝ) ^ n) ^ k * (bad.card : ℝ) ≤ 5 * x
  rw [hgoal_eq]
  have hfinal := mul_le_mul_of_nonneg_left hbad_card (show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity)
  rw [mul_add] at hfinal
  linarith
