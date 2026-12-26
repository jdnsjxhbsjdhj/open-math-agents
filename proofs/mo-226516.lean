import OMAStatements.S_mo_226516

open OMA.S_mo_226516

namespace OMA.S_mo_226516

private lemma gcd_three_cases (n : ℕ) :
    (3 ∣ n ∧ Nat.gcd n 3 = 3) ∨ (¬ 3 ∣ n ∧ Nat.gcd n 3 = 1) := by
  have hdvd : Nat.gcd n 3 ∣ 3 := Nat.gcd_dvd_right n 3
  have hle : Nat.gcd n 3 ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < Nat.gcd n 3 := Nat.gcd_pos_of_pos_right n (by norm_num)
  have hcases : Nat.gcd n 3 = 1 ∨ Nat.gcd n 3 = 2 ∨ Nat.gcd n 3 = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · right
    refine ⟨?_, h1⟩
    intro h3n
    have : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd h3n dvd_rfl
    omega
  · exfalso
    rw [h2] at hdvd
    norm_num at hdvd
  · left
    refine ⟨?_, h3⟩
    have : 3 ∣ n := h3 ▸ Nat.gcd_dvd_left n 3
    exact this

private lemma two_mul_cyclicGenus {n : ℕ} (hn : 2 ≤ n) :
    2 * cyclicGenus n = 2 * n - 1 - Nat.gcd n 3 := by
  unfold cyclicGenus
  rcases gcd_three_cases n with ⟨⟨q, rfl⟩, h⟩ | ⟨_, h⟩
  · rw [h]
    have : 2 * (3 * q) - 1 - 3 = 2 * (3 * q - 2) := by omega
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  · rw [h]
    have : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma hodgeDim_pair {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (ha2 : a < n) :
    hodgeDim n a + hodgeDim n (n - a) = if n ∣ 3 * a then 1 else 2 := by
  unfold hodgeDim
  have h3a_add : 3 * a + 3 * (n - a) = 3 * n := by
    rw [← Nat.mul_add, Nat.add_sub_of_le ha2.le]
  have hsum : 3 * a + 3 * (n - a) = 3 * n := h3a_add
  by_cases hd : n ∣ 3 * a
  · obtain ⟨k, hk⟩ := hd
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hk_le : k ≤ 2 := by
      have : n * k < 3 * n := by omega
      nlinarith
    have hd' : n ∣ 3 * (n - a) := ⟨3 - k, by
      have : n * (3 - k) = 3 * n - n * k := by rw [Nat.mul_sub_left_distrib, mul_comm n 3]
      omega⟩
    rw [if_pos ⟨k, hk⟩, if_pos hd', if_pos ⟨k, hk⟩]
    have hq1 : 3 * a / n = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
    have hq2 : 3 * (n - a) / n = 3 - k := by
      have : 3 * (n - a) = n * (3 - k) := by
        calc 3 * (n - a) = 3 * n - 3 * a := Nat.mul_sub_left_distrib 3 n a
          _ = n * 3 - n * k := by rw [mul_comm 3 n, hk]
          _ = n * (3 - k) := (Nat.mul_sub_left_distrib n 3 k).symm
      rw [this, Nat.mul_div_cancel_left (3 - k) (by omega)]
    rw [hq1, hq2]
    omega
  · have hd' : ¬ n ∣ 3 * (n - a) := by
      intro ⟨k, hk⟩
      have hk_le : k ≤ 3 := by
        have : n * k ≤ 3 * n := by omega
        nlinarith
      exact hd ⟨3 - k, by
        have h1 : n * (3 - k) = 3 * n - n * k := by rw [Nat.mul_sub_left_distrib, mul_comm n 3]
        have h2 : n * k = 3 * (n - a) := hk.symm
        omega⟩
    rw [if_neg hd, if_neg hd']
    have hdiv_add : 3 * a / n + 3 * (n - a) / n = 2 := by
      have hr1 : 3 * a % n < n := Nat.mod_lt _ (by omega)
      have hr2 : 3 * (n - a) % n < n := Nat.mod_lt _ (by omega)
      have hr1_pos : 0 < 3 * a % n := Nat.pos_of_ne_zero (fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
      have hr2_pos : 0 < 3 * (n - a) % n :=
        Nat.pos_of_ne_zero (fun h0 => hd' (Nat.dvd_of_mod_eq_zero h0))
      have hdm1 := Nat.div_add_mod (3 * a) n
      have hdm2 := Nat.div_add_mod (3 * (n - a)) n
      nlinarith
    rw [if_neg hd]
    exact hdiv_add

private lemma card_dvd_three_mul {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.Ico 1 n).filter (fun a => n ∣ 3 * a)).card = Nat.gcd n 3 - 1 := by
  rcases gcd_three_cases n with ⟨⟨q, rfl⟩, hgcd⟩ | ⟨hnd, hgcd⟩
  · have hq_pos : 1 ≤ q := by omega
    have hset : (Finset.Ico 1 (3 * q)).filter (fun a => 3 * q ∣ 3 * a) = {q, 2 * q} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ha1, ha2⟩, ⟨k, hk⟩⟩
        have hqa : a = q * k :=
          Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) (by linarith)
        have hk_ne : k ≠ 0 := by intro h0; subst h0; simp at hqa; omega
        have hk_lt : k < 3 := by
          by_contra hge
          have : 3 ≤ k := by omega
          have : 3 * q ≤ q * k := by nlinarith
          omega
        have hk_cases : k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl <;> [left; right] <;> omega
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, ⟨1, by ring⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨2, by ring⟩⟩
    rw [hset, Finset.card_pair (by omega), hgcd]
  · have hset : (Finset.Ico 1 n).filter (fun a => n ∣ 3 * a) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      rintro ⟨⟨ha1, ha2⟩, hd⟩
      have hcop : Nat.Coprime n 3 := by
        rw [Nat.coprime_comm]
        exact (Nat.prime_three.coprime_iff_not_dvd).mpr hnd
      have : n ∣ a := hcop.dvd_of_dvd_mul_left hd
      have := Nat.le_of_dvd (by omega) this
      omega
    rw [hset, Finset.card_empty, hgcd]

end OMA.S_mo_226516

theorem OMA.solution : type_of% @OMA.S_mo_226516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have h2 := OMA.S_mo_226516.two_mul_cyclicGenus hn
    have hg_le : Nat.gcd n 3 ≤ 3 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right n 3)
    omega
  · decide
  · decide
  · intro n hn
    have hrev : ∑ a ∈ Finset.Ico 1 n, hodgeDim n (n - a) =
        ∑ a ∈ Finset.Ico 1 n, hodgeDim n a := by
      refine Finset.sum_nbij (fun a => n - a) ?_ ?_ ?_ ?_
      · intro a ha; exact Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp ha; omega, by have := Finset.mem_Ico.mp ha; omega⟩
      · intro a ha b hb h
        dsimp at h
        have ha' := Finset.mem_Ico.mp ha; have hb' := Finset.mem_Ico.mp hb; omega
      · intro b hb
        have hb' := Finset.mem_Ico.mp hb
        exact ⟨n - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
      · intro a _; rfl
    have hdouble : 2 * ∑ a ∈ Finset.Ico 1 n, hodgeDim n a =
        ∑ a ∈ Finset.Ico 1 n, (if n ∣ 3 * a then 1 else 2) := by
      calc 2 * ∑ a ∈ Finset.Ico 1 n, hodgeDim n a
          = ∑ a ∈ Finset.Ico 1 n, hodgeDim n a + ∑ a ∈ Finset.Ico 1 n, hodgeDim n (n - a) := by
            rw [hrev]; ring
        _ = ∑ a ∈ Finset.Ico 1 n, (hodgeDim n a + hodgeDim n (n - a)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ a ∈ Finset.Ico 1 n, (if n ∣ 3 * a then 1 else 2) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp only [Finset.mem_Ico] at ha
            exact OMA.S_mo_226516.hodgeDim_pair hn ha.1 ha.2
    have hsum_ite : ∑ a ∈ Finset.Ico 1 n, (if n ∣ 3 * a then (1 : ℕ) else 2) =
        2 * (n - 1) - ((Finset.Ico 1 n).filter (fun a => n ∣ 3 * a)).card := by
      have hsplit : ∑ a ∈ Finset.Ico 1 n, ((if n ∣ 3 * a then (1 : ℕ) else 2) +
          (if n ∣ 3 * a then (1 : ℕ) else 0)) = ∑ a ∈ Finset.Ico 1 n, 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : n ∣ 3 * a <;> simp [h]
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hsplit
      have hfilt : ∑ a ∈ Finset.Ico 1 n, (if n ∣ 3 * a then (1 : ℕ) else 0) =
          ((Finset.Ico 1 n).filter (fun a => n ∣ 3 * a)).card := by
        simp [Finset.sum_boole]
      omega
    rw [hsum_ite, OMA.S_mo_226516.card_dvd_three_mul hn] at hdouble
    have h2g := OMA.S_mo_226516.two_mul_cyclicGenus hn
    have hg_pos : 1 ≤ Nat.gcd n 3 := Nat.gcd_pos_of_pos_right n (by norm_num)
    omega
  · intro g hg
    unfold dimAg dimMg
    have heven : 2 ∣ g * (g + 1) := Nat.even_mul_succ_self g |> Even.two_dvd
    have h2A : 2 * (g * (g + 1) / 2) = g * (g + 1) := Nat.mul_div_cancel' heven
    have hsub : (3 * g - 3 : ℕ) ≤ g * (g + 1) / 2 := by
      have : 2 * (3 * g - 3) ≤ g * (g + 1) := by
        rcases Nat.eq_or_lt_of_le hg with rfl | hg3
        · decide
        · zify [show 3 ≤ 3 * g by omega]
          have hg_z : (3 : ℤ) ≤ g := by exact_mod_cast hg3
          nlinarith
      omega
    have hmul : 2 * (g * (g + 1) / 2 - (3 * g - 3)) = (g - 2) * (g - 3) := by
      have h3g : 3 ≤ 3 * g := by omega
      have h2g : 2 ≤ g := hg
      rcases Nat.eq_or_lt_of_le hg with rfl | hg3
      · decide
      · zify [hsub, h3g, h2g, show 3 ≤ g by omega]
        have h2Az : (2 : ℤ) * ((g * (g + 1) / 2 : ℕ) : ℤ) = (g : ℤ) * (g + 1) := by exact_mod_cast h2A
        linarith
    exact hmul
  · decide
  · intro g hg
    unfold dimAg dimMg
    have heven : 2 ∣ g * (g + 1) := Nat.even_mul_succ_self g |> Even.two_dvd
    have h2A : 2 * (g * (g + 1) / 2) = g * (g + 1) := Nat.mul_div_cancel' heven
    have hlt : 2 * (3 * g - 3) < g * (g + 1) := by
      zify [show 3 ≤ 3 * g by omega]
      have hg_z : (4 : ℤ) ≤ g := by exact_mod_cast hg
      nlinarith
    omega
