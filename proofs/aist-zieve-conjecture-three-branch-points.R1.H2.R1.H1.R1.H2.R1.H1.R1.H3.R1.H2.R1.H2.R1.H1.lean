import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private def withNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

private lemma withNat_eq (n : ℕ) (f : ℕ → Bool) : withNat n f = f n := by
  cases n <;> rfl

private def maxB (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

private lemma maxB_eq (a b : ℕ) : maxB a b = max a b := by
  unfold maxB
  by_cases h : a ≤ b
  · rw [Nat.ble_eq.mpr h, cond_true, max_eq_right h]
  · have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · rw [Nat.ble_eq] at hb; omega
    rw [hf, cond_false, max_eq_left (by omega)]

private def natAllFrom (lo : ℕ) (f : ℕ → Bool) : ℕ → Bool
  | 0 => Nat.ble 1 lo || f 0
  | k + 1 => Nat.ble (k + 2) lo || (f (Nat.succ k) && natAllFrom lo f k)

private def natAll (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  withNat lo fun lo' => natAllFrom lo' f hi

private lemma natAllFrom_spec (lo : ℕ) (f : ℕ → Bool) (hi : ℕ)
    (h : natAllFrom lo f hi = true) : ∀ n, lo ≤ n → n ≤ hi → f n = true := by
  induction hi with
  | zero =>
    intro n hlo hhi
    have hn : n = 0 := by omega
    subst hn
    unfold natAllFrom at h
    rcases (Bool.or_eq_true _ _).mp h with hbad | hok
    · rw [Nat.ble_eq] at hbad; omega
    · exact hok
  | succ k ih =>
    intro n hlo hhi
    unfold natAllFrom at h
    rcases (Bool.or_eq_true _ _).mp h with hbad | hrest
    · rw [Nat.ble_eq] at hbad; omega
    · rcases (Bool.and_eq_true _ _).mp hrest with ⟨hfk, hrec⟩
      by_cases hnk : n = k + 1
      · rw [hnk]; exact hfk
      · exact ih hrec n hlo (by omega)

private lemma natAll_spec (lo hi : ℕ) (f : ℕ → Bool) (h : natAll lo hi f = true) :
    ∀ n, lo ≤ n → n ≤ hi → f n = true := by
  unfold natAll at h
  rw [withNat_eq] at h
  exact natAllFrom_spec lo f hi h

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

private lemma multiset_gcd_eq_one_of_odd_two {m : Multiset ℕ} {v : ℕ}
    (hv : v ∈ m) (hodd : ¬ 2 ∣ v) (h2 : 2 ∈ m) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdv : m.gcd ∣ v := Multiset.gcd_dvd hv
  rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2eq
  · exact h1
  · rw [h2eq] at hdv; exact absurd hdv hodd

private lemma multiset_sum_ge_mul_card_comm {m : Multiset ℕ} {k : ℕ} (h : ∀ x ∈ m, k ≤ x) :
    k * m.card ≤ m.sum := by
  simpa [mul_comm] using multiset_sum_ge_mul_card h

private lemma multiset_sum_le_sum_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  rw [← tsub_add_cancel_of_le h, Multiset.sum_add]; omega

private lemma multiset_filter_add_replicate {m : Multiset ℕ} (k : ℕ) :
    m.filter (· ≠ k) + Multiset.replicate (m.count k) k = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : a = k
    · subst h
      rw [Multiset.filter_cons_of_neg t (by simp), Multiset.count_cons_self,
        Multiset.replicate_succ, Multiset.add_cons, ih]
    · rw [Multiset.filter_cons_of_pos t h, Multiset.count_cons_of_ne (Ne.symm h),
        Multiset.cons_add, ih]

/-- Universal 2D Ping-Pong Lemma in pure `ℕ` (zero sorting, zero backtracking). -/
private lemma pingpong_2d
    (mB mC : Multiset (Multiset ℕ))
    (wB dB wC eC : Multiset ℕ → ℕ)
    (X₀ Y₀ LX UX LY UY : ℕ)
    (hLU_X : LX ≤ UX) (hLU_Y : LY ≤ UY)
    (hX₀ : LX ≤ X₀) (hY₀ : LY ≤ Y₀)
    (hstepB : ∀ t ∈ mB, wB t ≤ UX - LX + 1)
    (hstepC : ∀ t ∈ mC, wC t ≤ UY - LY + 1)
    (hsupB : X₀ + (mC.map eC).sum ≤ UX + (mB.map wB).sum)
    (hsupC : Y₀ + (mB.map dB).sum ≤ UY + (mC.map wC).sum) :
    ∃ S Sc : Multiset (Multiset ℕ), S ≤ mB ∧ Sc ≤ mC ∧
      LX + (S.map wB).sum ≤ X₀ + (Sc.map eC).sum ∧
      X₀ + (Sc.map eC).sum ≤ UX + (S.map wB).sum ∧
      LY + (Sc.map wC).sum ≤ Y₀ + (S.map dB).sum ∧
      Y₀ + (S.map dB).sum ≤ UY + (Sc.map wC).sum := by
  suffices h : ∀ n : ℕ, ∀ S Sc : Multiset (Multiset ℕ),
      S ≤ mB → Sc ≤ mC → (mB - S).card + (mC - Sc).card = n →
      LX + (S.map wB).sum ≤ X₀ + (Sc.map eC).sum →
      LY + (Sc.map wC).sum ≤ Y₀ + (S.map dB).sum →
      ∃ S' Sc', S' ≤ mB ∧ Sc' ≤ mC ∧
        LX + (S'.map wB).sum ≤ X₀ + (Sc'.map eC).sum ∧
        X₀ + (Sc'.map eC).sum ≤ UX + (S'.map wB).sum ∧
        LY + (Sc'.map wC).sum ≤ Y₀ + (S'.map dB).sum ∧
        Y₀ + (S'.map dB).sum ≤ UY + (Sc'.map wC).sum by
    exact h (mB.card + mC.card) 0 0 (Multiset.zero_le _) (Multiset.zero_le _) (by simp)
      (by simpa using hX₀) (by simpa using hY₀)
  intro n
  induction n with
  | zero =>
    intro S Sc hSB hSC hn hLX hLY
    have hB0 : mB - S = 0 := Multiset.card_eq_zero.mp (by omega)
    have hC0 : mC - Sc = 0 := Multiset.card_eq_zero.mp (by omega)
    have hSeq : S = mB := by have := tsub_add_cancel_of_le hSB; rw [hB0, zero_add] at this; exact this
    have hSceq : Sc = mC := by have := tsub_add_cancel_of_le hSC; rw [hC0, zero_add] at this; exact this
    subst hSeq; subst hSceq
    exact ⟨S, Sc, le_rfl, le_rfl, hLX, hsupB, hLY, hsupC⟩
  | succ n ih =>
    intro S Sc hSB hSC hn hLX hLY
    by_cases hUX : X₀ + (Sc.map eC).sum ≤ UX + (S.map wB).sum
    · by_cases hUY : Y₀ + (S.map dB).sum ≤ UY + (Sc.map wC).sum
      · exact ⟨S, Sc, hSB, hSC, hLX, hUX, hLY, hUY⟩
      · have hneC : mC - Sc ≠ 0 := by
          intro h0
          have hSceq : Sc = mC := by have := tsub_add_cancel_of_le hSC; rw [h0, zero_add] at this; exact this
          have hS_le_dB : (S.map dB).sum ≤ (mB.map dB).sum :=
            multiset_sum_le_sum_of_le (Multiset.map_le_map hSB)
          rw [hSceq] at hUY; omega
        rcases Multiset.exists_mem_of_ne_zero hneC with ⟨t, ht⟩
        have htC : t ∈ mC := Multiset.mem_of_le (Multiset.sub_le_self mC Sc) ht
        have hSc'_le : t ::ₘ Sc ≤ mC := by
          have h1 : ({t} : Multiset (Multiset ℕ)) + Sc ≤ (mC - Sc) + Sc :=
            add_le_add_left (Multiset.singleton_le.mpr ht) Sc
          rw [tsub_add_cancel_of_le hSC, Multiset.singleton_add] at h1; exact h1
        have hn' : (mB - S).card + (mC - (t ::ₘ Sc)).card = n := by
          have h1 : (mC - Sc).card + Sc.card = mC.card := by
            have := congrArg Multiset.card (tsub_add_cancel_of_le hSC); rw [Multiset.card_add] at this; exact this
          have h2 : (mC - (t ::ₘ Sc)).card + (t ::ₘ Sc).card = mC.card := by
            have := congrArg Multiset.card (tsub_add_cancel_of_le hSc'_le); rw [Multiset.card_add] at this; exact this
          simp only [Multiset.card_cons] at h2; omega
        have hLY' : LY + ((t ::ₘ Sc).map wC).sum ≤ Y₀ + (S.map dB).sum := by
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have := hstepC t htC; clear * - hUY this hLY hLU_Y; omega
        have hLX' : LX + (S.map wB).sum ≤ X₀ + ((t ::ₘ Sc).map eC).sum := by
          simp only [Multiset.map_cons, Multiset.sum_cons]; clear * - hLX; omega
        exact ih S (t ::ₘ Sc) hSB hSc'_le hn' hLX' hLY'
    · have hneB : mB - S ≠ 0 := by
        intro h0
        have hSeq : S = mB := by have := tsub_add_cancel_of_le hSB; rw [h0, zero_add] at this; exact this
        have hSc_le_eC : (Sc.map eC).sum ≤ (mC.map eC).sum :=
          multiset_sum_le_sum_of_le (Multiset.map_le_map hSC)
        rw [hSeq] at hUX; omega
      rcases Multiset.exists_mem_of_ne_zero hneB with ⟨t, ht⟩
      have htB : t ∈ mB := Multiset.mem_of_le (Multiset.sub_le_self mB S) ht
      have hS'_le : t ::ₘ S ≤ mB := by
        have h1 : ({t} : Multiset (Multiset ℕ)) + S ≤ (mB - S) + S :=
          add_le_add_left (Multiset.singleton_le.mpr ht) S
        rw [tsub_add_cancel_of_le hSB, Multiset.singleton_add] at h1; exact h1
      have hn' : (mB - (t ::ₘ S)).card + (mC - Sc).card = n := by
        have h1 : (mB - S).card + S.card = mB.card := by
          have := congrArg Multiset.card (tsub_add_cancel_of_le hSB); rw [Multiset.card_add] at this; exact this
        have h2 : (mB - (t ::ₘ S)).card + (t ::ₘ S).card = mB.card := by
          have := congrArg Multiset.card (tsub_add_cancel_of_le hS'_le); rw [Multiset.card_add] at this; exact this
        simp only [Multiset.card_cons] at h2; omega
      have hLX' : LX + ((t ::ₘ S).map wB).sum ≤ X₀ + (Sc.map eC).sum := by
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have := hstepB t htB; clear * - hUX this hLX hLU_X; omega
      have hLY' : LY + (Sc.map wC).sum ≤ Y₀ + ((t ::ₘ S).map dB).sum := by
        simp only [Multiset.map_cons, Multiset.sum_cons]; clear * - hLY; omega
      exact ih (t ::ₘ S) Sc hS'_le hSC hn' hLX' hLY'

/-- Pair up a multiset into 2-element multisets, leaving at most 1 leftover element. -/
private lemma pair_multiset (m : Multiset ℕ) :
    ∃ P : Multiset (Multiset ℕ), P.join ≤ m ∧ (m - P.join).card ≤ 1 ∧
      ∀ t ∈ P, t.card = 2 := by
  suffices h : ∀ n : ℕ, ∀ m : Multiset ℕ, m.card = n →
      ∃ P : Multiset (Multiset ℕ), P.join ≤ m ∧ (m - P.join).card ≤ 1 ∧ ∀ t ∈ P, t.card = 2 by
    exact h m.card m rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hm
    by_cases hle1 : n ≤ 1
    · exact ⟨0, by simp, by simp [hm, hle1], by simp⟩
    · have hne : m ≠ 0 := Multiset.card_pos.mp (by omega)
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨a, ha⟩
      let m1 := m.erase a
      have hm1_card : m1.card = n - 1 := by rw [Multiset.card_erase_of_mem ha, hm, Nat.pred_eq_sub_one]
      have hne1 : m1 ≠ 0 := Multiset.card_pos.mp (by omega)
      rcases Multiset.exists_mem_of_ne_zero hne1 with ⟨b, hb⟩
      let m2 := m1.erase b
      have hm2_card : m2.card = n - 2 := by rw [Multiset.card_erase_of_mem hb, hm1_card, Nat.pred_eq_sub_one]; omega
      rcases ih (n - 2) (by omega) m2 hm2_card with ⟨P, hP_le, hP_rem, hP_c2⟩
      have hm_eq : ({a, b} : Multiset ℕ) + m2 = m := by
        have h1 : b ::ₘ m2 = m1 := Multiset.cons_erase hb
        have h2 : a ::ₘ m1 = m := Multiset.cons_erase ha
        rw [← h2, ← h1]; change (a ::ₘ b ::ₘ 0) + m2 = a ::ₘ b ::ₘ m2; simp only [Multiset.cons_add, zero_add]
      refine ⟨({a, b} : Multiset ℕ) ::ₘ P, ?_, ?_, ?_⟩
      · rw [Multiset.join_cons, ← hm_eq]; exact add_le_add le_rfl hP_le
      · rw [Multiset.join_cons, ← hm_eq, add_tsub_add_eq_tsub_left]; exact hP_rem
      · intro t ht; rcases Multiset.mem_cons.mp ht with rfl | htP
        · simp
        · exact hP_c2 t htP

/-- Partition a multiset `m` of integers `≥ 3` into even-sum chunks (`card ∈ {1, 2}`),
    leaving at most 1 leftover element. -/
private lemma even_chunks_of_multiset (m : Multiset ℕ) (hm3 : ∀ x ∈ m, 3 ≤ x) :
    ∃ C : Multiset (Multiset ℕ), C.join ≤ m ∧ (m - C.join).card ≤ 1 ∧
      (∀ t ∈ C, 1 ≤ t.card ∧ t.card ≤ 2 ∧ 2 ∣ t.sum ∧ ∀ x ∈ t, 3 ≤ x) := by
  let ev := m.filter (fun x => x % 2 = 0)
  let od := m.filter (fun x => x % 2 = 1)
  have hsplit : ev + od = m := by
    have h := Multiset.filter_add_not (fun x => x % 2 = 0) m
    have hnot : m.filter (fun x => ¬ x % 2 = 0) = od := by
      apply Multiset.filter_congr; intro x _; omega
    rw [hnot] at h; exact h
  rcases pair_multiset od with ⟨P, hP_le, hP_rem, hP_c2⟩
  let Ce := ev.map (fun x => ({x} : Multiset ℕ))
  have hCe_join : Ce.join = ev := by
    have hjoin_sing : ∀ s : Multiset ℕ, (s.map (fun x => ({x} : Multiset ℕ))).join = s := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih => simp [ih]
    exact hjoin_sing ev
  refine ⟨Ce + P, ?_, ?_, ?_⟩
  · rw [Multiset.join_add, hCe_join, ← hsplit]; exact add_le_add le_rfl hP_le
  · rw [Multiset.join_add, hCe_join, ← hsplit, add_tsub_add_eq_tsub_left]; exact hP_rem
  · intro t ht
    rcases Multiset.mem_add.mp ht with htE | htP
    · rcases Multiset.mem_map.mp htE with ⟨x, hx, rfl⟩
      rcases Multiset.mem_filter.mp hx with ⟨hxm, hxev⟩
      refine ⟨by simp, by simp, by simp; omega, fun y hy => ?_⟩
      rw [Multiset.mem_singleton.mp hy]; exact hm3 x hxm
    · have hc2 : t.card = 2 := hP_c2 t htP
      rcases Multiset.card_eq_two.mp hc2 with ⟨a, b, rfl⟩
      have hab_le : ({a, b} : Multiset ℕ) ≤ od :=
        le_trans (le_trans (by
          have h := Multiset.cons_erase htP
          rw [← h, Multiset.join_cons]; exact Multiset.le_add_right _ _) hP_le) le_rfl
      have ha_od : a ∈ od := Multiset.mem_of_le hab_le (by simp)
      have hb_od : b ∈ od := Multiset.mem_of_le hab_le (by simp)
      rcases Multiset.mem_filter.mp ha_od with ⟨ham, ha1⟩
      rcases Multiset.mem_filter.mp hb_od with ⟨hbm, hb1⟩
      refine ⟨by simp, by simp, by simp; omega, fun y hy => ?_⟩
      simp at hy
      rcases hy with rfl | rfl
      · exact hm3 _ ham
      · exact hm3 _ hbm

private lemma multiset_join_map_w (C : Multiset (Multiset ℕ)) :
    (C.map (fun t => t.sum + 2 * t.card)).sum = C.join.sum + 2 * C.join.card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.join_cons, Multiset.sum_add,
      Multiset.card_add, ih]
    omega

private lemma multiset_join_map_d (C : Multiset (Multiset ℕ))
    (hge : ∀ t ∈ C, 2 * t.card ≤ t.sum) :
    (C.map (fun t => t.sum - 2 * t.card)).sum + 2 * C.join.card = C.join.sum := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    have ht := hge t (Multiset.mem_cons_self _ _)
    have hs := ih (fun u hu => hge u (Multiset.mem_cons_of_mem hu))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.join_cons, Multiset.sum_add,
      Multiset.card_add]
    clear * - ht hs; omega

private lemma multiset_join_even_sum (C : Multiset (Multiset ℕ))
    (hev : ∀ t ∈ C, 2 ∣ t.sum) : 2 ∣ C.join.sum := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    rw [Multiset.join_cons, Multiset.sum_add]
    exact dvd_add (hev t (Multiset.mem_cons_self _ _)) (ih (fun u hu => hev u (Multiset.mem_cons_of_mem hu)))

private lemma multiset_join_le_join {s t : Multiset (Multiset ℕ)} (h : s ≤ t) : s.join ≤ t.join := by
  have heq := tsub_add_cancel_of_le h
  rw [← heq, Multiset.join_add]
  exact Multiset.le_add_left _ _

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma perm_swap_alg {d : ℕ} {x y z : Perm (Fin d)} (h : x * y * z = 1) :
    x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
  have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using h)
  have h2 : z⁻¹ * y⁻¹ = x := by
    have := congrArg Inv.inv h1
    simpa [mul_inv_rev] using this
  rw [mul_assoc, h2, inv_mul_cancel]

private lemma perm_swap_tr {d : ℕ} {x y z : Perm (Fin d)} (htr : Transitive x y z) :
    Transitive x⁻¹ z⁻¹ y⁻¹ := by
  have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
      Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
    rw [Subgroup.closure_le]
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({s⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({x⁻¹, z⁻¹, s⁻¹} : Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
        (Subgroup.subset_closure (by simp : s⁻¹ ∈ ({x⁻¹, s⁻¹, y⁻¹} : Set (Perm (Fin d)))))
  intro i j
  rcases htr i j with ⟨g, hg, hgj⟩
  exact ⟨g, hsub hg, hgj⟩

private lemma realizable_swap {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hfx], by rw [fullCycleType_inv, hfz],
    by rw [fullCycleType_inv, hfy], perm_swap_alg hxyz, perm_swap_tr htr⟩

private lemma base_cycle_one :
    ∃ (x y z : Perm (Fin 2)),
      x * y * z = 1 ∧ Transitive x y z ∧
      x = 1 ∧ y = swap (0 : Fin 2) 1 ∧ z = swap (0 : Fin 2) 1 ∧
      fullCycleType x = {1, 1} ∧ fullCycleType y = {2} ∧ fullCycleType z = {2} ∧
      oL y 0 = 2 ∧ oL y 1 = 2 ∧ oL z 0 = 2 ∧ oL z 1 = 2 := by
  have hsw_fct : fullCycleType (swap (0 : Fin 2) 1) = {2} := by
    have hnot : ¬ (1 : Perm (Fin 2)).SameCycle 0 1 := fun h => by
      exact absurd (h.eq_of_left rfl) (by decide)
    have h := fullCycleType_mul_swap (1 : Perm (Fin 2)) hnot
    have ho0 : oL (1 : Perm (Fin 2)) 0 = 1 := (oL_eq_one_iff 1 0).mpr rfl
    have ho1 : oL (1 : Perm (Fin 2)) 1 = 1 := (oL_eq_one_iff 1 1).mpr rfl
    rw [one_mul, ho0, ho1] at h
    have hf1 : fullCycleType (1 : Perm (Fin 2)) = {1, 1} := by simp [fullCycleType]
    rw [hf1] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    exact add_right_cancel (by simpa [add_comm] using h :
      fullCycleType (swap (0 : Fin 2) 1) + ({1} + {1}) = {2} + ({1} + {1}))
  have hoL_sw0 : oL (swap (0 : Fin 2) 1) 0 = 2 := by
    have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1 := ⟨1, by decide⟩
    have hset : orbSet (swap (0 : Fin 2) 1) 0 = Finset.univ := by
      ext w; fin_cases w
      · exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_orbSet.mpr (SameCycle.refl _ _)⟩
      · exact ⟨fun _ => Finset.mem_univ _, fun _ => mem_orbSet.mpr h01⟩
    simp [oL, hset]
  have hoL_sw1 : oL (swap (0 : Fin 2) 1) 1 = 2 := by
    have h01 : (swap (0 : Fin 2) 1).SameCycle 0 1 := ⟨1, by decide⟩
    rw [← oL_of_sameCycle h01, hoL_sw0]
  refine ⟨1, swap (0 : Fin 2) 1, swap (0 : Fin 2) 1, by simp, ?_, rfl, rfl, rfl, ?_, hsw_fct, hsw_fct,
    hoL_sw0, hoL_sw1, hoL_sw0, hoL_sw1⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨swap 0 1, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  · simp [fullCycleType]

/-- Subdividing an `(f1, f2)`-edge `u` adds a fresh white 2-vertex `{0, 1}` and black 2-vertex `{0, u''}`,
    increments both `f1` and `f2` by 1, and preserves `u''` as an `(f1 + 1, f2 + 1)`-edge. -/
private lemma lift_subdiv {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hnx : ¬ x.SameCycle u (y u)) :
    let u2 : Fin (d + 2) := u.succ.succ
    let yu2 : Fin (d + 2) := (y u).succ.succ
    let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
    let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
    let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
    let x' : Perm (Fin (d + 2)) := swap u2 1 * x0 * swap yu2 0
    let y' : Perm (Fin (d + 2)) := y0 * swap 0 1
    let z' : Perm (Fin (d + 2)) := (swap u2 1 * z0 * swap u2 1) * swap u2 0
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    oL x' u2 = oL x u + 1 ∧ oL x' yu2 = oL x (y u) + 1 ∧ ¬ x'.SameCycle u2 yu2 ∧
    y' u2 = yu2 ∧ oL y' u2 = oL y u ∧ ¬ y'.SameCycle 0 u2 ∧
    y' 0 = 1 ∧ y' 1 = 0 ∧ oL y' 0 = 2 ∧
    x'.SameCycle u2 1 ∧ x'.SameCycle yu2 0 ∧
    z' 0 = u2 ∧ z' u2 = 0 ∧ oL z' 0 = 2 := by
  intro u2 yu2 x0 y0 z0 x' y' z'
  have hu2_ne0 : u2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hu2_ne1 : u2 ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero u (Fin.succ_injective _ h)
  have hyu2_ne0 : yu2 ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
  have hyu2_ne1 : yu2 ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero (y u) (Fin.succ_injective _ h)
  have h01 : (0 : Fin (d + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hy0_0 : y0 0 = 0 := ext0_zero _
  have hy0_1 : y0 1 = 1 := by change ext0 (ext0 y) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hz0_0 : z0 0 = 0 := ext0_zero _
  have hz0_1 : z0 1 = 1 := by change ext0 (ext0 z) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hx0_0 : x0 0 = 0 := ext0_zero _
  have hx0_1 : x0 1 = 1 := by change ext0 (ext0 x) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ; rw [ext0_succ, ext0_zero]
  have hy0_u2 : y0 u2 = yu2 := by simp [y0, u2, yu2, ext0_succ]
  have hcomm_y : swap yu2 0 * y0 = y0 * swap u2 0 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0; simp [hy0_0, hy0_u2]
    · by_cases hvu : v = u2
      · subst hvu; simp [hy0_0, hy0_u2]
      · have hyv0 : y0 v ≠ 0 := fun h => hv0 (y0.injective (h.trans hy0_0.symm))
        have hyvu : y0 v ≠ yu2 := fun h => hvu (y0.injective (h.trans hy0_u2.symm))
        rw [swap_apply_of_ne_of_ne hvu hv0, swap_apply_of_ne_of_ne hyvu hyv0]
  have hsw1 : swap u2 0 * swap 0 1 * swap u2 1 = swap 0 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0
      rw [swap_apply_of_ne_of_ne hu2_ne0.symm h01, swap_apply_left,
        swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm]
    · by_cases hv1 : v = 1
      · subst hv1
        rw [swap_apply_right, swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1, swap_apply_left, swap_apply_right]
      · by_cases hvu : v = u2
        · subst hvu
          rw [swap_apply_left, swap_apply_right, swap_apply_right,
            swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
        · rw [swap_apply_of_ne_of_ne hvu hv1, swap_apply_of_ne_of_ne hv0 hv1,
            swap_apply_of_ne_of_ne hvu hv0]
  have hsw2 : swap 0 1 * swap u2 1 * swap u2 0 = swap u2 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0
      rw [swap_apply_right, swap_apply_left, swap_apply_right,
        swap_apply_of_ne_of_ne hu2_ne0.symm h01]
    · by_cases hv1 : v = 1
      · subst hv1
        rw [swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm, swap_apply_right,
          swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1]
      · by_cases hvu : v = u2
        · subst hvu
          rw [swap_apply_left, swap_apply_of_ne_of_ne hu2_ne0.symm h01, swap_apply_left,
            swap_apply_left]
        · rw [swap_apply_of_ne_of_ne hvu hv0, swap_apply_of_ne_of_ne hvu hv1,
            swap_apply_of_ne_of_ne hv0 hv1]
  have hcomm_z : swap 0 1 * z0 = z0 * swap 0 1 := by
    apply Equiv.ext; intro v
    simp only [Perm.mul_apply]
    by_cases hv0 : v = 0
    · subst hv0; simp [hz0_0, hz0_1]
    · by_cases hv1 : v = 1
      · subst hv1; simp [hz0_0, hz0_1]
      · have hzv0 : z0 v ≠ 0 := fun h => hv0 (z0.injective (h.trans hz0_0.symm))
        have hzv1 : z0 v ≠ 1 := fun h => hv1 (z0.injective (h.trans hz0_1.symm))
        rw [swap_apply_of_ne_of_ne hv0 hv1, swap_apply_of_ne_of_ne hzv0 hzv1]
  have hxyz0 : x0 * y0 * z0 = 1 := by
    simp only [x0, y0, z0, ← ext0_mul, hxyz, ext0_one]
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z'
        = swap u2 1 * x0 * (swap yu2 0 * y0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0 := by
            simp only [x', y', z']; group
      _ = swap u2 1 * x0 * (y0 * swap u2 0) * swap 0 1 * (swap u2 1 * z0 * swap u2 1) * swap u2 0 := by
            rw [hcomm_y]
      _ = swap u2 1 * x0 * y0 * (swap u2 0 * swap 0 1 * swap u2 1) * z0 * swap u2 1 * swap u2 0 := by
            group
      _ = swap u2 1 * x0 * y0 * (swap 0 1 * z0) * swap u2 1 * swap u2 0 := by
            rw [hsw1]; group
      _ = swap u2 1 * x0 * y0 * (z0 * swap 0 1) * swap u2 1 * swap u2 0 := by
            rw [hcomm_z]
      _ = swap u2 1 * (x0 * y0 * z0) * (swap 0 1 * swap u2 1 * swap u2 0) := by group
      _ = swap u2 1 * 1 * swap u2 1 := by rw [hxyz0, hsw2]
      _ = 1 := by simp
  -- Basic action values of y' and z'
  have hy'_0 : y' 0 = 1 := by simp [y', hy0_1]
  have hy'_1 : y' 1 = 0 := by simp [y', hy0_0]
  have hy'_u2 : y' u2 = yu2 := by
    simp only [y', Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne hu2_ne0 hu2_ne1, hy0_u2]
  have hz'_0 : z' 0 = u2 := by
    simp only [z', Perm.mul_apply]
    rw [swap_apply_right, swap_apply_left, hz0_1, swap_apply_right]
  have hz'_u2 : z' u2 = 0 := by
    simp only [z', Perm.mul_apply]
    rw [swap_apply_left, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0,
      swap_apply_of_ne_of_ne hu2_ne0.symm h01]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hxyz']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hy'G : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz'G : z' ∈ G := Subgroup.subset_closure (by simp)
    have hstep_y : ∀ a : Fin d, y' a.succ.succ = (y a).succ.succ := by
      intro a
      have ha0 : a.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have ha1 : a.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
      simp only [y', Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne ha0 ha1]; simp [y0, ext0_succ]
    have hstep_z : ∀ a : Fin d, ∃ g ∈ G, g a.succ.succ = (z a).succ.succ := by
      intro a
      by_cases hau : a = u
      · rw [hau]
        by_cases hzu : z u = u
        · exact ⟨1, G.one_mem, by rw [hzu]; rfl⟩
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz'G hy'G) hz'G, ?_⟩
          simp only [Perm.mul_apply]
          rw [show u.succ.succ = u2 from rfl, hz'_u2, hy'_0]
          have hz'_1 : z' 1 = (z u).succ.succ := by
            simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hu2_ne1.symm h01.symm, swap_apply_right]
            have hzu2 : z0 u2 = (z u).succ.succ := by simp [z0, u2, ext0_succ]
            rw [hzu2]
            have hne_u : (z u).succ.succ ≠ u2 := fun h =>
              hzu (Fin.succ_injective _ (Fin.succ_injective _ h))
            have hne_1 : (z u).succ.succ ≠ (1 : Fin (d + 2)) := fun h =>
              Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
            exact swap_apply_of_ne_of_ne hne_u hne_1
          exact hz'_1
      · have ha0 : a.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
        have ha1 : a.succ.succ ≠ (1 : Fin (d + 2)) := fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h)
        have hau2 : a.succ.succ ≠ u2 := fun h => hau (Fin.succ_injective _ (Fin.succ_injective _ h))
        have hza : z0 a.succ.succ = (z a).succ.succ := by simp [z0, ext0_succ]
        by_cases hza_u : z a = u
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hz'G hy'G) hz'G, ?_⟩
          simp only [Perm.mul_apply]
          have hz_a : z' a.succ.succ = 1 := by
            simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hau2 ha0,
              swap_apply_of_ne_of_ne hau2 ha1, hza, hza_u]
            exact swap_apply_left u2 1
          rw [hz_a, hy'_1, hz'_0, hza_u]
        · refine ⟨z', hz'G, ?_⟩
          simp only [z', Perm.mul_apply, swap_apply_of_ne_of_ne hau2 ha0,
            swap_apply_of_ne_of_ne hau2 ha1, hza]
          have hne_u : (z a).succ.succ ≠ u2 := fun h =>
            hza_u (Fin.succ_injective _ (Fin.succ_injective _ h))
          have hne_1 : (z a).succ.succ ≠ (1 : Fin (d + 2)) := fun h =>
            Fin.succ_ne_zero (z a) (Fin.succ_injective _ h)
          exact swap_apply_of_ne_of_ne hne_u hne_1
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ a : Fin d, ∃ g ∈ G, g a.succ.succ = (g0 a).succ.succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact ⟨y', hy'G, hstep_y a⟩
        · exact hstep_z a
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ.succ = a.succ.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ v : Fin (d + 2), ∃ g ∈ G, g 0 = v := by
      intro v
      refine Fin.cases ⟨1, G.one_mem, rfl⟩ (Fin.cases ⟨y', hy'G, hy'_0⟩ (fun a => ?_)) v
      rcases htr_yz u a with ⟨g0, hg0, hga⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgu⟩
      exact ⟨g * z', G.mul_mem hg hz'G, by rw [Perm.mul_apply, hz'_0, hgu, hga]⟩
    intro i j
    rcases hreach0 i with ⟨gi, hgi, hi⟩
    rcases hreach0 j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  -- Cycle types of y' and z'
  have hny01 : ¬ y0.SameCycle 0 1 := fun h => h01 (h.eq_of_left hy0_0)
  have hfy' : fullCycleType y' = fullCycleType y + {2} := by
    have h := fullCycleType_mul_swap y0 hny01
    have hfy0 : fullCycleType y0 = fullCycleType y + {1} + {1} := by
      simp [y0, ext0_fullCycleType]
    have ho0 : oL y0 0 = 1 := (oL_eq_one_iff y0 0).mpr hy0_0
    have ho1 : oL y0 1 = 1 := (oL_eq_one_iff y0 1).mpr hy0_1
    rw [hfy0, ho0, ho1] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    have hcancel : fullCycleType y' + ({1} + {1}) = (fullCycleType y + {2}) + ({1} + {1}) := by
      dsimp only [y']; rw [h]; abel
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    let zc := swap u2 1 * z0 * swap u2 1
    have hzc_u2 : zc u2 = u2 := by simp [zc, hz0_1]
    have hzc_0 : zc 0 = 0 := by
      simp [zc, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0]
    have hnz : ¬ zc.SameCycle u2 0 := fun h => hu2_ne0 (h.eq_of_left hzc_u2)
    have h := fullCycleType_mul_swap zc hnz
    have hfzc : fullCycleType zc = fullCycleType z + {1} + {1} := by
      have hconj : zc = swap u2 1 * z0 * (swap u2 1)⁻¹ := by simp [zc]
      rw [hconj, fullCycleType_conj]
      simp [z0, ext0_fullCycleType]
    have ho_u2 : oL zc u2 = 1 := (oL_eq_one_iff zc u2).mpr hzc_u2
    have ho_0 : oL zc 0 = 1 := (oL_eq_one_iff zc 0).mpr hzc_0
    rw [hfzc, ho_u2, ho_0] at h
    have hp : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp] at h
    have hcancel : fullCycleType z' + ({1} + {1}) = (fullCycleType z + {2}) + ({1} + {1}) := by
      dsimp only [z']; rw [show swap u2 1 * z0 * swap u2 1 = zc from rfl, h]; abel
    exact add_right_cancel hcancel
  -- Cycle type and orbits of x' = swap u2 1 * (x0 * swap yu2 0)
  let x1 := x0 * swap yu2 0
  have hnx0_yu : ¬ x0.SameCycle yu2 0 := fun h => hyu2_ne0 (h.symm.eq_of_left hx0_0).symm
  have hoL_x0_u2 : oL x0 u2 = oL x u := by simp [x0, u2, ext0_oL_succ]
  have hoL_x0_yu2 : oL x0 yu2 = oL x (y u) := by simp [x0, yu2, ext0_oL_succ]
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr hx0_0
  have hoL_x0_1 : oL x0 1 = 1 := (oL_eq_one_iff x0 1).mpr hx0_1
  have hnx0_u_yu : ¬ x0.SameCycle yu2 u2 := by
    intro hsc
    have h1 : (ext0 x).SameCycle (y u).succ u.succ := (ext0_sameCycle_succ (ext0 x) (y u).succ u.succ).mp hsc
    exact hnx ((ext0_sameCycle_succ x (y u) u).mp h1).symm
  have hnx0_0_u : ¬ x0.SameCycle 0 u2 := fun h => hu2_ne0 (h.eq_of_left hx0_0).symm
  have hnx0_yu_1 : ¬ x0.SameCycle yu2 1 := fun h => hyu2_ne1 (h.symm.eq_of_left hx0_1).symm
  have hnx0_0_1 : ¬ x0.SameCycle 0 1 := fun h => h01 (h.eq_of_left hx0_0)
  have hnx0_u_1 : ¬ x0.SameCycle u2 1 := fun h => hu2_ne1 (h.symm.eq_of_left hx0_1).symm
  have hnx1_u_1 : ¬ x1.SameCycle u2 1 := by
    rw [sameCycle_mul_swap_other x0 hnx0_u_yu hnx0_0_u]; exact hnx0_u_1
  have hoL_x1_u2 : oL x1 u2 = oL x u := by
    rw [oL_mul_swap_other x0 hnx0_u_yu hnx0_0_u, hoL_x0_u2]
  have hoL_x1_1 : oL x1 1 = 1 := by
    rw [oL_mul_swap_other x0 hnx0_yu_1 hnx0_0_1, hoL_x0_1]
  have hoL_x1_yu2 : oL x1 yu2 = oL x (y u) + 1 := by
    rw [oL_mul_swap_left x0 hnx0_yu, hoL_x0_yu2, hoL_x0_0]
  have hfx1 : fullCycleType x1 + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} + {1} := by
    have h := fullCycleType_mul_swap x0 hnx0_yu
    have hfx0 : fullCycleType x0 = fullCycleType x + {1} + {1} := by simp [x0, ext0_fullCycleType]
    rw [hfx0, hoL_x0_yu2, hoL_x0_0] at h
    have hp : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hp] at h
    have hc : (fullCycleType x1 + {oL x (y u)}) + {1} =
        (fullCycleType x + {oL x (y u) + 1} + {1}) + {1} := by
      calc (fullCycleType x1 + {oL x (y u)}) + {1}
          = fullCycleType x1 + ({oL x (y u)} + {1}) := by abel
        _ = fullCycleType x + {1} + {1} + {oL x (y u) + 1} := h
        _ = (fullCycleType x + {oL x (y u) + 1} + {1}) + {1} := by abel
    exact add_right_cancel hc
  -- Notice x' = swap u2 1 * x1 = swap u2 1 * (x1 * swap u2 1) * (swap u2 1)⁻¹!
  have hx'_conj : x' = swap u2 1 * (x1 * swap u2 1) * (swap u2 1)⁻¹ := by
    simp [x', x1, mul_assoc]
  have hfx' : fullCycleType x' + {oL x u, oL x (y u)} =
      fullCycleType x + {oL x u + 1, oL x (y u) + 1} := by
    rw [hx'_conj, fullCycleType_conj]
    have h := fullCycleType_mul_swap x1 hnx1_u_1
    rw [hoL_x1_u2, hoL_x1_1] at h
    have hp1 : ({oL x u, 1} : Multiset ℕ) = {oL x u} + {1} := rfl
    have hp2 : ({oL x u, oL x (y u)} : Multiset ℕ) = {oL x u} + {oL x (y u)} := rfl
    have hp3 : ({oL x u + 1, oL x (y u) + 1} : Multiset ℕ) = {oL x u + 1} + {oL x (y u) + 1} := rfl
    rw [hp1] at h; rw [hp2, hp3]
    have hc : (fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)}) + {1} =
        (fullCycleType x + {oL x u + 1} + {oL x (y u) + 1}) + {1} := by
      calc (fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)}) + {1}
          = (fullCycleType (x1 * swap u2 1) + ({oL x u} + {1})) + {oL x (y u)} := by abel
        _ = (fullCycleType x1 + {oL x u + 1}) + {oL x (y u)} := by rw [h]
        _ = (fullCycleType x1 + {oL x (y u)}) + {oL x u + 1} := by abel
        _ = (fullCycleType x + {oL x (y u) + 1} + {1}) + {oL x u + 1} := by rw [hfx1]
        _ = (fullCycleType x + {oL x u + 1} + {oL x (y u) + 1}) + {1} := by abel
    have hc' : fullCycleType (x1 * swap u2 1) + {oL x u} + {oL x (y u)} =
        fullCycleType x + {oL x u + 1} + {oL x (y u) + 1} := add_right_cancel hc
    simpa [add_assoc] using hc'
  -- Orbits of x' at u2, 1, yu2, 0
  have hsc_x'_iff : ∀ a b : Fin (d + 2),
      x'.SameCycle a b ↔ (x1 * swap u2 1).SameCycle (swap u2 1 a) (swap u2 1 b) := by
    intro a b
    rw [hx'_conj]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [conj_zpow, Perm.mul_apply, Perm.mul_apply] at hn
      have h1 := congrArg (swap u2 1) hn
      simpa using h1
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [conj_zpow, Perm.mul_apply, Perm.mul_apply]
      simpa using congrArg (swap u2 1) hn
  have hoL_x'_eq : ∀ a : Fin (d + 2), oL x' a = oL (x1 * swap u2 1) (swap u2 1 a) := by
    intro a
    simp only [oL]
    refine Finset.card_bij (fun b _ => swap u2 1 b) ?_ ?_ ?_
    · intro b hb; rw [mem_orbSet] at hb ⊢; exact (hsc_x'_iff a b).mp hb
    · intro b1 _ b2 _ h; exact (swap u2 1).injective h
    · intro b hb; refine ⟨swap u2 1 b, ?_, by simp⟩
      rw [mem_orbSet] at hb ⊢; exact (hsc_x'_iff a (swap u2 1 b)).mpr (by simpa using hb)
  have hsc_x'_u2_1 : x'.SameCycle u2 1 := by
    rw [hsc_x'_iff, swap_apply_left, swap_apply_right]
    exact ((sameCycle_mul_swap x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).symm
  have hoL_x'_u2 : oL x' u2 = oL x u + 1 := by
    rw [oL_of_sameCycle hsc_x'_u2_1, hoL_x'_eq, swap_apply_right,
      oL_mul_swap_left x1 hnx1_u_1, hoL_x1_u2, hoL_x1_1]
  have hnx1_u_yu : ¬ x1.SameCycle u2 yu2 := by
    rw [sameCycle_mul_swap_other x0 hnx0_u_yu hnx0_0_u]
    exact fun h => hnx0_u_yu h.symm
  have hnx1_1_yu : ¬ x1.SameCycle 1 yu2 := by
    rw [sameCycle_mul_swap_other x0 hnx0_yu_1 hnx0_0_1]
    exact fun h => hnx0_yu_1 h.symm
  have hsw_yu2 : swap u2 1 yu2 = yu2 := by
    have hne : yu2 ≠ u2 := fun h => hnx0_u_yu (h ▸ SameCycle.refl _ _)
    exact swap_apply_of_ne_of_ne hne hyu2_ne1
  have hsw_0 : swap u2 1 0 = 0 := swap_apply_of_ne_of_ne hu2_ne0.symm h01
  have hoL_x'_yu2 : oL x' yu2 = oL x (y u) + 1 := by
    rw [hoL_x'_eq, hsw_yu2, oL_mul_swap_other x1 hnx1_u_yu hnx1_1_yu, hoL_x1_yu2]
  have hnx'_u2_yu2 : ¬ x'.SameCycle u2 yu2 := by
    rw [hsc_x'_iff, swap_apply_left, hsw_yu2]
    intro hsc
    have h1 := ((sameCycle_mul_swap x1 hnx1_u_1 1).mpr (Or.inr (SameCycle.refl _ 1))).trans hsc
    rcases (sameCycle_mul_swap x1 hnx1_u_1 yu2).mp h1 with h | h
    · exact hnx1_u_yu h
    · exact hnx1_1_yu h
  have hsc_x'_yu2_0 : x'.SameCycle yu2 0 := by
    rw [hsc_x'_iff, hsw_yu2, hsw_0, sameCycle_mul_swap_other x1 hnx1_u_yu hnx1_1_yu]
    exact (sameCycle_mul_swap x0 hnx0_yu 0).mpr (Or.inr (SameCycle.refl _ 0))
  -- Orbits of y' at u2, 0 and z' at 0
  have hny0_0_u2 : ¬ y0.SameCycle 0 u2 := fun h => hu2_ne0 (h.eq_of_left hy0_0).symm
  have hny0_1_u2 : ¬ y0.SameCycle 1 u2 := fun h => hu2_ne1 (h.eq_of_left hy0_1).symm
  have hoL_y'_u2 : oL y' u2 = oL y u := by
    rw [oL_mul_swap_other y0 hny0_0_u2 hny0_1_u2]; simp [y0, u2, ext0_oL_succ]
  have hny'_0_u2 : ¬ y'.SameCycle 0 u2 := by
    intro hsc
    rcases (sameCycle_mul_swap y0 hny01 u2).mp hsc with h | h
    · exact hny0_0_u2 h
    · exact hny0_1_u2 h
  have hoL_y'_0 : oL y' 0 = 2 := by
    rw [oL_mul_swap_left y0 hny01, (oL_eq_one_iff y0 0).mpr hy0_0, (oL_eq_one_iff y0 1).mpr hy0_1]
  have hoL_z'_0 : oL z' 0 = 2 := by
    let zc := swap u2 1 * z0 * swap u2 1
    have hzc_u2 : zc u2 = u2 := by simp [zc, hz0_1]
    have hzc_0 : zc 0 = 0 := by simp [zc, swap_apply_of_ne_of_ne hu2_ne0.symm h01, hz0_0]
    have hnz : ¬ zc.SameCycle u2 0 := fun h => hu2_ne0 (h.eq_of_left hzc_u2)
    have hsc0 : z'.SameCycle u2 0 := (sameCycle_mul_swap zc hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
    rw [← oL_of_sameCycle hsc0, oL_mul_swap_left zc hnz,
      (oL_eq_one_iff zc u2).mpr hzc_u2, (oL_eq_one_iff zc 0).mpr hzc_0]
  exact ⟨hxyz', htr', hfx', hfy', hfz', hoL_x'_u2, hoL_x'_yu2, hnx'_u2_yu2,
    hy'_u2, hoL_y'_u2, hny'_0_u2, hy'_0, hy'_1, hoL_y'_0,
    hsc_x'_u2_1, hsc_x'_yu2_0, hz'_0, hz'_u2, hoL_z'_0⟩

/-- A cycle-edge map that also tracks the degree `w₀` of the white vertex at `u`. -/
private def HasCycleEdgeAt (d f₁ f₂ s w₀ : ℕ) (b_rem c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = w₀ ::ₘ b_rem ∧ fullCycleType z = c ∧
    oL y u = w₀ ∧ oL x u = f₁ ∧ oL x (y u) = f₂ ∧ ¬ x.SameCycle u (y u)

/-- Glue a multi-tree `T` onto the tracked white vertex `u` (on Face 2) of a `HasCycleEdgeAt` map. -/
private lemma glue_cycleEdgeAt_multiTree {d₁ d₂ f₁ f₂ s w₀ w_T k_T : ℕ}
    {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk : (w_T ::ₘ b₂_rem).card + c₂.card - 1 = k_T)
    (h1 : HasCycleEdgeAt d₁ f₁ f₂ s w₀ b₁_rem c₁)
    (h2 : HasMultiTree d₂ (w_T ::ₘ b₂_rem) c₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = f₁ ::ₘ (f₂ + k_T) ::ₘ Multiset.replicate (s + (d₂ - k_T)) 1 ∧
      fullCycleType y = (w₀ + w_T) ::ₘ (b₁_rem + b₂_rem) ∧
      fullCycleType z = c₁ + c₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, _, hxyu₁, _⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  rw [hk] at hgoL₂ hfx₂
  have hw_mem : w_T ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw_mem with ⟨v₂0, hv₂0⟩
  rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w_T := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k_T := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v₂)
  have hfy' : fullCycleType y' = (w₀ + w_T) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have hp : ({w₀, w_T} : Multiset ℕ) = {w₀} + {w_T} := rfl
    rw [hp] at h
    have hc : fullCycleType y' + ({w₀} + {w_T}) = ((w₀ + w_T) ::ₘ (b₁_rem + b₂_rem)) + ({w₀} + {w_T}) := by
      rw [h]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = f₁ ::ₘ (f₂ + k_T) ::ₘ Multiset.replicate (s + (d₂ - k_T)) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxyu₁, hxv₂] at h
    have hp : ({f₂, k_T} : Multiset ℕ) = {f₂} + {k_T} := rfl
    rw [hp] at h
    have hc : fullCycleType x' + ({f₂} + {k_T}) =
        (f₁ ::ₘ (f₂ + k_T) ::ₘ Multiset.replicate (s + (d₂ - k_T)) 1) + ({f₂} + {k_T}) := by
      rw [h, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Bundle-2 WB engine: glue `T₁` at white dart 0 (Face 1) and `T₂` at black dart 1 (Face 2)
    of `base_cycle_one`, yielding `a = {k1 + 1, k2 + 1, 1^(s1 + s2)}`, `b = (w1 + 2) ::ₘ (b1 + b2)`,
    `c = (v2 + 2) ::ₘ (c1 + c2)`. -/
private lemma glue_bundle2_WB {d₁ d₂ w₁ v₂ k₁ k₂ : ℕ}
    {b₁ b₂ c₁ c₂ : Multiset ℕ}
    (hk₁ : (w₁ ::ₘ b₁).card + c₁.card - 1 = k₁)
    (hk₂ : (v₂ ::ₘ c₂).card + b₂.card - 1 = k₂)
    (hT₁ : HasMultiTree d₁ (w₁ ::ₘ b₁) c₁)
    (hT₂ : HasMultiTree d₂ (v₂ ::ₘ c₂) b₂) :
    ∃ x y z : Perm (Fin (2 + d₁ + d₂)),
      fullCycleType x = (k₁ + 1) ::ₘ (k₂ + 1) ::ₘ Multiset.replicate ((d₁ - k₁) + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₁ + 2) ::ₘ (b₁ + b₂) ∧
      fullCycleType z = (v₂ + 2) ::ₘ (c₁ + c₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases base_cycle_one with ⟨x0, y0, z0, hxyz0, htr0, hx0, hy0, hz0, hfx0, hfy0, hfz0, hoL_y0_0, _, _, hoL_z0_1⟩
  rcases hT₁ with ⟨x₁, y₁, z₁, g₁, hxyz₁, htr₁, hgoL₁, hfx₁, hfy₁, hfz₁, hyf₁, _⟩
  rw [hk₁] at hgoL₁ hfx₁
  have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw₁_mem with ⟨v₁0, hv₁0⟩
  rcases hyf₁ v₁0 with ⟨v₁, hyv₁_sc, hxv₁_sc⟩
  have hyv₁ : oL y₁ v₁ = w₁ := by rw [← oL_of_sameCycle hyv₁_sc, hv₁0]
  have hxv₁ : oL x₁ (y₁ v₁) = k₁ := by rw [← oL_of_sameCycle hxv₁_sc, hgoL₁]
  -- Step 1: glue T1 at white dart 0 of base_cycle_one (y0 0 = 1, x0 1 = 1)
  let i₁ : Fin (2 + d₁) := finSumFinEquiv (Sum.inl (0 : Fin 2))
  let i₂ : Fin (2 + d₁) := finSumFinEquiv (Sum.inr v₁)
  let j₁ : Fin (2 + d₁) := finSumFinEquiv (Sum.inl (y0 0))
  let j₂ : Fin (2 + d₁) := finSumFinEquiv (Sum.inr (y₁ v₁))
  let xm := permSum x0 x₁ * swap j₁ j₂
  let ym := permSum y0 y₁ * swap i₁ i₂
  let zm := permSum z0 z₁
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz0 hxyz₁ 0 v₁
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz0 hxyz₁ htr0 htr₁ 0 v₁
  have hnot_ym : ¬ (permSum y0 y₁).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y0 y₁ 0 v₁
  have hnot_xm : ¬ (permSum x0 x₁).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x0 x₁ (y0 0) (y₁ v₁)
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr (by simp [hx0])
  have hoL_x0_1 : oL x0 1 = 1 := (oL_eq_one_iff x0 1).mpr (by simp [hx0])
  have hy0_0 : y0 0 = 1 := by simp [hy0]
  have hfxm : fullCycleType xm = (k₁ + 1) ::ₘ 1 ::ₘ Multiset.replicate (d₁ - k₁) 1 := by
    have h := fullCycleType_mul_swap (permSum x0 x₁) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx0, hfx₁, hy0_0, hoL_x0_1, hxv₁] at h
    have hp1 : ({1, k₁} : Multiset ℕ) = {1} + {k₁} := rfl
    have hp2 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    rw [hp1, hp2] at h
    have hc : fullCycleType xm + ({1} + {k₁}) =
        ((k₁ + 1) ::ₘ 1 ::ₘ Multiset.replicate (d₁ - k₁) 1) + ({1} + {k₁}) := by
      rw [h, show 1 + k₁ = k₁ + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = (w₁ + 2) ::ₘ b₁ := by
    have h := fullCycleType_mul_swap (permSum y0 y₁) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy0, hfy₁, hoL_y0_0, hyv₁] at h
    have hp : ({2, w₁} : Multiset ℕ) = {2} + {w₁} := rfl
    rw [hp] at h
    have hc : fullCycleType ym + ({2} + {w₁}) = ((w₁ + 2) ::ₘ b₁) + ({2} + {w₁}) := by
      rw [h, show 2 + w₁ = w₁ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = 2 ::ₘ c₁ := by
    rw [show zm = permSum z0 z₁ from rfl, permSum_fullCycleType, hfz0, hfz₁]
    simp only [← Multiset.singleton_add]
  -- Step 2: color-swap (xm⁻¹, zm⁻¹, ym⁻¹), then glue T2 at white dart (inl 1) (where zm⁻¹ (inl 1) = inl 0 -> Face 2 of length 1!)
  let u_m : Fin (2 + d₁) := finSumFinEquiv (Sum.inl (1 : Fin 2))
  have hzm_inv_u : zm⁻¹ u_m = finSumFinEquiv (Sum.inl (0 : Fin 2)) := by
    have h1 : zm (finSumFinEquiv (Sum.inl (0 : Fin 2))) = u_m := by
      change permSum z0 z₁ (finSumFinEquiv (Sum.inl 0)) = finSumFinEquiv (Sum.inl 1)
      rw [permSum_inl]; simp [hz0]
    exact (Perm.inv_eq_iff_eq).mpr h1.symm
  have hoL_zm_u : oL zm⁻¹ u_m = 2 := by rw [oL_inv, permSum_oL_inl, hoL_z0_1]
  have hnxm_0 : oL xm⁻¹ (zm⁻¹ u_m) = 1 := by
    rw [hzm_inv_u, oL_inv]
    have h1 : ¬ (permSum x0 x₁).SameCycle j₁ (finSumFinEquiv (Sum.inl 0)) := by
      rw [permSum_sameCycle_inl, hy0_0]
      intro hsc; exact absurd (hsc.eq_of_left (by simp [hx0] : x0 1 = 1)) (by decide)
    have h2 : ¬ (permSum x0 x₁).SameCycle j₂ (finSumFinEquiv (Sum.inl 0)) := fun h =>
      permSum_not_sameCycle_lr x0 x₁ 0 (y₁ v₁) h.symm
    rw [oL_mul_swap_other (permSum x0 x₁) h1 h2, permSum_oL_inl, hoL_x0_0]
  have h_edge_m : HasCycleEdgeAt (2 + d₁) (k₁ + 1) 1 (d₁ - k₁) 2 c₁ ((w₁ + 2) ::ₘ b₁) := by
    refine ⟨xm⁻¹, zm⁻¹, ym⁻¹, u_m, perm_swap_alg hxyzm, perm_swap_tr htrm,
      by rw [fullCycleType_inv, hfxm], by rw [fullCycleType_inv, hfzm],
      by rw [fullCycleType_inv, hfym], hoL_zm_u, ?_, hnxm_0, ?_⟩
    · rw [oL_inv]
      have hu_j1 : u_m = j₁ := by simp [u_m, j₁, hy0_0]
      rw [hu_j1, oL_mul_swap_left (permSum x0 x₁) hnot_xm, permSum_oL_inl, permSum_oL_inr,
        hy0_0, hoL_x0_1, hxv₁, add_comm]
    · rw [hzm_inv_u, sameCycle_inv_iff]
      have hu_j1 : u_m = j₁ := by simp [u_m, j₁, hy0_0]
      rw [hu_j1]
      intro hsc
      rcases (sameCycle_mul_swap (permSum x0 x₁) hnot_xm _).mp hsc with h | h
      · rw [permSum_sameCycle_inl, hy0_0] at h
        exact absurd (h.eq_of_left (by simp [hx0] : x0 1 = 1)) (by decide)
      · exact permSum_not_sameCycle_lr x0 x₁ 0 (y₁ v₁) h.symm
  have hres := glue_cycleEdgeAt_multiTree hk₂ h_edge_m hT₂
  rcases realizable_swap hres with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 1 + k₂ = k₂ + 1 by omega]
  · rw [hfy]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, show 2 + v₂ = v₂ + 2 by omega]

/-- C4 WW engine (`L2_WW33`): glue `T₁` at white dart 0 (Face 1) and `T₂` at white dart 2 (Face 2)
    of `base_cycle 2`, yielding `a = {k1 + 2, k2 + 2, 1^(s1 + s2)}`, `b = (w1 + 2) ::ₘ (w2 + 2) ::ₘ (b1 + b2)`,
    `c = 2 ::ₘ 2 ::ₘ (c1 + c2)`. -/
private lemma glue_baseCycle2_WW {d₁ d₂ w₁ w₂ k₁ k₂ : ℕ}
    {b₁ b₂ c₁ c₂ : Multiset ℕ}
    (hk₁ : (w₁ ::ₘ b₁).card + c₁.card - 1 = k₁)
    (hk₂ : (w₂ ::ₘ b₂).card + c₂.card - 1 = k₂)
    (hT₁ : HasMultiTree d₁ (w₁ ::ₘ b₁) c₁)
    (hT₂ : HasMultiTree d₂ (w₂ ::ₘ b₂) c₂) :
    ∃ x y z : Perm (Fin (4 + d₁ + d₂)),
      fullCycleType x = (k₁ + 2) ::ₘ (k₂ + 2) ::ₘ Multiset.replicate ((d₁ - k₁) + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₁ + 2) ::ₘ (w₂ + 2) ::ₘ (b₁ + b₂) ∧
      fullCycleType z = 2 ::ₘ 2 ::ₘ (c₁ + c₂) ∧
      x * y * z = 1 ∧ Transitive x y z := by
  -- Build base_cycle 2 from base_cycle_one + lift_subdiv at u = 0!
  rcases base_cycle_one with ⟨x0, y0, z0, hxyz0, htr0, hx0, hy0, _, hfx0, hfy0, hfz0, hoL_y0_0, _, _, _⟩
  have hnx0 : ¬ x0.SameCycle 0 (y0 0) := by
    rw [show y0 0 = 1 by simp [hy0]]
    intro h; exact absurd (h.eq_of_left (by simp [hx0] : x0 0 = 0)) (by decide)
  let u2 : Fin 4 := (0 : Fin 2).succ.succ
  let yu2 : Fin 4 := (y0 0).succ.succ
  let x2 : Perm (Fin 4) := swap u2 1 * ext0 (ext0 x0) * swap yu2 0
  let y2 : Perm (Fin 4) := ext0 (ext0 y0) * swap 0 1
  let z2 : Perm (Fin 4) := (swap u2 1 * ext0 (ext0 z0) * swap u2 1) * swap u2 0
  rcases lift_subdiv hxyz0 htr0 (0 : Fin 2) hnx0 with
    ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hoL_x2_u2, hoL_x2_yu2, hnx2_u2_yu2,
     hy2_u2, hoL_y2_u2, hny2_0_u2, hy2_0, _, hoL_y2_0, hsc_x2_u2_1, _, _, _, _⟩
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr (by simp [hx0])
  have hoL_x0_y0 : oL x0 (y0 0) = 1 := (oL_eq_one_iff x0 (y0 0)).mpr (by simp [hx0])
  have hfx2_eq : fullCycleType x2 = 2 ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by
    have h : fullCycleType x2 + {oL x0 0, oL x0 (y0 0)} =
        fullCycleType x0 + {oL x0 0 + 1, oL x0 (y0 0) + 1} := hfx2
    rw [hoL_x0_0, hoL_x0_y0, hfx0] at h
    have hp1 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    have hp2 : ({2, 2} : Multiset ℕ) = {2} + {2} := rfl
    rw [hp1, hp2] at h
    exact add_right_cancel (by simpa [add_comm] using h :
      fullCycleType x2 + ({1} + {1}) = (2 ::ₘ 2 ::ₘ Multiset.replicate 0 1) + ({1} + {1}))
  have hfy2_eq : fullCycleType y2 = 2 ::ₘ 2 ::ₘ 0 := by
    have h : fullCycleType y2 = fullCycleType y0 + {2} := hfy2
    rw [h, hfy0]; rfl
  have hfz2_eq : fullCycleType z2 = 2 ::ₘ 2 ::ₘ 0 := by
    have h : fullCycleType z2 = fullCycleType z0 + {2} := hfz2
    rw [h, hfz0]; rfl
  -- Step 1: glue T1 at white dart 0 of base_cycle 2 (y2 0 = 1, on Face 1 of length 2!)
  rcases hT₁ with ⟨x₁, y₁, z₁, g₁, hxyz₁, htr₁, hgoL₁, hfx₁, hfy₁, hfz₁, hyf₁, _⟩
  rw [hk₁] at hgoL₁ hfx₁
  have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw₁_mem with ⟨v₁0, hv₁0⟩
  rcases hyf₁ v₁0 with ⟨v₁, hyv₁_sc, hxv₁_sc⟩
  have hyv₁ : oL y₁ v₁ = w₁ := by rw [← oL_of_sameCycle hyv₁_sc, hv₁0]
  have hxv₁ : oL x₁ (y₁ v₁) = k₁ := by rw [← oL_of_sameCycle hxv₁_sc, hgoL₁]
  let i₁ : Fin (4 + d₁) := finSumFinEquiv (Sum.inl (0 : Fin 4))
  let i₂ : Fin (4 + d₁) := finSumFinEquiv (Sum.inr v₁)
  let j₁ : Fin (4 + d₁) := finSumFinEquiv (Sum.inl (y2 0))
  let j₂ : Fin (4 + d₁) := finSumFinEquiv (Sum.inr (y₁ v₁))
  let xm := permSum x2 x₁ * swap j₁ j₂
  let ym := permSum y2 y₁ * swap i₁ i₂
  let zm := permSum z2 z₁
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz2 hxyz₁ 0 v₁
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz2 hxyz₁ htr2 htr₁ 0 v₁
  have hnot_ym : ¬ (permSum y2 y₁).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y2 y₁ 0 v₁
  have hnot_xm : ¬ (permSum x2 x₁).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x2 x₁ (y2 0) (y₁ v₁)
  have hoL_x2_1 : oL x2 (y2 0) = 2 := by
    rw [hy2_0, ← oL_of_sameCycle hsc_x2_u2_1, hoL_x2_u2, hoL_x0_0]
  have hfxm : fullCycleType xm = (k₁ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - k₁) 1 := by
    have h := fullCycleType_mul_swap (permSum x2 x₁) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx2_eq, hfx₁, hoL_x2_1, hxv₁] at h
    have hp : ({2, k₁} : Multiset ℕ) = {2} + {k₁} := rfl
    rw [hp] at h
    have hc : fullCycleType xm + ({2} + {k₁}) =
        ((k₁ + 2) ::ₘ 2 ::ₘ Multiset.replicate (d₁ - k₁) 1) + ({2} + {k₁}) := by
      rw [h, show 2 + k₁ = k₁ + 2 by omega]; simp only [Multiset.replicate_zero, ← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = 2 ::ₘ (w₁ + 2) ::ₘ b₁ := by
    have h := fullCycleType_mul_swap (permSum y2 y₁) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy2_eq, hfy₁, hoL_y2_0, hyv₁] at h
    have hp : ({2, w₁} : Multiset ℕ) = {2} + {w₁} := rfl
    rw [hp] at h
    have hc : fullCycleType ym + ({2} + {w₁}) = (2 ::ₘ (w₁ + 2) ::ₘ b₁) + ({2} + {w₁}) := by
      rw [h, show 2 + w₁ = w₁ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = 2 ::ₘ 2 ::ₘ c₁ := by
    rw [show zm = permSum z2 z₁ from rfl, permSum_fullCycleType, hfz2_eq, hfz₁]
    simp only [← Multiset.singleton_add]; abel
  -- Step 2: u2 stays untouched at white deg 2 on Face 2 -> glue T2 via glue_cycleEdgeAt_multiTree!
  let u_m : Fin (4 + d₁) := finSumFinEquiv (Sum.inl u2)
  have hny_u2 : ¬ (permSum y2 y₁).SameCycle i₁ u_m := by
    rw [permSum_sameCycle_inl]; exact hny2_0_u2
  have hny_u2_2 : ¬ (permSum y2 y₁).SameCycle i₂ u_m := fun h =>
    permSum_not_sameCycle_lr y2 y₁ u2 v₁ h.symm
  have hym_u2 : ym u_m = finSumFinEquiv (Sum.inl yu2) := by
    have hne1 : u_m ≠ i₁ := fun h => hny_u2 (h ▸ SameCycle.refl _ _)
    have hne2 : u_m ≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _)
    change permSum y2 y₁ (swap i₁ i₂ u_m) = finSumFinEquiv (Sum.inl yu2)
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl, hy2_u2]
  have hnx_yu2_1 : ¬ (permSum x2 x₁).SameCycle j₁ (ym u_m) := by
    rw [hym_u2, permSum_sameCycle_inl, hy2_0]
    exact fun h => hnx2_u2_yu2 (hsc_x2_u2_1.trans h)
  have hnx_yu2_2 : ¬ (permSum x2 x₁).SameCycle j₂ (ym u_m) := by
    rw [hym_u2]; exact fun h => permSum_not_sameCycle_lr x2 x₁ yu2 (y₁ v₁) h.symm
  have h_edge_m : HasCycleEdgeAt (4 + d₁) (k₁ + 2) 2 (d₁ - k₁) 2 ((w₁ + 2) ::ₘ b₁) (2 ::ₘ 2 ::ₘ c₁) := by
    refine ⟨xm, ym, zm, u_m, hxyzm, htrm, hfxm, hfym, hfzm, ?_, ?_, ?_, ?_⟩
    · rw [oL_mul_swap_other (permSum y2 y₁) hny_u2 hny_u2_2, permSum_oL_inl, hoL_y2_u2, hoL_y0_0]
    · have hsc : xm.SameCycle j₁ u_m :=
        (sameCycle_mul_swap (permSum x2 x₁) hnot_xm u_m).mpr
          (Or.inl ((permSum_sameCycle_inl x2 x₁ (y2 0) u2).mpr (by rw [hy2_0]; exact hsc_x2_u2_1.symm)))
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum x2 x₁) hnot_xm,
        permSum_oL_inl, permSum_oL_inr, hoL_x2_1, hxv₁]; omega
    · rw [oL_mul_swap_other (permSum x2 x₁) hnx_yu2_1 hnx_yu2_2, hym_u2,
        permSum_oL_inl, hoL_x2_yu2, hoL_x0_y0]
    · intro hsc
      have hsc1 : xm.SameCycle j₁ u_m :=
        (sameCycle_mul_swap (permSum x2 x₁) hnot_xm u_m).mpr
          (Or.inl ((permSum_sameCycle_inl x2 x₁ (y2 0) u2).mpr (by rw [hy2_0]; exact hsc_x2_u2_1.symm)))
      rcases (sameCycle_mul_swap (permSum x2 x₁) hnot_xm (ym u_m)).mp (hsc1.trans hsc) with h | h
      · exact hnx_yu2_1 h
      · exact hnx_yu2_2 h
  rcases glue_cycleEdgeAt_multiTree hk₂ h_edge_m hT₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 2 + k₂ = k₂ + 2 by omega]
  · rw [hfy, show 2 + w₂ = w₂ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz]; simp only [← Multiset.singleton_add]; abel

/-! ### Section 2: `1tree_cycle` (`p < q`, enough 2s in `b` and `c`) -/

private lemma exists_odd_mem_of_gcd_one {m : Multiset ℕ} (hgcd : m.gcd = 1) :
    ∃ w ∈ m, ¬ 2 ∣ w := by
  by_contra h
  push Not at h
  have hdvd : 2 ∣ m.gcd := Multiset.dvd_gcd.mpr h
  rw [hgcd] at hdvd
  omega

/-- Decompose `a` with `Branch d a`, `5 ≤ a.card`, `(a.filter (2 ≤ ·)).card = 2`, `2 ∉ a`
    into `a = p ::ₘ q ::ₘ replicate s 1` with `3 ≤ p ≤ q` and `3 ≤ s`. -/
private lemma decompose_a_r2 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha5 : 5 ≤ a.card) (hr2 : (a.filter (2 ≤ ·)).card = 2) (h2a : 2 ∉ a) :
    ∃ p q s : ℕ,
      3 ≤ p ∧ p ≤ q ∧ 3 ≤ s ∧ a.card = s + 2 ∧ p + q + s = d ∧
      a = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
  have hpart := Multiset.filter_add_not (2 ≤ ·) a
  have h1s : a.filter (fun n => ¬ 2 ≤ n) = Multiset.replicate (a.filter (fun n => ¬ 2 ≤ n)).card 1 :=
    multiset_eq_replicate_of_all_eq (fun x hx => by
      rw [Multiset.mem_filter] at hx
      have := ha.1 x hx.1; omega)
  have hge2_card : (a.filter (2 ≤ ·)).card = 2 := hr2
  rcases Multiset.card_eq_two.mp hge2_card with ⟨p0, q0, hpair⟩
  have hp0_mem : p0 ∈ a.filter (2 ≤ ·) := by rw [hpair]; exact Multiset.mem_cons_self _ _
  have hq0_mem : q0 ∈ a.filter (2 ≤ ·) := by rw [hpair]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
  rw [Multiset.mem_filter] at hp0_mem hq0_mem
  have hp0_ge3 : 3 ≤ p0 := by
    have : p0 ≠ 2 := fun h => h2a (h ▸ hp0_mem.1)
    omega
  have hq0_ge3 : 3 ≤ q0 := by
    have : q0 ≠ 2 := fun h => h2a (h ▸ hq0_mem.1)
    omega
  set s := (a.filter (fun n => ¬ 2 ≤ n)).card
  have ha_eq0 : a = p0 ::ₘ q0 ::ₘ Multiset.replicate s 1 := by
    rw [← hpart, hpair, h1s]; simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
  have hcard : a.card = s + 2 := by
    have := congrArg Multiset.card ha_eq0; simp at this; omega
  have hsum : p0 + q0 + s = d := by
    have := congrArg Multiset.sum ha_eq0; simp [ha.2.1] at this; omega
  by_cases hle : p0 ≤ q0
  · exact ⟨p0, q0, s, hp0_ge3, hle, by omega, hcard, hsum, ha_eq0⟩
  · exact ⟨q0, p0, s, hq0_ge3, by omega, by omega, hcard, by omega,
      by rw [ha_eq0, Multiset.cons_swap]⟩

/-- A genus-0 r = 2 constellation with two distinct white degree-2 roots `u₁, u₂` on opposite faces,
    with `(u₁, y u₁)` forming a cycle edge (`u₁` on Face 2, `y u₁` on Face 1) and `u₂` on Face 1. -/
private def HasBaseCycleWW (d f₁ f₂ s : ℕ) (b_rem c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = f₁ ::ₘ f₂ ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = 2 ::ₘ 2 ::ₘ b_rem ∧
    fullCycleType z = c ∧
    oL y u₁ = 2 ∧ oL y u₂ = 2 ∧ ¬ y.SameCycle u₁ u₂ ∧
    oL x (y u₁) = f₁ ∧ oL x (y u₂) = f₂ ∧ ¬ x.SameCycle (y u₁) (y u₂) ∧
    x.SameCycle u₁ (y u₂) ∧ x.SameCycle u₂ (y u₁)

private lemma hasBaseCycleWW_cast {d d' f₁ f₂ s : ℕ} (hd : d = d') {b_rem c : Multiset ℕ}
    (h : HasBaseCycleWW d f₁ f₂ s b_rem c) : HasBaseCycleWW d' f₁ f₂ s b_rem c := by
  subst hd; exact h

private lemma tree_32 : HasMultiTree 4 (1 ::ₘ {3}) {2, 2} := by
  apply universal_multiTree 4 rfl (by simp) (by simp)
  · intro x hx; simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  · intro y hy; simp at hy; omega
  · decide
  · decide
  · rw [multiset_gcd_eq_one_of_mem_one (by simp)]
    decide

private lemma baseCycleWW_zero :
    HasBaseCycleWW 4 2 2 0 0 (Multiset.replicate 2 2) := by
  rcases base_cycle_one with ⟨x0, y0, z0, hxyz0, htr0, hx0, hy0, _, hfx0, hfy0, hfz0, hoL_y0_0, _, _, _⟩
  have hnx0 : ¬ x0.SameCycle 0 (y0 0) := by
    rw [show y0 0 = 1 by simp [hy0]]
    intro h; exact absurd (h.eq_of_left (by simp [hx0] : x0 0 = 0)) (by decide)
  let u2 : Fin 4 := (0 : Fin 2).succ.succ
  let yu2 : Fin 4 := (y0 0).succ.succ
  let x2 : Perm (Fin 4) := swap u2 1 * ext0 (ext0 x0) * swap yu2 0
  let y2 : Perm (Fin 4) := ext0 (ext0 y0) * swap 0 1
  let z2 : Perm (Fin 4) := (swap u2 1 * ext0 (ext0 z0) * swap u2 1) * swap u2 0
  rcases lift_subdiv hxyz0 htr0 (0 : Fin 2) hnx0 with
    ⟨hxyz2, htr2, hfx2, hfy2, hfz2, hoL_x2_u2, hoL_x2_yu2, hnx2_u2_yu2,
     hy2_u2, hoL_y2_u2, hny2_0_u2, hy2_0, _, hoL_y2_0, hsc_x2_u2_1, hsc_x2_yu2_0, _, _, _⟩
  have hoL_x0_0 : oL x0 0 = 1 := (oL_eq_one_iff x0 0).mpr (by simp [hx0])
  have hoL_x0_y0 : oL x0 (y0 0) = 1 := (oL_eq_one_iff x0 (y0 0)).mpr (by simp [hx0])
  have hfx2_eq : fullCycleType x2 = 2 ::ₘ 2 ::ₘ Multiset.replicate 0 1 := by
    have h : fullCycleType x2 + {oL x0 0, oL x0 (y0 0)} =
        fullCycleType x0 + {oL x0 0 + 1, oL x0 (y0 0) + 1} := hfx2
    rw [hoL_x0_0, hoL_x0_y0, hfx0] at h
    have hp1 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
    have hp2 : ({2, 2} : Multiset ℕ) = {2} + {2} := rfl
    rw [hp1, hp2] at h
    exact add_right_cancel (by simpa [add_comm] using h :
      fullCycleType x2 + ({1} + {1}) = (2 ::ₘ 2 ::ₘ Multiset.replicate 0 1) + ({1} + {1}))
  have hfy2_eq : fullCycleType y2 = 2 ::ₘ 2 ::ₘ 0 := by
    have h : fullCycleType y2 = fullCycleType y0 + {2} := hfy2
    rw [h, hfy0]; rfl
  have hfz2_eq : fullCycleType z2 = Multiset.replicate 2 2 := by
    have h : fullCycleType z2 = fullCycleType z0 + {2} := hfz2
    rw [h, hfz0]; decide
  refine ⟨x2, y2, z2, 0, u2, hxyz2, htr2, hfx2_eq, hfy2_eq, hfz2_eq,
    hoL_y2_0, by rw [hoL_y2_u2, hoL_y0_0], hny2_0_u2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy2_0, ← oL_of_sameCycle hsc_x2_u2_1, hoL_x2_u2, hoL_x0_0]
  · rw [hy2_u2, hoL_x2_yu2, hoL_x0_y0]
  · rw [hy2_0, hy2_u2]
    intro hsc; exact hnx2_u2_yu2 (hsc_x2_u2_1.trans hsc)
  · rw [hy2_u2]; exact hsc_x2_yu2_0.symm
  · rw [hy2_0]; exact hsc_x2_u2_1

private lemma baseCycleWW_step {d f₁ f₂ s : ℕ} {b_rem c : Multiset ℕ}
    (h : HasBaseCycleWW d f₁ f₂ s b_rem c) :
    HasBaseCycleWW (d + 6) (f₁ + 1) (f₂ + 4) (s + 1) (3 ::ₘ 3 ::ₘ b_rem) (2 ::ₘ 2 ::ₘ 2 ::ₘ c) := by
  rcases h with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz,
    hoL_y_u1, hoL_y_u2, hny12, hoL_x_yu1, hoL_x_yu2, hnx12, hsc_u1_yu2, hsc_u2_yu1⟩
  have hoL_x_u1 : oL x u₁ = f₂ := by rw [oL_of_sameCycle hsc_u1_yu2, hoL_x_yu2]
  have hnx_u1 : ¬ x.SameCycle u₁ (y u₁) := fun hsc => hnx12 (hsc.symm.trans hsc_u1_yu2)
  let u1s : Fin (d + 2) := u₁.succ.succ
  let yu1s : Fin (d + 2) := (y u₁).succ.succ
  let u2s : Fin (d + 2) := u₂.succ.succ
  let yu2s : Fin (d + 2) := (y u₂).succ.succ
  let x0 : Perm (Fin (d + 2)) := ext0 (ext0 x)
  let y0 : Perm (Fin (d + 2)) := ext0 (ext0 y)
  let z0 : Perm (Fin (d + 2)) := ext0 (ext0 z)
  let x' : Perm (Fin (d + 2)) := swap u1s 1 * x0 * swap yu1s 0
  let y' : Perm (Fin (d + 2)) := y0 * swap 0 1
  let z' : Perm (Fin (d + 2)) := (swap u1s 1 * z0 * swap u1s 1) * swap u1s 0
  rcases lift_subdiv hxyz htr u₁ hnx_u1 with
    ⟨hxyz', htr', hfx', hfy', hfz', hoL_x'_u1s, hoL_x'_yu1s, hnx'_u1s_yu1s,
     hy'_u1s, hoL_y'_u1s, hny'_0_u1s, hy'_0, _, hoL_y'_0, hsc_x'_u1s_1, _, _, _, _⟩
  have hfx'_eq : fullCycleType x' = (f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1 := by
    have h1 : fullCycleType x' + {oL x u₁, oL x (y u₁)} =
        fullCycleType x + {oL x u₁ + 1, oL x (y u₁) + 1} := hfx'
    rw [hoL_x_u1, hoL_x_yu1, hfx] at h1
    have hp1 : ({f₂, f₁} : Multiset ℕ) = {f₂} + {f₁} := rfl
    have hp2 : ({f₂ + 1, f₁ + 1} : Multiset ℕ) = {f₂ + 1} + {f₁ + 1} := rfl
    rw [hp1, hp2] at h1
    have hc : fullCycleType x' + ({f₂} + {f₁}) =
        ((f₁ + 1) ::ₘ (f₂ + 1) ::ₘ Multiset.replicate s 1) + ({f₂} + {f₁}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfy'_eq : fullCycleType y' = 2 ::ₘ 2 ::ₘ 2 ::ₘ b_rem := by
    have h1 : fullCycleType y' = fullCycleType y + {2} := hfy'
    rw [h1, hfy]; simp only [← Multiset.singleton_add]; abel
  have hfz'_eq : fullCycleType z' = 2 ::ₘ c := by
    have h1 : fullCycleType z' = fullCycleType z + {2} := hfz'
    rw [h1, hfz]; simp only [← Multiset.singleton_add]; abel
  have hy0_0 : y0 0 = 0 := ext0_zero _
  have hy0_1 : y0 1 = 1 := by
    change ext0 (ext0 y) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ
    rw [ext0_succ, ext0_zero]
  have hx0_0 : x0 0 = 0 := ext0_zero _
  have hx0_1 : x0 1 = 1 := by
    change ext0 (ext0 x) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ
    rw [ext0_succ, ext0_zero]
  have hy'_u2s : y' u2s = yu2s := by
    have hne0 : u2s ≠ 0 := Fin.succ_ne_zero _
    have hne1 : u2s ≠ 1 := fun h => Fin.succ_ne_zero u₂ (Fin.succ_injective _ h)
    have hsw : swap (0 : Fin (d + 2)) 1 u2s = u2s := swap_apply_of_ne_of_ne hne0 hne1
    show y0 (swap 0 1 u2s) = yu2s
    rw [hsw]; simp [y0, u2s, yu2s, ext0_succ]
  have hny0_01 : ¬ y0.SameCycle 0 1 := fun h =>
    absurd (h.eq_of_left hy0_0) Fin.zero_ne_one
  have hny0_0_u2s : ¬ y0.SameCycle 0 u2s := fun h =>
    absurd (h.eq_of_left hy0_0) (Fin.succ_ne_zero _).symm
  have hny0_1_u2s : ¬ y0.SameCycle 1 u2s := fun h =>
    absurd (h.eq_of_left hy0_1) (fun heq => Fin.succ_ne_zero u₂ (Fin.succ_injective _ heq.symm))
  have hoL_y'_u2s : oL y' u2s = 2 := by
    rw [show y' = y0 * swap 0 1 from rfl, oL_mul_swap_other y0 hny0_0_u2s hny0_1_u2s]
    simp only [y0, u2s, ext0_oL_succ, hoL_y_u2]
  have hny'_0_u2s : ¬ y'.SameCycle 0 u2s := by
    rw [show y' = y0 * swap 0 1 from rfl, sameCycle_mul_swap y0 hny0_01]
    rintro (h | h)
    · exact hny0_0_u2s h
    · exact hny0_1_u2s h
  have hny'_u1s_u2s : ¬ y'.SameCycle u1s u2s := by
    have h0 : ¬ y0.SameCycle 0 u1s := fun h => absurd (h.eq_of_left hy0_0) (Fin.succ_ne_zero _).symm
    have h1 : ¬ y0.SameCycle 1 u1s := fun h =>
      absurd (h.eq_of_left hy0_1) (fun heq => Fin.succ_ne_zero u₁ (Fin.succ_injective _ heq.symm))
    rw [show y' = y0 * swap 0 1 from rfl, sameCycle_mul_swap_other y0 h0 h1]
    simp only [y0, u1s, u2s, ext0_sameCycle_succ]
    exact hny12
  let x1 : Perm (Fin (d + 2)) := swap u1s 1 * x0
  have hnx0_u1s_1 : ¬ x0⁻¹.SameCycle u1s 1 := by
    rw [sameCycle_inv_iff]
    intro hsc
    exact Fin.succ_ne_zero u₁ (Fin.succ_injective _ (hsc.symm.eq_of_left hx0_1).symm)
  have hx1_sc_iff : ∀ a b : Fin (d + 2), x1.SameCycle a b ↔ (x0⁻¹ * swap u1s 1).SameCycle a b := by
    intro a b
    rw [← sameCycle_inv_iff]
    have hinv : x1⁻¹ = x0⁻¹ * swap u1s 1 := by simp [x1, mul_inv_rev]
    rw [hinv]
  have hx1_sc_u1s_yu2s : x1.SameCycle u1s yu2s := by
    rw [hx1_sc_iff, sameCycle_mul_swap x0⁻¹ hnx0_u1s_1]
    left
    rw [sameCycle_inv_iff]
    simp only [x0, u1s, yu2s, ext0_sameCycle_succ]
    exact hsc_u1_yu2
  have hnx1_yu1s_u1s : ¬ x1.SameCycle yu1s u1s := by
    rw [hx1_sc_iff]
    intro hsc
    rcases (sameCycle_mul_swap x0⁻¹ hnx0_u1s_1 yu1s).mp hsc.symm with h1 | h2
    · rw [sameCycle_inv_iff] at h1
      simp only [x0, u1s, yu1s, ext0_sameCycle_succ] at h1
      exact hnx_u1 h1
    · rw [sameCycle_inv_iff] at h2
      exact Fin.succ_ne_zero (y u₁) (Fin.succ_injective _ (h2.eq_of_left hx0_1).symm)
  have hnx1_0_u1s : ¬ x1.SameCycle 0 u1s := by
    rw [hx1_sc_iff]
    intro hsc
    rcases (sameCycle_mul_swap x0⁻¹ hnx0_u1s_1 0).mp hsc.symm with h1 | h2
    · rw [sameCycle_inv_iff] at h1
      exact Fin.succ_ne_zero _ (h1.symm.eq_of_left hx0_0).symm
    · rw [sameCycle_inv_iff] at h2
      exact Fin.zero_ne_one (h2.symm.eq_of_left hx0_0)
  have hsc_x'_u1s_yu2s : x'.SameCycle u1s yu2s := by
    rw [show x' = x1 * swap yu1s 0 from rfl,
      sameCycle_mul_swap_other x1 hnx1_yu1s_u1s hnx1_0_u1s]
    exact hx1_sc_u1s_yu2s
  have hnx1_yu1s_0 : ¬ x1.SameCycle yu1s 0 := by
    rw [hx1_sc_iff]
    have h0a : ¬ x0⁻¹.SameCycle u1s 0 := by
      rw [sameCycle_inv_iff]
      intro h; exact Fin.succ_ne_zero _ (h.symm.eq_of_left hx0_0).symm
    have h0b : ¬ x0⁻¹.SameCycle 1 0 := by
      rw [sameCycle_inv_iff]
      intro h; exact Fin.zero_ne_one (h.symm.eq_of_left hx0_0)
    intro hsc
    have := (sameCycle_mul_swap_other x0⁻¹ h0a h0b).mp hsc.symm
    rw [sameCycle_inv_iff] at this
    exact Fin.succ_ne_zero _ (this.eq_of_left hx0_0).symm
  have hx1_sc_yu1s_u2s : x1.SameCycle yu1s u2s := by
    rw [hx1_sc_iff]
    have ha : ¬ x0⁻¹.SameCycle u1s yu1s := by
      rw [sameCycle_inv_iff]; simp only [x0, u1s, yu1s, ext0_sameCycle_succ]; exact hnx_u1
    have hb : ¬ x0⁻¹.SameCycle 1 yu1s := by
      rw [sameCycle_inv_iff]
      intro h; exact Fin.succ_ne_zero (y u₁) (Fin.succ_injective _ (h.eq_of_left hx0_1).symm)
    rw [sameCycle_mul_swap_other x0⁻¹ ha hb, sameCycle_inv_iff]
    simp only [x0, yu1s, u2s, ext0_sameCycle_succ]
    exact hsc_u2_yu1.symm
  have hsc_x'_u2s_yu1s : x'.SameCycle u2s yu1s := by
    rw [show x' = x1 * swap yu1s 0 from rfl]
    exact ((sameCycle_mul_swap x1 hnx1_yu1s_0 u2s).mpr (Or.inl hx1_sc_yu1s_u2s)).symm
  rcases tree_32 with ⟨xT, yT, zT, gT, hxyzT, htrT, hgoLT, hfxT, hfyT, hfzT, hyfT, _⟩
  have hkT : ((1 ::ₘ ({3} : Multiset ℕ)).card + ({2, 2} : Multiset ℕ).card - 1) = 3 := by decide
  rw [hkT] at hgoLT hfxT
  have h1_mem : (1 : ℕ) ∈ fullCycleType yT := by rw [hfyT]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType h1_mem with ⟨vT0, hvT0⟩
  rcases hyfT vT0 with ⟨vT, hyvT_sc, hxvT_sc⟩
  have hyvT : oL yT vT = 1 := by rw [← oL_of_sameCycle hyvT_sc, hvT0]
  have hxvT : oL xT (yT vT) = 3 := by rw [← oL_of_sameCycle hxvT_sc, hgoLT]
  let i₁ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl (0 : Fin (d + 2)))
  let i₂ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inr vT)
  let j₁ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl (y' 0))
  let j₂ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inr (yT vT))
  let xm := permSum x' xT * swap j₁ j₂
  let ym := permSum y' yT * swap i₁ i₂
  let zm := permSum z' zT
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz' hxyzT 0 vT
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz' hxyzT htr' htrT 0 vT
  have hnot_ym : ¬ (permSum y' yT).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y' yT 0 vT
  have hnot_xm : ¬ (permSum x' xT).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x' xT (y' 0) (yT vT)
  have hoL_x'_y'0 : oL x' (y' 0) = f₂ + 1 := by
    rw [hy'_0, ← oL_of_sameCycle hsc_x'_u1s_1, hoL_x'_u1s, hoL_x_u1]
  have hfxm : fullCycleType xm = (f₁ + 1) ::ₘ (f₂ + 4) ::ₘ Multiset.replicate (s + 1) 1 := by
    have h1 := fullCycleType_mul_swap (permSum x' xT) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx'_eq, hfxT, hoL_x'_y'0, hxvT] at h1
    have hp : ({f₂ + 1, 3} : Multiset ℕ) = {f₂ + 1} + {3} := rfl
    rw [hp] at h1
    have hrep : Multiset.replicate (s + 1) 1 = Multiset.replicate s 1 + Multiset.replicate (4 - 3) 1 := by
      rw [show (4 - 3 : ℕ) = 1 from rfl, Multiset.replicate_add]
    have hc : fullCycleType xm + ({f₂ + 1} + {3}) =
        ((f₁ + 1) ::ₘ (f₂ + 4) ::ₘ Multiset.replicate (s + 1) 1) + ({f₂ + 1} + {3}) := by
      rw [h1, hrep, show f₂ + 1 + 3 = f₂ + 4 by omega]
      simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = 2 ::ₘ 2 ::ₘ (3 ::ₘ 3 ::ₘ b_rem) := by
    have h1 := fullCycleType_mul_swap (permSum y' yT) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy'_eq, hfyT, hoL_y'_0, hyvT] at h1
    have hp : ({2, 1} : Multiset ℕ) = {2} + {1} := rfl
    rw [hp] at h1
    have hc : fullCycleType ym + ({2} + {1}) = (2 ::ₘ 2 ::ₘ (3 ::ₘ 3 ::ₘ b_rem)) + ({2} + {1}) := by
      rw [h1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = 2 ::ₘ 2 ::ₘ 2 ::ₘ c := by
    rw [show zm = permSum z' zT from rfl, permSum_fullCycleType, hfz'_eq, hfzT]
    have hp : ({2, 2} : Multiset ℕ) = {2} + {2} := rfl
    rw [hp]; simp only [← Multiset.singleton_add]; abel
  let w₁ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl u1s)
  let w₂ : Fin ((d + 2) + 4) := finSumFinEquiv (Sum.inl u2s)
  have hny_i1_w1 : ¬ (permSum y' yT).SameCycle i₁ w₁ := by
    rw [permSum_sameCycle_inl]; exact hny'_0_u1s
  have hny_i2_w1 : ¬ (permSum y' yT).SameCycle i₂ w₁ := fun h =>
    permSum_not_sameCycle_lr y' yT u1s vT h.symm
  have hny_i1_w2 : ¬ (permSum y' yT).SameCycle i₁ w₂ := by
    rw [permSum_sameCycle_inl]; exact hny'_0_u2s
  have hny_i2_w2 : ¬ (permSum y' yT).SameCycle i₂ w₂ := fun h =>
    permSum_not_sameCycle_lr y' yT u2s vT h.symm
  have hym_w1 : ym w₁ = finSumFinEquiv (Sum.inl yu1s) := by
    have hne1 : w₁ ≠ i₁ := fun h => hny_i1_w1 (h ▸ SameCycle.refl _ _)
    have hne2 : w₁ ≠ i₂ := fun h => hny_i2_w1 (h ▸ SameCycle.refl _ _)
    show permSum y' yT (swap i₁ i₂ w₁) = finSumFinEquiv (Sum.inl yu1s)
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl, hy'_u1s]
  have hym_w2 : ym w₂ = finSumFinEquiv (Sum.inl yu2s) := by
    have hne1 : w₂ ≠ i₁ := fun h => hny_i1_w2 (h ▸ SameCycle.refl _ _)
    have hne2 : w₂ ≠ i₂ := fun h => hny_i2_w2 (h ▸ SameCycle.refl _ _)
    show permSum y' yT (swap i₁ i₂ w₂) = finSumFinEquiv (Sum.inl yu2s)
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl, hy'_u2s]
  have hnx_j1_yw1 : ¬ (permSum x' xT).SameCycle j₁ (ym w₁) := by
    rw [hym_w1, permSum_sameCycle_inl, hy'_0]
    exact fun h => hnx'_u1s_yu1s (hsc_x'_u1s_1.trans h)
  have hnx_j2_yw1 : ¬ (permSum x' xT).SameCycle j₂ (ym w₁) := by
    rw [hym_w1]; exact fun h => permSum_not_sameCycle_lr x' xT yu1s (yT vT) h.symm
  have hsc_j1_w1 : (permSum x' xT).SameCycle j₁ w₁ := by
    rw [permSum_sameCycle_inl, hy'_0]; exact hsc_x'_u1s_1.symm
  have hsc_j1_yw2 : (permSum x' xT).SameCycle j₁ (ym w₂) := by
    rw [hym_w2, permSum_sameCycle_inl, hy'_0]; exact hsc_x'_u1s_1.symm.trans hsc_x'_u1s_yu2s
  have hsc_xm_j1_w1 : xm.SameCycle j₁ w₁ :=
    (sameCycle_mul_swap (permSum x' xT) hnot_xm w₁).mpr (Or.inl hsc_j1_w1)
  have hsc_xm_j1_yw2 : xm.SameCycle j₁ (ym w₂) :=
    (sameCycle_mul_swap (permSum x' xT) hnot_xm (ym w₂)).mpr (Or.inl hsc_j1_yw2)
  refine hasBaseCycleWW_cast (by omega) ⟨xm, ym, zm, w₁, w₂, hxyzm, htrm, hfxm, hfym, hfzm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oL_mul_swap_other (permSum y' yT) hny_i1_w1 hny_i2_w1, permSum_oL_inl, hoL_y'_u1s, hoL_y_u1]
  · rw [oL_mul_swap_other (permSum y' yT) hny_i1_w2 hny_i2_w2, permSum_oL_inl, hoL_y'_u2s]
  · rw [sameCycle_mul_swap_other (permSum y' yT) hny_i1_w1 hny_i2_w1, permSum_sameCycle_inl]
    exact hny'_u1s_u2s
  · rw [oL_mul_swap_other (permSum x' xT) hnx_j1_yw1 hnx_j2_yw1, hym_w1, permSum_oL_inl,
      hoL_x'_yu1s, hoL_x_yu1]
  · rw [← oL_of_sameCycle hsc_xm_j1_yw2, oL_mul_swap_left (permSum x' xT) hnot_xm,
      permSum_oL_inl, permSum_oL_inr, hoL_x'_y'0, hxvT]
  · intro hsc
    have h1 := hsc_xm_j1_yw2.trans hsc.symm
    rcases (sameCycle_mul_swap (permSum x' xT) hnot_xm (ym w₁)).mp h1 with h2 | h2
    · exact hnx_j1_yw1 h2
    · exact hnx_j2_yw1 h2
  · exact hsc_xm_j1_w1.symm.trans hsc_xm_j1_yw2
  · have hnx_j1_w2 : ¬ (permSum x' xT).SameCycle j₁ w₂ := by
      rw [permSum_sameCycle_inl, hy'_0]
      exact fun h => hnx'_u1s_yu1s (hsc_x'_u1s_1.trans (h.trans hsc_x'_u2s_yu1s))
    have hnx_j2_w2 : ¬ (permSum x' xT).SameCycle j₂ w₂ := fun h =>
      permSum_not_sameCycle_lr x' xT u2s (yT vT) h.symm
    rw [sameCycle_mul_swap_other (permSum x' xT) hnx_j1_w2 hnx_j2_w2, hym_w1, permSum_sameCycle_inl]
    exact hsc_x'_u2s_yu1s

private lemma baseCycleWW_iter (r : ℕ) :
    HasBaseCycleWW (4 + 6 * r) (2 + r) (2 + 4 * r) r
      (Multiset.replicate (2 * r) 3) (Multiset.replicate (2 + 3 * r) 2) := by
  induction r with
  | zero => simpa using baseCycleWW_zero
  | succ r ih =>
    have h := baseCycleWW_step ih
    have hb : 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * r) 3 = Multiset.replicate (2 * (r + 1)) 3 := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
      simp only [Multiset.replicate_succ]
    have hc : 2 ::ₘ 2 ::ₘ 2 ::ₘ Multiset.replicate (2 + 3 * r) 2 =
        Multiset.replicate (2 + 3 * (r + 1)) 2 := by
      rw [show 2 + 3 * (r + 1) = (2 + 3 * r) + 1 + 1 + 1 by omega]
      simp only [Multiset.replicate_succ]
    rw [hb, hc, show 2 + r + 1 = 2 + (r + 1) by omega,
      show 2 + 4 * r + 4 = 2 + 4 * (r + 1) by omega] at h
    exact hasBaseCycleWW_cast (by omega) h

/-- Glue `T₁` at `u₁` (Face 1) and `T₂` at `u₂` (Face 2) of `HasBaseCycleWW`. -/
private lemma glue_baseCycleWW {d d₁ d₂ f₁ f₂ s w₁ w₂ k₁ k₂ : ℕ}
    {b_rem c b₁ b₂ c₁ c₂ : Multiset ℕ}
    (hk₁ : (w₁ ::ₘ b₁).card + c₁.card - 1 = k₁)
    (hk₂ : (w₂ ::ₘ b₂).card + c₂.card - 1 = k₂)
    (hB : HasBaseCycleWW d f₁ f₂ s b_rem c)
    (hT₁ : HasMultiTree d₁ (w₁ ::ₘ b₁) c₁)
    (hT₂ : HasMultiTree d₂ (w₂ ::ₘ b₂) c₂) :
    ∃ x y z : Perm (Fin (d + d₁ + d₂)),
      fullCycleType x = (f₁ + k₁) ::ₘ (f₂ + k₂) ::ₘ Multiset.replicate (s + (d₁ - k₁) + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₁ + 2) ::ₘ (w₂ + 2) ::ₘ (b_rem + b₁ + b₂) ∧
      fullCycleType z = c + c₁ + c₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hB with ⟨x0, y0, z0, u₁, u₂, hxyz0, htr0, hfx0, hfy0, hfz0,
    hoL_y0_u1, hoL_y0_u2, hny0_12, hoL_x0_yu1, hoL_x0_yu2, hnx0_12, _, hsc_u2_yu1⟩
  rcases hT₁ with ⟨x₁, y₁, z₁, g₁, hxyz₁, htr₁, hgoL₁, hfx₁, hfy₁, hfz₁, hyf₁, _⟩
  rw [hk₁] at hgoL₁ hfx₁
  have hw₁_mem : w₁ ∈ fullCycleType y₁ := by rw [hfy₁]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw₁_mem with ⟨v₁0, hv₁0⟩
  rcases hyf₁ v₁0 with ⟨v₁, hyv₁_sc, hxv₁_sc⟩
  have hyv₁ : oL y₁ v₁ = w₁ := by rw [← oL_of_sameCycle hyv₁_sc, hv₁0]
  have hxv₁ : oL x₁ (y₁ v₁) = k₁ := by rw [← oL_of_sameCycle hxv₁_sc, hgoL₁]
  let i₁ : Fin (d + d₁) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d + d₁) := finSumFinEquiv (Sum.inr v₁)
  let j₁ : Fin (d + d₁) := finSumFinEquiv (Sum.inl (y0 u₁))
  let j₂ : Fin (d + d₁) := finSumFinEquiv (Sum.inr (y₁ v₁))
  let xm := permSum x0 x₁ * swap j₁ j₂
  let ym := permSum y0 y₁ * swap i₁ i₂
  let zm := permSum z0 z₁
  have hxyzm : xm * ym * zm = 1 := permSum_glue_alg hxyz0 hxyz₁ u₁ v₁
  have htrm : Transitive xm ym zm := permSum_glue_transitive hxyz0 hxyz₁ htr0 htr₁ u₁ v₁
  have hnot_ym : ¬ (permSum y0 y₁).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y0 y₁ u₁ v₁
  have hnot_xm : ¬ (permSum x0 x₁).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x0 x₁ (y0 u₁) (y₁ v₁)
  have hfxm : fullCycleType xm = (f₁ + k₁) ::ₘ f₂ ::ₘ Multiset.replicate (s + (d₁ - k₁)) 1 := by
    have h1 := fullCycleType_mul_swap (permSum x0 x₁) hnot_xm
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx0, hfx₁, hoL_x0_yu1, hxv₁] at h1
    have hp : ({f₁, k₁} : Multiset ℕ) = {f₁} + {k₁} := rfl
    rw [hp] at h1
    have hc : fullCycleType xm + ({f₁} + {k₁}) =
        ((f₁ + k₁) ::ₘ f₂ ::ₘ Multiset.replicate (s + (d₁ - k₁)) 1) + ({f₁} + {k₁}) := by
      rw [h1, Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfym : fullCycleType ym = 2 ::ₘ (w₁ + 2) ::ₘ (b_rem + b₁) := by
    have h1 := fullCycleType_mul_swap (permSum y0 y₁) hnot_ym
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy0, hfy₁, hoL_y0_u1, hyv₁] at h1
    have hp : ({2, w₁} : Multiset ℕ) = {2} + {w₁} := rfl
    rw [hp] at h1
    have hc : fullCycleType ym + ({2} + {w₁}) = (2 ::ₘ (w₁ + 2) ::ₘ (b_rem + b₁)) + ({2} + {w₁}) := by
      rw [h1, show 2 + w₁ = w₁ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel hc
  have hfzm : fullCycleType zm = c + c₁ := by
    rw [show zm = permSum z0 z₁ from rfl, permSum_fullCycleType, hfz0, hfz₁]
  let u_m : Fin (d + d₁) := finSumFinEquiv (Sum.inl u₂)
  have hny_u2_1 : ¬ (permSum y0 y₁).SameCycle i₁ u_m := by
    rw [permSum_sameCycle_inl]; exact hny0_12
  have hny_u2_2 : ¬ (permSum y0 y₁).SameCycle i₂ u_m := fun h =>
    permSum_not_sameCycle_lr y0 y₁ u₂ v₁ h.symm
  have hym_u2 : ym u_m = finSumFinEquiv (Sum.inl (y0 u₂)) := by
    have hne1 : u_m ≠ i₁ := fun h => hny_u2_1 (h ▸ SameCycle.refl _ _)
    have hne2 : u_m ≠ i₂ := fun h => hny_u2_2 (h ▸ SameCycle.refl _ _)
    show permSum y0 y₁ (swap i₁ i₂ u_m) = finSumFinEquiv (Sum.inl (y0 u₂))
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  have hnx_yu2_1 : ¬ (permSum x0 x₁).SameCycle j₁ (ym u_m) := by
    rw [hym_u2, permSum_sameCycle_inl]; exact hnx0_12
  have hnx_yu2_2 : ¬ (permSum x0 x₁).SameCycle j₂ (ym u_m) := by
    rw [hym_u2]; exact fun h => permSum_not_sameCycle_lr x0 x₁ (y0 u₂) (y₁ v₁) h.symm
  have hsc_xm_j1_um : xm.SameCycle j₁ u_m :=
    (sameCycle_mul_swap (permSum x0 x₁) hnot_xm u_m).mpr
      (Or.inl ((permSum_sameCycle_inl x0 x₁ (y0 u₁) u₂).mpr hsc_u2_yu1.symm))
  have h_edge : HasCycleEdgeAt (d + d₁) (f₁ + k₁) f₂ (s + (d₁ - k₁)) 2 ((w₁ + 2) ::ₘ (b_rem + b₁)) (c + c₁) := by
    refine ⟨xm, ym, zm, u_m, hxyzm, htrm, hfxm, hfym, hfzm, ?_, ?_, ?_, ?_⟩
    · rw [oL_mul_swap_other (permSum y0 y₁) hny_u2_1 hny_u2_2, permSum_oL_inl, hoL_y0_u2]
    · rw [← oL_of_sameCycle hsc_xm_j1_um, oL_mul_swap_left (permSum x0 x₁) hnot_xm,
        permSum_oL_inl, permSum_oL_inr, hoL_x0_yu1, hxv₁]
    · rw [oL_mul_swap_other (permSum x0 x₁) hnx_yu2_1 hnx_yu2_2, hym_u2, permSum_oL_inl, hoL_x0_yu2]
    · intro hsc
      rcases (sameCycle_mul_swap (permSum x0 x₁) hnot_xm (ym u_m)).mp (hsc_xm_j1_um.trans hsc) with h1 | h1
      · exact hnx_yu2_1 h1
      · exact hnx_yu2_2 h1
  rcases glue_cycleEdgeAt_multiTree hk₂ h_edge hT₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, hfx, ?_, ?_, hxyz, htr⟩
  · rw [hfy, show 2 + w₂ = w₂ + 2 by omega]; simp only [← Multiset.singleton_add]; abel
  · exact hfz

/-- If `∀ x ∈ m, 2 ≤ x` and `m.gcd = 1`, then `2 * m.card + 1 ≤ m.sum`. -/
private lemma sum_ge_two_card_add_one {m : Multiset ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x) (hgcd : m.gcd = 1) :
    2 * m.card + 1 ≤ m.sum := by
  rcases exists_odd_mem_of_gcd_one hgcd with ⟨w, hwm, hw_odd⟩
  have hw3 : 3 ≤ w := by have := hm2 w hwm; omega
  have herase : w ::ₘ m.erase w = m := Multiset.cons_erase hwm
  have hge2 : 2 * (m.erase w).card ≤ (m.erase w).sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hm2 x (Multiset.mem_of_mem_erase hx))
  have hc : (m.erase w).card + 1 = m.card := by
    have := congrArg Multiset.card herase; simp at this; omega
  have hs : w + (m.erase w).sum = m.sum := by
    have := congrArg Multiset.sum herase; simp at this; exact this
  clear * - hw3 hge2 hc hs; omega

/-- General `WB` wrapper for `∀ x ∈ b, 2 ≤ x`, `∀ y ∈ c, 2 ≤ y`, and odd roots `w ∈ b`, `v ∈ c`. -/
private lemma realizable_WB_gen {d p q s w v : ℕ} {b c b₁ c₁ : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hw_odd : ¬ 2 ∣ w) (hw3 : 3 ≤ w)
    (hv_odd : ¬ 2 ∣ v) (hv3 : 3 ≤ v)
    (hb_sub : w ::ₘ b₁ ≤ b) (hc_sub : v ::ₘ c₁ ≤ c)
    (hc1_ne : c₁ ≠ 0)
    (hp_eq : b₁.card + c₁.card + 1 = p)
    (hbal : (w - 2) + b₁.sum = c₁.sum)
    (hgcd1 : w = 3 ∨ 2 ∈ b₁ ∨ 2 ∈ c₁)
    (hgcd2 : v = 3 ∨ 2 ∈ (b - (w ::ₘ b₁)) ∨ 2 ∈ (c - (v ::ₘ c₁))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b₂ := b - (w ::ₘ b₁)
  let c₂ := c - (v ::ₘ c₁)
  have hb_eq : b₂ + (w ::ₘ b₁) = b := tsub_add_cancel_of_le hb_sub
  have hc_eq : c₂ + (v ::ₘ c₁) = c := tsub_add_cancel_of_le hc_sub
  have hb1_ge2 : ∀ x ∈ b₁, 2 ≤ x := fun x hx =>
    hb2 x (Multiset.mem_of_le (le_trans (Multiset.le_cons_self b₁ w) hb_sub) hx)
  have hc1_ge2 : ∀ y ∈ c₁, 2 ≤ y := fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans (Multiset.le_cons_self c₁ v) hc_sub) hy)
  have hb2_ge2 : ∀ x ∈ b₂, 2 ≤ x := fun x hx => hb2 x (Multiset.mem_of_le (Multiset.sub_le_self b _) hx)
  have hc2_ge2 : ∀ y ∈ c₂, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_le (Multiset.sub_le_self c _) hy)
  have hb1_sum_ge : 2 * b₁.card ≤ b₁.sum := multiset_sum_ge_mul_card_comm hb1_ge2
  have hc1_sum_ge : 2 * c₁.card ≤ c₁.sum := multiset_sum_ge_mul_card_comm hc1_ge2
  have hb2_sum_ge : 2 * b₂.card ≤ b₂.sum := multiset_sum_ge_mul_card_comm hb2_ge2
  have hc2_sum_ge : 2 * c₂.card ≤ c₂.sum := multiset_sum_ge_mul_card_comm hc2_ge2
  have hb2_card : b₂.card + 1 + b₁.card = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc2_card : c₂.card + 1 + c₁.card = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; clear * - this; omega
  have hb2_sum : b₂.sum + w + b₁.sum = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; clear * - this hbsum; omega
  have hc2_sum : c₂.sum + v + c₁.sum = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; clear * - this hcsum; omega
  let d₁ := c₁.sum
  let d₂ := b₂.sum
  have hd1_ge : p - 1 ≤ d₁ := by clear * - hb1_sum_ge hc1_sum_ge hp_eq hbal hw3 hp3; omega
  have hd2_eq : d₂ = (v - 2) + c₂.sum := by clear * - hb2_sum hc2_sum hbal hw3 hv3; omega
  have hd2_ge : q - 1 ≤ d₂ := by
    clear * - hb2_sum_ge hc2_sum_ge hb2_card hc2_card hcard hp_eq hd2_eq hv3 hq3; omega
  have hb2_ne : b₂ ≠ 0 := by
    intro h0; dsimp only [d₂] at hd2_ge; rw [h0] at hd2_ge; simp at hd2_ge; clear * - hd2_ge hq3; omega
  have hT1 : HasMultiTree d₁ ((w - 2) ::ₘ b₁) c₁ := by
    apply universal_multiTree (((w - 2) ::ₘ b₁).card + c₁.card) rfl (by simp) hc1_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · clear * - hw3; omega
      · have := hb1_ge2 x hx'; omega
    · intro y hy; have := hc1_ge2 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hbal; omega
    · rfl
    · have hgcd : (((w - 2) ::ₘ b₁) + c₁).gcd = 1 := by
        rcases hgcd1 with rfl | h2b | h2c
        · exact multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hw_odd hw3; omega)
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2b)))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hw_odd hw3; omega)
            (Multiset.mem_add.mpr (Or.inr h2c))
      rw [hgcd]; simp only [Multiset.card_cons]; clear * - hd1_ge hp_eq hp3; omega
  have hT2 : HasMultiTree d₂ ((v - 2) ::ₘ c₂) b₂ := by
    apply universal_multiTree (((v - 2) ::ₘ c₂).card + b₂.card) rfl (by simp) hb2_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · clear * - hv3; omega
      · have := hc2_ge2 x hx'; omega
    · intro y hy; have := hb2_ge2 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hd2_eq; omega
    · rfl
    · have hgcd : (((v - 2) ::ₘ c₂) + b₂).gcd = 1 := by
        rcases hgcd2 with rfl | h2b | h2c
        · exact multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hv_odd hv3; omega)
            (Multiset.mem_add.mpr (Or.inr h2b))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hv_odd hv3; omega)
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2c)))
      rw [hgcd]; simp only [Multiset.card_cons]
      clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq3; omega
  have hk1 : ((w - 2) ::ₘ b₁).card + c₁.card - 1 = p - 1 := by
    simp only [Multiset.card_cons]; clear * - hp_eq hp3; omega
  have hk2 : ((v - 2) ::ₘ c₂).card + b₂.card - 1 = q - 1 := by
    simp only [Multiset.card_cons]; clear * - hb2_card hc2_card hcard hp_eq hq3; omega
  rcases glue_bundle2_WB hk1 hk2 hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show 2 + d₁ + d₂ = d by clear * - hb2_sum hbal hw3; omega)
    ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 1 + 1 = p by clear * - hp3; omega,
      show q - 1 + 1 = q by clear * - hq3; omega,
      show (d₁ - (p - 1)) + (d₂ - (q - 1)) = s by clear * - hd1_ge hd2_ge hb2_sum hbal hw3 hd hp3 hq3; omega]
  · rw [hfy, ← hb_eq, show w - 2 + 2 = w by clear * - hw3; omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, ← hc_eq, show v - 2 + 2 = v by clear * - hv3; omega]
    simp only [← Multiset.singleton_add]; abel

/-- General `WW0` wrapper (`glue_baseCycle2_WW`) for `∀ x ∈ b, 2 ≤ x`, `∀ y ∈ c, 2 ≤ y`,
    and odd roots `w₁, w₂ ∈ b`. -/
private lemma realizable_WW0_gen {d p q s w₁ w₂ : ℕ} {b c b₁ c₁ : Multiset ℕ}
    (hp4 : 4 ≤ p) (hq4 : 4 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hw1_odd : ¬ 2 ∣ w₁) (hw1_3 : 3 ≤ w₁)
    (hw2_odd : ¬ 2 ∣ w₂) (hw2_3 : 3 ≤ w₂)
    (hb_sub : w₁ ::ₘ w₂ ::ₘ b₁ ≤ b) (hc_sub : 2 ::ₘ 2 ::ₘ c₁ ≤ c)
    (hc1_ne : c₁ ≠ 0)
    (hp_eq : b₁.card + c₁.card + 2 = p)
    (hbal : (w₁ - 2) + b₁.sum = c₁.sum)
    (hgcd1 : w₁ = 3 ∨ 2 ∈ b₁ ∨ 2 ∈ c₁)
    (hgcd2 : w₂ = 3 ∨ 2 ∈ (b - (w₁ ::ₘ w₂ ::ₘ b₁)) ∨ 2 ∈ (c - (2 ::ₘ 2 ::ₘ c₁))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b₂ := b - (w₁ ::ₘ w₂ ::ₘ b₁)
  let c₂ := c - (2 ::ₘ 2 ::ₘ c₁)
  have hb_eq : b₂ + (w₁ ::ₘ w₂ ::ₘ b₁) = b := tsub_add_cancel_of_le hb_sub
  have hc_eq : c₂ + (2 ::ₘ 2 ::ₘ c₁) = c := tsub_add_cancel_of_le hc_sub
  have hb1_ge2 : ∀ x ∈ b₁, 2 ≤ x := fun x hx =>
    hb2 x (Multiset.mem_of_le (le_trans (Multiset.le_cons_self _ w₁)
      (le_trans (Multiset.cons_le_cons w₁ (Multiset.le_cons_self b₁ w₂)) hb_sub)) hx)
  have hc1_ge2 : ∀ y ∈ c₁, 2 ≤ y := fun y hy =>
    hc2 y (Multiset.mem_of_le (le_trans (Multiset.le_cons_self _ 2)
      (le_trans (Multiset.cons_le_cons 2 (Multiset.le_cons_self c₁ 2)) hc_sub)) hy)
  have hb2_ge2 : ∀ x ∈ b₂, 2 ≤ x := fun x hx => hb2 x (Multiset.mem_of_le (Multiset.sub_le_self b _) hx)
  have hc2_ge2 : ∀ y ∈ c₂, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_le (Multiset.sub_le_self c _) hy)
  have hb1_sum_ge : 2 * b₁.card ≤ b₁.sum := multiset_sum_ge_mul_card_comm hb1_ge2
  have hc1_sum_ge : 2 * c₁.card ≤ c₁.sum := multiset_sum_ge_mul_card_comm hc1_ge2
  have hb2_sum_ge : 2 * b₂.card ≤ b₂.sum := multiset_sum_ge_mul_card_comm hb2_ge2
  have hc2_sum_ge : 2 * c₂.card ≤ c₂.sum := multiset_sum_ge_mul_card_comm hc2_ge2
  have hb2_card : b₂.card + 2 + b₁.card = b.card := by
    have := congrArg Multiset.card hb_eq; simp at this; clear * - this; omega
  have hc2_card : c₂.card + 2 + c₁.card = c.card := by
    have := congrArg Multiset.card hc_eq; simp at this; clear * - this; omega
  have hb2_sum : b₂.sum + w₁ + w₂ + b₁.sum = d := by
    have := congrArg Multiset.sum hb_eq; simp at this; clear * - this hbsum; omega
  have hc2_sum : c₂.sum + 4 + c₁.sum = d := by
    have := congrArg Multiset.sum hc_eq; simp at this; clear * - this hcsum; omega
  let d₁ := c₁.sum
  let d₂ := c₂.sum
  have hd1_ge : p - 2 ≤ d₁ := by clear * - hb1_sum_ge hc1_sum_ge hp_eq hbal hw1_3 hp4; omega
  have hd2_eq : d₂ = (w₂ - 2) + b₂.sum := by clear * - hb2_sum hc2_sum hbal hw1_3 hw2_3; omega
  have hd2_ge : q - 2 ≤ d₂ := by
    clear * - hb2_sum_ge hc2_sum_ge hb2_card hc2_card hcard hp_eq hd2_eq hw2_3 hq4; omega
  have hc2_ne : c₂ ≠ 0 := by
    intro h0; dsimp only [d₂] at hd2_ge; rw [h0] at hd2_ge; simp at hd2_ge; clear * - hd2_ge hq4; omega
  have hT1 : HasMultiTree d₁ ((w₁ - 2) ::ₘ b₁) c₁ := by
    apply universal_multiTree (((w₁ - 2) ::ₘ b₁).card + c₁.card) rfl (by simp) hc1_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · clear * - hw1_3; omega
      · have := hb1_ge2 x hx'; omega
    · intro y hy; have := hc1_ge2 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hbal; omega
    · rfl
    · have hgcd : (((w₁ - 2) ::ₘ b₁) + c₁).gcd = 1 := by
        rcases hgcd1 with rfl | h2b | h2c
        · exact multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hw1_odd hw1_3; omega)
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2b)))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hw1_odd hw1_3; omega)
            (Multiset.mem_add.mpr (Or.inr h2c))
      rw [hgcd]; simp only [Multiset.card_cons]; clear * - hd1_ge hp_eq hp4; omega
  have hT2 : HasMultiTree d₂ ((w₂ - 2) ::ₘ b₂) c₂ := by
    apply universal_multiTree (((w₂ - 2) ::ₘ b₂).card + c₂.card) rfl (by simp) hc2_ne
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx'
      · clear * - hw2_3; omega
      · have := hb2_ge2 x hx'; omega
    · intro y hy; have := hc2_ge2 y hy; omega
    · simp only [Multiset.sum_cons]; clear * - hd2_eq; omega
    · rfl
    · have hgcd : (((w₂ - 2) ::ₘ b₂) + c₂).gcd = 1 := by
        rcases hgcd2 with rfl | h2b | h2c
        · exact multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hw2_odd hw2_3; omega)
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h2b)))
        · exact multiset_gcd_eq_one_of_odd_two
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _))) (by clear * - hw2_odd hw2_3; omega)
            (Multiset.mem_add.mpr (Or.inr h2c))
      rw [hgcd]; simp only [Multiset.card_cons]
      clear * - hd2_ge hb2_card hc2_card hcard hp_eq hq4; omega
  have hk1 : ((w₁ - 2) ::ₘ b₁).card + c₁.card - 1 = p - 2 := by
    simp only [Multiset.card_cons]; clear * - hp_eq hp4; omega
  have hk2 : ((w₂ - 2) ::ₘ b₂).card + c₂.card - 1 = q - 2 := by
    simp only [Multiset.card_cons]; clear * - hb2_card hc2_card hcard hp_eq hq4; omega
  rcases glue_baseCycle2_WW hk1 hk2 hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show 4 + d₁ + d₂ = d by clear * - hc2_sum; omega)
    ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show p - 2 + 2 = p by clear * - hp4; omega,
      show q - 2 + 2 = q by clear * - hq4; omega,
      show (d₁ - (p - 2)) + (d₂ - (q - 2)) = s by clear * - hd1_ge hd2_ge hc2_sum hd hp4 hq4; omega]
  · rw [hfy, ← hb_eq, show w₁ - 2 + 2 = w₁ by clear * - hw1_3; omega,
      show w₂ - 2 + 2 = w₂ by clear * - hw2_3; omega]
    simp only [← Multiset.singleton_add]; abel
  · rw [hfz, ← hc_eq]; simp only [← Multiset.singleton_add]; abel

/-- Core Mod-4 2D Ping-Pong engine: `WW(u₁, u₂; v ∈ S_c)` vs `WB_flip(v, u₂; u₁ ∈ S_b)`
    with constant `(-2, +6)` shift and zero root dependence. -/
private lemma realizable_mod4_ww_wbf {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3 ≤ u₁)
    (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3 ≤ u₂)
    (hv_odd : ¬ 2 ∣ v) (hv3 : 3 ≤ v)
    (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0 ≤ b) (hv_mem : v ∈ c)
    (hb2_ge3 : 3 ≤ b.count 2) (hc2_ge4 : 4 ≤ c.count 2)
    (hX₀ : 6 + u₁ ≤ 2 * p - 4 + v)
    (hY₀ : 4 + v ≤ 2 * p - 8 + u₁)
    (hstepB_all : ∀ x₁ x₂ : ℕ, x₁ ∈ b.filter (· ≠ 2) → x₂ ∈ b.filter (· ≠ 2) →
      x₁ + x₂ + 4 ≤ 4 * b.count 2 - 9)
    (hstepC_all : ∀ y₁ y₂ : ℕ, y₁ ∈ c.filter (· ≠ 2) → y₂ ∈ c.filter (· ≠ 2) →
      y₁ + y₂ + 4 ≤ 4 * c.count 2 - 13)
    (hsupB_num : 2 * p + (d - 2 * c.card) + 11 ≤ 4 * b.card)
    (hsupC_num : 2 * p + (d - 2 * b.card) + 8 ≤ 4 * c.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b_n2 := b.filter (· ≠ 2)
  let c_n2 := c.filter (· ≠ 2)
  have hsplit_b : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsplit_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ 0 ≤ b_n2 := by
    have h1 : (u₁ ::ₘ u₂ ::ₘ 0).filter (· ≠ 2) ≤ b.filter (· ≠ 2) := Multiset.filter_le_filter _ hu12_sub
    have h2 : (u₁ ::ₘ u₂ ::ₘ 0).filter (· ≠ 2) = u₁ ::ₘ u₂ ::ₘ 0 := by
      rw [Multiset.filter_cons_of_pos _ (by clear * - hu1_3; omega),
        Multiset.filter_cons_of_pos _ (by clear * - hu2_3; omega), Multiset.filter_zero]
    rwa [h2] at h1
  have hv_cn2 : v ∈ c_n2 := Multiset.mem_filter.mpr ⟨hv_mem, by clear * - hv3; omega⟩
  let b_rem := b_n2 - (u₁ ::ₘ u₂ ::ₘ 0)
  let c_rem := c_n2.erase v
  have hbrem_eq : b_rem + (u₁ ::ₘ u₂ ::ₘ 0) = b_n2 := tsub_add_cancel_of_le hu12_bn2
  have hcrem_eq : v ::ₘ c_rem = c_n2 := Multiset.cons_erase hv_cn2
  have hbrem_ge3 : ∀ x ∈ b_rem, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self b_n2 _) hx) with ⟨hxb, hne⟩
    have := hb2 x hxb; omega
  have hcrem_ge3 : ∀ y ∈ c_rem, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy) with ⟨hyc, hne⟩
    have := hc2 y hyc; omega
  rcases even_chunks_of_multiset b_rem hbrem_ge3 with ⟨mB, hmB_le, hmB_rem, hmB_prop⟩
  rcases even_chunks_of_multiset c_rem hcrem_ge3 with ⟨mC, hmC_le, hmC_rem, hmC_prop⟩
  let wF : Multiset ℕ → ℕ := fun t => t.sum + 2 * t.card
  let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card
  let X₀ := 2 * p - 4 + v - u₁
  let Y₀ := 2 * p - 8 + u₁ - v
  have hmB_step : ∀ t ∈ mB, wF t ≤ (4 * b.count 2 - 4) - 6 + 1 := by
    intro t ht
    rcases hmB_prop t ht with ⟨hc1, hc2_t, _, hge3⟩
    have ht_le : t ≤ b_n2 := le_trans (le_trans (by
      have h := Multiset.cons_erase ht
      rw [← h, Multiset.join_cons]; exact Multiset.le_add_right _ _) hmB_le) (Multiset.sub_le_self _ _)
    by_cases h1 : t.card = 1
    · rcases Multiset.card_eq_one.mp h1 with ⟨x, rfl⟩
      have hx : x ∈ b_n2 := Multiset.mem_of_le ht_le (by simp)
      have hxx := hstepB_all x x hx hx
      have hx3 := hge3 x (by simp)
      dsimp only [wF]; simp; clear * - hxx hx3 hb2_ge3; omega
    · have h2 : t.card = 2 := by omega
      rcases Multiset.card_eq_two.mp h2 with ⟨x₁, x₂, rfl⟩
      have h12 := hstepB_all x₁ x₂ (Multiset.mem_of_le ht_le (by simp)) (Multiset.mem_of_le ht_le (by simp))
      dsimp only [wF]; simp; clear * - h12 hb2_ge3; omega
  have hmC_step : ∀ t ∈ mC, wF t ≤ (4 * c.count 2 - 10) - 4 + 1 := by
    intro t ht
    rcases hmC_prop t ht with ⟨hc1, hc2_t, _, hge3⟩
    have ht_le : t ≤ c_n2 := le_trans (le_trans (by
      have h := Multiset.cons_erase ht
      rw [← h, Multiset.join_cons]; exact Multiset.le_add_right _ _) hmC_le) (Multiset.erase_le _ _)
    by_cases h1 : t.card = 1
    · rcases Multiset.card_eq_one.mp h1 with ⟨y, rfl⟩
      have hy : y ∈ c_n2 := Multiset.mem_of_le ht_le (by simp)
      have hyy := hstepC_all y y hy hy
      have hy3 := hge3 y (by simp)
      dsimp only [wF]; simp; clear * - hyy hy3 hc2_ge4; omega
    · have h2 : t.card = 2 := by omega
      rcases Multiset.card_eq_two.mp h2 with ⟨y₁, y₂, rfl⟩
      have h12 := hstepC_all y₁ y₂ (Multiset.mem_of_le ht_le (by simp)) (Multiset.mem_of_le ht_le (by simp))
      dsimp only [wF]; simp; clear * - h12 hc2_ge4; omega
  have hmB_ge2t : ∀ t ∈ mB, 2 * t.card ≤ t.sum := fun t ht =>
    multiset_sum_ge_mul_card_comm (fun x hx => by have := (hmB_prop t ht).2.2.2 x hx; omega)
  have hmC_ge2t : ∀ t ∈ mC, 2 * t.card ≤ t.sum := fun t ht =>
    multiset_sum_ge_mul_card_comm (fun y hy => by have := (hmC_prop t ht).2.2.2 y hy; omega)
  have hbn2_card : b_n2.card + b.count 2 = b.card := by
    have := congrArg Multiset.card hsplit_b; simp at this; exact this
  have hbn2_sum : b_n2.sum + 2 * b.count 2 = d := by
    have := congrArg Multiset.sum hsplit_b; simp [hbsum] at this; clear * - this; omega
  have hcn2_card : c_n2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hsplit_c; simp at this; exact this
  have hcn2_sum : c_n2.sum + 2 * c.count 2 = d := by
    have := congrArg Multiset.sum hsplit_c; simp [hcsum] at this; clear * - this; omega
  have hmB_w_lb : 4 * b.card ≤ 4 * b.count 2 + (mB.map wF).sum + 12 := by
    rw [multiset_join_map_w]
    have hrem_eq : (b_rem - mB.join) + mB.join = b_rem := tsub_add_cancel_of_le hmB_le
    have hrem_c : (b_rem - mB.join).card + mB.join.card + 2 = b_n2.card := by
      have h1 := congrArg Multiset.card hrem_eq
      have h2 := congrArg Multiset.card hbrem_eq
      simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at h1 h2; clear * - h1 h2; omega
    have hrem_s : (b_rem - mB.join).sum + mB.join.sum + u₁ + u₂ = b_n2.sum := by
      have h1 := congrArg Multiset.sum hrem_eq
      have h2 := congrArg Multiset.sum hbrem_eq
      simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero] at h1 h2; clear * - h1 h2; omega
    have h2_join : 2 * mB.join.card ≤ mB.join.sum :=
      multiset_sum_ge_mul_card_comm (fun x hx => by
        have := hbrem_ge3 x (Multiset.mem_of_le hmB_le hx); omega)
    clear * - hrem_c hrem_s h2_join hmB_rem hbn2_card hbn2_sum; omega
  have hmC_w_lb : 4 * c.card ≤ 4 * c.count 2 + (mC.map wF).sum + 8 := by
    rw [multiset_join_map_w]
    have hrem_eq : (c_rem - mC.join) + mC.join = c_rem := tsub_add_cancel_of_le hmC_le
    have hrem_c : (c_rem - mC.join).card + mC.join.card + 1 = c_n2.card := by
      have h1 := congrArg Multiset.card hrem_eq
      have h2 := congrArg Multiset.card hcrem_eq
      simp only [Multiset.card_add, Multiset.card_cons] at h1 h2; clear * - h1 h2; omega
    have hrem_s : (c_rem - mC.join).sum + mC.join.sum + v = c_n2.sum := by
      have h1 := congrArg Multiset.sum hrem_eq
      have h2 := congrArg Multiset.sum hcrem_eq
      simp only [Multiset.sum_add, Multiset.sum_cons] at h1 h2; clear * - h1 h2; omega
    have h2_join : 2 * mC.join.card ≤ mC.join.sum :=
      multiset_sum_ge_mul_card_comm (fun y hy => by
        have := hcrem_ge3 y (Multiset.mem_of_le hmC_le hy); omega)
    clear * - hrem_c hrem_s h2_join hmC_rem hcn2_card hcn2_sum; omega
  have hmB_d_ub : (mB.map dF).sum + u₁ + u₂ ≤ (d - 2 * b.card) + 4 := by
    have hdB : (mB.map dF).sum + 2 * mB.join.card = mB.join.sum := multiset_join_map_d mB hmB_ge2t
    have hrem_eq : (b_rem - mB.join) + mB.join = b_rem := tsub_add_cancel_of_le hmB_le
    have hrem_c : (b_rem - mB.join).card + mB.join.card + 2 = b_n2.card := by
      have h1 := congrArg Multiset.card hrem_eq
      have h2 := congrArg Multiset.card hbrem_eq
      simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at h1 h2; clear * - h1 h2; omega
    have hrem_s : (b_rem - mB.join).sum + mB.join.sum + u₁ + u₂ = b_n2.sum := by
      have h1 := congrArg Multiset.sum hrem_eq
      have h2 := congrArg Multiset.sum hbrem_eq
      simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero] at h1 h2; clear * - h1 h2; omega
    have h2_rem : 2 * (b_rem - mB.join).card ≤ (b_rem - mB.join).sum :=
      multiset_sum_ge_mul_card_comm (fun x hx => by
        have := hbrem_ge3 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx); omega)
    have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
    clear * - hdB hrem_c hrem_s h2_rem hbn2_card hbn2_sum h2b_le; omega
  have hmC_d_ub : (mC.map dF).sum + v ≤ (d - 2 * c.card) + 2 := by
    have hdC : (mC.map dF).sum + 2 * mC.join.card = mC.join.sum := multiset_join_map_d mC hmC_ge2t
    have hrem_eq : (c_rem - mC.join) + mC.join = c_rem := tsub_add_cancel_of_le hmC_le
    have hrem_c : (c_rem - mC.join).card + mC.join.card + 1 = c_n2.card := by
      have h1 := congrArg Multiset.card hrem_eq
      have h2 := congrArg Multiset.card hcrem_eq
      simp only [Multiset.card_add, Multiset.card_cons] at h1 h2; clear * - h1 h2; omega
    have hrem_s : (c_rem - mC.join).sum + mC.join.sum + v = c_n2.sum := by
      have h1 := congrArg Multiset.sum hrem_eq
      have h2 := congrArg Multiset.sum hcrem_eq
      simp only [Multiset.sum_add, Multiset.sum_cons] at h1 h2; clear * - h1 h2; omega
    have h2_rem : 2 * (c_rem - mC.join).card ≤ (c_rem - mC.join).sum :=
      multiset_sum_ge_mul_card_comm (fun y hy => by
        have := hcrem_ge3 y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy); omega)
    have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
    clear * - hdC hrem_c hrem_s h2_rem hcn2_card hcn2_sum h2c_le; omega
  have hsupB : X₀ + (mC.map dF).sum ≤ (4 * b.count 2 - 4) + (mB.map wF).sum := by
    dsimp only [X₀]
    clear * - hmB_w_lb hmC_d_ub hsupB_num hu1_3 hv3 hp5 hb2_ge3; omega
  have hsupC : Y₀ + (mB.map dF).sum ≤ (4 * c.count 2 - 10) + (mC.map wF).sum := by
    dsimp only [Y₀]
    clear * - hmC_w_lb hmB_d_ub hsupC_num hu1_3 hu2_3 hv3 hp5 hc2_ge4; omega
  rcases pingpong_2d mB mC wF dF wF dF X₀ Y₀ 6 (4 * b.count 2 - 4) 4 (4 * c.count 2 - 10)
      (by clear * - hb2_ge3; omega)
      (by clear * - hc2_ge4; omega)
      (by dsimp only [X₀]; clear * - hX₀ hp5; omega)
      (by dsimp only [Y₀]; clear * - hY₀ hp5; omega)
      hmB_step hmC_step hsupB hsupC with
    ⟨S, Sc, hS_le, hSc_le, hLX, hUX, hLY, hUY⟩
  have hS_ge2t : ∀ t ∈ S, 2 * t.card ≤ t.sum := fun t ht => hmB_ge2t t (Multiset.mem_of_le hS_le ht)
  have hSc_ge2t : ∀ t ∈ Sc, 2 * t.card ≤ t.sum := fun t ht => hmC_ge2t t (Multiset.mem_of_le hSc_le ht)
  have hSw : (S.map wF).sum = S.join.sum + 2 * S.join.card := multiset_join_map_w S
  have hSd : (S.map dF).sum + 2 * S.join.card = S.join.sum := multiset_join_map_d S hS_ge2t
  have hScw : (Sc.map wF).sum = Sc.join.sum + 2 * Sc.join.card := multiset_join_map_w Sc
  have hScd : (Sc.map dF).sum + 2 * Sc.join.card = Sc.join.sum := multiset_join_map_d Sc hSc_ge2t
  have hS_ev : 2 ∣ S.join.sum := multiset_join_even_sum S (fun t ht => (hmB_prop t (Multiset.mem_of_le hS_le ht)).2.2.1)
  have hSc_ev : 2 ∣ Sc.join.sum := multiset_join_even_sum Sc (fun t ht => (hmC_prop t (Multiset.mem_of_le hSc_le ht)).2.2.1)
  let X := X₀ + (Sc.map dF).sum - (S.map wF).sum
  let Y := Y₀ + (S.map dF).sum - (Sc.map wF).sum
  have hXY_eq : X + Y + 4 * (S.join.card + Sc.join.card) = 4 * (p - 3) := by
    dsimp only [X, Y, X₀, Y₀]
    clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hp5 hu1_3 hv3; omega
  have hX_even : 2 ∣ X := by
    rcases hS_ev with ⟨ks, hks⟩; rcases hSc_ev with ⟨ksc, hksc⟩
    dsimp only [X, X₀]
    clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hv_odd hu1_3 hv3 hp5; omega
  have hS_join_le : S.join ≤ b_rem := le_trans (multiset_join_le_join hS_le) hmB_le
  have hSc_join_le : Sc.join ≤ c_rem := le_trans (multiset_join_le_join hSc_le) hmC_le
  have hS_no2 : S.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hbrem_ge3 2 (Multiset.mem_of_le hS_join_le h); omega)
  have hSc_no2 : Sc.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hcrem_ge3 2 (Multiset.mem_of_le hSc_join_le h); omega)
  by_cases hX4 : X % 4 = 0
  · let kb := X / 4
    let kc := Y / 4
    have hkb_b : 1 ≤ kb ∧ kb ≤ b.count 2 - 1 := by
      dsimp only [kb, X]; clear * - hLX hUX hX4 hb2_ge3; omega
    have hkc_b : 1 ≤ kc ∧ kc ≤ c.count 2 - 2 := by
      dsimp only [kc, Y]; clear * - hLY hUY hX4 hXY_eq hc2_ge4 hp5; omega
    have hb_sub : u₁ ::ₘ u₂ ::ₘ (S.join + Multiset.replicate kb 2) ≤ b := by
      have h1 : u₁ ::ₘ u₂ ::ₘ S.join ≤ b_n2 := by
        have h := add_le_add_left hS_join_le (u₁ ::ₘ u₂ ::ₘ 0)
        rw [hbrem_eq, add_comm] at h
        simpa [Multiset.cons_add] using h
      have h2 : Multiset.replicate kb 2 ≤ Multiset.replicate (b.count 2) 2 :=
        (Multiset.replicate_le_replicate 2).mpr (by omega)
      have h3 := add_le_add h1 h2
      rw [hsplit_b] at h3
      simpa [Multiset.cons_add] using h3
    have hc_sub : 2 ::ₘ 2 ::ₘ (v ::ₘ (Sc.join + Multiset.replicate kc 2)) ≤ c := by
      have h1 : v ::ₘ Sc.join ≤ c_n2 := by
        rw [← hcrem_eq]; exact Multiset.cons_le_cons v hSc_join_le
      have h2 : Multiset.replicate (kc + 2) 2 ≤ Multiset.replicate (c.count 2) 2 :=
        (Multiset.replicate_le_replicate 2).mpr (by omega)
      have h3 := add_le_add h1 h2
      rw [hsplit_c] at h3
      have heq : 2 ::ₘ 2 ::ₘ (v ::ₘ (Sc.join + Multiset.replicate kc 2)) =
          (v ::ₘ Sc.join) + Multiset.replicate (kc + 2) 2 := by
        simp only [Multiset.replicate_succ, ← Multiset.singleton_add]; abel
      rw [heq]; exact h3
    have h2_in_b1 : 2 ∈ S.join + Multiset.replicate kb 2 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have h2_in_b2 : 2 ∈ b - (u₁ ::ₘ u₂ ::ₘ (S.join + Multiset.replicate kb 2)) := by
      rw [← Multiset.count_pos, Multiset.count_sub,
        Multiset.count_cons_of_ne (by clear * - hu1_3; omega),
        Multiset.count_cons_of_ne (by clear * - hu2_3; omega),
        Multiset.count_add, hS_no2, Multiset.count_replicate_self]
      omega
    exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      hu1_odd hu1_3 hu2_odd hu2_3 hb_sub hc_sub (by simp)
      (by simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]
          dsimp only [kb, kc]; clear * - hXY_eq hX4 hp5; omega)
      (by
        simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        dsimp only [kb, kc, X, Y, X₀, Y₀] at hLX hLY hXY_eq hX4 ⊢
        clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hX4 hu1_3 hv3 hp5; omega)
      (Or.inr (Or.inl h2_in_b1)) (Or.inr (Or.inl h2_in_b2))
  · have hX2 : X % 4 = 2 := by rcases hX_even with ⟨k, hk⟩; omega
    let kb := (X - 2) / 4
    let kc := (Y + 6) / 4
    have hkb_b : 1 ≤ kb ∧ kb ≤ b.count 2 - 1 := by
      dsimp only [kb, X]; clear * - hLX hUX hX2 hb2_ge3; omega
    have hkc_b : 2 ≤ kc ∧ kc ≤ c.count 2 - 1 := by
      dsimp only [kc, Y]; clear * - hLY hUY hX2 hXY_eq hc2_ge4 hp5; omega
    have hc_sub : v ::ₘ (Sc.join + Multiset.replicate kc 2) ≤ c := by
      have h1 : v ::ₘ Sc.join ≤ c_n2 := by
        rw [← hcrem_eq]; exact Multiset.cons_le_cons v hSc_join_le
      have h2 : Multiset.replicate kc 2 ≤ Multiset.replicate (c.count 2) 2 :=
        (Multiset.replicate_le_replicate 2).mpr (by omega)
      have h3 := add_le_add h1 h2
      rw [hsplit_c] at h3
      simpa [Multiset.cons_add] using h3
    have hb_sub : u₂ ::ₘ (u₁ ::ₘ (S.join + Multiset.replicate kb 2)) ≤ b := by
      have h1 : u₂ ::ₘ u₁ ::ₘ S.join ≤ b_n2 := by
        have h := add_le_add_left hS_join_le (u₁ ::ₘ u₂ ::ₘ 0)
        rw [hbrem_eq] at h
        have heq : u₂ ::ₘ u₁ ::ₘ S.join = S.join + (u₁ ::ₘ u₂ ::ₘ 0) := by
          simp only [← Multiset.singleton_add]; abel
        rw [heq]; exact h
      have h2 : Multiset.replicate kb 2 ≤ Multiset.replicate (b.count 2) 2 :=
        (Multiset.replicate_le_replicate 2).mpr (by omega)
      have h3 := add_le_add h1 h2
      rw [hsplit_b] at h3
      simpa [Multiset.cons_add] using h3
    have h2_in_c1 : 2 ∈ Sc.join + Multiset.replicate kc 2 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have h2_in_b2 : 2 ∈ b - (u₂ ::ₘ (u₁ ::ₘ (S.join + Multiset.replicate kb 2))) := by
      rw [← Multiset.count_pos, Multiset.count_sub,
        Multiset.count_cons_of_ne (by clear * - hu2_3; omega),
        Multiset.count_cons_of_ne (by clear * - hu1_3; omega),
        Multiset.count_add, hS_no2, Multiset.count_replicate_self]
      omega
    exact realizable_swap (realizable_WB_gen (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
      hv_odd hv3 hu2_odd hu2_3 hc_sub hb_sub (by simp)
      (by simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]
          dsimp only [kb, kc]; clear * - hXY_eq hX2 hp5; omega)
      (by
        simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        dsimp only [kb, kc, X, Y, X₀, Y₀] at hLX hLY hXY_eq hX2 ⊢
        clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hX2 hu1_3 hv3 hp5; omega)
      (Or.inr (Or.inl h2_in_c1)) (Or.inr (Or.inr h2_in_b2)))

-- ============================================================================
-- Section 1: WW1 wrapper + Kernel-verified greedy solver for `3 ≤ s ≤ 8`
-- ============================================================================

/-- WW(r = 1) wrapper (`baseCycleWW_iter 1`) for `∀ x ∈ b, 2 ≤ x`, `∀ y ∈ c, 2 ≤ y`, `w₁ = w₂ = 3`. -/
private lemma realizable_WW1_gen {d p q s : ℕ} {b c b₁ c₁ : Multiset ℕ}
    (hp4 : 4 ≤ p) (hq7 : 7 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb_sub : Multiset.replicate 4 3 + b₁ ≤ b)
    (hc_sub : Multiset.replicate 5 2 + c₁ ≤ c)
    (hc1_ne : c₁ ≠ 0)
    (hp_eq : b₁.card + c₁.card + 3 = p)
    (hbal : 1 + b₁.sum = c₁.sum) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b₂ := b - (Multiset.replicate 4 3 + b₁)
  let c₂ := c - (Multiset.replicate 5 2 + c₁)
  have hb_eq : b₂ + (Multiset.replicate 4 3 + b₁) = b := tsub_add_cancel_of_le hb_sub
  have hc_eq : c₂ + (Multiset.replicate 5 2 + c₁) = c := tsub_add_cancel_of_le hc_sub
  have hb2_c : b₂.card + 4 + b₁.card = b.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; clear * - this; omega
  have hc2_c : c₂.card + 5 + c₁.card = c.card := by
    have := congrArg Multiset.card hc_eq; simp only [Multiset.card_add, Multiset.card_replicate] at this; clear * - this; omega
  have hb2_s : b₂.sum + 12 + b₁.sum = d := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; clear * - this; omega
  have hc2_s : c₂.sum + 10 + c₁.sum = d := by
    have := congrArg Multiset.sum hc_eq; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at this; clear * - this; omega
  let d₁ := c₁.sum; let d₂ := c₂.sum
  have hc2_sum : 10 + d₁ + d₂ = d := by dsimp only [d₁, d₂]; clear * - hc2_s; omega
  have hb1_ge2 : ∀ x ∈ b₁, 2 ≤ x := fun x hx => hb2 x (Multiset.mem_of_le (le_trans (Multiset.le_add_left _ _) hb_sub) hx)
  have hc1_ge2 : ∀ y ∈ c₁, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_le (le_trans (Multiset.le_add_left _ _) hc_sub) hy)
  have hb2_ge2 : ∀ x ∈ b₂, 2 ≤ x := fun x hx => hb2 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  have hc2_ge2 : ∀ y ∈ c₂, 2 ≤ y := fun y hy => hc2 y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy)
  have hb1_sum2 : 2 * b₁.card ≤ b₁.sum := multiset_sum_ge_mul_card_comm hb1_ge2
  have hc1_sum2 : 2 * c₁.card ≤ c₁.sum := multiset_sum_ge_mul_card_comm hc1_ge2
  have hb2_sum2 : 2 * b₂.card ≤ b₂.sum := multiset_sum_ge_mul_card_comm hb2_ge2
  have hc2_sum2 : 2 * c₂.card ≤ c₂.sum := multiset_sum_ge_mul_card_comm hc2_ge2
  have hd1_ge : p - 3 ≤ d₁ := by dsimp only [d₁]; clear * - hb1_sum2 hc1_sum2 hp_eq hbal hp4; omega
  have hd2_ge : q - 6 ≤ d₂ := by
    dsimp only [d₂]; clear * - hb2_sum2 hc2_sum2 hb2_c hc2_c hb2_s hc2_s hcard hp_eq hbal hq7; omega
  have hT1 : HasMultiTree d₁ (1 ::ₘ b₁) c₁ := by
    apply universal_multiTree ((1 ::ₘ b₁).card + c₁.card) rfl (by simp) hc1_ne
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · decide
      · have := hb1_ge2 x hx'; clear * - this; omega
    · intro y hy; have := hc1_ge2 y hy; clear * - this; omega
    · simp only [Multiset.sum_cons]; dsimp only [d₁]; clear * - hbal; omega
    · rfl
    · rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))]
      simp only [Multiset.card_cons]; dsimp only [d₁]; clear * - hd1_ge hp_eq hp4; omega
  have hT2 : HasMultiTree d₂ (1 ::ₘ b₂) c₂ := by
    have hc2_ne : c₂ ≠ 0 := by
      intro hc2_0
      have hc2_card0 : c₂.card = 0 := by rw [hc2_0]; rfl
      have hc2_sum0 : c₂.sum = 0 := by rw [hc2_0]; rfl
      clear * - hc2_card0 hc2_sum0 hb2_sum2 hb2_c hc2_c hb2_s hc2_s hcard hp_eq hbal hq7; omega
    apply universal_multiTree ((1 ::ₘ b₂).card + c₂.card) rfl (by simp) hc2_ne
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · decide
      · have := hb2_ge2 x hx'; clear * - this; omega
    · intro y hy; have := hc2_ge2 y hy; clear * - this; omega
    · simp only [Multiset.sum_cons]; dsimp only [d₂]; clear * - hb2_s hc2_s hbal; omega
    · rfl
    · rw [multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))]
      simp only [Multiset.card_cons]; dsimp only [d₂]; clear * - hd2_ge hb2_c hc2_c hcard hp_eq hq7; omega
  have hk1 : (1 ::ₘ b₁).card + c₁.card - 1 = p - 3 := by
    simp only [Multiset.card_cons]; clear * - hp_eq hp4; omega
  have hk2 : (1 ::ₘ b₂).card + c₂.card - 1 = q - 6 := by
    simp only [Multiset.card_cons]; clear * - hb2_c hc2_c hcard hp_eq hq7; omega
  rcases glue_baseCycleWW hk1 hk2 (baseCycleWW_iter 1) hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine realizable_cast (show (4 + 6 * 1) + d₁ + d₂ = d by clear * - hc2_sum; omega)
    ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 2 + 1 + (p - 3) = p by clear * - hp4; omega,
      show 2 + 4 * 1 + (q - 6) = q by clear * - hq7; omega,
      show 1 + (d₁ - (p - 3)) + (d₂ - (q - 6)) = s by clear * - hd1_ge hd2_ge hc2_sum hd hp4 hq7; omega]
  · rw [hfy, ← hb_eq]
    have hrep4 : Multiset.replicate 4 3 = 3 ::ₘ 3 ::ₘ Multiset.replicate (2 * 1) 3 := by decide
    rw [hrep4]; simp only [← Multiset.singleton_add]; abel
  · rw [hfz, ← hc_eq]
    have hrep5 : Multiset.replicate (2 + 3 * 1) 2 = Multiset.replicate 5 2 := rfl
    rw [hrep5]; abel

/-- Fast kernel greedy loop for solving `WB` / `WW0` / `WW1` balance equations on `(br, cr)`. -/
private def greedyLoop (kbMax kcMax B2 wRoot vRoot : ℕ) (prefC : Bool) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, X, Y, scN, br, cr =>
    if Nat.ble X (4 * kbMax) && Nat.beq (X % 4) 0 &&
       Nat.ble Y (4 * kcMax) && Nat.beq (Y % 4) 0 &&
       Nat.ble 1 (Y / 4 + scN) &&
       (Nat.beq wRoot 3 || Nat.ble 1 (X / 4) || Nat.ble 1 (Y / 4)) &&
       (Nat.beq vRoot 3 || Nat.ble (X / 4 + 1) B2 || Nat.ble (Y / 4 + 1) kcMax) then
      true
    else if Nat.ble (4 * kbMax + 1) X then
      match br with
      | [] => false
      | x :: br' =>
        if Nat.ble (x + 2) X then
          greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X - (x + 2)) (Y + (x - 2)) scN br' cr
        else
          greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel X Y scN br' cr
    else if Nat.ble (4 * kcMax + 1) Y then
      match cr with
      | [] => false
      | y :: cr' =>
        if Nat.ble (y + 2) Y then
          greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X + (y - 2)) (Y - (y + 2)) (scN + 1) br cr'
        else
          greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel X Y scN br cr'
    else if prefC then
      match cr with
      | y :: cr' =>
        if Nat.ble (y + 2) Y then
          greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X + (y - 2)) (Y - (y + 2)) (scN + 1) br cr'
        else
          match br with
          | x :: br' =>
            if Nat.ble (x + 2) X then
              greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X - (x + 2)) (Y + (x - 2)) scN br' cr
            else false
          | [] => false
      | [] =>
        match br with
        | x :: br' =>
          if Nat.ble (x + 2) X then
            greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X - (x + 2)) (Y + (x - 2)) scN br' cr
          else false
        | [] => false
    else
      match br with
      | x :: br' =>
        if Nat.ble (x + 2) X then
          greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X - (x + 2)) (Y + (x - 2)) scN br' cr
        else
          match cr with
          | y :: cr' =>
            if Nat.ble (y + 2) Y then
              greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X + (y - 2)) (Y - (y + 2)) (scN + 1) br cr'
            else false
          | [] => false
      | [] =>
        match cr with
        | y :: cr' =>
          if Nat.ble (y + 2) Y then
            greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel (X + (y - 2)) (Y - (y + 2)) (scN + 1) br cr'
          else false
        | [] => false

/-- Soundness of `greedyLoop`: whenever it returns `true`, there exist submultisets `sb ≤ br`, `sc ≤ cr`
    and `2`-counts `(kb, kc)` satisfying the exact balance, cardinality, nonemptiness, and `gcd = 1` conditions. -/
private lemma greedyLoop_sound (kbMax kcMax B2 wRoot vRoot : ℕ) (prefC : Bool) :
    ∀ (fuel X Y scN : ℕ) (br cr : List ℕ),
      (∀ x ∈ br, 2 ≤ x) → (∀ y ∈ cr, 2 ≤ y) →
      greedyLoop kbMax kcMax B2 wRoot vRoot prefC fuel X Y scN br cr = true →
      ∃ (sb sc : Multiset ℕ) (kb kc : ℕ),
        sb ≤ ↑br ∧ sc ≤ ↑cr ∧ kb ≤ kbMax ∧ kc ≤ kcMax ∧
        1 ≤ kc + scN + sc.card ∧
        (wRoot = 3 ∨ 1 ≤ kb ∨ 1 ≤ kc) ∧
        (vRoot = 3 ∨ kb < B2 ∨ kc < kcMax) ∧
        4 * kb + (sb.sum + 2 * sb.card) + 2 * sc.card = X + sc.sum ∧
        4 * kc + (sc.sum + 2 * sc.card) + 2 * sb.card = Y + sb.sum := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [greedyLoop] at h
  | succ f ih =>
    intro X Y scN br cr hbr hcr h
    unfold greedyLoop at h
    split at h
    · rename_i hdone
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hdone
      rcases hdone with ⟨⟨⟨⟨⟨⟨hXle, hX4⟩, hYle⟩, hY4⟩, hne⟩, hg1⟩, hg2⟩
      refine ⟨0, 0, X / 4, Y / 4, Multiset.zero_le _, Multiset.zero_le _,
        by clear * - hXle; omega, by clear * - hYle; omega,
        by simp; clear * - hne; omega, ?_, ?_,
        by simp; clear * - hX4; omega, by simp; clear * - hY4; omega⟩
      · rcases hg1 with (h1 | h1) | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · rcases hg2 with (h1 | h1) | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
    · split at h
      · cases br with
        | nil => simp at h
        | cons x br' =>
          have hx2 : 2 ≤ x := hbr x List.mem_cons_self
          have hbr' : ∀ u ∈ br', 2 ≤ u := fun u hu => hbr u (List.mem_cons_of_mem _ hu)
          simp only at h
          by_cases hle : Nat.ble (x + 2) X = true
          · rw [if_pos hle] at h; rw [Nat.ble_eq] at hle
            rcases ih _ _ _ _ _ hbr' hcr h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
            refine ⟨x ::ₘ sb, sc, kb, kc, Multiset.cons_le_cons x hsb, hsc, hkb, hkc, hne, hg1, hg2, ?_, ?_⟩
            · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle hx2; omega
            · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle hx2; omega
          · rw [if_neg hle] at h
            rcases ih _ _ _ _ _ hbr' hcr h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
            exact ⟨sb, sc, kb, kc, le_trans hsb (Multiset.le_cons_self _ _), hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
      · split at h
        · cases cr with
          | nil => simp at h
          | cons y cr' =>
            have hy2 : 2 ≤ y := hcr y List.mem_cons_self
            have hcr' : ∀ v ∈ cr', 2 ≤ v := fun v hv => hcr v (List.mem_cons_of_mem _ hv)
            simp only at h
            by_cases hle : Nat.ble (y + 2) Y = true
            · rw [if_pos hle] at h; rw [Nat.ble_eq] at hle
              rcases ih _ _ _ _ _ hbr hcr' h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
              refine ⟨sb, y ::ₘ sc, kb, kc, hsb, Multiset.cons_le_cons y hsc, hkb, hkc,
                by simp only [Multiset.card_cons]; clear * - hne; omega, hg1, hg2, ?_, ?_⟩
              · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle hy2; omega
              · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle hy2; omega
            · rw [if_neg hle] at h
              rcases ih _ _ _ _ _ hbr hcr' h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
              exact ⟨sb, sc, kb, kc, hsb, le_trans hsc (Multiset.le_cons_self _ _), hkb, hkc, hne, hg1, hg2, he1, he2⟩
        · by_cases hpc : prefC = true
          · rw [if_pos hpc] at h
            cases cr with
            | cons y cr' =>
              have hy2 : 2 ≤ y := hcr y List.mem_cons_self
              have hcr' : ∀ v ∈ cr', 2 ≤ v := fun v hv => hcr v (List.mem_cons_of_mem _ hv)
              simp only at h
              by_cases hle : Nat.ble (y + 2) Y = true
              · rw [if_pos hle] at h; rw [Nat.ble_eq] at hle
                rcases ih _ _ _ _ _ hbr hcr' h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
                refine ⟨sb, y ::ₘ sc, kb, kc, hsb, Multiset.cons_le_cons y hsc, hkb, hkc,
                  by simp only [Multiset.card_cons]; clear * - hne; omega, hg1, hg2, ?_, ?_⟩
                · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle hy2; omega
                · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle hy2; omega
              · rw [if_neg hle] at h
                cases br with
                | cons x br' =>
                  have hx2 : 2 ≤ x := hbr x List.mem_cons_self
                  have hbr' : ∀ u ∈ br', 2 ≤ u := fun u hu => hbr u (List.mem_cons_of_mem _ hu)
                  simp only at h
                  by_cases hle2 : Nat.ble (x + 2) X = true
                  · rw [if_pos hle2] at h; rw [Nat.ble_eq] at hle2
                    rcases ih _ _ _ _ _ hbr' hcr h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
                    refine ⟨x ::ₘ sb, sc, kb, kc, Multiset.cons_le_cons x hsb, hsc, hkb, hkc, hne, hg1, hg2, ?_, ?_⟩
                    · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle2 hx2; omega
                    · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle2 hx2; omega
                  · rw [if_neg hle2] at h; simp at h
                | nil => simp at h
            | nil =>
              cases br with
              | cons x br' =>
                have hx2 : 2 ≤ x := hbr x List.mem_cons_self
                have hbr' : ∀ u ∈ br', 2 ≤ u := fun u hu => hbr u (List.mem_cons_of_mem _ hu)
                simp only at h
                by_cases hle2 : Nat.ble (x + 2) X = true
                · rw [if_pos hle2] at h; rw [Nat.ble_eq] at hle2
                  rcases ih _ _ _ _ _ hbr' hcr h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
                  refine ⟨x ::ₘ sb, sc, kb, kc, Multiset.cons_le_cons x hsb, hsc, hkb, hkc, hne, hg1, hg2, ?_, ?_⟩
                  · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle2 hx2; omega
                  · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle2 hx2; omega
                · rw [if_neg hle2] at h; simp at h
              | nil => simp at h
          · rw [if_neg hpc] at h
            cases br with
            | cons x br' =>
              have hx2 : 2 ≤ x := hbr x List.mem_cons_self
              have hbr' : ∀ u ∈ br', 2 ≤ u := fun u hu => hbr u (List.mem_cons_of_mem _ hu)
              simp only at h
              by_cases hle : Nat.ble (x + 2) X = true
              · rw [if_pos hle] at h; rw [Nat.ble_eq] at hle
                rcases ih _ _ _ _ _ hbr' hcr h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
                refine ⟨x ::ₘ sb, sc, kb, kc, Multiset.cons_le_cons x hsb, hsc, hkb, hkc, hne, hg1, hg2, ?_, ?_⟩
                · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle hx2; omega
                · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle hx2; omega
              · rw [if_neg hle] at h
                cases cr with
                | cons y cr' =>
                  have hy2 : 2 ≤ y := hcr y List.mem_cons_self
                  have hcr' : ∀ v ∈ cr', 2 ≤ v := fun v hv => hcr v (List.mem_cons_of_mem _ hv)
                  simp only at h
                  by_cases hle2 : Nat.ble (y + 2) Y = true
                  · rw [if_pos hle2] at h; rw [Nat.ble_eq] at hle2
                    rcases ih _ _ _ _ _ hbr hcr' h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
                    refine ⟨sb, y ::ₘ sc, kb, kc, hsb, Multiset.cons_le_cons y hsc, hkb, hkc,
                      by simp only [Multiset.card_cons]; clear * - hne; omega, hg1, hg2, ?_, ?_⟩
                    · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle2 hy2; omega
                    · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle2 hy2; omega
                  · rw [if_neg hle2] at h; simp at h
                | nil => simp at h
            | nil =>
              cases cr with
              | cons y cr' =>
                have hy2 : 2 ≤ y := hcr y List.mem_cons_self
                have hcr' : ∀ v ∈ cr', 2 ≤ v := fun v hv => hcr v (List.mem_cons_of_mem _ hv)
                simp only at h
                by_cases hle2 : Nat.ble (y + 2) Y = true
                · rw [if_pos hle2] at h; rw [Nat.ble_eq] at hle2
                  rcases ih _ _ _ _ _ hbr hcr' h with ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
                  refine ⟨sb, y ::ₘ sc, kb, kc, hsb, Multiset.cons_le_cons y hsc, hkb, hkc,
                    by simp only [Multiset.card_cons]; clear * - hne; omega, hg1, hg2, ?_, ?_⟩
                  · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he1 hle2 hy2; omega
                  · simp only [Multiset.sum_cons, Multiset.card_cons]; clear * - he2 hle2 hy2; omega
                · rw [if_neg hle2] at h; simp at h
              | nil => simp at h

private def tryGreedyConfigAux (kbMax kcMax B2 wRoot vRoot X0 Y0 fuel : ℕ)
    (br brRev brOE cr crRev crOE : List ℕ) : Bool :=
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 br cr ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 br cr ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 br crRev ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 br crRev ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 br crOE ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 br crOE ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 brRev cr ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 brRev cr ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 brRev crRev ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 brRev crRev ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 brRev crOE ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 brRev crOE ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 brOE cr ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 brOE cr ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 brOE crRev ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 brOE crRev ||
  greedyLoop kbMax kcMax B2 wRoot vRoot false fuel X0 Y0 0 brOE crOE ||
  greedyLoop kbMax kcMax B2 wRoot vRoot true fuel X0 Y0 0 brOE crOE

/-- Try 3 canonical orderings of `br` and `cr` with both `prefC` flags. -/
private def tryGreedyConfig (kbMax kcMax B2 wRoot vRoot X0 Y0 : ℕ) (br cr : List ℕ) : Bool :=
  tryGreedyConfigAux kbMax kcMax B2 wRoot vRoot X0 Y0 (br.length + cr.length + 1)
    br br.reverse (br.filter (fun x => Nat.beq (x % 2) 1) ++ br.filter (fun x => Nat.beq (x % 2) 0))
    cr cr.reverse (cr.filter (fun y => Nat.beq (y % 2) 1) ++ cr.filter (fun y => Nat.beq (y % 2) 0))

private lemma perm_filter_odd_even (l : List ℕ) :
    (l.filter (fun x => Nat.beq (x % 2) 1) ++ l.filter (fun x => Nat.beq (x % 2) 0)).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a % 2 = 1
    · have h1 : Nat.beq (a % 2) 1 = true := Nat.beq_eq.mpr ha
      have h0 : Nat.beq (a % 2) 0 = false := by
        cases hb : Nat.beq (a % 2) 0
        · rfl
        · rw [Nat.beq_eq] at hb; omega
      simp only [List.filter_cons, h1, h0]
      exact ih.cons a
    · have h0 : Nat.beq (a % 2) 0 = true := Nat.beq_eq.mpr (by omega)
      have h1 : Nat.beq (a % 2) 1 = false := by
        cases hb : Nat.beq (a % 2) 1
        · rfl
        · rw [Nat.beq_eq] at hb; omega
      simp only [List.filter_cons, h1, h0]
      exact List.perm_middle.trans (ih.cons a)

private lemma tryGreedyConfig_sound {kbMax kcMax B2 wRoot vRoot X0 Y0 : ℕ} {br cr : List ℕ}
    (hbr : ∀ x ∈ br, 2 ≤ x) (hcr : ∀ y ∈ cr, 2 ≤ y)
    (h : tryGreedyConfig kbMax kcMax B2 wRoot vRoot X0 Y0 br cr = true) :
    ∃ (sb sc : Multiset ℕ) (kb kc : ℕ),
      sb ≤ ↑br ∧ sc ≤ ↑cr ∧ kb ≤ kbMax ∧ kc ≤ kcMax ∧
      1 ≤ kc + sc.card ∧
      (wRoot = 3 ∨ 1 ≤ kb ∨ 1 ≤ kc) ∧
      (vRoot = 3 ∨ kb < B2 ∨ kc < kcMax) ∧
      4 * kb + (sb.sum + 2 * sb.card) + 2 * sc.card = X0 + sc.sum ∧
      4 * kc + (sc.sum + 2 * sc.card) + 2 * sb.card = Y0 + sb.sum := by
  have hrev_b : br.reverse.Perm br := List.reverse_perm br
  have hrev_c : cr.reverse.Perm cr := List.reverse_perm cr
  have hoe_b := perm_filter_odd_even br
  have hoe_c := perm_filter_odd_even cr
  have hfrom : ∀ {bo co : List ℕ} {pc : Bool}, bo.Perm br → co.Perm cr →
      greedyLoop kbMax kcMax B2 wRoot vRoot pc (br.length + cr.length + 1) X0 Y0 0 bo co = true →
      ∃ (sb sc : Multiset ℕ) (kb kc : ℕ),
        sb ≤ ↑br ∧ sc ≤ ↑cr ∧ kb ≤ kbMax ∧ kc ≤ kcMax ∧
        1 ≤ kc + sc.card ∧
        (wRoot = 3 ∨ 1 ≤ kb ∨ 1 ≤ kc) ∧
        (vRoot = 3 ∨ kb < B2 ∨ kc < kcMax) ∧
        4 * kb + (sb.sum + 2 * sb.card) + 2 * sc.card = X0 + sc.sum ∧
        4 * kc + (sc.sum + 2 * sc.card) + 2 * sb.card = Y0 + sb.sum := by
    intro bo co pc hpb hpc hgl
    rcases greedyLoop_sound kbMax kcMax B2 wRoot vRoot pc _ X0 Y0 0 bo co
        (fun x hx => hbr x (hpb.subset hx)) (fun y hy => hcr y (hpc.subset hy)) hgl with
      ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
    have hmb : (↑bo : Multiset ℕ) = ↑br := Quotient.sound hpb
    have hmc : (↑co : Multiset ℕ) = ↑cr := Quotient.sound hpc
    exact ⟨sb, sc, kb, kc, hmb ▸ hsb, hmc ▸ hsc, hkb, hkc, by omega, hg1, hg2, he1, he2⟩
  unfold tryGreedyConfig tryGreedyConfigAux at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
      | exact hfrom (List.Perm.refl br) (List.Perm.refl cr) h
      | exact hfrom (List.Perm.refl br) hrev_c h
      | exact hfrom (List.Perm.refl br) hoe_c h
      | exact hfrom hrev_b (List.Perm.refl cr) h
      | exact hfrom hrev_b hrev_c h
      | exact hfrom hrev_b hoe_c h
      | exact hfrom hoe_b (List.Perm.refl cr) h
      | exact hfrom hoe_b hrev_c h
      | exact hfrom hoe_b hoe_c h

/-- One-sided greedy check (`WB`, `WW0`, and `WW1`) on ascending lists `(bn, cn)` of parts `≥ 3`. -/
private def tryGreedySide (B2 C2 p q : ℕ) (bn cn : List ℕ) : Bool :=
  let ob := bn.filter (fun x => Nat.beq (x % 2) 1)
  let oc := cn.filter (fun y => Nat.beq (y % 2) 1)
  match ob, oc with
  | w :: obRest, v :: _ =>
    let wbOk :=
      Nat.ble (w - 2) (2 * (p - 1)) &&
      tryGreedyConfig B2 C2 B2 w v (2 * (p - 1) - (w - 2)) (2 * (p - 1) + (w - 2)) (bn.erase w) (cn.erase v)
    let ww0Ok :=
      match obRest with
      | w2 :: _ =>
        Nat.ble 2 C2 && Nat.ble (w - 2) (2 * (p - 2)) &&
        tryGreedyConfig B2 (C2 - 2) B2 w w2 (2 * (p - 2) - (w - 2)) (2 * (p - 2) + (w - 2))
          ((bn.erase w).erase w2) cn
      | [] => false
    let ww1Ok :=
      Nat.ble 7 q && Nat.ble 4 (bn.count 3) && Nat.ble 5 C2 && Nat.ble 1 (2 * (p - 3)) &&
      tryGreedyConfig B2 (C2 - 5) B2 3 3 (2 * (p - 3) - 1) (2 * (p - 3) + 1)
        ((((bn.erase 3).erase 3).erase 3).erase 3) cn
    wbOk || ww0Ok || ww1Ok
  | _, _ => false

private lemma tryGreedySide_sound {d p q s B2 C2 q' : ℕ} {b c : Multiset ℕ} {bn cn : List ℕ}
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_le : B2 ≤ b.count 2) (hc2_le : C2 ≤ c.count 2) (hq_le : q' ≤ q)
    (hbn_le : (↑bn : Multiset ℕ) ≤ b.filter (· ≠ 2))
    (hcn_le : (↑cn : Multiset ℕ) ≤ c.filter (· ≠ 2))
    (h : tryGreedySide B2 C2 p q' bn cn = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsp_b : (↑bn : Multiset ℕ) + Multiset.replicate (b.count 2) 2 ≤ b := by
    have h1 := add_le_add hbn_le (le_refl (Multiset.replicate (b.count 2) 2))
    rwa [multiset_filter_add_replicate 2] at h1
  have hsp_c : (↑cn : Multiset ℕ) + Multiset.replicate (c.count 2) 2 ≤ c := by
    have h1 := add_le_add hcn_le (le_refl (Multiset.replicate (c.count 2) 2))
    rwa [multiset_filter_add_replicate 2] at h1
  have hbn3 : ∀ x ∈ bn, 3 ≤ x := fun x hx => by
    have hmem : x ∈ b.filter (· ≠ 2) := Multiset.mem_of_le hbn_le (Multiset.mem_coe.mpr hx)
    rcases Multiset.mem_filter.mp hmem with ⟨hxb, hne⟩; have := hb2 x hxb; omega
  have hcn3 : ∀ y ∈ cn, 3 ≤ y := fun y hy => by
    have hmem : y ∈ c.filter (· ≠ 2) := Multiset.mem_of_le hcn_le (Multiset.mem_coe.mpr hy)
    rcases Multiset.mem_filter.mp hmem with ⟨hyc, hne⟩; have := hc2 y hyc; omega
  unfold tryGreedySide at h
  cases hob : bn.filter (fun x => Nat.beq (x % 2) 1) with
  | nil => simp [hob] at h
  | cons w obRest =>
    cases hoc : cn.filter (fun y => Nat.beq (y % 2) 1) with
    | nil => simp [hob, hoc] at h
    | cons v ocRest =>
      simp only [hob, hoc, Bool.or_eq_true] at h
      have hw_f : w ∈ bn.filter (fun x => Nat.beq (x % 2) 1) := by rw [hob]; exact List.mem_cons_self
      have hv_f : v ∈ cn.filter (fun y => Nat.beq (y % 2) 1) := by rw [hoc]; exact List.mem_cons_self
      have hw_bn : w ∈ bn := (List.mem_filter.mp hw_f).1
      have hw_odd : ¬ 2 ∣ w := by have := Nat.beq_eq.mp (List.mem_filter.mp hw_f).2; omega
      have hw3 : 3 ≤ w := hbn3 w hw_bn
      have hv_cn : v ∈ cn := (List.mem_filter.mp hv_f).1
      have hv_odd : ¬ 2 ∣ v := by have := Nat.beq_eq.mp (List.mem_filter.mp hv_f).2; omega
      have hv3 : 3 ≤ v := hcn3 v hv_cn
      rcases h with (hwb | hww0) | hww1
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hwb
        rcases hwb with ⟨hle_w, hgc⟩
        rcases tryGreedyConfig_sound
            (fun x hx => by have := hbn3 x (List.mem_of_mem_erase hx); omega)
            (fun y hy => by have := hcn3 y (List.mem_of_mem_erase hy); omega) hgc with
          ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
        have hsb_2 : ∀ x ∈ sb, 2 ≤ x := fun x hx => by
          have := hbn3 x (List.mem_of_mem_erase (Multiset.mem_coe.mp (Multiset.mem_of_le hsb hx))); omega
        have hsc_2 : ∀ y ∈ sc, 2 ≤ y := fun y hy => by
          have := hcn3 y (List.mem_of_mem_erase (Multiset.mem_coe.mp (Multiset.mem_of_le hsc hy))); omega
        have hsb_no2 : sb.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
          have := hbn3 2 (List.mem_of_mem_erase (Multiset.mem_coe.mp (Multiset.mem_of_le hsb hm))); omega)
        have hsc_no2 : sc.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
          have := hcn3 2 (List.mem_of_mem_erase (Multiset.mem_coe.mp (Multiset.mem_of_le hsc hm))); omega)
        have hb_sub : w ::ₘ (sb + Multiset.replicate kb 2) ≤ b := by
          have h1 : w ::ₘ sb ≤ (↑bn : Multiset ℕ) := by
            have := Multiset.cons_le_cons w hsb
            rwa [← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.mpr hw_bn)] at this
          have h2 := le_trans (add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kb ≤ b.count 2 by omega))) hsp_b
          simpa [Multiset.cons_add] using h2
        have hc_sub : v ::ₘ (sc + Multiset.replicate kc 2) ≤ c := by
          have h1 : v ::ₘ sc ≤ (↑cn : Multiset ℕ) := by
            have := Multiset.cons_le_cons v hsc
            rwa [← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.mpr hv_cn)] at this
          have h2 := le_trans (add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by omega))) hsp_c
          simpa [Multiset.cons_add] using h2
        have hc1_ne : sc + Multiset.replicate kc 2 ≠ 0 := by
          apply Multiset.card_pos.mp; simp only [Multiset.card_add, Multiset.card_replicate]; clear * - hne; omega
        have hgcd1 : w = 3 ∨ 2 ∈ sb + Multiset.replicate kb 2 ∨ 2 ∈ sc + Multiset.replicate kc 2 := by
          rcases hg1 with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
          · exact Or.inr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
        have hgcd2 : v = 3 ∨ 2 ∈ b - (w ::ₘ (sb + Multiset.replicate kb 2)) ∨
            2 ∈ c - (v ::ₘ (sc + Multiset.replicate kc 2)) := by
          rcases hg2 with h1 | h1 | h1
          · exact Or.inl h1
          · refine Or.inr (Or.inl ?_)
            rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega),
              Multiset.count_add, hsb_no2, Multiset.count_replicate_self]; omega
          · refine Or.inr (Or.inr ?_)
            rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega),
              Multiset.count_add, hsc_no2, Multiset.count_replicate_self]; omega
        exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
          hw_odd hw3 hv_odd hv3 hb_sub hc_sub hc1_ne
          (by simp only [Multiset.card_add, Multiset.card_replicate]; clear * - he1 he2 hle_w hp5 hw3; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - he1 he2 hle_w hp5 hw3; omega)
          hgcd1 hgcd2
      · cases obRest with
        | nil => simp at hww0
        | cons w2 obTail =>
          simp only [Bool.and_eq_true, Nat.ble_eq] at hww0
          rcases hww0 with ⟨⟨hc2_2, hle_w⟩, hgc⟩
          have hw12_le : w ::ₘ w2 ::ₘ 0 ≤ (↑bn : Multiset ℕ) := by
            have h1 : w ::ₘ w2 ::ₘ 0 ≤ (↑(bn.filter (fun x => Nat.beq (x % 2) 1)) : Multiset ℕ) := by
              rw [hob]; change w ::ₘ w2 ::ₘ 0 ≤ w ::ₘ w2 ::ₘ (↑obTail : Multiset ℕ)
              exact Multiset.cons_le_cons w (Multiset.cons_le_cons w2 (Multiset.zero_le _))
            have hsub : (↑(bn.filter (fun x => Nat.beq (x % 2) 1)) : Multiset ℕ) ≤ ↑bn :=
              List.filter_sublist.subperm
            exact le_trans h1 hsub
          have hw2_er : w2 ∈ bn.erase w := by
            rw [← Multiset.mem_coe, ← Multiset.coe_erase]
            have h2 := Multiset.le_iff_count.mp hw12_le w2
            rw [← Multiset.count_pos]
            by_cases heq : w = w2
            · subst heq; rw [Multiset.count_erase_self]
              simp only [Multiset.count_cons_self, Multiset.count_zero] at h2; clear * - h2; omega
            · rw [Multiset.count_erase_of_ne (Ne.symm heq)]
              simp only [Multiset.count_cons_of_ne (Ne.symm heq), Multiset.count_cons_self, Multiset.count_zero] at h2
              clear * - h2; omega
          have hw2_odd : ¬ 2 ∣ w2 := by
            have hmem : w2 ∈ bn.filter (fun x => Nat.beq (x % 2) 1) := by
              rw [hob]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have := Nat.beq_eq.mp (List.mem_filter.mp hmem).2; omega
          have hw2_3 : 3 ≤ w2 := hbn3 w2 (List.mem_of_mem_erase hw2_er)
          rcases tryGreedyConfig_sound
              (fun x hx => by have := hbn3 x (List.mem_of_mem_erase (List.mem_of_mem_erase hx)); omega)
              (fun y hy => by have := hcn3 y hy; omega) hgc with
            ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, hg1, hg2, he1, he2⟩
          have hsb_no2 : sb.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
            have := hbn3 2 (List.mem_of_mem_erase (List.mem_of_mem_erase (Multiset.mem_coe.mp (Multiset.mem_of_le hsb hm)))); omega)
          have hsc_no2 : sc.count 2 = 0 := Multiset.count_eq_zero.mpr (fun hm => by
            have := hcn3 2 (Multiset.mem_coe.mp (Multiset.mem_of_le hsc hm)); omega)
          have hb_sub : w ::ₘ w2 ::ₘ (sb + Multiset.replicate kb 2) ≤ b := by
            have h1 : w ::ₘ w2 ::ₘ sb ≤ (↑bn : Multiset ℕ) := by
              have h0 := Multiset.cons_le_cons w2 hsb
              rw [← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.mpr hw2_er)] at h0
              have h0' := Multiset.cons_le_cons w h0
              rwa [← Multiset.coe_erase, Multiset.cons_erase (Multiset.mem_coe.mpr hw_bn)] at h0'
            have h2 := le_trans (add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kb ≤ b.count 2 by omega))) hsp_b
            simpa [Multiset.cons_add] using h2
          have hc_sub : 2 ::ₘ 2 ::ₘ (sc + Multiset.replicate kc 2) ≤ c := by
            have h2 := le_trans (add_le_add hsc ((Multiset.replicate_le_replicate 2).mpr (show kc + 2 ≤ c.count 2 by omega))) hsp_c
            have heq : 2 ::ₘ 2 ::ₘ (sc + Multiset.replicate kc 2) = sc + Multiset.replicate (kc + 2) 2 := by
              simp only [Multiset.replicate_succ, ← Multiset.singleton_add]; abel
            rwa [heq]
          have hc1_ne : sc + Multiset.replicate kc 2 ≠ 0 := by
            apply Multiset.card_pos.mp; simp only [Multiset.card_add, Multiset.card_replicate]; clear * - hne; omega
          have hgcd1 : w = 3 ∨ 2 ∈ sb + Multiset.replicate kb 2 ∨ 2 ∈ sc + Multiset.replicate kc 2 := by
            rcases hg1 with h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
            · exact Or.inr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))))
          have hgcd2 : w2 = 3 ∨ 2 ∈ b - (w ::ₘ w2 ::ₘ (sb + Multiset.replicate kb 2)) ∨
              2 ∈ c - (2 ::ₘ 2 ::ₘ (sc + Multiset.replicate kc 2)) := by
            rcases hg2 with h1 | h1 | h1
            · exact Or.inl h1
            · refine Or.inr (Or.inl ?_)
              rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega),
                Multiset.count_cons_of_ne (by omega), Multiset.count_add, hsb_no2, Multiset.count_replicate_self]; omega
            · refine Or.inr (Or.inr ?_)
              rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_self, Multiset.count_cons_self,
                Multiset.count_add, hsc_no2, Multiset.count_replicate_self]; omega
          exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
            hw_odd hw3 hw2_odd hw2_3 hb_sub hc_sub hc1_ne
            (by simp only [Multiset.card_add, Multiset.card_replicate]; clear * - he1 he2 hle_w hp5 hw3; omega)
            (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - he1 he2 hle_w hp5 hw3; omega)
            hgcd1 hgcd2
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hww1
        rcases hww1 with ⟨⟨⟨⟨hq7, hb3_4⟩, hc2_5⟩, hle1⟩, hgc⟩
        rcases tryGreedyConfig_sound
            (fun x hx => by
              have := hbn3 x (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hx))))
              omega)
            (fun y hy => by have := hcn3 y hy; omega) hgc with
          ⟨sb, sc, kb, kc, hsb, hsc, hkb, hkc, hne, _, _, he1, he2⟩
        have hb_sub : Multiset.replicate 4 3 + (sb + Multiset.replicate kb 2) ≤ b := by
          have h1 : Multiset.replicate 4 3 + sb ≤ (↑bn : Multiset ℕ) := by
            rw [Multiset.le_iff_count]; intro x
            have hle_sb := Multiset.le_iff_count.mp hsb x
            simp only [Multiset.count_add, Multiset.count_replicate, Multiset.coe_count] at hle_sb ⊢
            by_cases hx3 : x = 3
            · subst hx3; simp only [List.count_erase_self] at hle_sb; simp; clear * - hle_sb hb3_4; omega
            · simp only [List.count_erase_of_ne hx3] at hle_sb; simp [Ne.symm hx3]; exact hle_sb
          have h2 := le_trans (add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kb ≤ b.count 2 by omega))) hsp_b
          simpa [add_assoc] using h2
        have hc_sub : Multiset.replicate 5 2 + (sc + Multiset.replicate kc 2) ≤ c := by
          have h2 := le_trans (add_le_add hsc ((Multiset.replicate_le_replicate 2).mpr (show kc + 5 ≤ c.count 2 by omega))) hsp_c
          have heq : Multiset.replicate 5 2 + (sc + Multiset.replicate kc 2) = sc + Multiset.replicate (kc + 5) 2 := by
            rw [Multiset.replicate_add]; abel
          rwa [heq]
        have hc1_ne : sc + Multiset.replicate kc 2 ≠ 0 := by
          apply Multiset.card_pos.mp; simp only [Multiset.card_add, Multiset.card_replicate]; clear * - hne; omega
        exact realizable_WW1_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2 hb_sub hc_sub hc1_ne
          (by simp only [Multiset.card_add, Multiset.card_replicate]; clear * - he1 he2 hle1 hp5; omega)
          (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; clear * - he1 he2 hle1 hp5; omega)

/-- Structurally-recursive partition generator for `s = 3..8` kernel verification. -/
private def checkParts : ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | 0, _, _, _, _ => false
  | _ + 1, 0, _, acc, f => f acc.reverse
  | fuel + 1, rem + 1, minV, acc, f =>
    natAll minV (rem + 1) fun v =>
      checkParts fuel (rem + 1 - v) v ((v + 2) :: acc) f

private lemma checkParts_spec : ∀ (fuel rem minV : ℕ) (acc : List ℕ) (f : List ℕ → Bool),
    rem < fuel → 1 ≤ minV →
    checkParts fuel rem minV acc f = true →
    ∀ L : List ℕ, L.Pairwise (· ≤ ·) → (∀ x ∈ L, minV + 2 ≤ x) →
      (L.map (· - 2)).sum = rem →
      f (acc.reverse ++ L) = true := by
  intro fuel
  induction fuel with
  | zero => intro rem _ _ _ hlt; omega
  | succ f' ih =>
    intro rem minV acc f hlt hmin1 hchk L hpw hge hsum
    cases rem with
    | zero =>
      have hL0 : L = [] := by
        cases L with
        | nil => rfl
        | cons x t =>
          have hx := hge x List.mem_cons_self
          simp only [List.map_cons, List.sum_cons] at hsum; omega
      subst hL0; simpa [checkParts] using hchk
    | succ r =>
      cases L with
      | nil => simp at hsum
      | cons x t =>
        have hx_ge : minV + 2 ≤ x := hge x List.mem_cons_self
        simp only [List.map_cons, List.sum_cons] at hsum
        have hv_lo : minV ≤ x - 2 := by omega
        have hv_hi : x - 2 ≤ r + 1 := by omega
        unfold checkParts at hchk
        have hstep := natAll_spec minV (r + 1) _ hchk (x - 2) hv_lo hv_hi
        have hpw_t : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
        have hge_t : ∀ y ∈ t, (x - 2) + 2 ≤ y := fun y hy => by
          have := (List.pairwise_cons.mp hpw).1 y hy; omega
        have hsum_t : (t.map (· - 2)).sum = r + 1 - (x - 2) := by omega
        have hres := ih (r + 1 - (x - 2)) (x - 2) ((x - 2 + 2) :: acc) f (by omega) (by omega) hstep t hpw_t hge_t hsum_t
        have hx_eq : x - 2 + 2 = x := by omega
        rw [hx_eq, List.reverse_cons, List.append_assoc] at hres
        simpa using hres

private def minOddList : List ℕ → ℕ
  | [] => 0
  | x :: t => if Nat.beq (x % 2) 1 then x else minOddList t

private def maxOddList : List ℕ → ℕ
  | [] => 0
  | x :: t =>
    let r := maxOddList t
    if Nat.beq (x % 2) 1 then (if Nat.ble r x then x else r) else r

private def countOddList : List ℕ → ℕ
  | [] => 0
  | x :: t => (if Nat.beq (x % 2) 1 then 1 else 0) + countOddList t

private def countEqList (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: t => (if Nat.beq x v then 1 else 0) + countEqList v t

private def hasGe4List : List ℕ → Bool
  | [] => false
  | x :: t => Nat.ble 4 x || hasGe4List t

private def fastSkipFrob45 (b2 c2 p eb ec lB lC b3 vl : ℕ) : Bool :=
  Nat.ble 8 p && Nat.ble 4 b3 && Nat.ble 4 b2 && Nat.ble 5 c2 &&
  Nat.ble eb (4 * b2 - 8) && Nat.ble (ec + 6) (4 * c2 - 10 + vl) &&
  Nat.ble (2 * p - 3 + ec + 2) (4 * b2 + 3 + vl + (eb - 4) + 4 * (lB - 4)) &&
  Nat.ble (2 * p - 1 + (eb - 4) + vl) (4 * c2 - 7 + ec + 2 + 4 * (lC - 1))

private def fastSkipMod5 (b2 c2 p eb ec lB lC b3 _vl : ℕ) : Bool :=
  Nat.ble 6 p && Nat.ble 2 b2 && Nat.ble 5 b3 && Nat.ble 5 c2 &&
  withNat (if Nat.ble (b2 - 2) ((2 * p - 11) / 4) then b2 - 2 else (2 * p - 11) / 4) fun mb =>
    Nat.ble (eb + 4) (5 * b3 - 15 + b3) &&
    Nat.ble (ec + 3) (5 * c2 - 17) &&
    Nat.ble (4 * (b2 - mb) + 5) (2 * (b2 + lB + c2 + lC - p)) &&
    Nat.ble (3 * p + eb + 10) (5 * (c2 + lC) + mb)

/-- Check one valid `(s, eb, ec, bn, cn)` pair over all valid `(b2, p)` not covered by fast algebraic skips. -/
private def checkPairS (s eb ec : ℕ) (bn cn : List ℕ) : Bool :=
  withNat (countOddList bn) fun ob =>
  withNat (countOddList cn) fun oc =>
  if Nat.beq ob 0 || Nat.beq oc 0 || !(Nat.beq (ob % 2) (oc % 2)) ||
     (Nat.beq ob 1 && Nat.beq oc 1) || !(hasGe4List bn || hasGe4List cn) then
    true
  else
    withNat (minOddList bn) fun u1 =>
    withNat (minOddList cn) fun v1 =>
    withNat (maxOddList bn) fun ul =>
    withNat (maxOddList cn) fun vl =>
    withNat (countEqList 3 bn) fun b3 =>
    withNat (countEqList 3 cn) fun c3 =>
    withNat bn.length fun lB =>
    withNat cn.length fun lC =>
    withNat ((eb - ec) / 2) fun diff =>
    withNat (maxB 1 (maxB (s + 2 - lB) (3 + lC - (lB + diff)))) fun b2Lo =>
    withNat (maxB (2 * s + 5) (2 * s + 5 + lC - (lB + diff))) fun b2Hi =>
    natAll b2Lo b2Hi fun b2 =>
      withNat (b2 + lB) fun B =>
      withNat (B + diff) fun C =>
      withNat (C - lC) fun c2 =>
      withNat (2 * B + eb) fun d =>
      if !(Nat.ble 3 c2) || (Nat.ble (2 * s + 6) b2 && Nat.ble (2 * s + 6) c2) ||
         !(Nat.ble (C + 6) d) then
        true
      else
        withNat (B + C) fun pq =>
        natAll 5 (pq / 2) fun p =>
          withNat (pq - p) fun q =>
          if Nat.ble (p + 1) q &&
             ((Nat.ble (p - 1) b2 && Nat.ble p c2) || (Nat.ble (p - 1) c2 && Nat.ble p b2)) then
            true
          else if Nat.ble 5 b2 && Nat.ble 5 c2 &&
                  Nat.ble (u1 + 10) (2 * p) && Nat.ble (v1 + 10) (2 * p) &&
                  Nat.ble (2 * eb + 21) (4 * b2) && Nat.ble (2 * ec + 21) (4 * c2) &&
                  Nat.ble (2 * p + ec + 11) (4 * B) && Nat.ble (2 * p + eb + 11) (4 * C) then
            true
          else if fastSkipFrob45 b2 c2 p eb ec lB lC b3 vl ||
                  fastSkipFrob45 c2 b2 p ec eb lC lB c3 ul ||
                  fastSkipMod5 b2 c2 p eb ec lB lC b3 vl ||
                  fastSkipMod5 c2 b2 p ec eb lC lB c3 ul then
            true
          else
            tryGreedySide b2 c2 p q bn cn || tryGreedySide c2 b2 p q cn bn

private def checkForSEb (s eb : ℕ) : Bool :=
  withNat (2 * s - eb) fun ec =>
  if Nat.beq ((eb - ec) % 2) 1 then true
  else
    checkParts (eb + 1) eb 1 [] fun bn =>
      checkParts (ec + 1) ec 1 [] fun cn =>
        checkPairS s eb ec bn cn

private def checkAllForS (s : ℕ) : Bool :=
  natAll s (2 * s - 1) fun eb => checkForSEb s eb

private lemma h2_s3_ok : checkAllForS 3 = true := by decide +kernel

private lemma h2_s4_ok : checkAllForS 4 = true := by decide +kernel

private lemma h2_s5_ok : checkAllForS 5 = true := by decide +kernel

private lemma h2_s6_ok : checkAllForS 6 = true := by decide +kernel

private lemma h2_s7_ok : checkAllForS 7 = true := by decide +kernel

private lemma h2_s8_eb8_ok : checkForSEb 8 8 = true := by decide +kernel

private lemma h2_s8_eb9_ok : checkForSEb 8 9 = true := by decide +kernel

private lemma h2_s8_eb10_ok : checkForSEb 8 10 = true := by decide +kernel

private lemma h2_s8_eb11_ok : checkForSEb 8 11 = true := by decide +kernel

private lemma h2_s8_eb12_ok : checkForSEb 8 12 = true := by decide +kernel

private lemma h2_s8_eb13_ok : checkForSEb 8 13 = true := by decide +kernel

private lemma h2_s8_eb14_ok : checkForSEb 8 14 = true := by decide +kernel

private lemma h2_s8_eb15_ok : checkForSEb 8 15 = true := by decide +kernel

-- ============================================================================
-- Section 2: Multiset decomposition, odd-root extraction, and filtered chunking
-- ============================================================================

private lemma multiset_join_map_singleton (s : Multiset ℕ) :
    (s.map (fun x => ({x} : Multiset ℕ))).join = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma multiset_join_map_w3 (C : Multiset (Multiset ℕ)) :
    (C.map (fun t => t.sum + 3 * t.card)).sum = C.join.sum + 3 * C.join.card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.join_cons, Multiset.sum_add, Multiset.card_add]
    omega

private lemma multiset_join_map_d3 (C : Multiset (Multiset ℕ)) (hge : ∀ t ∈ C, 3 * t.card ≤ t.sum) :
    (C.map (fun t => t.sum - 3 * t.card)).sum + 3 * C.join.card = C.join.sum := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    have ht := hge t (Multiset.mem_cons_self _ _)
    have hs := ih (fun u hu => hge u (Multiset.mem_cons_of_mem hu))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.join_cons, Multiset.sum_add, Multiset.card_add]
    omega

/-- Extract the smallest odd element of `m` when `m.gcd = 1` and `∀ x ∈ m, 2 ≤ x`. -/
private lemma exists_min_odd {m : Multiset ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x) (hgcd : m.gcd = 1) :
    ∃ u : ℕ, ¬ 2 ∣ u ∧ 3 ≤ u ∧ u ∈ m ∧ ∀ x ∈ m, x % 2 = 1 → u ≤ x := by
  let od := m.filter (fun n => n % 2 = 1)
  have hod_ne : od ≠ 0 := by
    intro h0
    have h2dvd : ∀ x ∈ m, 2 ∣ x := fun x hx => by
      by_contra hnd
      have hm_od : x ∈ od := Multiset.mem_filter.mpr ⟨hx, by omega⟩
      rw [h0] at hm_od; simp at hm_od
    have h2g : 2 ∣ m.gcd := Multiset.dvd_gcd.mpr h2dvd
    rw [hgcd] at h2g; omega
  rcases multiset_min_exists hod_ne with ⟨u, hu, hmin⟩
  rcases Multiset.mem_filter.mp hu with ⟨hum, hu1⟩
  exact ⟨u, by omega, by have := hm2 u hum; omega, hum, fun x hx hx1 => hmin x (Multiset.mem_filter.mpr ⟨hx, hx1⟩)⟩

/-- Extract the largest odd element of `m` when `m.gcd = 1` and `∀ x ∈ m, 2 ≤ x`. -/
private lemma exists_max_odd {m : Multiset ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x) (hgcd : m.gcd = 1) :
    ∃ u : ℕ, ¬ 2 ∣ u ∧ 3 ≤ u ∧ u ∈ m ∧ ∀ x ∈ m, x % 2 = 1 → x ≤ u := by
  let od := m.filter (fun n => n % 2 = 1)
  have hod_ne : od ≠ 0 := by
    intro h0
    have h2dvd : ∀ x ∈ m, 2 ∣ x := fun x hx => by
      by_contra hnd
      have hm_od : x ∈ od := Multiset.mem_filter.mpr ⟨hx, by omega⟩
      rw [h0] at hm_od; simp at hm_od
    have h2g : 2 ∣ m.gcd := Multiset.dvd_gcd.mpr h2dvd
    rw [hgcd] at h2g; omega
  rcases multiset_max_exists hod_ne with ⟨u, hu, hmax⟩
  rcases Multiset.mem_filter.mp hu with ⟨hum, hu1⟩
  exact ⟨u, by omega, by have := hm2 u hum; omega, hum, fun x hx hx1 => hmax x (Multiset.mem_filter.mpr ⟨hx, hx1⟩)⟩

/-- Extract the two smallest odd elements of `m` when `2 ≤ o(m)`. -/
private lemma exists_two_min_odds {m : Multiset ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x)
    (h2 : 2 ≤ (m.filter (fun n => n % 2 = 1)).card) :
    ∃ u₁ u₂ : ℕ, ¬ 2 ∣ u₁ ∧ 3 ≤ u₁ ∧ ¬ 2 ∣ u₂ ∧ 3 ≤ u₂ ∧ u₁ ≤ u₂ ∧
      u₁ ::ₘ u₂ ::ₘ 0 ≤ m ∧ (∀ x ∈ m, x % 2 = 1 → u₁ ≤ x) ∧ (2 ≤ m.count 3 → u₂ = 3) := by
  let od := m.filter (fun n => n % 2 = 1)
  have hne1 : od ≠ 0 := Multiset.card_pos.mp (by dsimp only [od]; clear * - h2; omega)
  rcases multiset_min_exists hne1 with ⟨u₁, hu1, hmin1⟩
  let od1 := od.erase u₁
  have hne2 : od1 ≠ 0 := by
    apply Multiset.card_pos.mp; dsimp only [od1]
    rw [Multiset.card_erase_of_mem hu1, Nat.pred_eq_sub_one]; dsimp only [od]; clear * - h2; omega
  rcases multiset_min_exists hne2 with ⟨u₂, hu2, hmin2⟩
  have hu2_od : u₂ ∈ od := Multiset.mem_of_mem_erase hu2
  have hle : u₁ ::ₘ u₂ ::ₘ 0 ≤ od := by
    have h1 := Multiset.cons_le_cons u₁ (Multiset.singleton_le.mpr hu2)
    rwa [Multiset.cons_erase hu1] at h1
  rcases Multiset.mem_filter.mp hu1 with ⟨hu1m, hu1o⟩
  rcases Multiset.mem_filter.mp hu2_od with ⟨hu2m, hu2o⟩
  refine ⟨u₁, u₂, by omega, by have := hm2 u₁ hu1m; omega, by omega, by have := hm2 u₂ hu2m; omega,
    hmin1 u₂ hu2_od, le_trans hle (Multiset.filter_le _ m),
    fun x hx hx1 => hmin1 x (Multiset.mem_filter.mpr ⟨hx, hx1⟩), ?_⟩
  intro h3
  have h3_od : 2 ≤ od.count 3 := by
    dsimp only [od]; rw [Multiset.count_filter_of_pos (by decide)]; exact h3
  have h3_od1 : 3 ∈ od1 := by
    rw [← Multiset.count_pos]; dsimp only [od1]
    by_cases h : 3 = u₁
    · subst h; rw [Multiset.count_erase_self]; omega
    · rw [Multiset.count_erase_of_ne h]; omega
  have hu2_le3 := hmin2 3 h3_od1
  have hu2_ge3 := hm2 u₂ hu2m; omega

/-- Exact `{2, 3, 4, ≥5}` decomposition of a multiset with all parts `≥ 2`. -/
private lemma decomp_2345 {m : Multiset ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x) :
    m.count 2 + m.count 3 + m.count 4 + (m.filter (5 ≤ ·)).card = m.card ∧
    2 * m.count 2 + 3 * m.count 3 + 4 * m.count 4 + 5 * (m.filter (5 ≤ ·)).card +
      ((m.filter (5 ≤ ·)).map (· - 5)).sum = m.sum := by
  have hsp2 : m.filter (· ≠ 2) + Multiset.replicate (m.count 2) 2 = m := multiset_filter_add_replicate 2
  have hm3_c3 : (m.filter (· ≠ 2)).count 3 = m.count 3 := Multiset.count_filter_of_pos (by decide)
  have hsp3 : (m.filter (· ≠ 2)).filter (· ≠ 3) + Multiset.replicate (m.count 3) 3 = m.filter (· ≠ 2) := by
    rw [← hm3_c3]; exact multiset_filter_add_replicate 3
  have hm4_c4 : ((m.filter (· ≠ 2)).filter (· ≠ 3)).count 4 = m.count 4 := by
    rw [Multiset.count_filter_of_pos (by decide), Multiset.count_filter_of_pos (by decide)]
  have hsp4 : ((m.filter (· ≠ 2)).filter (· ≠ 3)).filter (· ≠ 4) + Multiset.replicate (m.count 4) 4 =
      (m.filter (· ≠ 2)).filter (· ≠ 3) := by
    rw [← hm4_c4]; exact multiset_filter_add_replicate 4
  have hm5_eq : ((m.filter (· ≠ 2)).filter (· ≠ 3)).filter (· ≠ 4) = m.filter (5 ≤ ·) := by
    rw [Multiset.ext]; intro x
    simp only [Multiset.count_filter]
    by_cases hxm : x ∈ m
    · have h2 := hm2 x hxm
      by_cases h5 : 5 ≤ x
      · have hne2 : x ≠ 2 := by omega
        have hne3 : x ≠ 3 := by omega
        have hne4 : x ≠ 4 := by omega
        simp [h5, hne2, hne3, hne4]
      · have hnot : ¬ (x ≠ 4 ∧ x ≠ 3 ∧ x ≠ 2) := by omega
        by_cases h4 : x = 4
        · simp [h4]
        · by_cases h3 : x = 3
          · simp [h3]
          · have h2e : x = 2 := by omega
            simp [h2e]
    · have hc0 : m.count x = 0 := Multiset.count_eq_zero.mpr hxm
      simp [hc0]
  rw [hm5_eq] at hsp4
  have hc2 := congrArg Multiset.card hsp2
  have hc3 := congrArg Multiset.card hsp3
  have hc4 := congrArg Multiset.card hsp4
  have hs2 := congrArg Multiset.sum hsp2
  have hs3 := congrArg Multiset.sum hsp3
  have hs4 := congrArg Multiset.sum hsp4
  simp only [Multiset.card_add, Multiset.card_replicate] at hc2 hc3 hc4
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs2 hs3 hs4
  have hm5_sum : ((m.filter (5 ≤ ·)).map (· - 5)).sum + 5 * (m.filter (5 ≤ ·)).card = (m.filter (5 ≤ ·)).sum := by
    have hge : ∀ x ∈ m.filter (5 ≤ ·), 5 ≤ x := fun x hx => (Multiset.mem_filter.mp hx).2
    generalize m.filter (5 ≤ ·) = s at hge ⊢
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha := hge a (Multiset.mem_cons_self _ _)
      have ht := ih (fun y hy => hge y (Multiset.mem_cons_of_mem hy))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ht ⊢; omega
  exact ⟨by omega, by omega⟩

private lemma elem_le_of_E5 {m : Multiset ℕ} {x : ℕ} (hx : x ∈ m) (hx5 : 5 ≤ x) :
    x ≤ 5 + ((m.filter (5 ≤ ·)).map (· - 5)).sum := by
  have hmem : x ∈ m.filter (5 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, hx5⟩
  have hle : ({x - 5} : Multiset ℕ) ≤ (m.filter (5 ≤ ·)).map (· - 5) :=
    Multiset.singleton_le.mpr (Multiset.mem_map.mpr ⟨x, hmem, rfl⟩)
  have hs := multiset_sum_le_sum_of_le hle; simp at hs; omega

private lemma card_odd_mod_two (m : Multiset ℕ) :
    (m.filter (fun n => n % 2 = 1)).card % 2 = m.sum % 2 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases ha : a % 2 = 1
    · rw [Multiset.filter_cons_of_pos (p := fun n => n % 2 = 1) t ha, Multiset.card_cons, Multiset.sum_cons]; omega
    · rw [Multiset.filter_cons_of_neg (p := fun n => n % 2 = 1) t ha, Multiset.sum_cons]; omega

/-- Universal Frobenius 2D Ping-Pong engine (`WB(u, v)` with singleton elements and `(K3, K4, K5)` buffer). -/
private lemma realizable_frob_pp {d p q s u v K3 K4 K5 LX : ℕ} {b c : Multiset ℕ}
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hu_odd : ¬ 2 ∣ u) (hu3 : 3 ≤ u) (hv_odd : ¬ 2 ∣ v) (hv3 : 3 ≤ v)
    (hb_res : u ::ₘ (Multiset.replicate K3 3 + Multiset.replicate K4 4 + Multiset.replicate K5 5) ≤ b.filter (· ≠ 2))
    (hv_mem : v ∈ c)
    (hUX_ge : LX ≤ 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX)
    (hUY_ge : 4 ≤ 4 * c.count 2 - 4 - (K3 + 2 * K4 + 3 * K5))
    (hX₀ : LX + (u - 2) ≤ 2 * (p - 1))
    (hcov : ∀ X : ℕ, LX ≤ X → X ≤ 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX →
      ∃ kb k3 k4 k5 : ℕ, kb ≤ b.count 2 ∧ k3 ≤ K3 ∧ k4 ≤ K4 ∧ k5 ≤ K5 ∧
        4 * kb + 5 * k3 + 6 * k4 + 7 * k5 = X)
    (hsupB :
      let UX := 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX
      let MB := UX - LX + 1
      let b_left := b.filter (· ≠ 2) - (u ::ₘ (Multiset.replicate K3 3 + Multiset.replicate K4 4 + Multiset.replicate K5 5))
      let b_drop := b_left.filter (fun x => ¬ x + 2 ≤ MB)
      (2 * (p - 1) - (u - 2)) + ((c.filter (· ≠ 2)).erase v).sum - 2 * ((c.filter (· ≠ 2)).erase v).card ≤
        UX + (b_left.sum + 2 * b_left.card) - (b_drop.sum + 2 * b_drop.card))
    (hsupC :
      let UY := 4 * c.count 2 - 4 - (K3 + 2 * K4 + 3 * K5)
      let MC := UY - 3
      let b_left := b.filter (· ≠ 2) - (u ::ₘ (Multiset.replicate K3 3 + Multiset.replicate K4 4 + Multiset.replicate K5 5))
      let c_left := (c.filter (· ≠ 2)).erase v
      let c_drop := c_left.filter (fun y => ¬ y + 2 ≤ MC)
      (2 * (p - 1) + (u - 2)) + (b_left.sum - 2 * b_left.card) ≤
        UY + (c_left.sum + 2 * c_left.card) - (c_drop.sum + 2 * c_drop.card)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b_n2 := b.filter (· ≠ 2)
  let c_n2 := c.filter (· ≠ 2)
  have hsp_b : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hv_cn2 : v ∈ c_n2 := Multiset.mem_filter.mpr ⟨hv_mem, by clear * - hv3; omega⟩
  let resB := u ::ₘ (Multiset.replicate K3 3 + Multiset.replicate K4 4 + Multiset.replicate K5 5)
  let b_left := b_n2 - resB
  let c_left := c_n2.erase v
  have hb_left_eq : b_left + resB = b_n2 := tsub_add_cancel_of_le hb_res
  have hc_left_eq : v ::ₘ c_left = c_n2 := Multiset.cons_erase hv_cn2
  let UX := 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX
  let UY := 4 * c.count 2 - 4 - (K3 + 2 * K4 + 3 * K5)
  let MB := UX - LX + 1
  let MC := UY - 3
  let b_keep := b_left.filter (fun x => x + 2 ≤ MB)
  let b_drop := b_left.filter (fun x => ¬ x + 2 ≤ MB)
  let c_keep := c_left.filter (fun y => y + 2 ≤ MC)
  let c_drop := c_left.filter (fun y => ¬ y + 2 ≤ MC)
  have hbk_sp : b_keep + b_drop = b_left := Multiset.filter_add_not _ b_left
  have hck_sp : c_keep + c_drop = c_left := Multiset.filter_add_not _ c_left
  have hb_ge3 : ∀ x ∈ b_left, 3 ≤ x := fun x hx => by
    have h1 := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
    rcases Multiset.mem_filter.mp h1 with ⟨hxb, hne⟩; have := hb2 x hxb; omega
  have hc_ge3 : ∀ y ∈ c_left, 3 ≤ y := fun y hy => by
    have h1 := Multiset.mem_of_mem_erase hy
    rcases Multiset.mem_filter.mp h1 with ⟨hyc, hne⟩; have := hc2 y hyc; omega
  let mB : Multiset (Multiset ℕ) := b_keep.map (fun x => {x})
  let mC : Multiset (Multiset ℕ) := c_keep.map (fun y => {y})
  let wF : Multiset ℕ → ℕ := fun t => t.sum + 2 * t.card
  let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card
  have hB_join : mB.join = b_keep := multiset_join_map_singleton b_keep
  have hC_join : mC.join = c_keep := multiset_join_map_singleton c_keep
  have hB_w : (mB.map wF).sum = b_keep.sum + 2 * b_keep.card := by rw [multiset_join_map_w, hB_join]
  have hC_w : (mC.map wF).sum = c_keep.sum + 2 * c_keep.card := by rw [multiset_join_map_w, hC_join]
  have hB_d : (mB.map dF).sum + 2 * b_keep.card = b_keep.sum := by
    rw [← hB_join]; exact multiset_join_map_d mB (fun t ht => by
      rcases Multiset.mem_map.mp ht with ⟨x, hx, rfl⟩
      have := hb_ge3 x (Multiset.mem_filter.mp hx).1; simp; omega)
  have hC_d : (mC.map dF).sum + 2 * c_keep.card = c_keep.sum := by
    rw [← hC_join]; exact multiset_join_map_d mC (fun t ht => by
      rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩
      have := hc_ge3 y (Multiset.mem_filter.mp hy).1; simp; omega)
  have h2_bd : 2 * b_drop.card ≤ b_drop.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => by have := hb_ge3 x (Multiset.mem_filter.mp hx).1; omega)
  have h2_cd : 2 * c_drop.card ≤ c_drop.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => by have := hc_ge3 y (Multiset.mem_filter.mp hy).1; omega)
  have h2_bk : 2 * b_keep.card ≤ b_keep.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => by have := hb_ge3 x (Multiset.mem_filter.mp hx).1; omega)
  have h2_ck : 2 * c_keep.card ≤ c_keep.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => by have := hc_ge3 y (Multiset.mem_filter.mp hy).1; omega)
  have hbk_c : b_keep.card + b_drop.card = b_left.card := by
    have := congrArg Multiset.card hbk_sp; simp only [Multiset.card_add] at this; exact this
  have hbk_s : b_keep.sum + b_drop.sum = b_left.sum := by
    have := congrArg Multiset.sum hbk_sp; simp only [Multiset.sum_add] at this; exact this
  have hck_c : c_keep.card + c_drop.card = c_left.card := by
    have := congrArg Multiset.card hck_sp; simp only [Multiset.card_add] at this; exact this
  have hck_s : c_keep.sum + c_drop.sum = c_left.sum := by
    have := congrArg Multiset.sum hck_sp; simp only [Multiset.sum_add] at this; exact this
  let X₀ := 2 * (p - 1) - (u - 2)
  let Y₀ := 2 * (p - 1) + (u - 2)
  have hsupB_ : X₀ + c_left.sum - 2 * c_left.card ≤ UX + (b_left.sum + 2 * b_left.card) - (b_drop.sum + 2 * b_drop.card) := hsupB
  have hsupC_ : Y₀ + (b_left.sum - 2 * b_left.card) ≤ UY + (c_left.sum + 2 * c_left.card) - (c_drop.sum + 2 * c_drop.card) := hsupC
  have hsupB' : X₀ + (mC.map dF).sum ≤ UX + (mB.map wF).sum := by
    clear * - hsupB_ hB_w hC_d hbk_c hbk_s hck_c hck_s h2_cd h2_ck; omega
  have hsupC' : Y₀ + (mB.map dF).sum ≤ UY + (mC.map wF).sum := by
    clear * - hsupC_ hC_w hB_d hbk_c hbk_s hck_c hck_s h2_bd h2_bk; omega
  rcases pingpong_2d mB mC wF dF wF dF X₀ Y₀ LX UX 4 UY hUX_ge hUY_ge
      (by dsimp only [X₀]; clear * - hX₀; omega)
      (by dsimp only [Y₀]; clear * - hp5 hu3; omega)
      (fun t ht => by
        rcases Multiset.mem_map.mp ht with ⟨x, hx, rfl⟩
        have h := (Multiset.mem_filter.mp hx).2; dsimp only [wF, MB] at h ⊢; simp; clear * - h; omega)
      (fun t ht => by
        rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩
        have h := (Multiset.mem_filter.mp hy).2; dsimp only [wF, MC] at h ⊢; simp; clear * - h hUY_ge; omega)
      hsupB' hsupC' with ⟨S, Sc, hS_le, hSc_le, hLX, hUX, hLY, hUY⟩
  have hS_join_le : S.join ≤ b_left := le_trans (hB_join ▸ multiset_join_le_join hS_le) (Multiset.filter_le _ _)
  have hSc_join_le : Sc.join ≤ c_left := le_trans (hC_join ▸ multiset_join_le_join hSc_le) (Multiset.filter_le _ _)
  have hS_ge2t : ∀ t ∈ S, 2 * t.card ≤ t.sum := fun t ht => by
    rcases Multiset.mem_map.mp (Multiset.mem_of_le hS_le ht) with ⟨x, hx, rfl⟩
    have := hb_ge3 x (Multiset.mem_filter.mp hx).1; simp; omega
  have hSc_ge2t : ∀ t ∈ Sc, 2 * t.card ≤ t.sum := fun t ht => by
    rcases Multiset.mem_map.mp (Multiset.mem_of_le hSc_le ht) with ⟨y, hy, rfl⟩
    have := hc_ge3 y (Multiset.mem_filter.mp hy).1; simp; omega
  have hSw : (S.map wF).sum = S.join.sum + 2 * S.join.card := multiset_join_map_w S
  have hSd : (S.map dF).sum + 2 * S.join.card = S.join.sum := multiset_join_map_d S hS_ge2t
  have hScw : (Sc.map wF).sum = Sc.join.sum + 2 * Sc.join.card := multiset_join_map_w Sc
  have hScd : (Sc.map dF).sum + 2 * Sc.join.card = Sc.join.sum := multiset_join_map_d Sc hSc_ge2t
  let X := X₀ + (Sc.map dF).sum - (S.map wF).sum
  let Y := Y₀ + (S.map dF).sum - (Sc.map wF).sum
  have hXY_eq : X + Y + 4 * (S.join.card + Sc.join.card) = 4 * (p - 1) := by
    dsimp only [X, Y, X₀, Y₀]; clear * - hLX hLY hX₀ hSw hSd hScw hScd hp5 hu3; omega
  rcases hcov X (by dsimp only [X]; clear * - hLX; omega) (by dsimp only [X]; clear * - hUX hLX; omega) with
    ⟨kb, k3, k4, k5, hkb, hk3, hk4, hk5, hXeq⟩
  let kc := (Y + k3 + 2 * k4 + 3 * k5) / 4
  have h4Y : 4 * kc = Y + k3 + 2 * k4 + 3 * k5 := by
    dsimp only [kc]; clear * - hXY_eq hXeq; omega
  have hkc_b : 1 ≤ kc ∧ kc ≤ c.count 2 - 1 := by
    dsimp only [UY] at hUY hUY_ge
    clear * - h4Y hLY hUY hk3 hk4 hk5 hUY_ge; omega
  let b₁ := S.join + Multiset.replicate k3 3 + Multiset.replicate k4 4 + Multiset.replicate k5 5 + Multiset.replicate kb 2
  let c₁ := Sc.join + Multiset.replicate kc 2
  have hSc_no2 : Sc.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hc_ge3 2 (Multiset.mem_of_le hSc_join_le h); omega)
  have hb_sub : u ::ₘ b₁ ≤ b := by
    have hrep_le : Multiset.replicate k3 3 + Multiset.replicate k4 4 + Multiset.replicate k5 5 ≤
        Multiset.replicate K3 3 + Multiset.replicate K4 4 + Multiset.replicate K5 5 :=
      add_le_add (add_le_add ((Multiset.replicate_le_replicate 3).mpr hk3) ((Multiset.replicate_le_replicate 4).mpr hk4))
        ((Multiset.replicate_le_replicate 5).mpr hk5)
    have h1 : S.join + (u ::ₘ (Multiset.replicate k3 3 + Multiset.replicate k4 4 + Multiset.replicate k5 5)) ≤ b_n2 := by
      rw [← hb_left_eq]; exact add_le_add hS_join_le (Multiset.cons_le_cons u hrep_le)
    have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkb)
    rw [hsp_b] at h2
    have heq : u ::ₘ b₁ = (S.join + (u ::ₘ (Multiset.replicate k3 3 + Multiset.replicate k4 4 + Multiset.replicate k5 5))) +
        Multiset.replicate kb 2 := by dsimp only [b₁]; simp only [← Multiset.singleton_add]; abel
    rwa [heq]
  have hc_sub : v ::ₘ c₁ ≤ c := by
    have h1 : v ::ₘ Sc.join ≤ c_n2 := by rw [← hc_left_eq]; exact Multiset.cons_le_cons v hSc_join_le
    have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by clear * - hkc_b; omega))
    rw [hsp_c] at h2; dsimp only [c₁]; simpa [Multiset.cons_add] using h2
  have h2_c1 : 2 ∈ c₁ := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hkc_b; omega, rfl⟩))
  have h2_c2 : 2 ∈ c - (v ::ₘ c₁) := by
    rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by clear * - hv3; omega)]
    dsimp only [c₁]; rw [Multiset.count_add, hSc_no2, Multiset.count_replicate_self]; clear * - hkc_b; omega
  exact realizable_WB_gen (by clear * - hp5; omega) (by clear * - hq5; omega) hd hcard hbsum hcsum hb2 hc2
    hu_odd hu3 hv_odd hv3 hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
    (by dsimp only [b₁, c₁]; simp only [Multiset.card_add, Multiset.card_replicate]
        clear * - hXY_eq hXeq h4Y hp5; omega)
    (by dsimp only [b₁, c₁]; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
        dsimp only [X, Y, X₀, Y₀] at hLX hLY hXeq h4Y
        clear * - hLX hLY hX₀ hSw hSd hScw hScd hXeq h4Y hp5 hu3; omega)
    (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

/-- Frobenius cover for `(4, 5)` with `B2 ≥ 4, K3 ≥ 3`: every `X ∈ [12, 4*B2 + 5*K3 - 12]`. -/
private lemma frob_cov_45 {B2 K3 X : ℕ} (hB2 : 4 ≤ B2) (hK3 : 3 ≤ K3)
    (hlo : 12 ≤ X) (hhi : X ≤ 4 * B2 + 5 * K3 - 12) :
    ∃ kb k3 k4 k5 : ℕ, kb ≤ B2 ∧ k3 ≤ K3 ∧ k4 ≤ 0 ∧ k5 ≤ 0 ∧ 4 * kb + 5 * k3 + 6 * k4 + 7 * k5 = X := by
  let r := X % 4
  by_cases h1 : X ≤ 4 * B2 + 5 * r
  · exact ⟨(X - 5 * r) / 4, r, 0, 0, by omega, by omega, le_rfl, le_rfl, by omega⟩
  · let t := (X - 4 * B2 - 5 * r + 16) / 20
    exact ⟨(X - 5 * (r + 4 * t)) / 4, r + 4 * t, 0, 0, by omega, by omega, le_rfl, le_rfl, by omega⟩

/-- Mod-5 engine for `b2 ≥ 2, b3 ≥ 5, c2 ≥ 5, p ≥ 6` (with `mb` pre-allocation, zero `WW1`). -/
private lemma realizable_mod5_b2ge2 {d p q s : ℕ} {b c : Multiset ℕ}
    (hp6 : 6 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_ge2 : 2 ≤ b.count 2) (hb3_ge5 : 5 ≤ b.count 3) (hc2_ge5 : 5 ≤ c.count 2)
    (hsupB :
      let mb := min (b.count 2 - 2) ((2 * p - 11) / 4)
      4 * (b.count 2 - mb) + 5 +
        (b.filter (fun x => 5 * b.count 3 - 16 ≤ x)).sum +
        2 * (b.filter (fun x => 5 * b.count 3 - 16 ≤ x)).card ≤ 2 * q)
    (hsupC :
      let mb := min (b.count 2 - 2) ((2 * p - 11) / 4)
      3 * p + (d - 2 * b.card) + 10 +
        5 * (c.filter (fun y => 5 * c.count 2 - 17 ≤ y)).card ≤ 5 * c.card + mb) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases exists_max_odd hc2 hcgcd with ⟨v, hv_odd, hv3, hvc, _⟩
  let mb := min (b.count 2 - 2) ((2 * p - 11) / 4)
  have hmb_le : mb + 2 ≤ b.count 2 := by dsimp only [mb]; clear * - hb2_ge2; omega
  have h4mb_le : 4 * mb ≤ 2 * p - 11 := by dsimp only [mb]; clear * - hp6; omega
  let b_n2 := b.filter (· ≠ 2)
  let b_ge4 := b_n2.filter (· ≠ 3)
  let c_n2 := c.filter (· ≠ 2)
  let c_rem := c_n2.erase v
  have hsp_b2 : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_b3 : b_ge4 + Multiset.replicate (b_n2.count 3) 3 = b_n2 := multiset_filter_add_replicate 3
  have hb_c3 : b_n2.count 3 = b.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
  have hsp_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hv_cn2 : v ∈ c_n2 := Multiset.mem_filter.mpr ⟨hvc, by clear * - hv3; omega⟩
  have hcrem_eq : v ::ₘ c_rem = c_n2 := Multiset.cons_erase hv_cn2
  let MB := 5 * b.count 3 - 15
  let MC := 5 * c.count 2 - 15
  let b_keep := b_ge4.filter (fun x => x + 2 ≤ MB)
  let b_drop := b_ge4.filter (fun x => ¬ x + 2 ≤ MB)
  let c_keep := c_rem.filter (fun y => y + 3 ≤ MC)
  let c_drop := c_rem.filter (fun y => ¬ y + 3 ≤ MC)
  have hbk_sp : b_keep + b_drop = b_ge4 := Multiset.filter_add_not _ b_ge4
  have hck_sp : c_keep + c_drop = c_rem := Multiset.filter_add_not _ c_rem
  have hbdrop_sub : b_drop ≤ b.filter (fun x => 5 * b.count 3 - 16 ≤ x) := by
    have hsub : b_ge4 ≤ b := le_trans (Multiset.filter_le _ _) (Multiset.filter_le _ _)
    rw [Multiset.le_iff_count]; intro x; dsimp only [b_drop]; simp only [Multiset.count_filter]
    by_cases h2 : 5 * b.count 3 - 16 ≤ x
    · simp only [if_pos h2]
      by_cases h1 : x + 2 ≤ MB
      · simp [h1]
      · simp [h1]; exact Multiset.le_iff_count.mp hsub x
    · have h1 : x + 2 ≤ MB := by dsimp only [MB]; clear * - h2 hb3_ge5; omega
      simp [h1, h2]
  have hcdrop_sub : c_drop ≤ c.filter (fun y => 5 * c.count 2 - 17 ≤ y) := by
    have hsub : c_rem ≤ c := le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _)
    rw [Multiset.le_iff_count]; intro y; dsimp only [c_drop]; simp only [Multiset.count_filter]
    by_cases h2 : 5 * c.count 2 - 17 ≤ y
    · simp only [if_pos h2]
      by_cases h1 : y + 3 ≤ MC
      · simp [h1]
      · simp [h1]; exact Multiset.le_iff_count.mp hsub y
    · have h1 : y + 3 ≤ MC := by dsimp only [MC]; clear * - h2 hc2_ge5; omega
      simp [h1, h2]
  have hbdrop_s := multiset_sum_le_sum_of_le hbdrop_sub
  have hbdrop_c := Multiset.card_le_card hbdrop_sub
  have hcdrop_c := Multiset.card_le_card hcdrop_sub
  have hb4_ge4 : ∀ x ∈ b_ge4, 4 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp hx with ⟨h1, hne3⟩
    rcases Multiset.mem_filter.mp h1 with ⟨hxb, hne2⟩; have := hb2 x hxb; omega
  have hck_ge3 : ∀ y ∈ c_keep, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hy).1) with ⟨hyc, hne2⟩
    have := hc2 y hyc; omega
  let mB : Multiset (Multiset ℕ) := b_keep.map (fun x => {x})
  let mC : Multiset (Multiset ℕ) := c_keep.map (fun y => {y})
  let wB : Multiset ℕ → ℕ := fun t => t.sum + 2 * t.card
  let dB : Multiset ℕ → ℕ := fun t => t.sum - 3 * t.card
  let wC : Multiset ℕ → ℕ := fun t => t.sum + 3 * t.card
  let eC : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card
  have hB_join : mB.join = b_keep := multiset_join_map_singleton b_keep
  have hC_join : mC.join = c_keep := multiset_join_map_singleton c_keep
  have hB_w : (mB.map wB).sum = b_keep.sum + 2 * b_keep.card := by rw [multiset_join_map_w, hB_join]
  have hB_d : (mB.map dB).sum + 3 * b_keep.card = b_keep.sum := by
    rw [← hB_join]; exact multiset_join_map_d3 mB (fun t ht => by
      rcases Multiset.mem_map.mp ht with ⟨x, hx, rfl⟩; have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; simp; omega)
  have hC_w : (mC.map wC).sum = c_keep.sum + 3 * c_keep.card := by rw [multiset_join_map_w3, hC_join]
  have hC_e : (mC.map eC).sum + 2 * c_keep.card = c_keep.sum := by
    rw [← hC_join]; exact multiset_join_map_d mC (fun t ht => by
      rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩; have := hck_ge3 y hy; simp; omega)
  have hbn2_c : b_n2.card + b.count 2 = b.card := by
    have := congrArg Multiset.card hsp_b2; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hbn2_s : b_n2.sum + 2 * b.count 2 = d := by
    have := congrArg Multiset.sum hsp_b2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; omega
  have hb4_c : b_ge4.card + b.count 3 = b_n2.card := by
    have := congrArg Multiset.card hsp_b3; simp only [Multiset.card_add, Multiset.card_replicate, hb_c3] at this; exact this
  have hb4_s : b_ge4.sum + 3 * b.count 3 = b_n2.sum := by
    have := congrArg Multiset.sum hsp_b3; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hb_c3] at this; omega
  have hbk_c : b_keep.card + b_drop.card = b_ge4.card := by
    have := congrArg Multiset.card hbk_sp; simp only [Multiset.card_add] at this; exact this
  have hbk_s : b_keep.sum + b_drop.sum = b_ge4.sum := by
    have := congrArg Multiset.sum hbk_sp; simp only [Multiset.sum_add] at this; exact this
  have hcn2_c : c_n2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hsp_c; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hcn2_s : c_n2.sum + 2 * c.count 2 = d := by
    have := congrArg Multiset.sum hsp_c; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at this; omega
  have hcrem_c : c_keep.card + c_drop.card + 1 = c_n2.card := by
    have h1 := congrArg Multiset.card hck_sp; have h2 := congrArg Multiset.card hcrem_eq
    simp only [Multiset.card_add, Multiset.card_cons] at h1 h2; clear * - h1 h2; omega
  have hcrem_s : c_keep.sum + c_drop.sum + v = c_n2.sum := by
    have h1 := congrArg Multiset.sum hck_sp; have h2 := congrArg Multiset.sum hcrem_eq
    simp only [Multiset.sum_add, Multiset.sum_cons] at h1 h2; clear * - h1 h2; omega
  have h3_bd : 3 * b_drop.card ≤ b_drop.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => by have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; omega)
  have h2_cd : 2 * c_drop.card ≤ c_drop.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => hc2 y (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hy).1)).1)
  have h2_ck : 2 * c_keep.card ≤ c_keep.sum := multiset_sum_ge_mul_card_comm (fun y hy => by have := hck_ge3 y hy; omega)
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hCe_ub : (mC.map eC).sum ≤ d - 2 * c.card := by
    clear * - hC_e hcrem_c hcrem_s h2_cd hcn2_c hcn2_s h2c_le hv3; omega
  have hBd_ub : (mB.map dB).sum ≤ d - 2 * b.card - b.count 3 := by
    clear * - hB_d hbk_c hbk_s h3_bd hb4_c hb4_s hbn2_c hbn2_s h2b_le; omega
  let X₀ := 2 * p - 3 - 4 * mb
  let Y₀ := 3 * p - 2 - mb
  have hsupB' : X₀ + (mC.map eC).sum ≤ (5 * b.count 3 - 8) + (mB.map wB).sum := by
    have htot : 5 * b.count 3 + (mB.map wB).sum + b_drop.sum + 2 * b_drop.card + 4 * b.count 2 = d + 2 * b.card := by
      clear * - hB_w hbk_c hbk_s hb4_c hb4_s hbn2_c hbn2_s; omega
    dsimp only [X₀, mb] at hsupB ⊢
    clear * - htot hbdrop_s hbdrop_c hCe_ub hsupB hcard h2c_le hp6 hb3_ge5 hmb_le h4mb_le; omega
  have hsupC' : Y₀ + (mB.map dB).sum ≤ (5 * c.count 2 - 7) + (mC.map wC).sum := by
    have h2 : 5 * c.card ≤ 5 * c.count 2 + (mC.map wC).sum + 5 + 5 * c_drop.card := by
      clear * - hC_w hcrem_c hcrem_s h2_ck hcn2_c hcn2_s; omega
    dsimp only [Y₀, mb] at hsupC ⊢
    clear * - h2 hcdrop_c hBd_ub hsupC hc2_ge5 hp6 hmb_le h4mb_le; omega
  rcases pingpong_2d mB mC wB dB wC eC X₀ Y₀ 8 (5 * b.count 3 - 8) 9 (5 * c.count 2 - 7)
      (by clear * - hb3_ge5; omega) (by clear * - hc2_ge5; omega)
      (by dsimp only [X₀]; clear * - h4mb_le hp6; omega) (by dsimp only [Y₀]; clear * - h4mb_le hp6; omega)
      (fun t ht => by
        rcases Multiset.mem_map.mp ht with ⟨x, hx, rfl⟩
        have h := (Multiset.mem_filter.mp hx).2; dsimp only [wB, MB] at h ⊢; simp; clear * - h hb3_ge5; omega)
      (fun t ht => by
        rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩
        have h := (Multiset.mem_filter.mp hy).2; dsimp only [wC, MC] at h ⊢; simp; clear * - h hc2_ge5; omega)
      hsupB' hsupC' with ⟨S, Sc, hS_le, hSc_le, hLX, hUX, hLY, hUY⟩
  have hS_join_le : S.join ≤ b_ge4 :=
    le_trans (hB_join ▸ multiset_join_le_join hS_le) (Multiset.filter_le _ _)
  have hSc_join_le : Sc.join ≤ c_rem :=
    le_trans (hC_join ▸ multiset_join_le_join hSc_le) (Multiset.filter_le _ _)
  have hSw : (S.map wB).sum = S.join.sum + 2 * S.join.card := multiset_join_map_w S
  have hSd : (S.map dB).sum + 3 * S.join.card = S.join.sum :=
    multiset_join_map_d3 S (fun t ht => by
      rcases Multiset.mem_map.mp (Multiset.mem_of_le hS_le ht) with ⟨x, hx, rfl⟩
      have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; simp; omega)
  have hScw : (Sc.map wC).sum = Sc.join.sum + 3 * Sc.join.card := multiset_join_map_w3 Sc
  have hSce : (Sc.map eC).sum + 2 * Sc.join.card = Sc.join.sum :=
    multiset_join_map_d Sc (fun t ht => by
      rcases Multiset.mem_map.mp (Multiset.mem_of_le hSc_le ht) with ⟨y, hy, rfl⟩
      have := hck_ge3 y hy; simp; omega)
  let X := X₀ + (Sc.map eC).sum - (S.map wB).sum
  let Y := Y₀ + (S.map dB).sum - (Sc.map wC).sum
  have hXY_eq : X + Y + 5 * (S.join.card + Sc.join.card + mb) = 5 * (p - 1) := by
    dsimp only [X, Y, X₀, Y₀]; clear * - hLX hLY h4mb_le hSw hSd hScw hSce hp6; omega
  have hSc_no2 : Sc.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hck_ge3 2 (Multiset.mem_of_le (by rw [← hC_join]; exact multiset_join_le_join hSc_le) h); omega)
  -- Helper to assemble `WB(3, v)` with `k3` spare 3s, `kb` twos in `b`, `kc` twos in `c`.
  have hdo_wb : ∀ k3 kb kc : ℕ, k3 + 1 ≤ b.count 3 → kb ≤ b.count 2 → 1 ≤ kc → kc ≤ c.count 2 - 1 →
      5 * k3 + 4 * kb = X + 4 * mb → 5 * kc + kb = Y + mb →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro k3 kb kc hk3 hkb hkc1 hkc2 hXeq hYeq
    let b₁ := S.join + Multiset.replicate k3 3 + Multiset.replicate kb 2
    let c₁ := Sc.join + Multiset.replicate kc 2
    have hb_sub : 3 ::ₘ b₁ ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 1) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr hk3)
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkb)
      rw [hsp_b2] at h2
      have heq : 3 ::ₘ b₁ = (S.join + Multiset.replicate (k3 + 1) 3) + Multiset.replicate kb 2 := by
        dsimp only [b₁]; rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : v ::ₘ c₁ ≤ c := by
      have h1 : v ::ₘ Sc.join ≤ c_n2 := by rw [← hcrem_eq]; exact Multiset.cons_le_cons v hSc_join_le
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by omega))
      rw [hsp_c] at h2; dsimp only [c₁]; simpa [Multiset.cons_add] using h2
    have h2_c1 : 2 ∈ c₁ := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have h2_c2 : 2 ∈ c - (v ::ₘ c₁) := by
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega)]
      dsimp only [c₁]; rw [Multiset.count_add, hSc_no2, Multiset.count_replicate_self]; omega
    exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) hv_odd hv3 hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by dsimp only [b₁, c₁]; simp only [Multiset.card_add, Multiset.card_replicate]
          clear * - hXY_eq hXeq hYeq hp6; omega)
      (by dsimp only [b₁, c₁]; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
          dsimp only [X, Y, X₀, Y₀] at hLX hLY hXeq hYeq
          clear * - hLX hLY h4mb_le hSw hSd hScw hSce hXeq hYeq hp6; omega)
      (Or.inl rfl) (Or.inr (Or.inr h2_c2))
  have hdo_ww : ∀ k3 kb kc : ℕ, k3 + 2 ≤ b.count 3 → kb ≤ b.count 2 → 1 ≤ kc → kc + 2 ≤ c.count 2 →
      5 * k3 + 4 * kb + 2 = X + 4 * mb → 5 * kc + kb + 3 = Y + mb →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro k3 kb kc hk3 hkb hkc1 hkc2 hXeq hYeq
    let b₁ := S.join + Multiset.replicate k3 3 + Multiset.replicate kb 2
    let c₁ := Sc.join + Multiset.replicate kc 2
    have hb_sub : 3 ::ₘ 3 ::ₘ b₁ ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 2) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr hk3)
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkb)
      rw [hsp_b2] at h2
      have heq : 3 ::ₘ 3 ::ₘ b₁ = (S.join + Multiset.replicate (k3 + 2) 3) + Multiset.replicate kb 2 := by
        dsimp only [b₁]; rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : 2 ::ₘ 2 ::ₘ c₁ ≤ c := by
      have h1 : Sc.join ≤ c_n2 := le_trans hSc_join_le (Multiset.erase_le _ _)
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc + 2 ≤ c.count 2 by omega))
      rw [hsp_c] at h2
      have heq : 2 ::ₘ 2 ::ₘ c₁ = Sc.join + Multiset.replicate (kc + 2) 2 := by
        dsimp only [c₁]; rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have h2_c1 : 2 ∈ c₁ := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) (by decide) (by decide) hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by dsimp only [b₁, c₁]; simp only [Multiset.card_add, Multiset.card_replicate]
          clear * - hXY_eq hXeq hYeq hp6; omega)
      (by dsimp only [b₁, c₁]; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
          dsimp only [X, Y, X₀, Y₀] at hLX hLY hXeq hYeq
          clear * - hLX hLY h4mb_le hSw hSd hScw hSce hXeq hYeq hp6; omega)
      (Or.inl rfl) (Or.inl rfl)
  have hmod : X % 5 = 0 ∨ X % 5 = 4 ∨ X % 5 = 3 ∨ X % 5 = 2 ∨ X % 5 = 1 := by omega
  rcases hmod with h0 | h4 | h3 | h2 | h1
  · exact hdo_wb (X / 5) mb (Y / 5) (by clear * - hLX hUX h0 hb3_ge5; omega) (by clear * - hmb_le; omega)
      (by clear * - hLY h0 hXY_eq; omega) (by clear * - hUY h0 hXY_eq hc2_ge5; omega)
      (by clear * - h0; omega) (by clear * - h0 hXY_eq; omega)
  · exact hdo_wb ((X - 4) / 5) (mb + 1) ((Y - 1) / 5) (by clear * - hLX hUX h4 hb3_ge5; omega) (by clear * - hmb_le; omega)
      (by clear * - hLY h4 hXY_eq; omega) (by clear * - hUY h4 hXY_eq hc2_ge5; omega)
      (by clear * - hLX h4; omega) (by clear * - hLY h4 hXY_eq; omega)
  · exact hdo_wb ((X - 8) / 5) (mb + 2) ((Y - 2) / 5) (by clear * - hLX hUX h3 hb3_ge5; omega) (by clear * - hmb_le; omega)
      (by clear * - hLY h3 hXY_eq; omega) (by clear * - hUY h3 hXY_eq hc2_ge5; omega)
      (by clear * - hLX h3; omega) (by clear * - hLY h3 hXY_eq; omega)
  · exact hdo_ww ((X - 2) / 5) mb ((Y - 3) / 5) (by clear * - hLX hUX h2 hb3_ge5; omega) (by clear * - hmb_le; omega)
      (by clear * - hLY h2 hXY_eq; omega) (by clear * - hUY h2 hXY_eq hc2_ge5; omega)
      (by clear * - hLX h2; omega) (by clear * - hLY h2 hXY_eq; omega)
  · exact hdo_ww ((X - 6) / 5) (mb + 1) ((Y - 4) / 5) (by clear * - hLX hUX h1 hb3_ge5; omega) (by clear * - hmb_le; omega)
      (by clear * - hLY h1 hXY_eq; omega) (by clear * - hUY h1 hXY_eq hc2_ge5; omega)
      (by clear * - hLX h1; omega) (by clear * - hLY h1 hXY_eq; omega)

private lemma multiset_elem_le_excess {m : Multiset ℕ} {x : ℕ}
    (hm3 : ∀ z ∈ m, 3 ≤ z) (hx : x ∈ m) :
    x + m.card ≤ 3 + (m.sum - 2 * m.card) := by
  have hce := Multiset.cons_erase hx
  have hc := congrArg Multiset.card hce; simp only [Multiset.card_cons] at hc
  have hs := congrArg Multiset.sum hce; simp only [Multiset.sum_cons] at hs
  have hrem : 3 * (m.erase x).card ≤ (m.erase x).sum :=
    multiset_sum_ge_mul_card_comm (fun z hz => hm3 z (Multiset.mem_of_mem_erase hz))
  have hx3 := hm3 x hx
  clear * - hc hs hrem hx3; omega

private lemma multiset_sub_234 {m : Multiset ℕ} (n2 n3 n4 : ℕ)
    (h2 : n2 ≤ m.count 2) (h3 : n3 ≤ m.count 3) (h4 : n4 ≤ m.count 4) :
    Multiset.replicate n2 2 + Multiset.replicate n3 3 + Multiset.replicate n4 4 ≤ m := by
  rw [Multiset.le_iff_count]; intro x
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases hx2 : x = 2
  · subst hx2; simp; omega
  · by_cases hx3 : x = 3
    · subst hx3; simp; omega
    · by_cases hx4 : x = 4
      · subst hx4; simp; omega
      · simp [Ne.symm hx2, Ne.symm hx3, Ne.symm hx4]

/-- Partition generator for lists of parts `≥ 5` with `sum(x - 4) = rem`. -/
private def checkParts5 : ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | 0, _, _, _, _ => false
  | _ + 1, 0, _, acc, f => f acc.reverse
  | fuel + 1, rem + 1, minV, acc, f =>
    natAll minV (rem + 1) fun v =>
      checkParts5 fuel (rem + 1 - v) v ((v + 4) :: acc) f

private lemma checkParts5_spec : ∀ (fuel rem minV : ℕ) (acc : List ℕ) (f : List ℕ → Bool),
    rem < fuel → 1 ≤ minV →
    checkParts5 fuel rem minV acc f = true →
    ∀ L : List ℕ, L.Pairwise (· ≤ ·) → (∀ x ∈ L, minV + 4 ≤ x) →
      (L.map (· - 4)).sum = rem →
      f (acc.reverse ++ L) = true := by
  intro fuel
  induction fuel with
  | zero => intro rem _ _ _ hlt; omega
  | succ f' ih =>
    intro rem minV acc f hlt hmin1 hchk L hpw hge hsum
    cases rem with
    | zero =>
      have hL0 : L = [] := by
        cases L with
        | nil => rfl
        | cons x t =>
          have hx := hge x List.mem_cons_self
          simp only [List.map_cons, List.sum_cons] at hsum; omega
      subst hL0; simpa [checkParts5] using hchk
    | succ r =>
      cases L with
      | nil => simp at hsum
      | cons x t =>
        have hx_ge : minV + 4 ≤ x := hge x List.mem_cons_self
        simp only [List.map_cons, List.sum_cons] at hsum
        have hv_lo : minV ≤ x - 4 := by omega
        have hv_hi : x - 4 ≤ r + 1 := by omega
        unfold checkParts5 at hchk
        have hstep := natAll_spec minV (r + 1) _ hchk (x - 4) hv_lo hv_hi
        have hpw_t : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
        have hge_t : ∀ y ∈ t, (x - 4) + 4 ≤ y := fun y hy => by
          have := (List.pairwise_cons.mp hpw).1 y hy; omega
        have hsum_t : (t.map (· - 4)).sum = r + 1 - (x - 4) := by omega
        have hres := ih (r + 1 - (x - 4)) (x - 4) ((x - 4 + 4) :: acc) f (by omega) (by omega) hstep t hpw_t hge_t hsum_t
        have hx_eq : x - 4 + 4 = x := by omega
        rw [hx_eq, List.reverse_cons, List.append_assoc] at hres
        simpa using hres

private def checkP6Res : Bool :=
  natAll 1 4 fun b2 =>
  natAll 0 1 fun b3 =>
    if Nat.ble (2 * b2 + b3) 4 then true
    else
      withNat (2 * b2 + b3 - 4) fun budget =>
      natAll 0 (budget - 1) fun cb =>
        checkParts5 (cb + 1) cb 1 [] fun b5s =>
          natAll 1 (budget - cb) fun ec =>
            checkParts (ec + 1) ec 1 [] fun cn =>
              withNat (b3 + countOddList b5s) fun ob =>
              withNat (countOddList cn) fun oc =>
              if Nat.beq ob 0 || Nat.beq oc 0 || !(Nat.beq (ob % 2) (oc % 2)) ||
                 (Nat.beq ob 1 && Nat.beq oc 1) ||
                 (Nat.ble 2 (countEqList 3 cn) && Nat.ble 4 b2) then
                true
              else
                withNat (if Nat.ble 2 (11 - b2 - b3 - b5s.length) then 2 else 11 - b2 - b3 - b5s.length) fun b4c =>
                let bn := List.replicate b3 3 ++ List.replicate b4c 4 ++ b5s
                tryGreedySide b2 6 6 15 bn cn || tryGreedySide 6 b2 6 15 cn bn

private def checkP7Res : Bool :=
  natAll 1 5 fun b2 =>
  natAll 0 2 fun b3 =>
    if Nat.ble (2 * b2 + b3) 4 then true
    else
      withNat (2 * b2 + b3 - 4) fun budget =>
      natAll 0 (budget - 1) fun cb =>
        checkParts5 (cb + 1) cb 1 [] fun b5s =>
          natAll 1 (budget - cb) fun ec =>
            checkParts (ec + 1) ec 1 [] fun cn =>
              withNat (b3 + countOddList b5s) fun ob =>
              withNat (countOddList cn) fun oc =>
              if Nat.beq ob 0 || Nat.beq oc 0 || !(Nat.beq (ob % 2) (oc % 2)) ||
                 (Nat.beq ob 1 && Nat.beq oc 1) ||
                 (Nat.ble 3 (countEqList 3 cn) && Nat.ble 5 b2) then
                true
              else
                withNat (if Nat.ble 2 (11 - b2 - b3 - b5s.length) then 2 else 11 - b2 - b3 - b5s.length) fun b4c =>
                if Nat.beq b3 2 && (Nat.ble 1 b4c || (Nat.ble 1 (countEqList 3 cn) && Nat.ble 3 b2)) then
                  true
                else
                  let bn := List.replicate b3 3 ++ List.replicate b4c 4 ++ b5s
                  tryGreedySide b2 6 7 15 bn cn || tryGreedySide 6 b2 7 15 cn bn

private lemma h2_p6_res_ok : checkP6Res = true := by decide +kernel

private lemma h2_p7_res_ok : checkP7Res = true := by decide +kernel

/-- Auxiliary lemma: `countOddList` on a list equals `(m.filter (fun n => n % 2 = 1)).card` for `m = ↑L`. -/
private lemma countOddList_eq_card (L : List ℕ) :
    countOddList L = ((↑L : Multiset ℕ).filter (fun n => n % 2 = 1)).card := by
  induction L with
  | nil => simp [countOddList]
  | cons x t ih =>
    simp only [countOddList, ← Multiset.cons_coe]
    by_cases hx : x % 2 = 1
    · rw [Multiset.filter_cons_of_pos (p := fun n => n % 2 = 1) _ hx, Multiset.card_cons, ← ih]
      have hb : Nat.beq (x % 2) 1 = true := Nat.beq_eq.mpr hx
      simp [hb]; omega
    · rw [Multiset.filter_cons_of_neg (p := fun n => n % 2 = 1) _ hx, ← ih]
      have hb : Nat.beq (x % 2) 1 = false := by
        cases h : Nat.beq (x % 2) 1
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hx
      simp [hb]

/-- Auxiliary lemma: `countEqList v` on a list equals `(↑L : Multiset ℕ).count v`. -/
private lemma countEqList_eq_count (v : ℕ) (L : List ℕ) :
    countEqList v L = (↑L : Multiset ℕ).count v := by
  induction L with
  | nil => simp [countEqList]
  | cons x t ih =>
    simp only [countEqList, ← Multiset.cons_coe]
    by_cases hx : x = v
    · subst hx
      rw [Multiset.count_cons_self, ← ih]
      simp; omega
    · rw [Multiset.count_cons_of_ne (Ne.symm hx), ← ih]
      have hb : Nat.beq x v = false := by
        cases h : Nat.beq x v
        · rfl
        · exact absurd (Nat.beq_eq.mp h) hx
      simp [hb]

/-- Complete proof for `p = 5`, `s ≥ 9`. -/
private lemma h2_p5_ge9 {d q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (_hq5 : 5 ≤ q) (hd : 5 + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = 5 + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hc2_ge3 : 3 ≤ c.count 2)
    (hnot_o11 : ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1))
    (hnot_1t : 5 < q → ¬ ((4 ≤ b.count 2 ∧ 5 ≤ c.count 2) ∨ (4 ≤ c.count 2 ∧ 5 ≤ b.count 2))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 5 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_dec := decomp_2345 hb2; rw [hbsum] at hb_dec
  have hc_dec := decomp_2345 hc2; rw [hcsum] at hc_dec
  set b5 := b.filter (5 ≤ ·); set Eb5 := (b5.map (· - 5)).sum
  set c5 := c.filter (5 ≤ ·); set Ec5 := (c5.map (· - 5)).sum
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEc2_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  have hq15 : 15 ≤ q := by clear * - hcard hB_lo hBC hs9; omega
  have h2c2_c3 : s + 4 ≤ 2 * c.count 2 + c.count 3 := by
    clear * - hb_dec hc_dec hd hcard hB_lo hBC h2b_le h2c_le; omega
  have hEb5_budget : b5.card + Eb5 + (d - 2 * c.card) ≤ 2 * b.count 2 + b.count 3 - 4 := by
    clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs9; omega
  rcases exists_min_odd hb2 hbgcd with ⟨u₁, hu1_odd, hu1_3, hu1_b, _⟩
  rcases exists_min_odd hc2 hcgcd with ⟨v₁, hv1_odd, hv1_3, hv1_c, _⟩
  by_cases hb3_3 : 3 ≤ b.count 3
  · by_cases hc2_4 : 4 ≤ c.count 2
    · have hb_sub : 3 ::ₘ 3 ::ₘ ({3} : Multiset ℕ) ≤ b := by
        have h := (Multiset.le_count_iff_replicate_le).mp hb3_3; simpa [Multiset.replicate_succ] using h
      have hc_sub : 2 ::ₘ 2 ::ₘ ({2, 2} : Multiset ℕ) ≤ c := by
        have h := (Multiset.le_count_iff_replicate_le).mp hc2_4; simpa [Multiset.replicate_succ] using h
      exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
        (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inl rfl)
    · have hc3_3 : 3 ≤ c.count 3 := by clear * - h2c2_c3 hs9 hc2_4; omega
      have hb_sub : 3 ::ₘ ({2, 3} : Multiset ℕ) ≤ b := by
        have h := multiset_sub_234 1 2 0 hb2_pos (by omega) (Nat.zero_le _)
        have heq : 3 ::ₘ ({2, 3} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 2 3 + Multiset.replicate 0 4 := by decide
        rwa [heq]
      have hc_sub : 3 ::ₘ ({3, 3} : Multiset ℕ) ≤ c := by
        have h := (Multiset.le_count_iff_replicate_le).mp hc3_3; simpa [Multiset.replicate_succ] using h
      exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
        (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inl rfl)
  · by_cases hflip : 4 ≤ b.count 2 ∧ 3 ≤ c.count 3
    · have hc_sub : 3 ::ₘ 3 ::ₘ ({3} : Multiset ℕ) ≤ c := by
        have h := (Multiset.le_count_iff_replicate_le).mp hflip.2; simpa [Multiset.replicate_succ] using h
      have hb_sub : 2 ::ₘ 2 ::ₘ ({2, 2} : Multiset ℕ) ≤ b := by
        have h := (Multiset.le_count_iff_replicate_le).mp hflip.1; simpa [Multiset.replicate_succ] using h
      exact realizable_swap_bc (realizable_WW0_gen (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
        (by decide) (by omega) (by decide) (by omega) hc_sub hb_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inl rfl))
    · have hb2_le3 : b.count 2 ≤ 3 := by
        by_contra h4
        have hnt := hnot_1t (by omega)
        have hc2_4 : c.count 2 ≤ 4 := by omega
        have hc3_3 : 3 ≤ c.count 3 := by clear * - h2c2_c3 hs9 hc2_4; omega
        exact hflip ⟨by omega, hc3_3⟩
      have hc2_ge6 : 6 ≤ c.count 2 := by
        clear * - hb_dec hc_dec hd hcard hB_lo hBC hs9 hEb5_budget hb2_le3 hb3_3; omega
      have hb4_ge2 : 2 ≤ b.count 4 := by
        clear * - hb_dec hB_lo hs9 hEb5_budget hb2_le3 hb3_3 hEc2_pos h2c_le; omega
      by_cases hc3_2 : 2 ≤ c.count 3
      · have hc_sub : 3 ::ₘ ({3, 2} : Multiset ℕ) ≤ c := by
          have h := multiset_sub_234 1 2 0 (by omega) hc3_2 (Nat.zero_le _)
          have heq : 3 ::ₘ ({3, 2} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 2 3 + Multiset.replicate 0 4 := by decide
          rwa [heq]
        have hb_sub : u₁ ::ₘ ({2, 4} : Multiset ℕ) ≤ b := by
          rw [Multiset.le_iff_count]; intro x
          have h24 : ({2, 4} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 0 3 + Multiset.replicate 1 4 := by decide
          by_cases hxu : x = u₁
          · subst x
            have hne2 : u₁ ≠ 2 := by omega
            have hne4 : u₁ ≠ 4 := by omega
            rw [Multiset.count_cons_self]
            have h0 : Multiset.count u₁ ({2, 4} : Multiset ℕ) = 0 :=
              Multiset.count_eq_zero.mpr (by simp [hne2, hne4])
            rw [h0]; exact Multiset.count_pos.mpr hu1_b
          · rw [Multiset.count_cons_of_ne hxu, h24]
            exact Multiset.le_iff_count.mp (multiset_sub_234 1 0 1 hb2_pos (Nat.zero_le _) (by omega)) x
        have h2_c2 : 2 ∈ c - (3 ::ₘ ({3, 2} : Multiset ℕ)) := by
          rw [← Multiset.count_pos, Multiset.count_sub]
          have hc2_cnt : Multiset.count 2 (3 ::ₘ ({3, 2} : Multiset ℕ)) = 1 := by decide
          rw [hc2_cnt]; omega
        exact realizable_swap_bc (realizable_WB_gen (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
          (by decide) (by omega) hu1_odd hu1_3 hc_sub hb_sub (by simp) (by simp) (by simp)
          (Or.inl rfl) (Or.inr (Or.inl h2_c2)))
      · by_cases hb3_2 : 2 ≤ b.count 3
        · by_cases hc3_1 : 1 ≤ c.count 3
          · have hb_sub : 3 ::ₘ 3 ::ₘ ({4} : Multiset ℕ) ≤ b := by
              have h := multiset_sub_234 0 2 1 (Nat.zero_le _) hb3_2 (by omega)
              have heq : 3 ::ₘ 3 ::ₘ ({4} : Multiset ℕ) = Multiset.replicate 0 2 + Multiset.replicate 2 3 + Multiset.replicate 1 4 := by decide
              rwa [heq]
            have hc_sub : 2 ::ₘ 2 ::ₘ ({2, 3} : Multiset ℕ) ≤ c := by
              have h := multiset_sub_234 3 1 0 (by omega) hc3_1 (Nat.zero_le _)
              have heq : 2 ::ₘ 2 ::ₘ ({2, 3} : Multiset ℕ) = Multiset.replicate 3 2 + Multiset.replicate 1 3 + Multiset.replicate 0 4 := by decide
              rwa [heq]
            exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
              (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
              (Or.inl rfl) (Or.inl rfl)
          · have hv1_5 : v₁ = 5 := by
              have hne3 : v₁ ≠ 3 := fun h => by subst h; have := Multiset.count_pos.mpr hv1_c; omega
              have hrem : 2 * (c.erase v₁).card ≤ (c.erase v₁).sum :=
                multiset_sum_ge_mul_card_comm (fun y hy => hc2 y (Multiset.mem_of_mem_erase hy))
              have hce := Multiset.cons_erase hv1_c
              have hc1 := congrArg Multiset.card hce; simp only [Multiset.card_cons] at hc1
              have hs1 := congrArg Multiset.sum hce; simp only [Multiset.sum_cons, hcsum] at hs1
              clear * - hv1_odd hv1_3 hne3 hrem hc1 hs1 h2c_le hEb5_budget hb2_le3 hb3_3; omega
            have hb2_2 : 2 ≤ b.count 2 := by
              clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs9 hb3_3; omega
            have hb_sub : 3 ::ₘ 3 ::ₘ ({2, 2} : Multiset ℕ) ≤ b := by
              have h := multiset_sub_234 2 2 0 hb2_2 hb3_2 (Nat.zero_le _)
              have heq : 3 ::ₘ 3 ::ₘ ({2, 2} : Multiset ℕ) = Multiset.replicate 2 2 + Multiset.replicate 2 3 + Multiset.replicate 0 4 := by decide
              rwa [heq]
            have hc_sub : 2 ::ₘ 2 ::ₘ ({5} : Multiset ℕ) ≤ c := by
              rw [Multiset.le_iff_count]; intro y
              by_cases hy5 : y = 5
              · subst hy5; simp only [Multiset.count_cons_of_ne (by decide : (5 : ℕ) ≠ 2), Multiset.count_singleton_self]
                exact Multiset.count_pos.mpr (hv1_5 ▸ hv1_c)
              · by_cases hy2 : y = 2
                · subst hy2
                  have hcnt : Multiset.count 2 (2 ::ₘ 2 ::ₘ ({5} : Multiset ℕ)) = 2 := by decide
                  rw [hcnt]; omega
                · simp [hy2, hy5]
            exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
              (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
              (Or.inl rfl) (Or.inl rfl)
        · have hoc_eq1 : (c.filter (fun n => n % 2 = 1)).card = 1 := by
            by_contra hne
            have hoc_pos : 1 ≤ (c.filter (fun n => n % 2 = 1)).card :=
              Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hv1_c, by omega⟩))
            rcases exists_two_min_odds hc2 (by omega) with ⟨y₁, y₂, hy1o, hy13, hy2o, hy23, hy12, hy12_sub, _, _⟩
            have hy2_5 : 5 ≤ y₂ := by
              by_contra hlt
              have hy1_eq3 : y₁ = 3 := by omega
              have hy2_eq3 : y₂ = 3 := by omega
              subst hy1_eq3; subst hy2_eq3
              have hle := Multiset.le_iff_count.mp hy12_sub 3; simp at hle; omega
            have hrem : 2 * (c - (y₁ ::ₘ y₂ ::ₘ 0)).card ≤ (c - (y₁ ::ₘ y₂ ::ₘ 0)).sum :=
              multiset_sum_ge_mul_card_comm (fun y hy => hc2 y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy))
            have hadd := tsub_add_cancel_of_le hy12_sub
            have hc1 := congrArg Multiset.card hadd; simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at hc1
            have hs1 := congrArg Multiset.sum hadd; simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, hcsum] at hs1
            clear * - hrem hc1 hs1 h2c_le hy13 hy2_5 hEb5_budget hb2_le3 hb3_2; omega
          have hob2 : 2 ≤ (b.filter (fun n => n % 2 = 1)).card := by
            have hob_pos : 1 ≤ (b.filter (fun n => n % 2 = 1)).card :=
              Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu1_b, by omega⟩))
            have : (b.filter (fun n => n % 2 = 1)).card ≠ 1 := fun h => hnot_o11 ⟨h, hoc_eq1⟩
            omega
          rcases exists_two_min_odds hb2 hob2 with ⟨w₁, w₂, hw1o, hw13, hw2o, hw23, hw12, hw12_sub, hw1_min, _⟩
          have hw2_5 : 5 ≤ w₂ := by
            by_contra hlt
            have h1 : w₁ = 3 := by omega
            have h2 : w₂ = 3 := by omega
            subst h1; subst h2
            have hle := Multiset.le_iff_count.mp hw12_sub 3; simp at hle; omega
          have hw1_3 : w₁ = 3 := by
            by_contra hne
            have hw1_5 : 5 ≤ w₁ := by omega
            have hb5_2 : 2 ≤ b5.card := by
              have hf := Multiset.filter_le_filter (5 ≤ ·) hw12_sub
              rw [Multiset.filter_cons_of_pos _ hw1_5, Multiset.filter_cons_of_pos _ hw2_5, Multiset.filter_zero] at hf
              have := Multiset.card_le_card hf; simp at this; exact this
            have hb3_0 : b.count 3 = 0 := by
              by_contra h3
              have h3b : 3 ∈ b := Multiset.count_pos.mp (by omega)
              have hle := hw1_min 3 h3b (by decide); omega
            clear * - hb5_2 hb3_0 hEb5_budget hEc2_pos hb2_le3 h2c_le; omega
          have hw2_eq5 : w₂ = 5 := by
            have hle : w₂ ≤ 5 + Eb5 := elem_le_of_E5 (Multiset.mem_of_le hw12_sub (by simp)) hw2_5
            have hb5_1 : 1 ≤ b5.card := Multiset.card_pos.mpr
              (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨Multiset.mem_of_le hw12_sub (by simp), hw2_5⟩))
            clear * - hle hb5_1 hEb5_budget hEc2_pos hb2_le3 hb3_2 h2c_le hw2_5 hw2o; omega
          have hb_sub : 3 ::ₘ ({5} : Multiset ℕ) ≤ b := by
            rw [← hw1_3, ← hw2_eq5]; exact hw12_sub
          have hc_sub : v₁ ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ c := by
            have hsp := multiset_filter_add_replicate (m := c) 2
            have hv_cn2 : ({v₁} : Multiset ℕ) ≤ c.filter (· ≠ 2) :=
              Multiset.singleton_le.mpr (Multiset.mem_filter.mpr ⟨hv1_c, by omega⟩)
            have h3 := add_le_add hv_cn2 ((Multiset.replicate_le_replicate 2).mpr (show 3 ≤ c.count 2 by omega))
            rw [hsp] at h3
            have heq : v₁ ::ₘ ({2, 2, 2} : Multiset ℕ) = {v₁} + Multiset.replicate 3 2 := by
              simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add]
            rwa [heq]
          have h2_c2 : 2 ∈ c - (v₁ ::ₘ ({2, 2, 2} : Multiset ℕ)) := by
            rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega)]
            have hcnt : Multiset.count 2 ({2, 2, 2} : Multiset ℕ) = 3 := by decide
            rw [hcnt]; omega
          exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
            (by decide) (by omega) hv1_odd hv1_3 hb_sub hc_sub (by simp) (by simp) (by simp)
            (Or.inl rfl) (Or.inr (Or.inr h2_c2))

/-- Complete proof for `p = 6`, `s ≥ 9`. -/
private lemma h2_p6_ge9 {d q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hq5 : 5 ≤ q) (hd : 6 + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = 6 + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hc2_ge3 : 3 ≤ c.count 2)
    (hnot_o11 : ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1))
    (hnot_1t : 6 < q → ¬ ((5 ≤ b.count 2 ∧ 6 ≤ c.count 2) ∨ (5 ≤ c.count 2 ∧ 6 ≤ b.count 2))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 6 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_dec := decomp_2345 hb2; rw [hbsum] at hb_dec
  have hc_dec := decomp_2345 hc2; rw [hcsum] at hc_dec
  set b5 := b.filter (5 ≤ ·); set Eb5 := (b5.map (· - 5)).sum
  set c5 := c.filter (5 ≤ ·); set Ec5 := (c5.map (· - 5)).sum
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEc2_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  have hq15 : 15 ≤ q := by clear * - hcard hB_lo hBC hs9; omega
  have h2c2_c3 : s + 4 ≤ 2 * c.count 2 + c.count 3 := by
    clear * - hb_dec hc_dec hd hcard hB_lo hBC h2b_le h2c_le; omega
  have hEb5_budget : b5.card + Eb5 + (d - 2 * c.card) ≤ 2 * b.count 2 + b.count 3 - 4 := by
    clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs9; omega
  rcases exists_min_odd hb2 hbgcd with ⟨u₁, hu1_odd, hu1_3, hu1_b, _⟩
  rcases exists_min_odd hc2 hcgcd with ⟨v₁, hv1_odd, hv1_3, hv1_c, _⟩
  by_cases hb3_2 : 2 ≤ b.count 3
  · have hb_sub : 3 ::ₘ ({2, 3} : Multiset ℕ) ≤ b := by
      have h := multiset_sub_234 1 2 0 hb2_pos hb3_2 (Nat.zero_le _)
      have heq : 3 ::ₘ ({2, 3} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 2 3 + Multiset.replicate 0 4 := by decide
      rwa [heq]
    by_cases hc3_1 : 1 ≤ c.count 3
    · have hc_sub : 3 ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ c := by
        have h := multiset_sub_234 3 1 0 hc2_ge3 hc3_1 (Nat.zero_le _)
        have heq : 3 ::ₘ ({2, 2, 2} : Multiset ℕ) = Multiset.replicate 3 2 + Multiset.replicate 1 3 + Multiset.replicate 0 4 := by decide
        rwa [heq]
      exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
        (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inl rfl)
    · have hc2_4 : 4 ≤ c.count 2 := by clear * - h2c2_c3 hs9 hc3_1; omega
      have hc_sub : v₁ ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ c := by
        have hsp := multiset_filter_add_replicate (m := c) 2
        have hv_cn2 : ({v₁} : Multiset ℕ) ≤ c.filter (· ≠ 2) :=
          Multiset.singleton_le.mpr (Multiset.mem_filter.mpr ⟨hv1_c, by omega⟩)
        have h3 := add_le_add hv_cn2 ((Multiset.replicate_le_replicate 2).mpr hc2_ge3)
        rw [hsp] at h3
        have heq : v₁ ::ₘ ({2, 2, 2} : Multiset ℕ) = {v₁} + Multiset.replicate 3 2 := by
          simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        rwa [heq]
      have h2_c2 : 2 ∈ c - (v₁ ::ₘ ({2, 2, 2} : Multiset ℕ)) := by
        rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega)]
        have hcnt : Multiset.count 2 ({2, 2, 2} : Multiset ℕ) = 3 := by decide
        rw [hcnt]; omega
      exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
        (by decide) (by omega) hv1_odd hv1_3 hb_sub hc_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inr (Or.inr h2_c2))
  · by_cases hflip : 2 ≤ c.count 3 ∧ 4 ≤ b.count 2
    · have hc_sub : 3 ::ₘ ({2, 3} : Multiset ℕ) ≤ c := by
        have h := multiset_sub_234 1 2 0 (by omega) hflip.1 (Nat.zero_le _)
        have heq : 3 ::ₘ ({2, 3} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 2 3 + Multiset.replicate 0 4 := by decide
        rwa [heq]
      have hb_sub : u₁ ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ b := by
        have hsp := multiset_filter_add_replicate (m := b) 2
        have hu_bn2 : ({u₁} : Multiset ℕ) ≤ b.filter (· ≠ 2) :=
          Multiset.singleton_le.mpr (Multiset.mem_filter.mpr ⟨hu1_b, by omega⟩)
        have h3 := add_le_add hu_bn2 ((Multiset.replicate_le_replicate 2).mpr (show 3 ≤ b.count 2 by omega))
        rw [hsp] at h3
        have heq : u₁ ::ₘ ({2, 2, 2} : Multiset ℕ) = {u₁} + Multiset.replicate 3 2 := by
          simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add]
        rwa [heq]
      have h2_b2 : 2 ∈ b - (u₁ ::ₘ ({2, 2, 2} : Multiset ℕ)) := by
        rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega)]
        have hcnt : Multiset.count 2 ({2, 2, 2} : Multiset ℕ) = 3 := by decide
        rw [hcnt]; omega
      exact realizable_swap_bc (realizable_WB_gen (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
        (by decide) (by omega) hu1_odd hu1_3 hc_sub hb_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inr (Or.inr h2_b2)))
    · have hb2_le4 : b.count 2 ≤ 4 := by
        by_contra h5
        have hnt := hnot_1t (by omega)
        have hc2_5 : c.count 2 ≤ 5 := by omega
        have hc3_2 : 2 ≤ c.count 3 := by clear * - h2c2_c3 hs9 hc2_5; omega
        exact hflip ⟨hc3_2, by omega⟩
      have hc2_ge6 : 6 ≤ c.count 2 := by
        clear * - hb_dec hc_dec hd hcard hB_lo hBC hs9 hEb5_budget hb2_le4 hb3_2; omega
      let lb5 := b5.sort (· ≤ ·)
      let lcn := (c.filter (· ≠ 2)).sort (· ≤ ·)
      have hlb5_eq : (↑lb5 : Multiset ℕ) = b5 := Multiset.sort_eq _ _
      have hlcn_eq : (↑lcn : Multiset ℕ) = c.filter (· ≠ 2) := Multiset.sort_eq _ _
      have hlb5_pw : lb5.Pairwise (· ≤ ·) := Multiset.pairwise_sort b5 (· ≤ ·)
      have hlcn_pw : lcn.Pairwise (· ≤ ·) := Multiset.pairwise_sort (c.filter (· ≠ 2)) (· ≤ ·)
      have hlb5_ge5 : ∀ x ∈ lb5, 5 ≤ x := fun x hx => (Multiset.mem_filter.mp (hlb5_eq ▸ Multiset.mem_coe.mpr hx)).2
      have hlcn_ge3 : ∀ y ∈ lcn, 3 ≤ y := fun y hy => by
        rcases Multiset.mem_filter.mp (hlcn_eq ▸ Multiset.mem_coe.mpr hy) with ⟨hyc, hne⟩
        have := hc2 y hyc; omega
      have hcb_sum : (lb5.map (· - 4)).sum = b5.card + Eb5 := by
        have h1 : (lb5.map (· - 4)).sum = (b5.map (· - 4)).sum := by
          rw [← hlb5_eq]; rfl
        rw [h1]
        have hge : ∀ x ∈ b5, 5 ≤ x := fun x hx => (Multiset.mem_filter.mp hx).2
        dsimp only [Eb5]
        generalize b5 = s at hge ⊢
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          have ha := hge a (Multiset.mem_cons_self _ _)
          have ht := ih (fun y hy => hge y (Multiset.mem_cons_of_mem hy))
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ht ⊢; omega
      have hec_sum : (lcn.map (· - 2)).sum = d - 2 * c.card := by
        have hsp := multiset_filter_add_replicate (m := c) 2
        have hc1 := congrArg Multiset.card hsp; simp only [Multiset.card_add, Multiset.card_replicate] at hc1
        have hs1 := congrArg Multiset.sum hsp; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at hs1
        have h1 : (lcn.map (· - 2)).sum + 2 * (c.filter (· ≠ 2)).card = (c.filter (· ≠ 2)).sum := by
          have h2 : (lcn.map (· - 2)).sum = ((c.filter (· ≠ 2)).map (· - 2)).sum := by rw [← hlcn_eq]; rfl
          rw [h2]
          have hge : ∀ y ∈ c.filter (· ≠ 2), 3 ≤ y := fun y hy => by
            rcases Multiset.mem_filter.mp hy with ⟨hyc, hne⟩; have := hc2 y hyc; omega
          generalize c.filter (· ≠ 2) = s at hge ⊢
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            have ha := hge a (Multiset.mem_cons_self _ _)
            have ht := ih (fun y hy => hge y (Multiset.mem_cons_of_mem hy))
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ht ⊢; omega
        clear * - hc1 hs1 h1 h2c_le; omega
      have hbudget_ge1 : 1 ≤ 2 * b.count 2 + b.count 3 - 4 := by clear * - hEb5_budget hEc2_pos h2c_le; omega
      have hstep1 := natAll_spec 1 4 _ h2_p6_res_ok (b.count 2) hb2_pos hb2_le4
      have hstep2 := natAll_spec 0 1 _ hstep1 (b.count 3) (Nat.zero_le _) (by omega)
      have hnot_le4 : Nat.ble (2 * b.count 2 + b.count 3) 4 = false := by
        cases h : Nat.ble (2 * b.count 2 + b.count 3) 4
        · rfl
        · have := Nat.ble_eq.mp h; omega
      simp only [hnot_le4, Bool.false_eq_true, ↓reduceIte, withNat_eq] at hstep2
      have hstep3 := natAll_spec 0 (2 * b.count 2 + b.count 3 - 4 - 1) _ hstep2 (b5.card + Eb5) (Nat.zero_le _)
        (by clear * - hEb5_budget hEc2_pos h2c_le; omega)
      have hstep4 := checkParts5_spec (b5.card + Eb5 + 1) (b5.card + Eb5) 1 [] _ (by omega) (by omega) hstep3
        lb5 hlb5_pw hlb5_ge5 hcb_sum
      simp only [List.reverse_nil, List.nil_append] at hstep4
      have hstep5 := natAll_spec 1 (2 * b.count 2 + b.count 3 - 4 - (b5.card + Eb5)) _ hstep4 (d - 2 * c.card)
        (by clear * - hEc2_pos h2c_le; omega) (by clear * - hEb5_budget; omega)
      have hstep6 := checkParts_spec (d - 2 * c.card + 1) (d - 2 * c.card) 1 [] _ (by omega) (by omega) hstep5
        lcn hlcn_pw hlcn_ge3 hec_sum
      simp only [List.reverse_nil, List.nil_append] at hstep6
      have hob_eq : b.count 3 + countOddList lb5 = (b.filter (fun n => n % 2 = 1)).card := by
        rw [countOddList_eq_card, hlb5_eq]
        have hsp2 := multiset_filter_add_replicate (m := b) 2
        have hsp3 : (b.filter (· ≠ 2)).filter (· ≠ 3) + Multiset.replicate (b.count 3) 3 = b.filter (· ≠ 2) := by
          have hc3 : (b.filter (· ≠ 2)).count 3 = b.count 3 := Multiset.count_filter_of_pos (by decide)
          rw [← hc3]; exact multiset_filter_add_replicate 3
        have hsp4 : b5 + Multiset.replicate (b.count 4) 4 = (b.filter (· ≠ 2)).filter (· ≠ 3) := by
          have hc4 : ((b.filter (· ≠ 2)).filter (· ≠ 3)).count 4 = b.count 4 := by
            rw [Multiset.count_filter_of_pos (by decide), Multiset.count_filter_of_pos (by decide)]
          have h5eq : ((b.filter (· ≠ 2)).filter (· ≠ 3)).filter (· ≠ 4) = b5 := by
            rw [Multiset.ext]; intro x; simp only [b5, Multiset.count_filter]
            by_cases hxb : x ∈ b
            · have := hb2 x hxb; by_cases h5 : 5 ≤ x
              · have hne2 : x ≠ 2 := by omega
                have hne3 : x ≠ 3 := by omega
                have hne4 : x ≠ 4 := by omega
                simp [h5, hne2, hne3, hne4]
              · by_cases h4 : x = 4
                · simp [h4]
                · by_cases h3 : x = 3
                  · simp [h3]
                  · have h2e : x = 2 := by omega
                    simp [h2e]
            · simp [Multiset.count_eq_zero.mpr hxb]
          rw [← h5eq, ← hc4]; exact multiset_filter_add_replicate 4
        have htot : b = b5 + Multiset.replicate (b.count 4) 4 + Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 := by
          rw [hsp4, hsp3, hsp2]
        conv_rhs => rw [htot]
        simp only [Multiset.filter_add, Multiset.card_add]
        have hf2 : (Multiset.replicate (b.count 2) 2).filter (fun n => n % 2 = 1) = 0 :=
          Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; decide)
        have hf4 : (Multiset.replicate (b.count 4) 4).filter (fun n => n % 2 = 1) = 0 :=
          Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; decide)
        have hf3 : (Multiset.replicate (b.count 3) 3).filter (fun n => n % 2 = 1) = Multiset.replicate (b.count 3) 3 :=
          Multiset.filter_eq_self.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2])
        rw [hf2, hf4, hf3]; simp; omega
      have hoc_eq : countOddList lcn = (c.filter (fun n => n % 2 = 1)).card := by
        rw [countOddList_eq_card, hlcn_eq]
        have hsp := multiset_filter_add_replicate (m := c) 2
        conv_rhs => rw [← hsp]
        rw [Multiset.filter_add, Multiset.card_add]
        have hf2 : (Multiset.replicate (c.count 2) 2).filter (fun n => n % 2 = 1) = 0 :=
          Multiset.filter_eq_nil.mpr (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; decide)
        rw [hf2]; simp
      have hc3_lcn : countEqList 3 lcn = c.count 3 := by
        rw [countEqList_eq_count, hlcn_eq, Multiset.count_filter_of_pos (by decide)]
      have hob_pos : 1 ≤ (b.filter (fun n => n % 2 = 1)).card :=
        Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu1_b, by omega⟩))
      have hoc_pos : 1 ≤ (c.filter (fun n => n % 2 = 1)).card :=
        Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hv1_c, by omega⟩))
      have hpar : (b.filter (fun n => n % 2 = 1)).card % 2 = (c.filter (fun n => n % 2 = 1)).card % 2 := by
        rw [card_odd_mod_two, card_odd_mod_two, hbsum, hcsum]
      have hskip_false : (Nat.beq (b.count 3 + countOddList lb5) 0 || Nat.beq (countOddList lcn) 0 ||
          !(Nat.beq ((b.count 3 + countOddList lb5) % 2) (countOddList lcn % 2)) ||
          (Nat.beq (b.count 3 + countOddList lb5) 1 && Nat.beq (countOddList lcn) 1) ||
          (Nat.ble 2 (countEqList 3 lcn) && Nat.ble 4 (b.count 2))) = false := by
        rw [hob_eq, hoc_eq, hc3_lcn]
        cases h : (Nat.beq (b.filter (fun n => n % 2 = 1)).card 0 || Nat.beq (c.filter (fun n => n % 2 = 1)).card 0 ||
            !(Nat.beq ((b.filter (fun n => n % 2 = 1)).card % 2) ((c.filter (fun n => n % 2 = 1)).card % 2)) ||
            (Nat.beq (b.filter (fun n => n % 2 = 1)).card 1 && Nat.beq (c.filter (fun n => n % 2 = 1)).card 1) ||
            (Nat.ble 2 (c.count 3) && Nat.ble 4 (b.count 2)))
        · rfl
        · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq] at h
          rcases h with ((((h1 | h2) | h3) | ⟨h4, h5⟩) | ⟨h6, h7⟩)
          · omega
          · omega
          · exact absurd (Nat.beq_eq.mpr hpar) (by rw [h3]; decide)
          · exact False.elim (hnot_o11 ⟨h4, h5⟩)
          · exact False.elim (hflip ⟨h6, h7⟩)
      simp only [hskip_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hstep6
      let b4c := if Nat.ble 2 (11 - b.count 2 - b.count 3 - lb5.length) then 2 else 11 - b.count 2 - b.count 3 - lb5.length
      have hb4c_le : b4c ≤ b.count 4 := by
        have hl : lb5.length = b5.card := by rw [← Multiset.coe_card, hlb5_eq]
        dsimp only [b4c]
        by_cases h : Nat.ble 2 (11 - b.count 2 - b.count 3 - lb5.length) = true
        · rw [if_pos h]; have := Nat.ble_eq.mp h; clear * - this hb_dec hB_lo hs9 hl; omega
        · rw [if_neg h]; clear * - hb_dec hB_lo hs9 hl; omega
      have hbn_le : (↑((List.replicate (b.count 3) 3 ++ List.replicate b4c 4 ++ lb5 : List ℕ)) : Multiset ℕ) ≤ b.filter (· ≠ 2) := by
        rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, hlb5_eq]
        rw [Multiset.le_iff_count]; intro x
        simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter, b5]
        by_cases hx2 : x = 2
        · subst hx2; simp
        · simp only [if_pos hx2]
          by_cases hx3 : x = 3
          · subst hx3; simp
          · by_cases hx4 : x = 4
            · subst hx4; simp [hb4c_le]
            · by_cases hx5 : 5 ≤ x
              · simp [Ne.symm hx3, Ne.symm hx4, hx5]
              · simp [Ne.symm hx3, Ne.symm hx4, hx5]
      rcases hstep6 with hdir | hsw
      · exact tryGreedySide_sound (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
          le_rfl hc2_ge6 hq15 hbn_le (le_of_eq hlcn_eq) hdir
      · exact realizable_swap_bc (tryGreedySide_sound (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
          hc2_ge6 le_rfl hq15 (le_of_eq hlcn_eq) hbn_le hsw)

/-- Complete proof for `p = 7`, `s ≥ 9`. -/
private lemma h2_p7_ge9 {d q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hq5 : 5 ≤ q) (hd : 7 + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = 7 + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hc2_ge3 : 3 ≤ c.count 2)
    (hnot_o11 : ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1))
    (hnot_1t : 7 < q → ¬ ((6 ≤ b.count 2 ∧ 7 ≤ c.count 2) ∨ (6 ≤ c.count 2 ∧ 7 ≤ b.count 2))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 7 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_dec := decomp_2345 hb2; rw [hbsum] at hb_dec
  have hc_dec := decomp_2345 hc2; rw [hcsum] at hc_dec
  set b5 := b.filter (5 ≤ ·); set Eb5 := (b5.map (· - 5)).sum
  set c5 := c.filter (5 ≤ ·); set Ec5 := (c5.map (· - 5)).sum
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEc2_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  have hq15 : 15 ≤ q := by clear * - hcard hB_lo hBC hs9; omega
  have h2c2_c3 : s + 4 ≤ 2 * c.count 2 + c.count 3 := by
    clear * - hb_dec hc_dec hd hcard hB_lo hBC h2b_le h2c_le; omega
  have hEb5_budget : b5.card + Eb5 + (d - 2 * c.card) ≤ 2 * b.count 2 + b.count 3 - 4 := by
    clear * - hb_dec hc_dec hd hcard hB_lo hBC hEc2_pos hs9; omega
  rcases exists_min_odd hb2 hbgcd with ⟨u₁, hu1_odd, hu1_3, hu1_b, _⟩
  rcases exists_min_odd hc2 hcgcd with ⟨v₁, hv1_odd, hv1_3, hv1_c, _⟩
  -- Helper: `WB(3, 3)` with `b₁ = {2, 2, 2}, c₁ = {2, 2, 3}` (needs `b2 ≥ 3, b3 ≥ 1, c2 ≥ 2, c3 ≥ 2`).
  have hwb_222_223 : 3 ≤ b.count 2 → 1 ≤ b.count 3 → 2 ≤ c.count 3 →
      ∃ x y z : Perm (Fin d), fullCycleType x = 7 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro hb2_3 hb3_1 hc3_2
    have hb_sub : 3 ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ b := by
      have h := multiset_sub_234 3 1 0 hb2_3 hb3_1 (Nat.zero_le _)
      have heq : 3 ::ₘ ({2, 2, 2} : Multiset ℕ) = Multiset.replicate 3 2 + Multiset.replicate 1 3 + Multiset.replicate 0 4 := by decide
      rwa [heq]
    have hc_sub : 3 ::ₘ ({2, 2, 3} : Multiset ℕ) ≤ c := by
      have h := multiset_sub_234 2 2 0 (by omega) hc3_2 (Nat.zero_le _)
      have heq : 3 ::ₘ ({2, 2, 3} : Multiset ℕ) = Multiset.replicate 2 2 + Multiset.replicate 2 3 + Multiset.replicate 0 4 := by decide
      rwa [heq]
    exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
      (Or.inl rfl) (Or.inl rfl)
  -- Helper: flipped `WB(3, 3)` with `c₁ = {2, 2, 2}, b₁ = {2, 2, 3}` (needs `c2 ≥ 3, c3 ≥ 1, b2 ≥ 2, b3 ≥ 2`).
  have hwb_flip_222 : 2 ≤ b.count 2 → 2 ≤ b.count 3 → 1 ≤ c.count 3 →
      ∃ x y z : Perm (Fin d), fullCycleType x = 7 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro hb2_2 hb3_2 hc3_1
    have hc_sub : 3 ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ c := by
      have h := multiset_sub_234 3 1 0 hc2_ge3 hc3_1 (Nat.zero_le _)
      have heq : 3 ::ₘ ({2, 2, 2} : Multiset ℕ) = Multiset.replicate 3 2 + Multiset.replicate 1 3 + Multiset.replicate 0 4 := by decide
      rwa [heq]
    have hb_sub : 3 ::ₘ ({2, 2, 3} : Multiset ℕ) ≤ b := by
      have h := multiset_sub_234 2 2 0 hb2_2 hb3_2 (Nat.zero_le _)
      have heq : 3 ::ₘ ({2, 2, 3} : Multiset ℕ) = Multiset.replicate 2 2 + Multiset.replicate 2 3 + Multiset.replicate 0 4 := by decide
      rwa [heq]
    exact realizable_swap_bc (realizable_WB_gen (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
      (by decide) (by omega) (by decide) (by omega) hc_sub hb_sub (by simp) (by simp) (by simp)
      (Or.inl rfl) (Or.inl rfl))
  by_cases hb3_3 : 3 ≤ b.count 3
  · by_cases hc2_5 : 5 ≤ c.count 2
    · have hb_sub : 3 ::ₘ 3 ::ₘ ({2, 3} : Multiset ℕ) ≤ b := by
        have h := multiset_sub_234 1 3 0 hb2_pos hb3_3 (Nat.zero_le _)
        have heq : 3 ::ₘ 3 ::ₘ ({2, 3} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 3 3 + Multiset.replicate 0 4 := by decide
        rwa [heq]
      have hc_sub : 2 ::ₘ 2 ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ c := by
        have h := (Multiset.le_count_iff_replicate_le).mp hc2_5; simpa [Multiset.replicate_succ] using h
      exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
        (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inl rfl)
    · have hc3_4 : 4 ≤ c.count 3 := by clear * - h2c2_c3 hs9 hc2_5; omega
      have hb_sub : 3 ::ₘ ({2, 3, 3} : Multiset ℕ) ≤ b := by
        have h := multiset_sub_234 1 3 0 hb2_pos hb3_3 (Nat.zero_le _)
        have heq : 3 ::ₘ ({2, 3, 3} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 3 3 + Multiset.replicate 0 4 := by decide
        rwa [heq]
      have hc_sub : 3 ::ₘ ({3, 3, 3} : Multiset ℕ) ≤ c := by
        have h := (Multiset.le_count_iff_replicate_le).mp hc3_4; simpa [Multiset.replicate_succ] using h
      exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
        (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inl rfl)
  · by_cases hflip : 3 ≤ c.count 3 ∧ 5 ≤ b.count 2
    · have hc_sub : 3 ::ₘ 3 ::ₘ ({2, 3} : Multiset ℕ) ≤ c := by
        have h := multiset_sub_234 1 3 0 (by omega) hflip.1 (Nat.zero_le _)
        have heq : 3 ::ₘ 3 ::ₘ ({2, 3} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 3 3 + Multiset.replicate 0 4 := by decide
        rwa [heq]
      have hb_sub : 2 ::ₘ 2 ::ₘ ({2, 2, 2} : Multiset ℕ) ≤ b := by
        have h := (Multiset.le_count_iff_replicate_le).mp hflip.2; simpa [Multiset.replicate_succ] using h
      exact realizable_swap_bc (realizable_WW0_gen (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
        (by decide) (by omega) (by decide) (by omega) hc_sub hb_sub (by simp) (by simp) (by simp)
        (Or.inl rfl) (Or.inl rfl))
    · by_cases hb2_6 : 6 ≤ b.count 2
      · have hc2_6 : c.count 2 ≤ 6 := by have := hnot_1t (by omega); omega
        have hc3_le2 : c.count 3 ≤ 2 := by omega
        have hc2_eq6 : c.count 2 = 6 := by clear * - h2c2_c3 hs9 hc2_6 hc3_le2; omega
        have hb2_eq6 : b.count 2 = 6 := by have := hnot_1t (by omega); omega
        have hb3_pos : 1 ≤ b.count 3 := by
          by_contra h0
          have hb5_pos : 1 ≤ b5.card := by
            have hne3 : u₁ ≠ 3 := fun h => by subst h; have := Multiset.count_pos.mpr hu1_b; omega
            have hu5 : 5 ≤ u₁ := by omega
            exact Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu1_b, hu5⟩))
          clear * - hb_dec hc_dec hd hcard hB_lo hBC hs9 hb2_eq6 hc2_eq6 h0 hc3_le2 hb5_pos; omega
        have hc3_pos : 1 ≤ c.count 3 := by clear * - h2c2_c3 hs9 hc2_eq6; omega
        by_cases hb3_2 : 2 ≤ b.count 3
        · exact hwb_flip_222 (by omega) hb3_2 hc3_pos
        · by_cases hc3_2 : 2 ≤ c.count 3
          · exact hwb_222_223 (by omega) hb3_pos hc3_2
          · exfalso
            have hb5_0 : b5.card = 0 := by
              clear * - hb_dec hc_dec hd hcard hB_lo hBC hs9 hb2_eq6 hc2_eq6 hb3_2 hc3_2; omega
            have hc5_0 : c5.card = 0 := by
              clear * - hb_dec hc_dec hd hcard hB_lo hBC hs9 hb2_eq6 hc2_eq6 hb3_2 hc3_2; omega
            have hob1 : (b.filter (fun n => n % 2 = 1)).card = 1 := by
              have hb5_eq0 : b5 = 0 := Multiset.card_eq_zero.mp hb5_0
              have hsub : b.filter (fun n => n % 2 = 1) = Multiset.replicate (b.count 3) 3 := by
                rw [Multiset.ext]; intro x; simp only [Multiset.count_filter, Multiset.count_replicate]
                by_cases hxb : x ∈ b
                · have h2 := hb2 x hxb
                  by_cases hx3 : x = 3
                  · subst hx3; simp
                  · by_cases hxo : x % 2 = 1
                    · have h5 : 5 ≤ x := by omega
                      have : x ∈ b5 := Multiset.mem_filter.mpr ⟨hxb, h5⟩
                      rw [hb5_eq0] at this; simp at this
                    · simp [hxo, Ne.symm hx3]
                · simp [Multiset.count_eq_zero.mpr hxb]
                  intro hx3; subst hx3; exact (Multiset.count_eq_zero.mpr hxb).symm
              rw [hsub, Multiset.card_replicate]; omega
            have hoc1 : (c.filter (fun n => n % 2 = 1)).card = 1 := by
              have hc5_eq0 : c5 = 0 := Multiset.card_eq_zero.mp hc5_0
              have hsub : c.filter (fun n => n % 2 = 1) = Multiset.replicate (c.count 3) 3 := by
                rw [Multiset.ext]; intro x; simp only [Multiset.count_filter, Multiset.count_replicate]
                by_cases hxc : x ∈ c
                · have h2 := hc2 x hxc
                  by_cases hx3 : x = 3
                  · subst hx3; simp
                  · by_cases hxo : x % 2 = 1
                    · have h5 : 5 ≤ x := by omega
                      have : x ∈ c5 := Multiset.mem_filter.mpr ⟨hxc, h5⟩
                      rw [hc5_eq0] at this; simp at this
                    · simp [hxo, Ne.symm hx3]
                · simp [Multiset.count_eq_zero.mpr hxc]
                  intro hx3; subst hx3; exact (Multiset.count_eq_zero.mpr hxc).symm
              rw [hsub, Multiset.card_replicate]; omega
            exact hnot_o11 ⟨hob1, hoc1⟩
      · by_cases hb32_4 : b.count 3 = 2 ∧ 1 ≤ b.count 4
        · by_cases hc2_5 : 5 ≤ c.count 2
          · have hb_sub : 3 ::ₘ ({3, 4} : Multiset ℕ) ≤ b := by
              have h := multiset_sub_234 0 2 1 (Nat.zero_le _) (by omega) hb32_4.2
              have heq : 3 ::ₘ ({3, 4} : Multiset ℕ) = Multiset.replicate 0 2 + Multiset.replicate 2 3 + Multiset.replicate 1 4 := by decide
              rwa [heq]
            have hc_sub : v₁ ::ₘ ({2, 2, 2, 2} : Multiset ℕ) ≤ c := by
              have hsp := multiset_filter_add_replicate (m := c) 2
              have hv_cn2 : ({v₁} : Multiset ℕ) ≤ c.filter (· ≠ 2) :=
                Multiset.singleton_le.mpr (Multiset.mem_filter.mpr ⟨hv1_c, by omega⟩)
              have h4 := add_le_add hv_cn2 ((Multiset.replicate_le_replicate 2).mpr (show 4 ≤ c.count 2 by omega))
              rw [hsp] at h4
              have heq : v₁ ::ₘ ({2, 2, 2, 2} : Multiset ℕ) = {v₁} + Multiset.replicate 4 2 := by
                simp only [Multiset.replicate_succ, Multiset.replicate_zero, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add]
              rwa [heq]
            have h2_c2 : 2 ∈ c - (v₁ ::ₘ ({2, 2, 2, 2} : Multiset ℕ)) := by
              rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega)]
              have hcnt : Multiset.count 2 ({2, 2, 2, 2} : Multiset ℕ) = 4 := by decide
              rw [hcnt]; omega
            exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
              (by decide) (by omega) hv1_odd hv1_3 hb_sub hc_sub (by simp) (by simp) (by simp)
              (Or.inl rfl) (Or.inr (Or.inr h2_c2))
          · have hc3_3 : 3 ≤ c.count 3 := by clear * - h2c2_c3 hs9 hc2_5; omega
            have hc_sub : 3 ::ₘ ({2, 3, 3} : Multiset ℕ) ≤ c := by
              have h := multiset_sub_234 1 3 0 (by omega) hc3_3 (Nat.zero_le _)
              have heq : 3 ::ₘ ({2, 3, 3} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 3 3 + Multiset.replicate 0 4 := by decide
              rwa [heq]
            have hb_sub : 3 ::ₘ ({2, 3, 4} : Multiset ℕ) ≤ b := by
              have h := multiset_sub_234 1 2 1 hb2_pos (by omega) hb32_4.2
              have heq : 3 ::ₘ ({2, 3, 4} : Multiset ℕ) = Multiset.replicate 1 2 + Multiset.replicate 2 3 + Multiset.replicate 1 4 := by decide
              rwa [heq]
            exact realizable_swap_bc (realizable_WB_gen (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
              (by decide) (by omega) (by decide) (by omega) hc_sub hb_sub (by simp) (by simp) (by simp)
              (Or.inl rfl) (Or.inl rfl))
        · by_cases hb32_c3 : b.count 3 = 2 ∧ 1 ≤ c.count 3 ∧ 3 ≤ b.count 2
          · exact hwb_flip_222 (by omega) (by omega) hb32_c3.2.1
          · have hb2_le5 : b.count 2 ≤ 5 := by omega
            have hb3_le2 : b.count 3 ≤ 2 := by omega
            have hc2_ge6 : 6 ≤ c.count 2 := by
              by_cases h32 : b.count 3 = 2
              · have hb4_0 : b.count 4 = 0 := by omega
                clear * - hb_dec hc_dec hd hcard hB_lo hBC hs9 hEb5_budget hb2_le5 h32 hb4_0; omega
              · clear * - hb_dec hc_dec hd hcard hB_lo hBC hs9 hEb5_budget hb2_le5 hb3_le2 h32; omega
            let lb5 := b5.sort (· ≤ ·)
            let lcn := (c.filter (· ≠ 2)).sort (· ≤ ·)
            have hlb5_eq : (↑lb5 : Multiset ℕ) = b5 := Multiset.sort_eq _ _
            have hlcn_eq : (↑lcn : Multiset ℕ) = c.filter (· ≠ 2) := Multiset.sort_eq _ _
            have hlb5_pw : lb5.Pairwise (· ≤ ·) := Multiset.pairwise_sort b5 (· ≤ ·)
            have hlcn_pw : lcn.Pairwise (· ≤ ·) := Multiset.pairwise_sort (c.filter (· ≠ 2)) (· ≤ ·)
            have hlb5_ge5 : ∀ x ∈ lb5, 5 ≤ x := fun x hx => (Multiset.mem_filter.mp (hlb5_eq ▸ Multiset.mem_coe.mpr hx)).2
            have hlcn_ge3 : ∀ y ∈ lcn, 3 ≤ y := fun y hy => by
              rcases Multiset.mem_filter.mp (hlcn_eq ▸ Multiset.mem_coe.mpr hy) with ⟨hyc, hne⟩
              have := hc2 y hyc; omega
            have hcb_sum : (lb5.map (· - 4)).sum = b5.card + Eb5 := by
              have h1 : (lb5.map (· - 4)).sum = (b5.map (· - 4)).sum := by rw [← hlb5_eq]; rfl
              rw [h1]
              have hge : ∀ x ∈ b5, 5 ≤ x := fun x hx => (Multiset.mem_filter.mp hx).2
              dsimp only [Eb5]
              generalize b5 = s at hge ⊢
              induction s using Multiset.induction_on with
              | empty => simp
              | cons a t ih =>
                have ha := hge a (Multiset.mem_cons_self _ _)
                have ht := ih (fun y hy => hge y (Multiset.mem_cons_of_mem hy))
                simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ht ⊢; omega
            have hec_sum : (lcn.map (· - 2)).sum = d - 2 * c.card := by
              have hsp := multiset_filter_add_replicate (m := c) 2
              have hc1 := congrArg Multiset.card hsp; simp only [Multiset.card_add, Multiset.card_replicate] at hc1
              have hs1 := congrArg Multiset.sum hsp; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at hs1
              have h1 : (lcn.map (· - 2)).sum + 2 * (c.filter (· ≠ 2)).card = (c.filter (· ≠ 2)).sum := by
                have h2 : (lcn.map (· - 2)).sum = ((c.filter (· ≠ 2)).map (· - 2)).sum := by rw [← hlcn_eq]; rfl
                rw [h2]
                have hge : ∀ y ∈ c.filter (· ≠ 2), 3 ≤ y := fun y hy => by
                  rcases Multiset.mem_filter.mp hy with ⟨hyc, hne⟩; have := hc2 y hyc; omega
                generalize c.filter (· ≠ 2) = s at hge ⊢
                induction s using Multiset.induction_on with
                | empty => simp
                | cons a t ih =>
                  have ha := hge a (Multiset.mem_cons_self _ _)
                  have ht := ih (fun y hy => hge y (Multiset.mem_cons_of_mem hy))
                  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ht ⊢; omega
              clear * - hc1 hs1 h1 h2c_le; omega
            have hstep1 := natAll_spec 1 5 _ h2_p7_res_ok (b.count 2) hb2_pos hb2_le5
            have hstep2 := natAll_spec 0 2 _ hstep1 (b.count 3) (Nat.zero_le _) hb3_le2
            have hnot_le4 : Nat.ble (2 * b.count 2 + b.count 3) 4 = false := by
              cases h : Nat.ble (2 * b.count 2 + b.count 3) 4
              · rfl
              · have := Nat.ble_eq.mp h; clear * - this hEb5_budget hEc2_pos h2c_le; omega
            simp only [hnot_le4, Bool.false_eq_true, ↓reduceIte, withNat_eq] at hstep2
            have hstep3 := natAll_spec 0 (2 * b.count 2 + b.count 3 - 4 - 1) _ hstep2 (b5.card + Eb5) (Nat.zero_le _)
              (by clear * - hEb5_budget hEc2_pos h2c_le; omega)
            have hstep4 := checkParts5_spec (b5.card + Eb5 + 1) (b5.card + Eb5) 1 [] _ (by omega) (by omega) hstep3
              lb5 hlb5_pw hlb5_ge5 hcb_sum
            simp only [List.reverse_nil, List.nil_append] at hstep4
            have hstep5 := natAll_spec 1 (2 * b.count 2 + b.count 3 - 4 - (b5.card + Eb5)) _ hstep4 (d - 2 * c.card)
              (by clear * - hEc2_pos h2c_le; omega) (by clear * - hEb5_budget; omega)
            have hstep6 := checkParts_spec (d - 2 * c.card + 1) (d - 2 * c.card) 1 [] _ (by omega) (by omega) hstep5
              lcn hlcn_pw hlcn_ge3 hec_sum
            simp only [List.reverse_nil, List.nil_append] at hstep6
            have hob_eq : b.count 3 + countOddList lb5 = (b.filter (fun n => n % 2 = 1)).card := by
              rw [countOddList_eq_card, hlb5_eq]
              have hsp2 := multiset_filter_add_replicate (m := b) 2
              have hsp3 : (b.filter (· ≠ 2)).filter (· ≠ 3) + Multiset.replicate (b.count 3) 3 = b.filter (· ≠ 2) := by
                have hc3 : (b.filter (· ≠ 2)).count 3 = b.count 3 := Multiset.count_filter_of_pos (by decide)
                rw [← hc3]; exact multiset_filter_add_replicate 3
              have hsp4 : b5 + Multiset.replicate (b.count 4) 4 = (b.filter (· ≠ 2)).filter (· ≠ 3) := by
                have hc4 : ((b.filter (· ≠ 2)).filter (· ≠ 3)).count 4 = b.count 4 := by
                  rw [Multiset.count_filter_of_pos (by decide), Multiset.count_filter_of_pos (by decide)]
                have h5eq : ((b.filter (· ≠ 2)).filter (· ≠ 3)).filter (· ≠ 4) = b5 := by
                  rw [Multiset.ext]; intro x; simp only [b5, Multiset.count_filter]
                  by_cases hxb : x ∈ b
                  · have := hb2 x hxb; by_cases h5 : 5 ≤ x
                    · have hne2 : x ≠ 2 := by omega
                      have hne3 : x ≠ 3 := by omega
                      have hne4 : x ≠ 4 := by omega
                      simp [h5, hne2, hne3, hne4]
                    · by_cases h4 : x = 4
                      · simp [h4]
                      · by_cases h3 : x = 3
                        · simp [h3]
                        · have h2e : x = 2 := by omega
                          simp [h2e]
                  · simp [Multiset.count_eq_zero.mpr hxb]
                rw [← h5eq, ← hc4]; exact multiset_filter_add_replicate 4
              have htot : b = b5 + Multiset.replicate (b.count 4) 4 + Multiset.replicate (b.count 3) 3 + Multiset.replicate (b.count 2) 2 := by
                rw [hsp4, hsp3, hsp2]
              conv_rhs => rw [htot]
              simp only [Multiset.filter_add, Multiset.card_add]
              have hf2 : (Multiset.replicate (b.count 2) 2).filter (fun n => n % 2 = 1) = 0 :=
                Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; decide)
              have hf4 : (Multiset.replicate (b.count 4) 4).filter (fun n => n % 2 = 1) = 0 :=
                Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; decide)
              have hf3 : (Multiset.replicate (b.count 3) 3).filter (fun n => n % 2 = 1) = Multiset.replicate (b.count 3) 3 :=
                Multiset.filter_eq_self.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2])
              rw [hf2, hf4, hf3]; simp; omega
            have hoc_eq : countOddList lcn = (c.filter (fun n => n % 2 = 1)).card := by
              rw [countOddList_eq_card, hlcn_eq]
              have hsp := multiset_filter_add_replicate (m := c) 2
              conv_rhs => rw [← hsp]
              rw [Multiset.filter_add, Multiset.card_add]
              have hf2 : (Multiset.replicate (c.count 2) 2).filter (fun n => n % 2 = 1) = 0 :=
                Multiset.filter_eq_nil.mpr (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; decide)
              rw [hf2]; simp
            have hc3_lcn : countEqList 3 lcn = c.count 3 := by
              rw [countEqList_eq_count, hlcn_eq, Multiset.count_filter_of_pos (by decide)]
            have hob_pos : 1 ≤ (b.filter (fun n => n % 2 = 1)).card :=
              Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu1_b, by omega⟩))
            have hoc_pos : 1 ≤ (c.filter (fun n => n % 2 = 1)).card :=
              Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hv1_c, by omega⟩))
            have hpar : (b.filter (fun n => n % 2 = 1)).card % 2 = (c.filter (fun n => n % 2 = 1)).card % 2 := by
              rw [card_odd_mod_two, card_odd_mod_two, hbsum, hcsum]
            have hskip1 : (Nat.beq (b.count 3 + countOddList lb5) 0 || Nat.beq (countOddList lcn) 0 ||
                !(Nat.beq ((b.count 3 + countOddList lb5) % 2) (countOddList lcn % 2)) ||
                (Nat.beq (b.count 3 + countOddList lb5) 1 && Nat.beq (countOddList lcn) 1) ||
                (Nat.ble 3 (countEqList 3 lcn) && Nat.ble 5 (b.count 2))) = false := by
              rw [hob_eq, hoc_eq, hc3_lcn]
              cases h : (Nat.beq (b.filter (fun n => n % 2 = 1)).card 0 || Nat.beq (c.filter (fun n => n % 2 = 1)).card 0 ||
                  !(Nat.beq ((b.filter (fun n => n % 2 = 1)).card % 2) ((c.filter (fun n => n % 2 = 1)).card % 2)) ||
                  (Nat.beq (b.filter (fun n => n % 2 = 1)).card 1 && Nat.beq (c.filter (fun n => n % 2 = 1)).card 1) ||
                  (Nat.ble 3 (c.count 3) && Nat.ble 5 (b.count 2)))
              · rfl
              · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq] at h
                rcases h with ((((h1 | h2) | h3) | ⟨h4, h5⟩) | ⟨h6, h7⟩)
                · omega
                · omega
                · exact absurd (Nat.beq_eq.mpr hpar) (by rw [h3]; decide)
                · exact False.elim (hnot_o11 ⟨h4, h5⟩)
                · exact False.elim (hflip ⟨h6, h7⟩)
            simp only [hskip1, Bool.false_eq_true, ↓reduceIte] at hstep6
            let b4c := if Nat.ble 2 (11 - b.count 2 - b.count 3 - lb5.length) then 2 else 11 - b.count 2 - b.count 3 - lb5.length
            have hb4c_le : b4c ≤ b.count 4 := by
              have hl : lb5.length = b5.card := by rw [← Multiset.coe_card, hlb5_eq]
              dsimp only [b4c]
              by_cases h : Nat.ble 2 (11 - b.count 2 - b.count 3 - lb5.length) = true
              · rw [if_pos h]; have := Nat.ble_eq.mp h; clear * - this hb_dec hB_lo hs9 hl; omega
              · rw [if_neg h]; clear * - hb_dec hB_lo hs9 hl; omega
            have hskip2 : (Nat.beq (b.count 3) 2 && (Nat.ble 1 b4c || (Nat.ble 1 (countEqList 3 lcn) && Nat.ble 3 (b.count 2)))) = false := by
              rw [hc3_lcn]
              cases h : (Nat.beq (b.count 3) 2 && (Nat.ble 1 b4c || (Nat.ble 1 (c.count 3) && Nat.ble 3 (b.count 2))))
              · rfl
              · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
                rcases h with ⟨h32, hb41 | ⟨hc31, hb23⟩⟩
                · exact False.elim (hb32_4 ⟨h32, by omega⟩)
                · exact False.elim (hb32_c3 ⟨h32, hc31, hb23⟩)
            change (if (Nat.beq (b.count 3) 2 && (Nat.ble 1 b4c || (Nat.ble 1 (countEqList 3 lcn) && Nat.ble 3 (b.count 2)))) then true
              else tryGreedySide (b.count 2) 6 7 15 (List.replicate (b.count 3) 3 ++ List.replicate b4c 4 ++ lb5) lcn ||
                   tryGreedySide 6 (b.count 2) 7 15 lcn (List.replicate (b.count 3) 3 ++ List.replicate b4c 4 ++ lb5)) = true at hstep6
            rw [hskip2] at hstep6
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hstep6
            have hbn_le : (↑((List.replicate (b.count 3) 3 ++ List.replicate b4c 4 ++ lb5 : List ℕ)) : Multiset ℕ) ≤ b.filter (· ≠ 2) := by
              rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, hlb5_eq]
              rw [Multiset.le_iff_count]; intro x
              simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter, b5]
              by_cases hx2 : x = 2
              · subst hx2; simp
              · simp only [if_pos hx2]
                by_cases hx3 : x = 3
                · subst hx3; simp
                · by_cases hx4 : x = 4
                  · subst hx4; simp [hb4c_le]
                  · by_cases hx5 : 5 ≤ x
                    · simp [Ne.symm hx3, Ne.symm hx4, hx5]
                    · simp [Ne.symm hx3, Ne.symm hx4, hx5]
            rcases hstep6 with hdir | hsw
            · exact tryGreedySide_sound (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
                le_rfl hc2_ge6 hq15 hbn_le (le_of_eq hlcn_eq) hdir
            · exact realizable_swap_bc (tryGreedySide_sound (by omega) (by omega) hd (by omega) hcsum hbsum hc2 hb2
                hc2_ge6 le_rfl hq15 (le_of_eq hlcn_eq) hbn_le hsw)

-- ============================================================================
-- Section 5A: Soundness bridge for `3 ≤ s ≤ 8`
-- ============================================================================

private lemma minOddList_mem {L : List ℕ} (h : ∃ x ∈ L, x % 2 = 1) :
    minOddList L ∈ L ∧ minOddList L % 2 = 1 := by
  induction L with
  | nil => rcases h with ⟨x, hx, _⟩; simp at hx
  | cons a t ih =>
    unfold minOddList
    by_cases ha : a % 2 = 1
    · have hb : Nat.beq (a % 2) 1 = true := Nat.beq_eq.mpr ha
      simp only [hb, ↓reduceIte]; exact ⟨List.mem_cons_self, ha⟩
    · have hb : Nat.beq (a % 2) 1 = false := by
        cases hq : Nat.beq (a % 2) 1
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) ha
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have ht : ∃ x ∈ t, x % 2 = 1 := by
        rcases h with ⟨x, hx, hxo⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd hxo ha
        · exact ⟨x, hxt, hxo⟩
      rcases ih ht with ⟨hmem, ho⟩
      exact ⟨List.mem_cons_of_mem _ hmem, ho⟩

private lemma maxOddList_mem {L : List ℕ} (h : ∃ x ∈ L, x % 2 = 1) :
    maxOddList L ∈ L ∧ maxOddList L % 2 = 1 := by
  induction L with
  | nil => rcases h with ⟨x, hx, _⟩; simp at hx
  | cons a t ih =>
    unfold maxOddList
    by_cases ha : a % 2 = 1
    · have hb : Nat.beq (a % 2) 1 = true := Nat.beq_eq.mpr ha
      simp only [hb, ↓reduceIte]
      by_cases hle : Nat.ble (maxOddList t) a = true
      · simp only [hle, ↓reduceIte]; exact ⟨List.mem_cons_self, ha⟩
      · simp only [hle, Bool.false_eq_true, ↓reduceIte]
        have ht : ∃ x ∈ t, x % 2 = 1 := by
          by_contra hnone
          have h0 : maxOddList t = 0 := by
            clear hle ih ha h; induction t with
            | nil => rfl
            | cons y s iht =>
              unfold maxOddList
              have hy : y % 2 ≠ 1 := fun hy1 => hnone ⟨y, List.mem_cons_self, hy1⟩
              have hby : Nat.beq (y % 2) 1 = false := by
                cases hq : Nat.beq (y % 2) 1
                · rfl
                · exact absurd (Nat.beq_eq.mp hq) hy
              simp only [hby, Bool.false_eq_true, ↓reduceIte]
              exact iht (fun ⟨z, hz, hzo⟩ => hnone ⟨z, List.mem_cons_of_mem _ hz, hzo⟩)
          rw [h0] at hle; exact hle (Nat.ble_eq.mpr (Nat.zero_le a))
        rcases ih ht with ⟨hmem, ho⟩
        exact ⟨List.mem_cons_of_mem _ hmem, ho⟩
    · have hb : Nat.beq (a % 2) 1 = false := by
        cases hq : Nat.beq (a % 2) 1
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) ha
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have ht : ∃ x ∈ t, x % 2 = 1 := by
        rcases h with ⟨x, hx, hxo⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd hxo ha
        · exact ⟨x, hxt, hxo⟩
      rcases ih ht with ⟨hmem, ho⟩
      exact ⟨List.mem_cons_of_mem _ hmem, ho⟩

private lemma hasGe4List_true {L : List ℕ} (h : ∃ x ∈ L, 4 ≤ x) :
    hasGe4List L = true := by
  induction L with
  | nil => rcases h with ⟨x, hx, _⟩; simp at hx
  | cons a t ih =>
    unfold hasGe4List
    rcases h with ⟨x, hx, hx4⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [Nat.ble_eq.mpr hx4]; simp
    · rw [ih ⟨x, hxt, hx4⟩]; simp

private lemma fastSkipFrob45_sound {d p q s vl : ℕ} {b c : Multiset ℕ}
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hvl_mem : vl ∈ c) (hvl_odd : ¬ 2 ∣ vl) (hvl3 : 3 ≤ vl)
    (hskip : fastSkipFrob45 (b.count 2) (c.count 2) p (d - 2 * b.card) (d - 2 * c.card)
      (b.filter (· ≠ 2)).card (c.filter (· ≠ 2)).card (b.count 3) vl = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  unfold fastSkipFrob45 at hskip
  simp only [Bool.and_eq_true, Nat.ble_eq] at hskip
  rcases hskip with ⟨⟨⟨⟨⟨⟨⟨hp8, hb3_4⟩, hb2_4⟩, hc2_5⟩, heb_le⟩, hec_le⟩, hsB⟩, hsC⟩
  let b_n2 := b.filter (· ≠ 2)
  let c_n2 := c.filter (· ≠ 2)
  have hsp_b : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hbn_c : b_n2.card + b.count 2 = b.card := by
    have := congrArg Multiset.card hsp_b; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hbn_s : b_n2.sum + 2 * b.count 2 = d := by
    have := congrArg Multiset.sum hsp_b; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; omega
  have hcn_c : c_n2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hsp_c; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hcn_s : c_n2.sum + 2 * c.count 2 = d := by
    have := congrArg Multiset.sum hsp_c; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at this; omega
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hres : 3 ::ₘ (Multiset.replicate 3 3 + Multiset.replicate 0 4 + Multiset.replicate 0 5) ≤ b_n2 := by
    have heq : 3 ::ₘ (Multiset.replicate 3 3 + Multiset.replicate 0 4 + Multiset.replicate 0 5) = Multiset.replicate 4 3 := by decide
    rw [heq, ← Multiset.le_count_iff_replicate_le]
    dsimp only [b_n2]; rw [Multiset.count_filter_of_pos (by decide)]; exact hb3_4
  let resB := 3 ::ₘ (Multiset.replicate 3 3 + Multiset.replicate 0 4 + Multiset.replicate 0 5)
  let b_left := b_n2 - resB
  let c_left := c_n2.erase vl
  have hbl_eq : b_left + resB = b_n2 := tsub_add_cancel_of_le hres
  have hcl_eq : vl ::ₘ c_left = c_n2 := Multiset.cons_erase (Multiset.mem_filter.mpr ⟨hvl_mem, by omega⟩)
  have hbl_c : b_left.card + 4 = b_n2.card := by
    have := congrArg Multiset.card hbl_eq
    have hr : resB.card = 4 := by decide
    simp only [Multiset.card_add, hr] at this; exact this
  have hbl_s : b_left.sum + 12 = b_n2.sum := by
    have := congrArg Multiset.sum hbl_eq
    have hr : resB.sum = 12 := by decide
    simp only [Multiset.sum_add, hr] at this; exact this
  have hcl_c : c_left.card + 1 = c_n2.card := by
    have := congrArg Multiset.card hcl_eq; simp only [Multiset.card_cons] at this; omega
  have hcl_s : c_left.sum + vl = c_n2.sum := by
    have := congrArg Multiset.sum hcl_eq; simp only [Multiset.sum_cons] at this; omega
  have hbl_ge3 : ∀ x ∈ b_left, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx) with ⟨hxb, hne⟩
    have := hb2 x hxb; omega
  have hcl_ge3 : ∀ y ∈ c_left, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy) with ⟨hyc, hne⟩
    have := hc2 y hyc; omega
  have h2bl : 2 * b_left.card ≤ b_left.sum := multiset_sum_ge_mul_card_comm (fun x hx => by have := hbl_ge3 x hx; omega)
  have h2cl : 2 * c_left.card ≤ c_left.sum := multiset_sum_ge_mul_card_comm (fun y hy => by have := hcl_ge3 y hy; omega)
  have hbd0 : b_left.filter (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * 3 + 6 * 0 + 7 * 0 - 12) - 12 + 1) = 0 :=
    Multiset.filter_eq_nil.mpr (fun x hx => by
      have hle := multiset_elem_le_excess hbl_ge3 hx
      have hx_c : 1 ≤ b_left.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hx)
      clear * - hle hx_c hbl_c hbl_s hbn_c hbn_s h2b_le heb_le hb2_4; omega)
  have hcd0 : c_left.filter (fun y => ¬ y + 2 ≤ (4 * c.count 2 - 4 - (3 + 2 * 0 + 3 * 0)) - 3) = 0 :=
    Multiset.filter_eq_nil.mpr (fun y hy => by
      have hle := multiset_elem_le_excess hcl_ge3 hy
      have hy_c : 1 ≤ c_left.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy)
      clear * - hle hy_c hcl_c hcl_s hcn_c hcn_s h2c_le hec_le hc2_5 hvl3; omega)
  exact realizable_frob_pp (K3 := 3) (K4 := 0) (K5 := 0) (LX := 12) hp5 hq5 hd hcard hbsum hcsum hb2 hc2
    (by decide) (by omega) hvl_odd hvl3 hres hvl_mem (by omega) (by omega) (by omega)
    (fun X hlo hhi => frob_cov_45 hb2_4 (by omega) hlo (by omega))
    (by dsimp only
        rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl, hbd0]
        simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero, tsub_zero]
        dsimp only [b_n2, c_n2] at hbl_c hbl_s hcl_c hcl_s hbn_c hbn_s hcn_c hcn_s
        clear * - hbl_c hbl_s hcl_c hcl_s hbn_c hbn_s hcn_c hcn_s h2b_le h2c_le h2bl h2cl hsB hp8 hb2_4 hvl3; omega)
    (by dsimp only
        rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl, hcd0]
        simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero, tsub_zero]
        dsimp only [b_n2, c_n2] at hbl_c hbl_s hcl_c hcl_s hbn_c hbn_s hcn_c hcn_s
        clear * - hbl_c hbl_s hcl_c hcl_s hbn_c hbn_s hcn_c hcn_s h2b_le h2c_le h2bl h2cl hsC hp8 hc2_5 hvl3; omega)

private lemma fastSkipMod5_sound {d p q s vl : ℕ} {b c : Multiset ℕ}
    (_hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (_hvl_mem : vl ∈ c) (_hvl_odd : ¬ 2 ∣ vl) (_hvl3 : 3 ≤ vl)
    (hskip : fastSkipMod5 (b.count 2) (c.count 2) p (d - 2 * b.card) (d - 2 * c.card)
      (b.filter (· ≠ 2)).card (c.filter (· ≠ 2)).card (b.count 3) vl = true) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  unfold fastSkipMod5 at hskip
  simp only [withNat_eq, Bool.and_eq_true, Nat.ble_eq] at hskip
  rcases hskip with ⟨⟨⟨⟨hp6, hb2_2⟩, hb3_5⟩, hc2_5⟩, ⟨⟨⟨heb_le, hec_le⟩, hsB⟩, hsC⟩⟩
  let mb := min (b.count 2 - 2) ((2 * p - 11) / 4)
  have hmb_eq : (if b.count 2 - 2 ≤ (2 * p - 11) / 4 then b.count 2 - 2 else (2 * p - 11) / 4) = mb := by
    dsimp only [mb]; split_ifs <;> omega
  rw [hmb_eq] at hsB hsC
  let b_n2 := b.filter (· ≠ 2); let b_ge4 := b_n2.filter (· ≠ 3)
  let c_n2 := c.filter (· ≠ 2)
  have hsp_b2 : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_b3 : b_ge4 + Multiset.replicate (b_n2.count 3) 3 = b_n2 := multiset_filter_add_replicate 3
  have hb_c3 : b_n2.count 3 = b.count 3 := Multiset.count_filter_of_pos (by decide)
  have hsp_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hbn_c : b_n2.card + b.count 2 = b.card := by
    have := congrArg Multiset.card hsp_b2; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hbn_s : b_n2.sum + 2 * b.count 2 = d := by
    have := congrArg Multiset.sum hsp_b2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; omega
  have hb4_c : b_ge4.card + b.count 3 = b_n2.card := by
    have := congrArg Multiset.card hsp_b3; simp only [Multiset.card_add, Multiset.card_replicate, hb_c3] at this; exact this
  have hb4_s : b_ge4.sum + 3 * b.count 3 = b_n2.sum := by
    have := congrArg Multiset.sum hsp_b3; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hb_c3] at this; omega
  have hcn_c : c_n2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hsp_c; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hb4_ge4 : ∀ x ∈ b_ge4, 4 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp hx with ⟨h1, hne3⟩
    rcases Multiset.mem_filter.mp h1 with ⟨hxb, hne2⟩; have := hb2 x hxb; omega
  have hbd0 : b.filter (fun x => 5 * b.count 3 - 16 ≤ x) = 0 :=
    Multiset.filter_eq_nil.mpr (fun x hxb => by
      by_cases hx4 : 4 ≤ x
      · have hx_b4 : x ∈ b_ge4 := Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hxb, by omega⟩, by omega⟩
        have hle := multiset_elem_le_excess (fun z hz => by have := hb4_ge4 z hz; omega) hx_b4
        have hc1 : 1 ≤ b_ge4.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hx_b4)
        clear * - hle hc1 hb4_c hb4_s hbn_c hbn_s h2b_le heb_le hb3_5; omega
      · clear * - hx4 hb3_5; omega)
  have hcd0 : c.filter (fun y => 5 * c.count 2 - 17 ≤ y) = 0 :=
    Multiset.filter_eq_nil.mpr (fun y hyc => by
      have hce := Multiset.cons_erase hyc
      have hc1 := congrArg Multiset.card hce; simp only [Multiset.card_cons] at hc1
      have hs1 := congrArg Multiset.sum hce; simp only [Multiset.sum_cons, hcsum] at hs1
      have h2r : 2 * (c.erase y).card ≤ (c.erase y).sum :=
        multiset_sum_ge_mul_card_comm (fun z hz => hc2 z (Multiset.mem_of_mem_erase hz))
      clear * - hc1 hs1 h2r h2c_le hec_le hc2_5; omega)
  exact realizable_mod5_b2ge2 hp6 hq5 hd hcard hbsum hcsum hcgcd hb2 hc2 hb2_2 hb3_5 hc2_5
    (by dsimp only; rw [hbd0]; simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero]
        change 4 * (b.count 2 - mb) + 5 ≤ 2 * q
        dsimp only [b_n2, c_n2] at hbn_c hcn_c
        clear * - hsB hbn_c hcn_c hcard; omega)
    (by dsimp only; rw [hcd0]; simp only [Multiset.card_zero, mul_zero, add_zero]
        change 3 * p + (d - 2 * b.card) + 10 ≤ 5 * c.card + mb
        dsimp only [c_n2] at hcn_c
        clear * - hsC hcn_c; omega)

/-- Complete soundness bridge for `3 ≤ s ≤ 8`. -/
private lemma h2_s_le8 {d p q s : ℕ} {b c : Multiset ℕ}
    (hs3 : 3 ≤ s) (hs8 : s ≤ 8) (hp5 : 5 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = p + q) (hc6 : c.card + 6 ≤ d)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hc2_ge3 : 3 ≤ c.count 2)
    (hb2_or_c2 : b.count 2 ≤ 2 * s + 5 ∨ c.count 2 ≤ 2 * s + 5)
    (hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y))
    (hnot_o11 : ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1))
    (hnot_1t : p < q → ¬ ((p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨ (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEb_pos : 2 * b.card + 1 ≤ d := hbsum ▸ sum_ge_two_card_add_one hb2 hbgcd
  have hEc_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  let eb := d - 2 * b.card
  let ec := d - 2 * c.card
  have heb_ec : eb + ec = 2 * s := by dsimp only [eb, ec]; clear * - hd hcard h2b_le h2c_le; omega
  have heb_ge_ec : ec ≤ eb := by dsimp only [eb, ec]; clear * - hBC h2b_le h2c_le; omega
  have heb_lo : s ≤ eb := by clear * - heb_ec heb_ge_ec; omega
  have heb_hi : eb ≤ 2 * s - 1 := by dsimp only [eb, ec]; clear * - heb_ec hEc_pos h2c_le; omega
  have hebec_ev : (eb - ec) % 2 = 0 := by dsimp only [eb, ec]; clear * - hBC h2b_le h2c_le; omega
  have hforSEb : checkForSEb s eb = true := by
    have hcases : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact natAll_spec 3 5 _ h2_s3_ok eb heb_lo heb_hi
    · exact natAll_spec 4 7 _ h2_s4_ok eb heb_lo heb_hi
    · exact natAll_spec 5 9 _ h2_s5_ok eb heb_lo heb_hi
    · exact natAll_spec 6 11 _ h2_s6_ok eb heb_lo heb_hi
    · exact natAll_spec 7 13 _ h2_s7_ok eb heb_lo heb_hi
    · have heb8 : eb = 8 ∨ eb = 9 ∨ eb = 10 ∨ eb = 11 ∨ eb = 12 ∨ eb = 13 ∨ eb = 14 ∨ eb = 15 := by omega
      rcases heb8 with h | h | h | h | h | h | h | h <;> rw [h]
      · exact h2_s8_eb8_ok
      · exact h2_s8_eb9_ok
      · exact h2_s8_eb10_ok
      · exact h2_s8_eb11_ok
      · exact h2_s8_eb12_ok
      · exact h2_s8_eb13_ok
      · exact h2_s8_eb14_ok
      · exact h2_s8_eb15_ok
  unfold checkForSEb at hforSEb
  rw [withNat_eq] at hforSEb
  have hec_eq : 2 * s - eb = ec := by clear * - heb_ec; omega
  rw [hec_eq] at hforSEb
  have hnot_odd : Nat.beq ((eb - ec) % 2) 1 = false := by
    rw [hebec_ev]; decide
  rw [hnot_odd] at hforSEb; simp only [Bool.false_eq_true, ↓reduceIte] at hforSEb
  let bn := (b.filter (· ≠ 2)).sort (· ≤ ·)
  let cn := (c.filter (· ≠ 2)).sort (· ≤ ·)
  have hbn_eq : (↑bn : Multiset ℕ) = b.filter (· ≠ 2) := Multiset.sort_eq _ _
  have hcn_eq : (↑cn : Multiset ℕ) = c.filter (· ≠ 2) := Multiset.sort_eq _ _
  have hbn_pw : bn.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hcn_pw : cn.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hbn_ge3 : ∀ x ∈ bn, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp (hbn_eq ▸ Multiset.mem_coe.mpr hx) with ⟨hxb, hne⟩; have := hb2 x hxb; omega
  have hcn_ge3 : ∀ y ∈ cn, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp (hcn_eq ▸ Multiset.mem_coe.mpr hy) with ⟨hyc, hne⟩; have := hc2 y hyc; omega
  have hsp_b : b.filter (· ≠ 2) + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_c : c.filter (· ≠ 2) + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hbn_len : bn.length = (b.filter (· ≠ 2)).card := by rw [← Multiset.coe_card, hbn_eq]
  have hcn_len : cn.length = (c.filter (· ≠ 2)).card := by rw [← Multiset.coe_card, hcn_eq]
  have hbn_c : bn.length + b.count 2 = b.card := by
    have := congrArg Multiset.card hsp_b; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
  have hcn_c : cn.length + c.count 2 = c.card := by
    have := congrArg Multiset.card hsp_c; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
  have hbn_sum : (bn.map (· - 2)).sum = eb := by
    have hs1 := congrArg Multiset.sum hsp_b; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at hs1
    have h1 : (bn.map (· - 2)).sum + 2 * (b.filter (· ≠ 2)).card = (b.filter (· ≠ 2)).sum := by
      have h2 : (bn.map (· - 2)).sum = ((b.filter (· ≠ 2)).map (· - 2)).sum := by rw [← hbn_eq]; rfl
      rw [h2]
      have hge : ∀ x ∈ b.filter (· ≠ 2), 3 ≤ x := fun x hx => by
        rcases Multiset.mem_filter.mp hx with ⟨hxb, hne⟩; have := hb2 x hxb; omega
      generalize b.filter (· ≠ 2) = s at hge ⊢
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        have ha := hge a (Multiset.mem_cons_self _ _)
        have ht := ih (fun y hy => hge y (Multiset.mem_cons_of_mem hy))
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ht ⊢; omega
    clear * - hbn_c hbn_len hs1 h1 h2b_le; omega
  have hcn_sum : (cn.map (· - 2)).sum = ec := by
    have hs1 := congrArg Multiset.sum hsp_c; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at hs1
    have h1 : (cn.map (· - 2)).sum + 2 * (c.filter (· ≠ 2)).card = (c.filter (· ≠ 2)).sum := by
      have h2 : (cn.map (· - 2)).sum = ((c.filter (· ≠ 2)).map (· - 2)).sum := by rw [← hcn_eq]; rfl
      rw [h2]
      have hge : ∀ y ∈ c.filter (· ≠ 2), 3 ≤ y := fun y hy => by
        rcases Multiset.mem_filter.mp hy with ⟨hyc, hne⟩; have := hc2 y hyc; omega
      generalize c.filter (· ≠ 2) = s at hge ⊢
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        have ha := hge a (Multiset.mem_cons_self _ _)
        have ht := ih (fun y hy => hge y (Multiset.mem_cons_of_mem hy))
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at ht ⊢; omega
    clear * - hcn_c hcn_len hs1 h1 h2c_le; omega
  have hpair1 := checkParts_spec (eb + 1) eb 1 [] _ (by omega) (by omega) hforSEb bn hbn_pw hbn_ge3 hbn_sum
  simp only [List.reverse_nil, List.nil_append] at hpair1
  have hpair := checkParts_spec (ec + 1) ec 1 [] _ (by omega) (by omega) hpair1 cn hcn_pw hcn_ge3 hcn_sum
  simp only [List.reverse_nil, List.nil_append] at hpair
  unfold checkPairS at hpair
  simp only [withNat_eq] at hpair
  have hob_eq : countOddList bn = (b.filter (fun n => n % 2 = 1)).card := by
    rw [countOddList_eq_card, hbn_eq]
    conv_rhs => rw [← hsp_b]
    rw [Multiset.filter_add, Multiset.card_add]
    have hf2 : (Multiset.replicate (b.count 2) 2).filter (fun n => n % 2 = 1) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; decide)
    rw [hf2]; simp
  have hoc_eq : countOddList cn = (c.filter (fun n => n % 2 = 1)).card := by
    rw [countOddList_eq_card, hcn_eq]
    conv_rhs => rw [← hsp_c]
    rw [Multiset.filter_add, Multiset.card_add]
    have hf2 : (Multiset.replicate (c.count 2) 2).filter (fun n => n % 2 = 1) = 0 :=
      Multiset.filter_eq_nil.mpr (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; decide)
    rw [hf2]; simp
  rcases exists_min_odd hb2 hbgcd with ⟨u0, hu0o, hu03, hu0b, _⟩
  rcases exists_min_odd hc2 hcgcd with ⟨v0, hv0o, hv03, hv0c, _⟩
  have hob_pos : 1 ≤ (b.filter (fun n => n % 2 = 1)).card :=
    Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu0b, by omega⟩))
  have hoc_pos : 1 ≤ (c.filter (fun n => n % 2 = 1)).card :=
    Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hv0c, by omega⟩))
  have hpar : (b.filter (fun n => n % 2 = 1)).card % 2 = (c.filter (fun n => n % 2 = 1)).card % 2 := by
    rw [card_odd_mod_two, card_odd_mod_two, hbsum, hcsum]
  have hge4_true : (hasGe4List bn || hasGe4List cn) = true := by
    rcases hge4 with ⟨x, hxb, hx4⟩ | ⟨y, hyc, hy4⟩
    · have hmem : x ∈ bn := Multiset.mem_coe.mp (hbn_eq.symm ▸ Multiset.mem_filter.mpr ⟨hxb, by omega⟩)
      rw [hasGe4List_true ⟨x, hmem, hx4⟩]; simp
    · have hmem : y ∈ cn := Multiset.mem_coe.mp (hcn_eq.symm ▸ Multiset.mem_filter.mpr ⟨hyc, by omega⟩)
      rw [hasGe4List_true ⟨y, hmem, hy4⟩]; simp
  have hskip_outer : (Nat.beq (countOddList bn) 0 || Nat.beq (countOddList cn) 0 ||
      !(Nat.beq (countOddList bn % 2) (countOddList cn % 2)) ||
      (Nat.beq (countOddList bn) 1 && Nat.beq (countOddList cn) 1) ||
      !(hasGe4List bn || hasGe4List cn)) = false := by
    rw [hob_eq, hoc_eq, hge4_true]
    cases h : (Nat.beq (b.filter (fun n => n % 2 = 1)).card 0 || Nat.beq (c.filter (fun n => n % 2 = 1)).card 0 ||
        !(Nat.beq ((b.filter (fun n => n % 2 = 1)).card % 2) ((c.filter (fun n => n % 2 = 1)).card % 2)) ||
        (Nat.beq (b.filter (fun n => n % 2 = 1)).card 1 && Nat.beq (c.filter (fun n => n % 2 = 1)).card 1) ||
        !true)
    · rfl
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_true, Nat.beq_eq] at h
      rcases h with ((((h1 | h2) | h3) | ⟨h4, h5⟩) | h6)
      · omega
      · omega
      · exact absurd (Nat.beq_eq.mpr hpar) (by rw [h3]; decide)
      · exact False.elim (hnot_o11 ⟨h4, h5⟩)
      · cases h6
  rw [hskip_outer] at hpair; simp only [Bool.false_eq_true, ↓reduceIte] at hpair
  have hdiff_eq : (eb - ec) / 2 = c.card - b.card := by dsimp only [eb, ec]; clear * - hBC h2b_le h2c_le; omega
  have hb2_lo : maxB 1 (maxB (s + 2 - bn.length) (3 + cn.length - (bn.length + (eb - ec) / 2))) ≤ b.count 2 := by
    simp only [maxB_eq]; clear * - hb2_pos hB_lo hbn_c hcn_c hc2_ge3 hBC hdiff_eq; omega
  have hb2_hi : b.count 2 ≤ maxB (2 * s + 5) (2 * s + 5 + cn.length - (bn.length + (eb - ec) / 2)) := by
    simp only [maxB_eq]
    rcases hb2_or_c2 with hb_le | hc_le
    · clear * - hb_le hbn_c hcn_c hBC hdiff_eq; omega
    · clear * - hc_le hbn_c hcn_c hBC hdiff_eq; omega
  have hb2_step := natAll_spec _ _ _ hpair (b.count 2) hb2_lo hb2_hi
  have hB_eq : b.count 2 + bn.length = b.card := by omega
  have hC_eq : b.count 2 + bn.length + (eb - ec) / 2 = c.card := by omega
  have hc2_eq : b.count 2 + bn.length + (eb - ec) / 2 - cn.length = c.count 2 := by omega
  have hd_eq : 2 * (b.count 2 + bn.length) + eb = d := by dsimp only [eb]; clear * - hB_eq h2b_le; omega
  rw [hB_eq, show b.card + (eb - ec) / 2 = c.card by omega, show c.card - cn.length = c.count 2 by omega,
    show 2 * b.card + eb = d by dsimp only [eb]; omega] at hb2_step
  have hskip_mid : (!(Nat.ble 3 (c.count 2)) ||
      (Nat.ble (2 * s + 6) (b.count 2) && Nat.ble (2 * s + 6) (c.count 2)) ||
      !(Nat.ble (c.card + 6) d)) = false := by
    cases h : (!(Nat.ble 3 (c.count 2)) ||
        (Nat.ble (2 * s + 6) (b.count 2) && Nat.ble (2 * s + 6) (c.count 2)) ||
        !(Nat.ble (c.card + 6) d))
    · rfl
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
      rcases h with (h1 | ⟨h2, h3⟩) | h4
      · exact absurd (Nat.ble_eq.mpr hc2_ge3) (by rw [h1]; decide)
      · rcases hb2_or_c2 with hle | hle <;> omega
      · exact absurd (Nat.ble_eq.mpr hc6) (by rw [h4]; decide)
  rw [hskip_mid] at hb2_step; simp only [Bool.false_eq_true, ↓reduceIte] at hb2_step
  have hp_step := natAll_spec 5 ((b.card + c.card) / 2) _ hb2_step p hp5 (by clear * - hcard hpq; omega)
  have hq_eq : b.card + c.card - p = q := by omega
  rw [hq_eq] at hp_step
  have hskip_1t : (Nat.ble (p + 1) q &&
      ((Nat.ble (p - 1) (b.count 2) && Nat.ble p (c.count 2)) ||
       (Nat.ble (p - 1) (c.count 2) && Nat.ble p (b.count 2)))) = false := by
    cases h : (Nat.ble (p + 1) q &&
        ((Nat.ble (p - 1) (b.count 2) && Nat.ble p (c.count 2)) ||
         (Nat.ble (p - 1) (c.count 2) && Nat.ble p (b.count 2))))
    · rfl
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
      exact absurd h.2 (hnot_1t (by omega))
  rw [hskip_1t] at hp_step; simp only [Bool.false_eq_true, ↓reduceIte] at hp_step
  have hu0_bn : ∃ x ∈ bn, x % 2 = 1 := ⟨u0, Multiset.mem_coe.mp (hbn_eq.symm ▸ Multiset.mem_filter.mpr ⟨hu0b, by omega⟩), by omega⟩
  have hv0_cn : ∃ y ∈ cn, y % 2 = 1 := ⟨v0, Multiset.mem_coe.mp (hcn_eq.symm ▸ Multiset.mem_filter.mpr ⟨hv0c, by omega⟩), by omega⟩
  have ⟨hu1_mem_bn, hu1_odd1⟩ := minOddList_mem hu0_bn
  have ⟨hv1_mem_cn, hv1_odd1⟩ := minOddList_mem hv0_cn
  have ⟨hul_mem_bn, hul_odd1⟩ := maxOddList_mem hu0_bn
  have ⟨hvl_mem_cn, hvl_odd1⟩ := maxOddList_mem hv0_cn
  have hu1_b : minOddList bn ∈ b := (Multiset.mem_filter.mp (hbn_eq ▸ Multiset.mem_coe.mpr hu1_mem_bn)).1
  have hv1_c : minOddList cn ∈ c := (Multiset.mem_filter.mp (hcn_eq ▸ Multiset.mem_coe.mpr hv1_mem_cn)).1
  have hul_b : maxOddList bn ∈ b := (Multiset.mem_filter.mp (hbn_eq ▸ Multiset.mem_coe.mpr hul_mem_bn)).1
  have hvl_c : maxOddList cn ∈ c := (Multiset.mem_filter.mp (hcn_eq ▸ Multiset.mem_coe.mpr hvl_mem_cn)).1
  have hu1_3 : 3 ≤ minOddList bn := hbn_ge3 _ hu1_mem_bn
  have hv1_3 : 3 ≤ minOddList cn := hcn_ge3 _ hv1_mem_cn
  have hul_3 : 3 ≤ maxOddList bn := hbn_ge3 _ hul_mem_bn
  have hvl_3 : 3 ≤ maxOddList cn := hcn_ge3 _ hvl_mem_cn
  have hb3_eq : countEqList 3 bn = b.count 3 := by
    rw [countEqList_eq_count, hbn_eq, Multiset.count_filter_of_pos (by decide)]
  have hc3_eq : countEqList 3 cn = c.count 3 := by
    rw [countEqList_eq_count, hcn_eq, Multiset.count_filter_of_pos (by decide)]
  by_cases hum4 : (Nat.ble 5 (b.count 2) && Nat.ble 5 (c.count 2) &&
      Nat.ble (minOddList bn + 10) (2 * p) && Nat.ble (minOddList cn + 10) (2 * p) &&
      Nat.ble (2 * eb + 21) (4 * b.count 2) && Nat.ble (2 * ec + 21) (4 * c.count 2) &&
      Nat.ble (2 * p + ec + 11) (4 * b.card) && Nat.ble (2 * p + eb + 11) (4 * c.card)) = true
  · simp only [Bool.and_eq_true, Nat.ble_eq] at hum4
    rcases hum4 with ⟨⟨⟨⟨⟨⟨⟨hb2_5, hc2_5⟩, hu1_p⟩, hv1_p⟩, heb_4b2⟩, hec_4c2⟩, hsB⟩, hsC⟩
    have hstepB : ∀ x₁ x₂ : ℕ, x₁ ∈ b.filter (· ≠ 2) → x₂ ∈ b.filter (· ≠ 2) →
        x₁ + x₂ + 4 ≤ 4 * b.count 2 - 13 := fun x₁ x₂ h1 h2 => by
      have hm : ∀ x ∈ b.filter (· ≠ 2), 3 ≤ x := fun x hx => by
        rcases Multiset.mem_filter.mp hx with ⟨hxb, hne⟩; have := hb2 x hxb; omega
      have hx1 := multiset_elem_le_excess hm h1
      have hx2 := multiset_elem_le_excess hm h2
      have hcard1 : 1 ≤ (b.filter (· ≠ 2)).card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1)
      have hsum_eq : (b.filter (· ≠ 2)).sum - 2 * (b.filter (· ≠ 2)).card = eb := by
        have hc1 := congrArg Multiset.card hsp_b; simp only [Multiset.card_add, Multiset.card_replicate] at hc1
        have hs1 := congrArg Multiset.sum hsp_b; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at hs1
        dsimp only [eb]; clear * - hc1 hs1 h2b_le; omega
      clear * - hx1 hx2 hcard1 hsum_eq heb_4b2 hb2_5; omega
    have hstepC : ∀ y₁ y₂ : ℕ, y₁ ∈ c.filter (· ≠ 2) → y₂ ∈ c.filter (· ≠ 2) →
        y₁ + y₂ + 4 ≤ 4 * c.count 2 - 13 := fun y₁ y₂ h1 h2 => by
      have hm : ∀ y ∈ c.filter (· ≠ 2), 3 ≤ y := fun y hy => by
        rcases Multiset.mem_filter.mp hy with ⟨hyc, hne⟩; have := hc2 y hyc; omega
      have hy1 := multiset_elem_le_excess hm h1
      have hy2 := multiset_elem_le_excess hm h2
      have hcard1 : 1 ≤ (c.filter (· ≠ 2)).card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem h1)
      have hsum_eq : (c.filter (· ≠ 2)).sum - 2 * (c.filter (· ≠ 2)).card = ec := by
        have hc1 := congrArg Multiset.card hsp_c; simp only [Multiset.card_add, Multiset.card_replicate] at hc1
        have hs1 := congrArg Multiset.sum hsp_c; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at hs1
        dsimp only [ec]; clear * - hc1 hs1 h2c_le; omega
      clear * - hy1 hy2 hcard1 hsum_eq hec_4c2 hc2_5; omega
    by_cases hob2 : 2 ≤ (b.filter (fun n => n % 2 = 1)).card
    · rcases exists_two_min_odds hb2 hob2 with ⟨u₁, u₂, hu1o, hu13, hu2o, hu23, _, hu12_sub, hu1_min, _⟩
      rcases exists_min_odd hc2 hcgcd with ⟨v₁, hv1o, hv13, hv1c, hv1_min⟩
      have hu1_le : u₁ ≤ minOddList bn := hu1_min _ hu1_b hu1_odd1
      have hv1_le : v₁ ≤ minOddList cn := hv1_min _ hv1_c hv1_odd1
      exact realizable_mod4_ww_wbf hp5 (by omega) hd hcard hbsum hcsum hb2 hc2
        hu1o hu13 hu2o hu23 hv1o hv13 hu12_sub hv1c (by omega) (by omega)
        (by clear * - hu1_le hu1_p hv13; omega) (by clear * - hv1_le hv1_p hu13; omega)
        (fun x₁ x₂ h1 h2 => by have := hstepB x₁ x₂ h1 h2; omega) hstepC
        (by dsimp only [ec] at hsB; clear * - hsB; omega) (by dsimp only [eb] at hsC; clear * - hsC; omega)
    · have hoc2 : 2 ≤ (c.filter (fun n => n % 2 = 1)).card := by
        have hob1 : (b.filter (fun n => n % 2 = 1)).card = 1 := by omega
        by_contra hlt
        exact hnot_o11 ⟨hob1, by omega⟩
      rcases exists_two_min_odds hc2 hoc2 with ⟨v₁, v₂, hv1o, hv13, hv2o, hv23, _, hv12_sub, hv1_min, _⟩
      rcases exists_min_odd hb2 hbgcd with ⟨u₁, hu1o, hu13, hu1b, hu1_min⟩
      have hu1_le : u₁ ≤ minOddList bn := hu1_min _ hu1_b hu1_odd1
      have hv1_le : v₁ ≤ minOddList cn := hv1_min _ hv1_c hv1_odd1
      exact realizable_swap_bc (realizable_mod4_ww_wbf hp5 (by omega) hd (by omega) hcsum hbsum hc2 hb2
        hv1o hv13 hv2o hv23 hu1o hu13 hv12_sub hu1b (by omega) (by omega)
        (by clear * - hv1_le hv1_p hu13; omega) (by clear * - hu1_le hu1_p hv13; omega)
        (fun y₁ y₂ h1 h2 => by have := hstepC y₁ y₂ h1 h2; omega) hstepB
        (by dsimp only [eb] at hsC; clear * - hsC; omega) (by dsimp only [ec] at hsB; clear * - hsB; omega))
  · rw [Bool.eq_false_iff.mpr hum4] at hp_step; simp only [Bool.false_eq_true, ↓reduceIte] at hp_step
    by_cases hfsk : (fastSkipFrob45 (b.count 2) (c.count 2) p eb ec bn.length cn.length (countEqList 3 bn) (maxOddList cn) ||
        fastSkipFrob45 (c.count 2) (b.count 2) p ec eb cn.length bn.length (countEqList 3 cn) (maxOddList bn) ||
        fastSkipMod5 (b.count 2) (c.count 2) p eb ec bn.length cn.length (countEqList 3 bn) (maxOddList cn) ||
        fastSkipMod5 (c.count 2) (b.count 2) p ec eb cn.length bn.length (countEqList 3 cn) (maxOddList bn)) = true
    · simp only [Bool.or_eq_true] at hfsk
      rcases hfsk with ((h1 | h2) | h3) | h4
      · rw [hbn_len, hcn_len, hb3_eq] at h1
        exact fastSkipFrob45_sound hp5 (by omega) hd hcard hbsum hcsum hb2 hc2 hvl_c (by omega) hvl_3 h1
      · rw [hbn_len, hcn_len, hc3_eq] at h2
        exact realizable_swap_bc (fastSkipFrob45_sound hp5 (by omega) hd (by omega) hcsum hbsum hc2 hb2 hul_b (by omega) hul_3 h2)
      · rw [hbn_len, hcn_len, hb3_eq] at h3
        exact fastSkipMod5_sound hp5 (by omega) hd hcard hbsum hcsum hcgcd hb2 hc2 hvl_c (by omega) hvl_3 h3
      · rw [hbn_len, hcn_len, hc3_eq] at h4
        exact realizable_swap_bc (fastSkipMod5_sound hp5 (by omega) hd (by omega) hcsum hbsum hbgcd hc2 hb2 hul_b (by omega) hul_3 h4)
    · rw [Bool.eq_false_iff.mpr hfsk] at hp_step; simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hp_step
      rcases hp_step with hdir | hsw
      · exact tryGreedySide_sound hp5 (by omega) hd hcard hbsum hcsum hb2 hc2
          le_rfl le_rfl le_rfl (le_of_eq hbn_eq) (le_of_eq hcn_eq) hdir
      · exact realizable_swap_bc (tryGreedySide_sound hp5 (by omega) hd (by omega) hcsum hbsum hc2 hb2
          le_rfl le_rfl le_rfl (le_of_eq hcn_eq) (le_of_eq hbn_eq) hsw)

-- ============================================================================
-- Section 5B: Closed-form corner lemmas (`b2 = 1, b3 = 3` and `p = 8` WW0)
-- ============================================================================

/-- Master theorem proving `H1` of `H2.R1.H2.R1` (`s ≤ 8 ∨ p ≤ 7`). -/
private lemma h2_r1_h2_r1_h1_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro d hd10 a b c ha hb hc ha_ge5 ha31 hab hbc hsum hc6 hr2 h2a hno1 h2b hc2_3 hb2_or_c2 hge4 hnot_o11 hp5_all hnot1t hsmall _ _ _ _
  rcases decompose_a_r2 ha ha_ge5 hr2 h2a with ⟨p, q, s, hp3, hpq, hs3, hacard, hpqs, ha_eq⟩
  have hs29 : s ≤ 29 := by omega
  have hb2 : ∀ x ∈ b, 2 ≤ x := fun x hx => by
    have hpos := hb.1 x hx
    have hne1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
    omega
  have hc2 : ∀ y ∈ c, 2 ≤ y := fun y hy => by
    have hpos := hc.1 y hy
    have hne1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
    omega
  have hB_lo : s + 2 ≤ b.card := by omega
  have hcard : b.card + c.card = p + q := by omega
  have hb2_pos : 1 ≤ b.count 2 := Multiset.count_pos.mpr h2b
  have hnot_1t : p < q → ¬ ((p - 1 ≤ b.count 2 ∧ p ≤ c.count 2) ∨ (p - 1 ≤ c.count 2 ∧ p ≤ b.count 2)) :=
    fun hlt => hnot1t p q (by rw [hacard, ha_eq]; simp) hlt
  have hb2_c2 : b.count 2 ≤ 2 * s + 5 ∨ c.count 2 ≤ 2 * s + 5 := by
    rw [hacard] at hb2_or_c2; simpa using hb2_or_c2
  rw [ha_eq]
  have hp5 : 5 ≤ p := hp5_all p q (by rw [hacard, ha_eq]; simp) hpq
  by_cases hs8 : s ≤ 8
  · exact h2_s_le8 hs3 hs8 hp5 hpq hpqs hB_lo hbc hcard hc6 hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
      hb2_pos hc2_3 hb2_c2 hge4 hnot_o11 hnot_1t
  · have hs9 : 9 ≤ s := by omega
    have hp7 : p ≤ 7 := by
      rcases hsmall with ha10 | ⟨p2, q2, ha_eq2, _hpq2, hp2_7⟩
      · omega
      · have h1 : p ::ₘ q ::ₘ Multiset.replicate s 1 = p2 ::ₘ q2 ::ₘ Multiset.replicate s 1 := by
          rw [← ha_eq]; rw [hacard] at ha_eq2; simpa using ha_eq2
        have hm : p2 ∈ p ::ₘ q ::ₘ Multiset.replicate s 1 := h1 ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hm with rfl | hm'
        · exact hp2_7
        · rcases Multiset.mem_cons.mp hm' with rfl | hm''
          · omega
          · have hp2_1 : p2 = 1 := Multiset.eq_of_mem_replicate hm''
            have hcf := congrArg (fun m => (m.filter (2 ≤ ·)).card) h1
            have hrep : (Multiset.replicate s 1).filter (2 ≤ ·) = 0 :=
              Multiset.filter_eq_nil.mpr (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; omega)
            rw [Multiset.filter_cons_of_pos _ (by omega : 2 ≤ p),
                Multiset.filter_cons_of_pos _ (by omega : 2 ≤ q),
                hp2_1, Multiset.filter_cons_of_neg _ (by omega : ¬ 2 ≤ 1), hrep] at hcf
            by_cases hq2 : 2 ≤ q2
            · rw [Multiset.filter_cons_of_pos _ hq2, hrep] at hcf; simp at hcf
            · rw [Multiset.filter_cons_of_neg _ hq2, hrep] at hcf; simp at hcf
    by_cases hp_eq5 : p = 5
    · subst hp_eq5
      exact h2_p5_ge9 hs9 (by omega) hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
        hb2_pos hc2_3 hnot_o11 hnot_1t
    · by_cases hp_eq6 : p = 6
      · subst hp_eq6
        exact h2_p6_ge9 hs9 (by omega) hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
          hb2_pos hc2_3 hnot_o11 hnot_1t
      · have hp_eq7 : p = 7 := by omega
        subst hp_eq7
        exact h2_p7_ge9 hs9 (by omega) hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
          hb2_pos hc2_3 hnot_o11 hnot_1t

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1.h2_r1_h2_r1_h1_main
