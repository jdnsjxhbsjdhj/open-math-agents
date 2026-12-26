import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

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

/-- Extract the smallest and largest odd elements of `m` when `2 ≤ o(m)`. -/
private lemma exists_min_max_odds {m : Multiset ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x)
    (h2 : 2 ≤ (m.filter (fun n => n % 2 = 1)).card) :
    ∃ u₁ u₂ : ℕ, ¬ 2 ∣ u₁ ∧ 3 ≤ u₁ ∧ ¬ 2 ∣ u₂ ∧ 3 ≤ u₂ ∧ u₁ ≤ u₂ ∧
      u₁ ::ₘ u₂ ::ₘ 0 ≤ m ∧
      (∀ x ∈ m, x % 2 = 1 → u₁ ≤ x) ∧
      (∀ x ∈ m, x % 2 = 1 → x ≤ u₂) := by
  let od := m.filter (fun n => n % 2 = 1)
  have hne1 : od ≠ 0 := Multiset.card_pos.mp (by dsimp only [od]; clear * - h2; omega)
  rcases multiset_min_exists hne1 with ⟨u₁, hu1, hmin1⟩
  let od1 := od.erase u₁
  have hne2 : od1 ≠ 0 := by
    apply Multiset.card_pos.mp; dsimp only [od1]
    rw [Multiset.card_erase_of_mem hu1, Nat.pred_eq_sub_one]; dsimp only [od]; clear * - h2; omega
  rcases multiset_max_exists hne2 with ⟨u₂, hu2, hmax2⟩
  have hu2_od : u₂ ∈ od := Multiset.mem_of_mem_erase hu2
  have hle : u₁ ::ₘ u₂ ::ₘ 0 ≤ od := by
    have h1 := Multiset.cons_le_cons u₁ (Multiset.singleton_le.mpr hu2)
    rwa [Multiset.cons_erase hu1] at h1
  rcases Multiset.mem_filter.mp hu1 with ⟨hu1m, hu1o⟩
  rcases Multiset.mem_filter.mp hu2_od with ⟨hu2m, hu2o⟩
  have h12 : u₁ ≤ u₂ := hmin1 u₂ hu2_od
  refine ⟨u₁, u₂, by omega, by have := hm2 u₁ hu1m; omega, by omega, by have := hm2 u₂ hu2m; omega,
    h12, le_trans hle (Multiset.filter_le _ m),
    fun x hx hx1 => hmin1 x (Multiset.mem_filter.mpr ⟨hx, hx1⟩),
    fun x hx hx1 => ?_⟩
  by_cases hxu : x = u₁
  · subst hxu; exact h12
  · have hmem : x ∈ od1 := (Multiset.mem_erase_of_ne hxu).mpr (Multiset.mem_filter.mpr ⟨hx, hx1⟩)
    exact hmax2 x hmem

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

/-- Lower bound `m.count 5` from `(m.filter (5 ≤ ·)).card` and `E₅`. -/
private lemma count5_ge_sub_E5 {m : Multiset ℕ} :
    (m.filter (5 ≤ ·)).card ≤ m.count 5 + ((m.filter (5 ≤ ·)).map (· - 5)).sum := by
  have hsp : (m.filter (5 ≤ ·)).filter (· ≠ 5) + Multiset.replicate ((m.filter (5 ≤ ·)).count 5) 5 =
      m.filter (5 ≤ ·) := multiset_filter_add_replicate 5
  have hc5 : (m.filter (5 ≤ ·)).count 5 = m.count 5 := Multiset.count_filter_of_pos (by decide)
  rw [hc5] at hsp
  have hcard := congrArg Multiset.card hsp
  simp only [Multiset.card_add, Multiset.card_replicate] at hcard
  have hle : ((m.filter (5 ≤ ·)).filter (· ≠ 5)).card ≤ ((m.filter (5 ≤ ·)).map (· - 5)).sum := by
    have hadd := congrArg (fun s => (s.map (· - 5)).sum) hsp
    simp only [Multiset.map_add, Multiset.sum_add] at hadd
    have h1 : ∀ s : Multiset ℕ, (∀ x ∈ s, 6 ≤ x) → s.card ≤ (s.map (· - 5)).sum := fun s hs => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        have ha := hs a (Multiset.mem_cons_self _ _)
        have ht := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega
    have h2 := h1 ((m.filter (5 ≤ ·)).filter (· ≠ 5)) (fun x hx => by
      rcases Multiset.mem_filter.mp hx with ⟨h5, hne⟩
      have := (Multiset.mem_filter.mp h5).2; omega)
    omega
  omega

-- ============================================================================
-- Section 3: The 6 Unified Ping-Pong Engines for `9 ≤ s ≤ 29`
-- ============================================================================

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

/-- Frobenius cover for `(4, 5, 6)` with `(B2 ≥ 3 ∧ K3 ≥ 1 ∧ K4 ≥ 1) ∨ (B2 ≥ 2 ∧ K3 ≥ 1 ∧ K4 ≥ 2)`:
    every `X ∈ [8, 4*B2 + 5*K3 + 6*K4 - 8]`. -/
private lemma frob_cov_456 {B2 K3 K4 X : ℕ}
    (hcfg : (3 ≤ B2 ∧ 1 ≤ K3 ∧ 1 ≤ K4) ∨ (2 ≤ B2 ∧ 1 ≤ K3 ∧ 2 ≤ K4))
    (hlo : 8 ≤ X) (hhi : X ≤ 4 * B2 + 5 * K3 + 6 * K4 - 8) :
    ∃ kb k3 k4 k5 : ℕ, kb ≤ B2 ∧ k3 ≤ K3 ∧ k4 ≤ K4 ∧ k5 ≤ 0 ∧ 4 * kb + 5 * k3 + 6 * k4 + 7 * k5 = X := by
  -- Peel `k3` and `k4` down to `X'` in `[8, 4*B2 + 11]`, leaving `(1, 1)` or `(1, 2)` in reserve.
  suffices hbase : ∀ (b2 k3 k4 x : ℕ),
      ((3 ≤ b2 ∧ 1 ≤ k3 ∧ 1 ≤ k4) ∨ (2 ≤ b2 ∧ 1 ≤ k3 ∧ 2 ≤ k4)) →
      8 ≤ x → x ≤ 4 * b2 + 5 * k3 + 6 * k4 - 8 →
      ∃ a b c : ℕ, a ≤ b2 ∧ b ≤ k3 ∧ c ≤ k4 ∧ 4 * a + 5 * b + 6 * c = x by
    rcases hbase B2 K3 K4 X hcfg hlo hhi with ⟨a, b, c, ha, hb, hc, heq⟩
    exact ⟨a, b, c, 0, ha, hb, hc, le_rfl, by omega⟩
  intro b2 k3
  induction k3 with
  | zero => intro _ _ hc; rcases hc with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega
  | succ k3' ih3 =>
    intro k4
    induction k4 with
    | zero => intro _ hc; rcases hc with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> omega
    | succ k4' ih4 =>
      intro x hc hlo' hhi'
      by_cases hk3_2 : 2 ≤ k3' + 1
      · have hc' : (3 ≤ b2 ∧ 1 ≤ k3' ∧ 1 ≤ k4' + 1) ∨ (2 ≤ b2 ∧ 1 ≤ k3' ∧ 2 ≤ k4' + 1) := by
          rcases hc with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
          · exact Or.inl ⟨h1, by omega, h3⟩
          · exact Or.inr ⟨h1, by omega, h3⟩
        by_cases hx_hi : 4 * b2 + 5 * k3' + 6 * (k4' + 1) - 8 < x
        · rcases ih3 (k4' + 1) (x - 5) hc' (by omega) (by omega) with ⟨a, b, c, ha, hb, hc0, heq⟩
          exact ⟨a, b + 1, c, ha, by omega, hc0, by omega⟩
        · rcases ih3 (k4' + 1) x hc' hlo' (by omega) with ⟨a, b, c, ha, hb, hc0, heq⟩
          exact ⟨a, b, c, ha, by omega, hc0, heq⟩
      · have hk3_eq : k3' = 0 := by omega
        subst hk3_eq
        by_cases hk4_extra : (3 ≤ b2 ∧ 2 ≤ k4' + 1) ∨ (2 ≤ b2 ∧ 3 ≤ k4' + 1)
        · have hc' : (3 ≤ b2 ∧ 1 ≤ 1 ∧ 1 ≤ k4') ∨ (2 ≤ b2 ∧ 1 ≤ 1 ∧ 2 ≤ k4') := by
            rcases hk4_extra with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, le_rfl, by omega⟩
            · exact Or.inr ⟨h1, le_rfl, by omega⟩
          by_cases hx_hi : 4 * b2 + 5 * 1 + 6 * k4' - 8 < x
          · rcases ih4 (x - 6) hc' (by omega) (by omega) with ⟨a, b, c, ha, hb, hc0, heq⟩
            exact ⟨a, b, c + 1, ha, hb, by omega, by omega⟩
          · rcases ih4 x hc' hlo' (by omega) with ⟨a, b, c, ha, hb, hc0, heq⟩
            exact ⟨a, b, c, ha, hb, by omega, heq⟩
        · -- Base cases: `(b2 ≥ 3, k3 = 1, k4 = 1)` or `(b2 = 2, k3 = 1, k4 = 2)`
          rcases hc with ⟨hb3, _, _⟩ | ⟨hb2, _, hk42⟩
          · have hk4_eq : k4' = 0 := by omega
            subst hk4_eq
            have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
            rcases hmod with h0 | h1 | h2 | h3
            · exact ⟨x / 4, 0, 0, by omega, by omega, by omega, by omega⟩
            · exact ⟨(x - 5) / 4, 1, 0, by omega, by omega, by omega, by omega⟩
            · exact ⟨(x - 6) / 4, 0, 1, by omega, by omega, by omega, by omega⟩
            · exact ⟨(x - 11) / 4, 1, 1, by omega, by omega, by omega, by omega⟩
          · have hb2_eq : b2 = 2 := by omega
            have hk4_eq : k4' = 1 := by omega
            subst hb2_eq; subst hk4_eq
            have hx_cases : x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by omega
            rcases hx_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨2, 0, 0, by decide, by decide, by decide, by decide⟩
            · exact ⟨1, 1, 0, by decide, by decide, by decide, by decide⟩
            · exact ⟨1, 0, 1, by decide, by decide, by decide, by decide⟩
            · exact ⟨0, 1, 1, by decide, by decide, by decide, by decide⟩
            · exact ⟨0, 0, 2, by decide, by decide, by decide, by decide⟩
            · exact ⟨2, 1, 0, by decide, by decide, by decide, by decide⟩
            · exact ⟨2, 0, 1, by decide, by decide, by decide, by decide⟩
            · exact ⟨1, 1, 1, by decide, by decide, by decide, by decide⟩
            · exact ⟨1, 0, 2, by decide, by decide, by decide, by decide⟩
            · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩

/-- Frobenius cover for `(4, 6, 7)` with `B2 ≥ 4, K4 ≥ 2, K5 ≥ 2`: every `X ∈ [12, 4*B2 + 12 + 14 - 12]`. -/
private lemma frob_cov_467 {B2 X : ℕ} (hB2 : 4 ≤ B2) (hlo : 12 ≤ X) (hhi : X ≤ 4 * B2 + 14) :
    ∃ kb k3 k4 k5 : ℕ, kb ≤ B2 ∧ k3 ≤ 0 ∧ k4 ≤ 2 ∧ k5 ≤ 2 ∧ 4 * kb + 5 * k3 + 6 * k4 + 7 * k5 = X := by
  have hmod : X % 4 = 0 ∨ X % 4 = 1 ∨ X % 4 = 2 ∨ X % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · by_cases hx : X ≤ 4 * B2
    · exact ⟨X / 4, 0, 0, 0, by omega, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨(X - 12) / 4, 0, 2, 0, by omega, le_rfl, by omega, by omega, by omega⟩
  · by_cases hx : X ≤ 4 * B2 + 13
    · exact ⟨(X - 13) / 4, 0, 1, 1, by omega, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨(X - 21) / 4, 0, 1, 2, by omega, le_rfl, by omega, by omega, by omega⟩
  · by_cases hx : X ≤ 4 * B2 + 6
    · exact ⟨(X - 6) / 4, 0, 1, 0, by omega, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨(X - 14) / 4, 0, 0, 2, by omega, le_rfl, by omega, by omega, by omega⟩
  · by_cases hx : X ≤ 4 * B2 + 7
    · exact ⟨(X - 7) / 4, 0, 0, 1, by omega, le_rfl, by omega, by omega, by omega⟩
    · exact ⟨(X - 19) / 4, 0, 2, 1, by omega, le_rfl, by omega, by omega, by omega⟩

/-- Frobenius cover for `(4, 5, 7)` with `(B2 ≥ 3, K3 = 3, K5 = 1)` or `(B2 ≥ 4, K3 = 1, K5 = 2)`:
    every `X ∈ [12, 4*B2 + 5*K3 + 7*K5 - 12]`. -/
private lemma frob_cov_457 {B2 K3 K5 X : ℕ}
    (hcfg : (3 ≤ B2 ∧ K3 = 3 ∧ K5 = 1) ∨ (4 ≤ B2 ∧ K3 = 1 ∧ K5 = 2))
    (hlo : 12 ≤ X) (hhi : X ≤ 4 * B2 + 5 * K3 + 7 * K5 - 12) :
    ∃ kb k3 k4 k5 : ℕ, kb ≤ B2 ∧ k3 ≤ K3 ∧ k4 ≤ 0 ∧ k5 ≤ K5 ∧ 4 * kb + 5 * k3 + 6 * k4 + 7 * k5 = X := by
  have hmod : X % 4 = 0 ∨ X % 4 = 1 ∨ X % 4 = 2 ∨ X % 4 = 3 := by omega
  rcases hcfg with ⟨hB3, rfl, rfl⟩ | ⟨hB4, rfl, rfl⟩
  · rcases hmod with h0 | h1 | h2 | h3
    · by_cases hx : X ≤ 4 * B2
      · exact ⟨X / 4, 0, 0, 0, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨(X - 12) / 4, 1, 0, 1, by omega, by omega, le_rfl, by omega, by omega⟩
    · by_cases hx : X ≤ 4 * B2 + 5
      · exact ⟨(X - 5) / 4, 1, 0, 0, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨(X - 17) / 4, 2, 0, 1, by omega, by omega, le_rfl, by omega, by omega⟩
    · by_cases hx : X ≤ 4 * B2 + 10
      · exact ⟨(X - 10) / 4, 2, 0, 0, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨(X - 22) / 4, 3, 0, 1, by omega, by omega, le_rfl, by omega, by omega⟩
    · by_cases hx : X ≤ 4 * B2 + 7
      · exact ⟨(X - 7) / 4, 0, 0, 1, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨(X - 15) / 4, 3, 0, 0, by omega, by omega, le_rfl, by omega, by omega⟩
  · rcases hmod with h0 | h1 | h2 | h3
    · by_cases hx : X ≤ 4 * B2
      · exact ⟨X / 4, 0, 0, 0, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨(X - 12) / 4, 1, 0, 1, by omega, by omega, le_rfl, by omega, by omega⟩
    · exact ⟨(X - 5) / 4, 1, 0, 0, by omega, by omega, le_rfl, by omega, by omega⟩
    · exact ⟨(X - 14) / 4, 0, 0, 2, by omega, by omega, le_rfl, by omega, by omega⟩
    · by_cases hx : X ≤ 4 * B2 + 7
      · exact ⟨(X - 7) / 4, 0, 0, 1, by omega, by omega, le_rfl, by omega, by omega⟩
      · exact ⟨(X - 19) / 4, 1, 0, 2, by omega, by omega, le_rfl, by omega, by omega⟩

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

/-- Mod-5 engine for `b2 = 1, b3 ≥ 6, c2 ≥ 5` with a `3` or `4` toggle in `c_rem` (zero `WW1`). -/
private lemma realizable_mod5_b2eq1_tog {d p q s t : ℕ} {b c : Multiset ℕ}
    (hp6 : 6 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (_hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hb3_ge6 : 6 ≤ b.count 3) (hc2_ge5 : 5 ≤ c.count 2)
    (ht_val : t = 3 ∨ t = 4) (ht_c : ∃ v ∈ c, ¬ 2 ∣ v ∧ 3 ≤ v ∧ t ∈ (c.filter (· ≠ 2)).erase v)
    (hsupB : 4 * b.count 2 + 5 +
        (b.filter (fun x => 5 * b.count 3 - 14 ≤ x)).sum +
        2 * (b.filter (fun x => 5 * b.count 3 - 14 ≤ x)).card ≤ 2 * q)
    (hsupC : 3 * p + (d - 2 * b.card) + 17 +
        5 * (c.filter (fun y => 5 * c.count 2 - 20 ≤ y)).card ≤ 5 * c.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht_c with ⟨v, hvc, hv_odd, hv3, ht_mem⟩
  let b_n2 := b.filter (· ≠ 2)
  let b_ge4 := b_n2.filter (· ≠ 3)
  let c_n2 := c.filter (· ≠ 2)
  let c_rem0 := c_n2.erase v
  let c_rem := c_rem0.erase t
  have hsp_b2 : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_b3 : b_ge4 + Multiset.replicate (b_n2.count 3) 3 = b_n2 := multiset_filter_add_replicate 3
  have hb_c3 : b_n2.count 3 = b.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
  have hsp_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hv_cn2 : v ∈ c_n2 := Multiset.mem_filter.mpr ⟨hvc, by clear * - hv3; omega⟩
  have hcrem0_eq : v ::ₘ c_rem0 = c_n2 := Multiset.cons_erase hv_cn2
  have hcrem_eq : t ::ₘ c_rem = c_rem0 := Multiset.cons_erase ht_mem
  let MB := 5 * b.count 3 - 13
  let MC := 5 * c.count 2 - 18
  let b_keep := b_ge4.filter (fun x => x + 2 ≤ MB)
  let b_drop := b_ge4.filter (fun x => ¬ x + 2 ≤ MB)
  let c_keep := c_rem.filter (fun y => y + 3 ≤ MC)
  let c_drop := c_rem.filter (fun y => ¬ y + 3 ≤ MC)
  have hbk_sp : b_keep + b_drop = b_ge4 := Multiset.filter_add_not _ b_ge4
  have hck_sp : c_keep + c_drop = c_rem := Multiset.filter_add_not _ c_rem
  have hbdrop_sub : b_drop ≤ b.filter (fun x => 5 * b.count 3 - 14 ≤ x) := by
    have hsub : b_ge4 ≤ b := le_trans (Multiset.filter_le _ _) (Multiset.filter_le _ _)
    rw [Multiset.le_iff_count]; intro x; dsimp only [b_drop]; simp only [Multiset.count_filter]
    by_cases h2 : 5 * b.count 3 - 14 ≤ x
    · simp only [if_pos h2]
      split_ifs
      · exact Nat.zero_le _
      · exact Multiset.le_iff_count.mp hsub x
    · have h1 : x + 2 ≤ MB := by dsimp only [MB]; clear * - h2 hb3_ge6; omega
      simp [h1, h2]
  have hcdrop_sub : c_drop ≤ c.filter (fun y => 5 * c.count 2 - 20 ≤ y) := by
    have hsub : c_rem ≤ c := le_trans (Multiset.erase_le _ _) (le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _))
    rw [Multiset.le_iff_count]; intro y; dsimp only [c_drop]; simp only [Multiset.count_filter]
    by_cases h2 : 5 * c.count 2 - 20 ≤ y
    · simp only [if_pos h2]
      split_ifs
      · exact Nat.zero_le _
      · exact Multiset.le_iff_count.mp hsub y
    · have h1 : y + 3 ≤ MC := by dsimp only [MC]; clear * - h2 hc2_ge5; omega
      simp [h1, h2]
  have hbdrop_s := multiset_sum_le_sum_of_le hbdrop_sub
  have hbdrop_c := Multiset.card_le_card hbdrop_sub
  have hcdrop_c := Multiset.card_le_card hcdrop_sub
  have hb4_ge4 : ∀ x ∈ b_ge4, 4 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp hx with ⟨h1, hne3⟩
    rcases Multiset.mem_filter.mp h1 with ⟨hxb, hne2⟩; have := hb2 x hxb; omega
  have hck_ge3 : ∀ y ∈ c_keep, 3 ≤ y := fun y hy => by
    have h1 := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hy).1)
    rcases Multiset.mem_filter.mp h1 with ⟨hyc, hne2⟩; have := hc2 y hyc; omega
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
    rw [← hB_join]; exact multiset_join_map_d3 mB (fun u hu => by
      rcases Multiset.mem_map.mp hu with ⟨x, hx, rfl⟩; have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; simp; omega)
  have hC_w : (mC.map wC).sum = c_keep.sum + 3 * c_keep.card := by rw [multiset_join_map_w3, hC_join]
  have hC_e : (mC.map eC).sum + 2 * c_keep.card = c_keep.sum := by
    rw [← hC_join]; exact multiset_join_map_d mC (fun u hu => by
      rcases Multiset.mem_map.mp hu with ⟨y, hy, rfl⟩; have := hck_ge3 y hy; simp; omega)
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
  have hcrem_c : c_keep.card + c_drop.card + 2 = c_n2.card := by
    have h1 := congrArg Multiset.card hck_sp; have h2 := congrArg Multiset.card hcrem_eq; have h3 := congrArg Multiset.card hcrem0_eq
    simp only [Multiset.card_add, Multiset.card_cons] at h1 h2 h3; clear * - h1 h2 h3; omega
  have hcrem_s : c_keep.sum + c_drop.sum + t + v = c_n2.sum := by
    have h1 := congrArg Multiset.sum hck_sp; have h2 := congrArg Multiset.sum hcrem_eq; have h3 := congrArg Multiset.sum hcrem0_eq
    simp only [Multiset.sum_add, Multiset.sum_cons] at h1 h2 h3; clear * - h1 h2 h3; omega
  have h3_bd : 3 * b_drop.card ≤ b_drop.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => by have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; omega)
  have h2_cd : 2 * c_drop.card ≤ c_drop.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => hc2 y (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (Multiset.mem_filter.mp hy).1))).1)
  have h2_ck : 2 * c_keep.card ≤ c_keep.sum := multiset_sum_ge_mul_card_comm (fun y hy => by have := hck_ge3 y hy; omega)
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hCe_ub : (mC.map eC).sum ≤ d - 2 * c.card := by
    clear * - hC_e hcrem_c hcrem_s h2_cd hcn2_c hcn2_s h2c_le hv3 ht_val; omega
  have hBd_ub : (mB.map dB).sum ≤ d - 2 * b.card - b.count 3 := by
    clear * - hB_d hbk_c hbk_s h3_bd hb4_c hb4_s hbn2_c hbn2_s h2b_le; omega
  have hsupB' : (2 * p - 3) + (mC.map eC).sum ≤ (5 * b.count 3 - 8) + (mB.map wB).sum := by
    have htot : 5 * b.count 3 + (mB.map wB).sum + b_drop.sum + 2 * b_drop.card + 4 * b.count 2 = d + 2 * b.card := by
      clear * - hB_w hbk_c hbk_s hb4_c hb4_s hbn2_c hbn2_s; omega
    clear * - htot hbdrop_s hbdrop_c hCe_ub hsupB hcard h2c_le hp6 hb3_ge6; omega
  have hsupC' : (3 * p - 2) + (mB.map dB).sum ≤ (5 * c.count 2 - 7) + (mC.map wC).sum := by
    have h2 : 5 * c.card ≤ 5 * c.count 2 + (mC.map wC).sum + 12 + 5 * c_drop.card := by
      clear * - hC_w hcrem_c hcrem_s h2_ck hcn2_c hcn2_s ht_val; omega
    clear * - h2 hcdrop_c hBd_ub hsupC hc2_ge5 hp6; omega
  rcases pingpong_2d mB mC wB dB wC eC (2 * p - 3) (3 * p - 2) 6 (5 * b.count 3 - 8) 12 (5 * c.count 2 - 7)
      (by clear * - hb3_ge6; omega) (by clear * - hc2_ge5; omega)
      (by clear * - hp6; omega) (by clear * - hp6; omega)
      (fun u hu => by
        rcases Multiset.mem_map.mp hu with ⟨x, hx, rfl⟩
        have h := (Multiset.mem_filter.mp hx).2; dsimp only [wB, MB] at h ⊢; simp; clear * - h hb3_ge6; omega)
      (fun u hu => by
        rcases Multiset.mem_map.mp hu with ⟨y, hy, rfl⟩
        have h := (Multiset.mem_filter.mp hy).2; dsimp only [wC, MC] at h ⊢; simp; clear * - h hc2_ge5; omega)
      hsupB' hsupC' with ⟨S, Sc, hS_le, hSc_le, hLX, hUX, hLY, hUY⟩
  have hS_join_le : S.join ≤ b_ge4 :=
    le_trans (hB_join ▸ multiset_join_le_join hS_le) (Multiset.filter_le _ _)
  have hSc_join_le : Sc.join ≤ c_rem :=
    le_trans (hC_join ▸ multiset_join_le_join hSc_le) (Multiset.filter_le _ _)
  have hSw : (S.map wB).sum = S.join.sum + 2 * S.join.card := multiset_join_map_w S
  have hSd : (S.map dB).sum + 3 * S.join.card = S.join.sum :=
    multiset_join_map_d3 S (fun u hu => by
      rcases Multiset.mem_map.mp (Multiset.mem_of_le hS_le hu) with ⟨x, hx, rfl⟩
      have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; simp; omega)
  have hScw : (Sc.map wC).sum = Sc.join.sum + 3 * Sc.join.card := multiset_join_map_w3 Sc
  have hSce : (Sc.map eC).sum + 2 * Sc.join.card = Sc.join.sum :=
    multiset_join_map_d Sc (fun u hu => by
      rcases Multiset.mem_map.mp (Multiset.mem_of_le hSc_le hu) with ⟨y, hy, rfl⟩
      have := hck_ge3 y hy; simp; omega)
  let X := (2 * p - 3) + (Sc.map eC).sum - (S.map wB).sum
  let Y := (3 * p - 2) + (S.map dB).sum - (Sc.map wC).sum
  have hXY_eq : X + Y + 5 * (S.join.card + Sc.join.card) = 5 * (p - 1) := by
    dsimp only [X, Y]; clear * - hLX hLY hSw hSd hScw hSce hp6; omega
  have hSc_no2 : Sc.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hck_ge3 2 (Multiset.mem_of_le (by rw [← hC_join]; exact multiset_join_le_join hSc_le) h); omega)
  have hdo_wb : ∀ (k3 kb kc : ℕ) (useT : Bool),
      k3 + 1 ≤ b.count 3 → kb ≤ b.count 2 → 1 ≤ kc → kc ≤ c.count 2 - 1 →
      5 * k3 + 4 * kb = X + (if useT then t - 2 else 0) →
      5 * kc + kb + (if useT then t + 3 else 0) = Y →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro k3 kb kc useT hk3 hkb hkc1 hkc2 hXeq hYeq
    let b₁ := S.join + Multiset.replicate k3 3 + Multiset.replicate kb 2
    let c₁ := (if useT then t ::ₘ Sc.join else Sc.join) + Multiset.replicate kc 2
    have hb_sub : 3 ::ₘ b₁ ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 1) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr hk3)
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkb)
      rw [hsp_b2] at h2
      have heq : 3 ::ₘ b₁ = (S.join + Multiset.replicate (k3 + 1) 3) + Multiset.replicate kb 2 := by
        dsimp only [b₁]; rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : v ::ₘ c₁ ≤ c := by
      have h1 : v ::ₘ (if useT then t ::ₘ Sc.join else Sc.join) ≤ c_n2 := by
        rw [← hcrem0_eq]; apply Multiset.cons_le_cons
        cases useT
        · simp; exact le_trans hSc_join_le (Multiset.erase_le _ _)
        · simp; rw [← hcrem_eq]; exact Multiset.cons_le_cons t hSc_join_le
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by omega))
      rw [hsp_c] at h2; dsimp only [c₁]; simpa [Multiset.cons_add] using h2
    have h2_c1 : 2 ∈ c₁ := Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have h2_c2 : 2 ∈ c - (v ::ₘ c₁) := by
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega)]
      dsimp only [c₁]; rw [Multiset.count_add, Multiset.count_replicate_self]
      cases useT
      · simp [hSc_no2]; omega
      · simp only [↓reduceIte]; rw [Multiset.count_cons_of_ne (by clear * - ht_val; omega : (2 : ℕ) ≠ t), hSc_no2]; omega
    exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) hv_odd hv3 hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by dsimp only [b₁, c₁]; cases useT <;> simp only [Bool.false_eq_true, ↓reduceIte, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate] at hXeq hYeq ⊢
          · clear * - hXY_eq hXeq hYeq hp6; omega
          · clear * - hXY_eq hXeq hYeq hp6 ht_val; omega)
      (by dsimp only [b₁, c₁]; cases useT <;> simp only [Bool.false_eq_true, ↓reduceIte, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at hXeq hYeq ⊢
          · dsimp only [X, Y] at hLX hLY hXeq hYeq; clear * - hLX hLY hSw hSd hScw hSce hXeq hYeq hp6; omega
          · dsimp only [X, Y] at hLX hLY hXeq hYeq; clear * - hLX hLY hSw hSd hScw hSce hXeq hYeq hp6 ht_val; omega)
      (Or.inl rfl) (Or.inr (Or.inr h2_c2))
  have hdo_ww : ∀ k3 kb kc : ℕ, k3 + 2 ≤ b.count 3 → kb ≤ b.count 2 → 1 ≤ kc → kc + 2 ≤ c.count 2 →
      5 * k3 + 4 * kb + 2 = X → 5 * kc + kb + 3 = Y →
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
      have h1 : Sc.join ≤ c_n2 := le_trans hSc_join_le (le_trans (Multiset.erase_le _ _) (Multiset.erase_le _ _))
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
          dsimp only [X, Y] at hLX hLY hXeq hYeq
          clear * - hLX hLY hSw hSd hScw hSce hXeq hYeq hp6; omega)
      (Or.inl rfl) (Or.inl rfl)
  have hmod : X % 5 = 0 ∨ X % 5 = 4 ∨ X % 5 = 2 ∨ X % 5 = 1 ∨ X % 5 = 3 := by omega
  rcases hmod with h0 | h4 | h2 | h1 | h3
  · exact hdo_wb (X / 5) 0 (Y / 5) false (by clear * - hLX hUX h0 hb3_ge6; omega) (Nat.zero_le _)
      (by clear * - hLY h0 hXY_eq; omega) (by clear * - hUY h0 hXY_eq hc2_ge5; omega)
      (by simp; omega) (by simp; clear * - h0 hXY_eq; omega)
  · exact hdo_wb ((X - 4) / 5) 1 ((Y - 1) / 5) false (by clear * - hLX hUX h4 hb3_ge6; omega) hb2_pos
      (by clear * - hLY h4 hXY_eq; omega) (by clear * - hUY h4 hXY_eq hc2_ge5; omega)
      (by simp; clear * - hLX h4; omega) (by simp; clear * - hLY h4 hXY_eq; omega)
  · exact hdo_ww ((X - 2) / 5) 0 ((Y - 3) / 5) (by clear * - hLX hUX h2 hb3_ge6; omega) (Nat.zero_le _)
      (by clear * - hLY h2 hXY_eq; omega) (by clear * - hUY h2 hXY_eq hc2_ge5; omega)
      (by clear * - hLX h2; omega) (by clear * - hLY h2 hXY_eq; omega)
  · exact hdo_ww ((X - 6) / 5) 1 ((Y - 4) / 5) (by clear * - hLX hUX h1 hb3_ge6; omega) hb2_pos
      (by clear * - hLY h1 hXY_eq; omega) (by clear * - hUY h1 hXY_eq hc2_ge5; omega)
      (by clear * - hLX h1; omega) (by clear * - hLY h1 hXY_eq; omega)
  · rcases ht_val with rfl | rfl
    · exact hdo_wb ((X - 3) / 5) 1 ((Y - 7) / 5) true (by clear * - hLX hUX h3 hb3_ge6; omega) hb2_pos
        (by clear * - hLY h3 hXY_eq; omega) (by clear * - hUY h3 hXY_eq hc2_ge5; omega)
        (by simp; clear * - hLX h3; omega) (by simp; clear * - hLY h3 hXY_eq; omega)
    · exact hdo_wb ((X + 2) / 5) 0 ((Y - 7) / 5) true (by clear * - hLX hUX h3 hb3_ge6; omega) (Nat.zero_le _)
        (by clear * - hLY h3 hXY_eq; omega) (by clear * - hUY h3 hXY_eq hc2_ge5; omega)
        (by simp; clear * - hLX h3; omega) (by simp; clear * - hLY h3 hXY_eq; omega)

/-- Mod-5 engine for `b2 = 1, b3 ≥ 6, c2 ≥ 9` (with `WW1` for `X % 5 = 3`). -/
private lemma realizable_mod5_b2eq1_ww1 {d p q s : ℕ} {b c : Multiset ℕ}
    (hp6 : 6 ≤ p) (hq7 : 7 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hb3_ge6 : 6 ≤ b.count 3) (hc2_ge9 : 9 ≤ c.count 2)
    (hsupB : 4 * b.count 2 + 9 +
      (b.filter (fun x => 5 * b.count 3 - 20 ≤ x)).sum +
      2 * (b.filter (fun x => 5 * b.count 3 - 20 ≤ x)).card ≤ 2 * q)
    (hsupC : 3 * p + (d - 2 * b.card - b.count 3) + 21 +
      5 * (c.filter (fun y => 5 * c.count 2 - 31 ≤ y)).card ≤ 5 * c.card) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases exists_max_odd hc2 hcgcd with ⟨v, hv_odd, hv3, hvc, _⟩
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
  let MB := 5 * b.count 3 - 19
  let MC := 5 * c.count 2 - 29
  let b_keep := b_ge4.filter (fun x => x + 2 ≤ MB)
  let b_drop := b_ge4.filter (fun x => ¬ x + 2 ≤ MB)
  let c_keep := c_rem.filter (fun y => y + 3 ≤ MC)
  let c_drop := c_rem.filter (fun y => ¬ y + 3 ≤ MC)
  have hbk_sp : b_keep + b_drop = b_ge4 := Multiset.filter_add_not _ b_ge4
  have hck_sp : c_keep + c_drop = c_rem := Multiset.filter_add_not _ c_rem
  have hbdrop_sub : b_drop ≤ b.filter (fun x => 5 * b.count 3 - 20 ≤ x) := by
    have hsub : b_ge4 ≤ b := le_trans (Multiset.filter_le _ _) (Multiset.filter_le _ _)
    rw [Multiset.le_iff_count]; intro x; dsimp only [b_drop]; simp only [Multiset.count_filter]
    by_cases h2 : 5 * b.count 3 - 20 ≤ x
    · simp only [if_pos h2]
      split_ifs
      · exact Nat.zero_le _
      · exact Multiset.le_iff_count.mp hsub x
    · have h1 : x + 2 ≤ MB := by dsimp only [MB]; clear * - h2 hb3_ge6; omega
      simp [h1, h2]
  have hcdrop_sub : c_drop ≤ c.filter (fun y => 5 * c.count 2 - 31 ≤ y) := by
    have hsub : c_rem ≤ c := le_trans (Multiset.erase_le _ _) (Multiset.filter_le _ _)
    rw [Multiset.le_iff_count]; intro y; dsimp only [c_drop]; simp only [Multiset.count_filter]
    by_cases h2 : 5 * c.count 2 - 31 ≤ y
    · simp only [if_pos h2]
      split_ifs
      · exact Nat.zero_le _
      · exact Multiset.le_iff_count.mp hsub y
    · have h1 : y + 3 ≤ MC := by dsimp only [MC]; clear * - h2 hc2_ge9; omega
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
    rw [← hB_join]; exact multiset_join_map_d3 mB (fun u hu => by
      rcases Multiset.mem_map.mp hu with ⟨x, hx, rfl⟩; have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; simp; omega)
  have hC_w : (mC.map wC).sum = c_keep.sum + 3 * c_keep.card := by rw [multiset_join_map_w3, hC_join]
  have hC_e : (mC.map eC).sum + 2 * c_keep.card = c_keep.sum := by
    rw [← hC_join]; exact multiset_join_map_d mC (fun u hu => by
      rcases Multiset.mem_map.mp hu with ⟨y, hy, rfl⟩; have := hck_ge3 y hy; simp; omega)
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
  have hsupB' : (2 * p - 3) + (mC.map eC).sum ≤ (5 * b.count 3 - 12) + (mB.map wB).sum := by
    have htot : 5 * b.count 3 + (mB.map wB).sum + b_drop.sum + 2 * b_drop.card + 4 * b.count 2 = d + 2 * b.card := by
      clear * - hB_w hbk_c hbk_s hb4_c hb4_s hbn2_c hbn2_s; omega
    clear * - htot hbdrop_s hbdrop_c hCe_ub hsupB hcard h2c_le hp6 hb3_ge6; omega
  have hsupC' : (3 * p - 2) + (mB.map dB).sum ≤ (5 * c.count 2 - 18) + (mC.map wC).sum := by
    have h2 : 5 * c.card ≤ 5 * c.count 2 + (mC.map wC).sum + 5 + 5 * c_drop.card := by
      clear * - hC_w hcrem_c hcrem_s h2_ck hcn2_c hcn2_s; omega
    clear * - h2 hcdrop_c hBd_ub hsupC hc2_ge9 hp6; omega
  rcases pingpong_2d mB mC wB dB wC eC (2 * p - 3) (3 * p - 2) 8 (5 * b.count 3 - 12) 12 (5 * c.count 2 - 18)
      (by clear * - hb3_ge6; omega) (by clear * - hc2_ge9; omega)
      (by clear * - hp6; omega) (by clear * - hp6; omega)
      (fun u hu => by
        rcases Multiset.mem_map.mp hu with ⟨x, hx, rfl⟩
        have h := (Multiset.mem_filter.mp hx).2; dsimp only [wB, MB] at h ⊢; simp; clear * - h hb3_ge6; omega)
      (fun u hu => by
        rcases Multiset.mem_map.mp hu with ⟨y, hy, rfl⟩
        have h := (Multiset.mem_filter.mp hy).2; dsimp only [wC, MC] at h ⊢; simp; clear * - h hc2_ge9; omega)
      hsupB' hsupC' with ⟨S, Sc, hS_le, hSc_le, hLX, hUX, hLY, hUY⟩
  have hS_join_le : S.join ≤ b_ge4 :=
    le_trans (hB_join ▸ multiset_join_le_join hS_le) (Multiset.filter_le _ _)
  have hSc_join_le : Sc.join ≤ c_rem :=
    le_trans (hC_join ▸ multiset_join_le_join hSc_le) (Multiset.filter_le _ _)
  have hSw : (S.map wB).sum = S.join.sum + 2 * S.join.card := multiset_join_map_w S
  have hSd : (S.map dB).sum + 3 * S.join.card = S.join.sum :=
    multiset_join_map_d3 S (fun u hu => by
      rcases Multiset.mem_map.mp (Multiset.mem_of_le hS_le hu) with ⟨x, hx, rfl⟩
      have := hb4_ge4 x (Multiset.mem_filter.mp hx).1; simp; omega)
  have hScw : (Sc.map wC).sum = Sc.join.sum + 3 * Sc.join.card := multiset_join_map_w3 Sc
  have hSce : (Sc.map eC).sum + 2 * Sc.join.card = Sc.join.sum :=
    multiset_join_map_d Sc (fun u hu => by
      rcases Multiset.mem_map.mp (Multiset.mem_of_le hSc_le hu) with ⟨y, hy, rfl⟩
      have := hck_ge3 y hy; simp; omega)
  let X := (2 * p - 3) + (Sc.map eC).sum - (S.map wB).sum
  let Y := (3 * p - 2) + (S.map dB).sum - (Sc.map wC).sum
  have hXY_eq : X + Y + 5 * (S.join.card + Sc.join.card) = 5 * (p - 1) := by
    dsimp only [X, Y]; clear * - hLX hLY hSw hSd hScw hSce hp6; omega
  have hSc_no2 : Sc.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hck_ge3 2 (Multiset.mem_of_le (by rw [← hC_join]; exact multiset_join_le_join hSc_le) h); omega)
  have hmod : X % 5 = 0 ∨ X % 5 = 4 ∨ X % 5 = 2 ∨ X % 5 = 1 ∨ X % 5 = 3 := by omega
  rcases hmod with h0 | h4 | h2 | h1 | h3
  · let k3 := X / 5; let kc := Y / 5
    have hb_sub : 3 ::ₘ (S.join + Multiset.replicate k3 3) ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 1) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr (by dsimp only [k3]; clear * - hUX hLX h0 hb3_ge6; omega))
      have h2 : S.join + Multiset.replicate (k3 + 1) 3 ≤ b := le_trans h1 (hsp_b2 ▸ Multiset.le_add_right _ _)
      have heq : 3 ::ₘ (S.join + Multiset.replicate k3 3) = S.join + Multiset.replicate (k3 + 1) 3 := by
        rw [Multiset.replicate_succ 3 k3]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : v ::ₘ (Sc.join + Multiset.replicate kc 2) ≤ c := by
      have h1 : v ::ₘ Sc.join ≤ c_n2 := by rw [← hcrem_eq]; exact Multiset.cons_le_cons v hSc_join_le
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by dsimp only [kc]; clear * - hUY h0 hXY_eq hc2_ge9; omega))
      rw [hsp_c] at h2; simpa [Multiset.cons_add] using h2
    have h2_c1 : 2 ∈ Sc.join + Multiset.replicate kc 2 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp only [kc]; clear * - hLY h0 hXY_eq; omega, rfl⟩))
    have h2_c2 : 2 ∈ c - (v ::ₘ (Sc.join + Multiset.replicate kc 2)) := by
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega),
        Multiset.count_add, hSc_no2, Multiset.count_replicate_self]
      dsimp only [kc]; clear * - hUY h0 hXY_eq hc2_ge9; omega
    exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) hv_odd hv3 hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; dsimp only [k3, kc]; clear * - hXY_eq h0 hp6; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; dsimp only [k3, kc, X, Y] at hLX hLY h0 hXY_eq ⊢
          clear * - hLX hLY hSw hSd hScw hSce h0 hXY_eq hp6; omega)
      (Or.inl rfl) (Or.inr (Or.inr h2_c2))
  · let k3 := (X - 4) / 5; let kc := (Y - 1) / 5
    have hb_sub : 3 ::ₘ (S.join + Multiset.replicate k3 3 + Multiset.replicate 1 2) ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 1) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr (by dsimp only [k3]; clear * - hUX hLX h4 hb3_ge6; omega))
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hb2_pos)
      rw [hsp_b2] at h2
      have heq : 3 ::ₘ (S.join + Multiset.replicate k3 3 + Multiset.replicate 1 2) =
          (S.join + Multiset.replicate (k3 + 1) 3) + Multiset.replicate 1 2 := by
        rw [Multiset.replicate_succ 3 k3]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : v ::ₘ (Sc.join + Multiset.replicate kc 2) ≤ c := by
      have h1 : v ::ₘ Sc.join ≤ c_n2 := by rw [← hcrem_eq]; exact Multiset.cons_le_cons v hSc_join_le
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by dsimp only [kc]; clear * - hUY h4 hXY_eq hc2_ge9; omega))
      rw [hsp_c] at h2; simpa [Multiset.cons_add] using h2
    have h2_c1 : 2 ∈ Sc.join + Multiset.replicate kc 2 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp only [kc]; clear * - hLY h4 hXY_eq; omega, rfl⟩))
    have h2_c2 : 2 ∈ c - (v ::ₘ (Sc.join + Multiset.replicate kc 2)) := by
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by omega),
        Multiset.count_add, hSc_no2, Multiset.count_replicate_self]
      dsimp only [kc]; clear * - hUY h4 hXY_eq hc2_ge9; omega
    exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) hv_odd hv3 hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; dsimp only [k3, kc]; clear * - hLX hLY hXY_eq h4 hp6; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; dsimp only [k3, kc, X, Y] at hLX hLY h4 hXY_eq ⊢
          clear * - hLX hLY hSw hSd hScw hSce h4 hXY_eq hp6; omega)
      (Or.inl rfl) (Or.inr (Or.inr h2_c2))
  · let k3 := (X - 2) / 5; let kc := (Y - 3) / 5
    have hb_sub : 3 ::ₘ 3 ::ₘ (S.join + Multiset.replicate k3 3) ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 2) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr (by dsimp only [k3]; clear * - hUX hLX h2 hb3_ge6; omega))
      have h2 : S.join + Multiset.replicate (k3 + 2) 3 ≤ b := le_trans h1 (hsp_b2 ▸ Multiset.le_add_right _ _)
      have heq : 3 ::ₘ 3 ::ₘ (S.join + Multiset.replicate k3 3) = S.join + Multiset.replicate (k3 + 2) 3 := by
        rw [Multiset.replicate_succ 3 (k3 + 1), Multiset.replicate_succ 3 k3]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : 2 ::ₘ 2 ::ₘ (Sc.join + Multiset.replicate kc 2) ≤ c := by
      have h1 : Sc.join ≤ c_n2 := le_trans hSc_join_le (Multiset.erase_le _ _)
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc + 2 ≤ c.count 2 by dsimp only [kc]; clear * - hUY h2 hXY_eq hc2_ge9; omega))
      rw [hsp_c] at h2
      have heq : 2 ::ₘ 2 ::ₘ (Sc.join + Multiset.replicate kc 2) = Sc.join + Multiset.replicate (kc + 2) 2 := by
        rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have h2_c1 : 2 ∈ Sc.join + Multiset.replicate kc 2 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp only [kc]; clear * - hLY h2 hXY_eq; omega, rfl⟩))
    exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) (by decide) (by decide) hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; dsimp only [k3, kc]; clear * - hLX hLY hXY_eq h2 hp6; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; dsimp only [k3, kc, X, Y] at hLX hLY h2 hXY_eq ⊢
          clear * - hLX hLY hSw hSd hScw hSce h2 hXY_eq hp6; omega)
      (Or.inl rfl) (Or.inl rfl)
  · let k3 := (X - 6) / 5; let kc := (Y - 4) / 5
    have hb_sub : 3 ::ₘ 3 ::ₘ (S.join + Multiset.replicate k3 3 + Multiset.replicate 1 2) ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 2) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr (by dsimp only [k3]; clear * - hUX hLX h1 hb3_ge6; omega))
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hb2_pos)
      rw [hsp_b2] at h2
      have heq : 3 ::ₘ 3 ::ₘ (S.join + Multiset.replicate k3 3 + Multiset.replicate 1 2) =
          (S.join + Multiset.replicate (k3 + 2) 3) + Multiset.replicate 1 2 := by
        rw [Multiset.replicate_succ 3 (k3 + 1), Multiset.replicate_succ 3 k3]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : 2 ::ₘ 2 ::ₘ (Sc.join + Multiset.replicate kc 2) ≤ c := by
      have h1 : Sc.join ≤ c_n2 := le_trans hSc_join_le (Multiset.erase_le _ _)
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc + 2 ≤ c.count 2 by dsimp only [kc]; clear * - hUY h1 hXY_eq hc2_ge9; omega))
      rw [hsp_c] at h2
      have heq : 2 ::ₘ 2 ::ₘ (Sc.join + Multiset.replicate kc 2) = Sc.join + Multiset.replicate (kc + 2) 2 := by
        rw [Multiset.replicate_succ, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have h2_c1 : 2 ∈ Sc.join + Multiset.replicate kc 2 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp only [kc]; clear * - hLY h1 hXY_eq; omega, rfl⟩))
    exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) (by decide) (by decide) hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; dsimp only [k3, kc]; clear * - hLX hLY hXY_eq h1 hp6; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; dsimp only [k3, kc, X, Y] at hLX hLY h1 hXY_eq ⊢
          clear * - hLX hLY hSw hSd hScw hSce h1 hXY_eq hp6; omega)
      (Or.inl rfl) (Or.inl rfl)
  · let k3 := (X - 8) / 5; let kc := (Y - 7) / 5
    have hb_sub : Multiset.replicate 4 3 + (S.join + Multiset.replicate k3 3 + Multiset.replicate 1 2) ≤ b := by
      have h1 : S.join + Multiset.replicate (k3 + 4) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]; exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr (by dsimp only [k3]; clear * - hUX hLX h3 hb3_ge6; omega))
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hb2_pos)
      rw [hsp_b2] at h2
      have heq : Multiset.replicate 4 3 + (S.join + Multiset.replicate k3 3 + Multiset.replicate 1 2) =
          (S.join + Multiset.replicate (k3 + 4) 3) + Multiset.replicate 1 2 := by
        rw [show k3 + 4 = 4 + k3 by omega, Multiset.replicate_add]; abel
      rwa [heq]
    have hc_sub : Multiset.replicate 5 2 + (Sc.join + Multiset.replicate kc 2) ≤ c := by
      have h1 : Sc.join ≤ c_n2 := le_trans hSc_join_le (Multiset.erase_le _ _)
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc + 5 ≤ c.count 2 by dsimp only [kc]; clear * - hUY h3 hXY_eq hc2_ge9; omega))
      rw [hsp_c] at h2
      have heq : Multiset.replicate 5 2 + (Sc.join + Multiset.replicate kc 2) = Sc.join + Multiset.replicate (kc + 5) 2 := by
        rw [show kc + 5 = 5 + kc by omega, Multiset.replicate_add]; abel
      rwa [heq]
    have h2_c1 : 2 ∈ Sc.join + Multiset.replicate kc 2 :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by dsimp only [kc]; clear * - hLY h3 hXY_eq; omega, rfl⟩))
    exact realizable_WW1_gen (by omega) hq7 hd hcard hbsum hcsum hb2 hc2 hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; dsimp only [k3, kc]; clear * - hLX hLY hXY_eq h3 hp6; omega)
      (by simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; dsimp only [k3, kc, X, Y] at hLX hLY h3 hXY_eq ⊢
          clear * - hLX hLY hSw hSd hScw hSce h3 hXY_eq hp6; omega)

/-- Mod-6 Frobenius engine (`WB(3, 3)` only, `b3 ≥ 5, c3 ≥ 5, p ≥ 8`, `(mb, mc)` pre-allocation). -/
private lemma realizable_frob6_pp {d p q s mb mc : ℕ} {b c : Multiset ℕ}
    (hp8 : 8 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb3_ge5 : 5 ≤ b.count 3) (hc3_ge5 : 5 ≤ c.count 3)
    (hmode : (mb + 2 ≤ b.count 2 ∧ mc + 3 ≤ c.count 2 ∧ 10 + 5 * mb + mc ≤ 3 * p - 4 ∧ 15 + mb + 5 * mc ≤ 3 * p - 2 ∧
              (∀ x ∈ b, 4 ≤ x → x + 3 ≤ 6 * b.count 3 - 15) ∧
              (∀ y ∈ c, 4 ≤ y → y + 3 ≤ 6 * c.count 3 - 20)) ∨
             (mb = 0 ∧ 1 ≤ b.count 2 ∧ mc + 4 ≤ c.count 2 ∧ 5 + mc ≤ 3 * p - 4 ∧ 20 + 5 * mc ≤ 3 * p - 2 ∧
              (∀ x ∈ b, 4 ≤ x → x + 3 ≤ 6 * b.count 3 - 10) ∧
              (∀ y ∈ c, 4 ≤ y → y + 3 ≤ 6 * c.count 3 - 25)))
    (hsupB : 5 * (b.count 2 - mb) + (c.count 2 - mc) + 2 ≤ 3 * q)
    (hsupC : 5 * (c.count 2 - mc) + (b.count 2 - mb) + 4 ≤ 3 * q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b_n2 := b.filter (· ≠ 2)
  let b_ge4 := b_n2.filter (· ≠ 3)
  let c_n2 := c.filter (· ≠ 2)
  let c_ge4 := c_n2.filter (· ≠ 3)
  have hsp_b2 : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_b3 : b_ge4 + Multiset.replicate (b_n2.count 3) 3 = b_n2 := multiset_filter_add_replicate 3
  have hb_c3 : b_n2.count 3 = b.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
  have hsp_c2 : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hsp_c3 : c_ge4 + Multiset.replicate (c_n2.count 3) 3 = c_n2 := multiset_filter_add_replicate 3
  have hc_c3 : c_n2.count 3 = c.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
  have hb4_ge4 : ∀ x ∈ b_ge4, 4 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp hx with ⟨h1, hne3⟩
    rcases Multiset.mem_filter.mp h1 with ⟨hxb, hne2⟩; have := hb2 x hxb; omega
  have hc4_ge4 : ∀ y ∈ c_ge4, 4 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp hy with ⟨h1, hne3⟩
    rcases Multiset.mem_filter.mp h1 with ⟨hyc, hne2⟩; have := hc2 y hyc; omega
  let mB : Multiset (Multiset ℕ) := b_ge4.map (fun x => {x})
  let mC : Multiset (Multiset ℕ) := c_ge4.map (fun y => {y})
  let w3 : Multiset ℕ → ℕ := fun t => t.sum + 3 * t.card
  let d3 : Multiset ℕ → ℕ := fun t => t.sum - 3 * t.card
  have hB_join : mB.join = b_ge4 := multiset_join_map_singleton b_ge4
  have hC_join : mC.join = c_ge4 := multiset_join_map_singleton c_ge4
  have hB_w : (mB.map w3).sum = b_ge4.sum + 3 * b_ge4.card := by rw [multiset_join_map_w3, hB_join]
  have hC_w : (mC.map w3).sum = c_ge4.sum + 3 * c_ge4.card := by rw [multiset_join_map_w3, hC_join]
  have hB_d : (mB.map d3).sum + 3 * b_ge4.card = b_ge4.sum := by
    rw [← hB_join]; exact multiset_join_map_d3 mB (fun t ht => by
      rcases Multiset.mem_map.mp ht with ⟨x, hx, rfl⟩; have := hb4_ge4 x hx; simp; omega)
  have hC_d : (mC.map d3).sum + 3 * c_ge4.card = c_ge4.sum := by
    rw [← hC_join]; exact multiset_join_map_d3 mC (fun t ht => by
      rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩; have := hc4_ge4 y hy; simp; omega)
  have hbn2_c : b_n2.card + b.count 2 = b.card := by
    have := congrArg Multiset.card hsp_b2; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hbn2_s : b_n2.sum + 2 * b.count 2 = d := by
    have := congrArg Multiset.sum hsp_b2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; omega
  have hb4_c : b_ge4.card + b.count 3 = b_n2.card := by
    have := congrArg Multiset.card hsp_b3; simp only [Multiset.card_add, Multiset.card_replicate, hb_c3] at this; exact this
  have hb4_s : b_ge4.sum + 3 * b.count 3 = b_n2.sum := by
    have := congrArg Multiset.sum hsp_b3; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hb_c3] at this; omega
  have hcn2_c : c_n2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hsp_c2; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hcn2_s : c_n2.sum + 2 * c.count 2 = d := by
    have := congrArg Multiset.sum hsp_c2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at this; omega
  have hc4_c : c_ge4.card + c.count 3 = c_n2.card := by
    have := congrArg Multiset.card hsp_c3; simp only [Multiset.card_add, Multiset.card_replicate, hc_c3] at this; exact this
  have hc4_s : c_ge4.sum + 3 * c.count 3 = c_n2.sum := by
    have := congrArg Multiset.sum hsp_c3; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hc_c3] at this; omega
  let X₀ := 3 * p - 4 - 5 * mb - mc
  let Y₀ := 3 * p - 2 - mb - 5 * mc
  have hmb_le : mb ≤ b.count 2 := by rcases hmode with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> omega
  have hmc_le : mc ≤ c.count 2 := by rcases hmode with ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩ <;> omega
  have hX₀_ok : 5 * mb + mc ≤ 3 * p - 4 := by rcases hmode with ⟨_, _, h1, _⟩ | ⟨rfl, _, _, h1, _⟩ <;> omega
  have hY₀_ok : mb + 5 * mc ≤ 3 * p - 2 := by rcases hmode with ⟨_, _, _, h1, _⟩ | ⟨rfl, _, _, _, h1, _⟩ <;> omega
  have hsupB' : X₀ + (mC.map d3).sum ≤ 6 * (b.count 3 - 1) + (mB.map w3).sum := by
    dsimp only [X₀]
    clear * - hB_w hC_d hbn2_c hbn2_s hb4_c hb4_s hcn2_c hcn2_s hc4_c hc4_s hcard hsupB hmb_le hmc_le hX₀_ok hp8 hb3_ge5; omega
  have hsupC' : Y₀ + (mB.map d3).sum ≤ 6 * (c.count 3 - 1) + (mC.map w3).sum := by
    dsimp only [Y₀]
    clear * - hC_w hB_d hbn2_c hbn2_s hb4_c hb4_s hcn2_c hcn2_s hc4_c hc4_s hcard hsupC hmb_le hmc_le hY₀_ok hp8 hc3_ge5; omega
  have hfinish : ∀ LX LY : ℕ, LX ≤ 6 * (b.count 3 - 1) → LY ≤ 6 * (c.count 3 - 1) →
      LX ≤ X₀ → LY ≤ Y₀ →
      (∀ t ∈ mB, w3 t ≤ 6 * (b.count 3 - 1) - LX + 1) →
      (∀ t ∈ mC, w3 t ≤ 6 * (c.count 3 - 1) - LY + 1) →
      (∀ X Y : ℕ, LX ≤ X → X ≤ 6 * (b.count 3 - 1) → LY ≤ Y → Y ≤ 6 * (c.count 3 - 1) →
        (X + Y) % 6 = 0 →
        ∃ kb0 kc0 : ℕ, mb + kb0 ≤ b.count 2 ∧ mc + kc0 ≤ c.count 2 ∧
          5 * kb0 + kc0 ≤ X ∧ kb0 + 5 * kc0 ≤ Y ∧
          (X - (5 * kb0 + kc0)) % 6 = 0 ∧ 1 ≤ mc + kc0 + (Y - (kb0 + 5 * kc0)) / 6) →
      ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
        fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z := by
    intro LX LY hLUx hLUy hX0 hY0 hsB hsC hpick
    rcases pingpong_2d mB mC w3 d3 w3 d3 X₀ Y₀ LX (6 * (b.count 3 - 1)) LY (6 * (c.count 3 - 1))
        hLUx hLUy hX0 hY0 hsB hsC hsupB' hsupC' with ⟨S, Sc, hS_le, hSc_le, hLX, hUX, hLY, hUY⟩
    have hS_join_le : S.join ≤ b_ge4 := by rw [← hB_join]; exact multiset_join_le_join hS_le
    have hSc_join_le : Sc.join ≤ c_ge4 := by rw [← hC_join]; exact multiset_join_le_join hSc_le
    have hSw : (S.map w3).sum = S.join.sum + 3 * S.join.card := multiset_join_map_w3 S
    have hSd : (S.map d3).sum + 3 * S.join.card = S.join.sum :=
      multiset_join_map_d3 S (fun t ht => by
        rcases Multiset.mem_map.mp (Multiset.mem_of_le hS_le ht) with ⟨x, hx, rfl⟩; have := hb4_ge4 x hx; simp; omega)
    have hScw : (Sc.map w3).sum = Sc.join.sum + 3 * Sc.join.card := multiset_join_map_w3 Sc
    have hScd : (Sc.map d3).sum + 3 * Sc.join.card = Sc.join.sum :=
      multiset_join_map_d3 Sc (fun t ht => by
        rcases Multiset.mem_map.mp (Multiset.mem_of_le hSc_le ht) with ⟨y, hy, rfl⟩; have := hc4_ge4 y hy; simp; omega)
    let X := X₀ + (Sc.map d3).sum - (S.map w3).sum
    let Y := Y₀ + (S.map d3).sum - (Sc.map w3).sum
    have hXY_eq : X + Y + 6 * (S.join.card + Sc.join.card + mb + mc) = 6 * (p - 1) := by
      dsimp only [X, Y, X₀, Y₀] at hX0 hY0 ⊢; clear * - hLX hLY hX0 hY0 hX₀_ok hY₀_ok hSw hSd hScw hScd hp8; omega
    rcases hpick X Y (by dsimp only [X]; clear * - hLX; omega) (by dsimp only [X]; clear * - hUX hLX; omega)
        (by dsimp only [Y]; clear * - hLY; omega) (by dsimp only [Y]; clear * - hUY hLY; omega)
        (by clear * - hXY_eq; omega) with ⟨kb0, kc0, hkb, hkc, hleX, hleY, hdivX, hneC⟩
    let k3b := (X - (5 * kb0 + kc0)) / 6
    let k3c := (Y - (kb0 + 5 * kc0)) / 6
    let b₁ := S.join + Multiset.replicate k3b 3 + Multiset.replicate (mb + kb0) 2
    let c₁ := Sc.join + Multiset.replicate k3c 3 + Multiset.replicate (mc + kc0) 2
    have hb_sub : 3 ::ₘ b₁ ≤ b := by
      have h1 : S.join + Multiset.replicate (k3b + 1) 3 ≤ b_n2 := by
        rw [← hsp_b3, hb_c3]
        exact add_le_add hS_join_le ((Multiset.replicate_le_replicate 3).mpr (by dsimp only [k3b]; clear * - hUX hLX hleX hb3_ge5; omega))
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkb)
      rw [hsp_b2] at h2
      have heq : 3 ::ₘ b₁ = (S.join + Multiset.replicate (k3b + 1) 3) + Multiset.replicate (mb + kb0) 2 := by
        dsimp only [b₁]; rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc_sub : 3 ::ₘ c₁ ≤ c := by
      have h1 : Sc.join + Multiset.replicate (k3c + 1) 3 ≤ c_n2 := by
        rw [← hsp_c3, hc_c3]
        exact add_le_add hSc_join_le ((Multiset.replicate_le_replicate 3).mpr (by dsimp only [k3c]; clear * - hUY hLY hleY hc3_ge5; omega))
      have h2 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkc)
      rw [hsp_c2] at h2
      have heq : 3 ::ₘ c₁ = (Sc.join + Multiset.replicate (k3c + 1) 3) + Multiset.replicate (mc + kc0) 2 := by
        dsimp only [c₁]; rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have hc1_ne : c₁ ≠ 0 := by
      apply Multiset.card_pos.mp; dsimp only [c₁, k3c]
      simp only [Multiset.card_add, Multiset.card_replicate]; clear * - hneC; omega
    exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) (by decide) (by decide) hb_sub hc_sub hc1_ne
      (by dsimp only [b₁, c₁, k3b, k3c]; simp only [Multiset.card_add, Multiset.card_replicate]
          clear * - hXY_eq hleX hleY hdivX hp8; omega)
      (by dsimp only [b₁, c₁, k3b, k3c]; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
          dsimp only [X, Y, X₀, Y₀] at hLX hLY hleX hleY hdivX hXY_eq hX0 hY0
          clear * - hLX hLY hX0 hY0 hSw hSd hScw hScd hleX hleY hdivX hXY_eq hp8; omega)
      (Or.inl rfl) (Or.inl rfl)
  rcases hmode with ⟨hmb2, hmc3, hX0, hY0, hsB, hsC⟩ | ⟨rfl, hb1, hmc4, hX0, hY0, hsB, hsC⟩
  · refine hfinish 10 15 (by omega) (by omega) (by dsimp only [X₀]; omega) (by dsimp only [Y₀]; omega)
      (fun t ht => by rcases Multiset.mem_map.mp ht with ⟨x, hx, rfl⟩
                      have h1 := hb4_ge4 x hx; have h2 := hsB x (Multiset.mem_filter.mp (Multiset.mem_filter.mp hx).1).1 h1
                      dsimp only [w3]; simp; omega)
      (fun t ht => by rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩
                      have h1 := hc4_ge4 y hy; have h2 := hsC y (Multiset.mem_filter.mp (Multiset.mem_filter.mp hy).1).1 h1
                      dsimp only [w3]; simp; omega) ?_
    intro X Y hXlo _ hYlo _ h6
    have hm : X % 6 = 0 ∨ X % 6 = 1 ∨ X % 6 = 2 ∨ X % 6 = 3 ∨ X % 6 = 4 ∨ X % 6 = 5 := by omega
    rcases hm with h0 | h1 | h2 | h3 | h4 | h5
    · exact ⟨0, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 3, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨2, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨1, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine hfinish 5 20 (by omega) (by omega) (by dsimp only [X₀]; omega) (by dsimp only [Y₀]; omega)
      (fun t ht => by rcases Multiset.mem_map.mp ht with ⟨x, hx, rfl⟩
                      have h1 := hb4_ge4 x hx; have h2 := hsB x (Multiset.mem_filter.mp (Multiset.mem_filter.mp hx).1).1 h1
                      dsimp only [w3]; simp; omega)
      (fun t ht => by rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩
                      have h1 := hc4_ge4 y hy; have h2 := hsC y (Multiset.mem_filter.mp (Multiset.mem_filter.mp hy).1).1 h1
                      dsimp only [w3]; simp; omega) ?_
    intro X Y hXlo _ hYlo _ h6
    have hm : X % 6 = 0 ∨ X % 6 = 1 ∨ X % 6 = 2 ∨ X % 6 = 3 ∨ X % 6 = 4 ∨ X % 6 = 5 := by omega
    rcases hm with h0 | h1 | h2 | h3 | h4 | h5
    · exact ⟨0, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 3, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 4, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨1, 0, by omega, by omega, by omega, by omega, by omega, by omega⟩

-- ============================================================================
-- Section 3B: Linear drop bounds, Boosted Mod-4 suite, and 4-cycle Even-Frobenius
-- ============================================================================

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

private lemma multiset_filter_card_mul_le {m : Multiset ℕ} {P : ℕ → Prop} [DecidablePred P] {K : ℕ}
    (hm2 : ∀ x ∈ m, 2 ≤ x) (hK : ∀ x ∈ m, P x → K + 2 ≤ x) :
    K * (m.filter P).card ≤ m.sum - 2 * m.card := by
  have hsp : m.filter P + m.filter (fun x => ¬ P x) = m := Multiset.filter_add_not P m
  have hc := congrArg Multiset.card hsp; simp only [Multiset.card_add] at hc
  have hs := congrArg Multiset.sum hsp; simp only [Multiset.sum_add] at hs
  have h1 : (K + 2) * (m.filter P).card ≤ (m.filter P).sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => by
      rcases Multiset.mem_filter.mp hx with ⟨hxm, hpx⟩; exact hK x hxm hpx)
  have h2 : 2 * (m.filter (fun x => ¬ P x)).card ≤ (m.filter (fun x => ¬ P x)).sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hm2 x (Multiset.mem_filter.mp hx).1)
  have hmul : (K + 2) * (m.filter P).card = K * (m.filter P).card + 2 * (m.filter P).card := by ring
  clear * - hc hs h1 h2 hmul; omega

/-- Exact filtered even-sum chunking weight lower bound: all kept even elements (`x + 2 ≤ M`) plus
    all kept odd elements (`2 * x + 4 ≤ M`) paired up (leaving at most 1 odd element `≤ M / 2 - 2`). -/
private def evenChunkLb (m : Multiset ℕ) (M : ℕ) : ℕ :=
  let mEv := m.filter (fun x => x % 2 = 0 ∧ x + 2 ≤ M)
  let mOd := m.filter (fun x => x % 2 = 1 ∧ 2 * x + 4 ≤ M)
  (mEv.sum + 2 * mEv.card) +
    max (5 * (mOd.card - mOd.card % 2))
        (mOd.sum + 2 * mOd.card - if mOd.card % 2 = 1 then M / 2 else 0)

/-- Strengthened filtered even-sum chunking achieving at least `evenChunkLb m M` total weight. -/
private lemma even_chunks_filtered_strong (m : Multiset ℕ) (M : ℕ) (hm3 : ∀ x ∈ m, 3 ≤ x) :
    ∃ C : Multiset (Multiset ℕ), C.join ≤ m ∧
      evenChunkLb m M ≤ C.join.sum + 2 * C.join.card ∧
      (∀ t ∈ C, 1 ≤ t.card ∧ t.card ≤ 2 ∧ 2 ∣ t.sum ∧ t.sum + 2 * t.card ≤ M ∧ ∀ x ∈ t, 3 ≤ x) := by
  let keepPred : ℕ → Prop := fun x => (x % 2 = 0 ∧ x + 2 ≤ M) ∨ (x % 2 = 1 ∧ 2 * x + 4 ≤ M)
  let mEv := m.filter (fun x => x % 2 = 0 ∧ x + 2 ≤ M)
  let mOd := m.filter (fun x => x % 2 = 1 ∧ 2 * x + 4 ≤ M)
  let mKeep := m.filter keepPred
  let mDrop := m.filter (fun x => ¬ keepPred x)
  have hkeep_eq : mEv + mOd = mKeep := by
    rw [Multiset.ext]; intro x
    simp only [mEv, mOd, mKeep, keepPred, Multiset.count_add, Multiset.count_filter]
    by_cases h1 : x % 2 = 0 ∧ x + 2 ≤ M
    · simp [h1]
    · by_cases h2 : x % 2 = 1 ∧ 2 * x + 4 ≤ M
      · simp [h2]
      · simp [h1, h2]
  have hsplit : mKeep + mDrop = m := Multiset.filter_add_not keepPred m
  rcases pair_multiset mOd with ⟨P, hP_le, hP_rem, hP_c2⟩
  let Ce := mEv.map (fun x => ({x} : Multiset ℕ))
  have hCe_join : Ce.join = mEv := multiset_join_map_singleton mEv
  have hPj_card_even : 2 ∣ P.join.card := by
    have hsum : P.join.card = (P.map Multiset.card).sum := Multiset.card_join P
    have h2 : P.map Multiset.card = Multiset.replicate P.card 2 := by
      rw [Multiset.map_congr rfl hP_c2, Multiset.map_const']
    rw [hsum, h2, Multiset.sum_replicate, smul_eq_mul]; exact ⟨P.card, mul_comm _ _⟩
  have hsub_eq : P.join + (mOd - P.join) = mOd := add_tsub_cancel_of_le hP_le
  have hsub_c := congrArg Multiset.card hsub_eq; simp only [Multiset.card_add] at hsub_c
  have hsub_s := congrArg Multiset.sum hsub_eq; simp only [Multiset.sum_add] at hsub_s
  have hrem_mod : (mOd - P.join).card = mOd.card % 2 := by
    rcases hPj_card_even with ⟨k, hk⟩; clear * - hsub_c hP_rem hk; omega
  have hPj_3 : 3 * P.join.card ≤ P.join.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hm3 x (Multiset.mem_filter.mp (Multiset.mem_of_le hP_le hx)).1)
  have hPj_lb1 : 5 * (mOd.card - mOd.card % 2) ≤ P.join.sum + 2 * P.join.card := by
    clear * - hsub_c hrem_mod hPj_3; omega
  have hPj_lb2 : mOd.sum + 2 * mOd.card - (if mOd.card % 2 = 1 then M / 2 else 0) ≤ P.join.sum + 2 * P.join.card := by
    by_cases hodd : mOd.card % 2 = 1
    · simp only [if_pos hodd]
      have h1 : (mOd - P.join).card = 1 := by rw [hrem_mod, hodd]
      rcases Multiset.card_eq_one.mp h1 with ⟨x0, hx0⟩
      have hx0_mOd : x0 ∈ mOd := Multiset.mem_of_le (Multiset.sub_le_self _ _) (by rw [hx0]; simp)
      have hx0_2 : 2 * x0 + 4 ≤ M := (Multiset.mem_filter.mp hx0_mOd).2.2
      have hrem_s : (mOd - P.join).sum = x0 := by rw [hx0]; simp
      clear * - hsub_c hsub_s h1 hrem_s hx0_2; omega
    · simp only [if_neg hodd]
      have h0 : (mOd - P.join).card = 0 := by clear * - hrem_mod hodd; omega
      have hrem0 : mOd - P.join = 0 := Multiset.card_eq_zero.mp h0
      rw [hrem0, Multiset.sum_zero, add_zero] at hsub_s
      rw [h0, add_zero] at hsub_c; clear * - hsub_c hsub_s; omega
  refine ⟨Ce + P, ?_, ?_, ?_⟩
  · rw [Multiset.join_add, hCe_join, ← hsplit, ← hkeep_eq]
    exact le_trans (add_le_add le_rfl hP_le) (Multiset.le_add_right _ _)
  · rw [Multiset.join_add, hCe_join, Multiset.sum_add, Multiset.card_add]
    have hmax : max (5 * (mOd.card - mOd.card % 2))
        (mOd.sum + 2 * mOd.card - if mOd.card % 2 = 1 then M / 2 else 0) ≤ P.join.sum + 2 * P.join.card :=
      max_le hPj_lb1 hPj_lb2
    dsimp only [evenChunkLb]
    change (mEv.sum + 2 * mEv.card) +
      max (5 * (mOd.card - mOd.card % 2)) (mOd.sum + 2 * mOd.card - if mOd.card % 2 = 1 then M / 2 else 0) ≤ _
    clear * - hmax; omega
  · intro t ht
    rcases Multiset.mem_add.mp ht with htE | htP
    · rcases Multiset.mem_map.mp htE with ⟨x, hx, rfl⟩
      rcases Multiset.mem_filter.mp hx with ⟨hxm, hxev, hxle⟩
      refine ⟨by simp, by simp, by simp; omega, by simp; omega, fun y hy => ?_⟩
      rw [Multiset.mem_singleton.mp hy]; exact hm3 x hxm
    · have hc2 : t.card = 2 := hP_c2 t htP
      rcases Multiset.card_eq_two.mp hc2 with ⟨a, b, rfl⟩
      have hab_le : ({a, b} : Multiset ℕ) ≤ mOd :=
        le_trans (by
          have h := Multiset.cons_erase htP
          rw [← h, Multiset.join_cons]; exact Multiset.le_add_right _ _) hP_le
      have ha_od : a ∈ mOd := Multiset.mem_of_le hab_le (by simp)
      have hb_od : b ∈ mOd := Multiset.mem_of_le hab_le (by simp)
      rcases Multiset.mem_filter.mp ha_od with ⟨ham, ha1, haM⟩
      rcases Multiset.mem_filter.mp hb_od with ⟨hbm, hb1, hbM⟩
      refine ⟨by simp, by simp, by simp; omega, by simp; omega, fun y hy => ?_⟩
      simp at hy
      rcases hy with rfl | rfl
      · exact hm3 _ ham
      · exact hm3 _ hbm

/-- Even Frobenius cover: every even `X ∈ [4, 4*b2 + 20]` is `4*kb + 6*k4` with `kb ≤ b2, k4 ≤ 4`. -/
private lemma even_frob_4_6 {b2 X : ℕ} (hb2 : 2 ≤ b2) (hXev : 2 ∣ X) (hlo : 4 ≤ X) (hhi : X ≤ 4 * b2 + 20) :
    ∃ kb k4 : ℕ, kb ≤ b2 ∧ k4 ≤ 4 ∧ 4 * kb + 6 * k4 = X := by
  rcases hXev with ⟨m, rfl⟩
  by_cases hle : 2 * m ≤ 4 * b2
  · by_cases h4 : (2 * m) % 4 = 0
    · exact ⟨m / 2, 0, by omega, by omega, by omega⟩
    · exact ⟨(2 * m - 6) / 4, 1, by omega, by omega, by omega⟩
  · have hcases : 2 * m = 4 * b2 + 2 ∨ 2 * m = 4 * b2 + 4 ∨ 2 * m = 4 * b2 + 6 ∨
        2 * m = 4 * b2 + 8 ∨ 2 * m = 4 * b2 + 10 ∨ 2 * m = 4 * b2 + 12 ∨
        2 * m = 4 * b2 + 14 ∨ 2 * m = 4 * b2 + 16 ∨ 2 * m = 4 * b2 + 18 ∨ 2 * m = 4 * b2 + 20 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · exact ⟨b2 - 1, 1, by omega, by omega, by omega⟩
    · exact ⟨b2 - 2, 2, by omega, by omega, by omega⟩
    · exact ⟨b2, 1, by omega, by omega, by omega⟩
    · exact ⟨b2 - 1, 2, by omega, by omega, by omega⟩
    · exact ⟨b2 - 2, 3, by omega, by omega, by omega⟩
    · exact ⟨b2, 2, by omega, by omega, by omega⟩
    · exact ⟨b2 - 1, 3, by omega, by omega, by omega⟩
    · exact ⟨b2 - 2, 4, by omega, by omega, by omega⟩
    · exact ⟨b2, 3, by omega, by omega, by omega⟩
    · exact ⟨b2 - 1, 4, by omega, by omega, by omega⟩

/-- Filtered 4-cycle Even-Frobenius engine (`2 ≤ b2`, `4 ≤ b4`, `5 ≤ c2`), mode A (`2 ≤ o(b)`):
    `WB(u₁, v; u₂ ∈ S_b)` with `X ∈ [4, 4*b2 + 20], Y ∈ [4, 4*c2 - 12]`. -/
private lemma realizable_b5_4cyc_ob2 {d p q s u₁ u₂ v : ℕ} {b c : Multiset ℕ}
    (hp6 : 6 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3 ≤ u₁)
    (hu2_odd : ¬ 2 ∣ u₂) (hu2_3 : 3 ≤ u₂)
    (hv_odd : ¬ 2 ∣ v) (hv3 : 3 ≤ v)
    (hu12_sub : u₁ ::ₘ u₂ ::ₘ 0 ≤ b) (hv_mem : v ∈ c)
    (hb2_ge2 : 2 ≤ b.count 2) (hb4_ge4 : 4 ≤ b.count 4) (hc2_ge5 : 5 ≤ c.count 2)
    (hX₀ : 4 + u₁ + u₂ ≤ 2 * p - 2)
    (hsupB :
      let b_rem := b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)
      let c_rem := (c.filter (· ≠ 2)).erase v
      (2 * p - 2 - u₁ - u₂) + (c_rem.sum - 2 * c_rem.card) ≤
        (4 * b.count 2 + 20) + evenChunkLb b_rem (4 * b.count 2 + 17))
    (hsupC :
      let b_rem := b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)
      let c_rem := (c.filter (· ≠ 2)).erase v
      (2 * p - 6 + u₁ + u₂) + (b_rem.sum - 2 * b_rem.card) ≤
        (4 * c.count 2 - 12) + evenChunkLb c_rem (4 * c.count 2 - 15)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b_n2 := b.filter (· ≠ 2)
  let c_n2 := c.filter (· ≠ 2)
  have hsplit_b : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsplit_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hres_le : u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4 ≤ b_n2 := by
    rw [Multiset.le_iff_count]; intro x
    have h1 := Multiset.le_iff_count.mp (Multiset.filter_le_filter (· ≠ 2) hu12_sub) x
    by_cases hx4 : x = 4
    · subst hx4
      rw [Multiset.count_cons_of_ne (by clear * - hu1_odd; omega : (4 : ℕ) ≠ u₁),
        Multiset.count_cons_of_ne (by clear * - hu2_odd; omega : (4 : ℕ) ≠ u₂), Multiset.count_replicate_self]
      dsimp only [b_n2]; rw [Multiset.count_filter_of_pos (by decide)]; exact hb4_ge4
    · simp only [Multiset.count_cons, Multiset.count_replicate, if_neg (Ne.symm hx4)]
      rw [Multiset.filter_cons_of_pos _ (by clear * - hu1_3; omega),
        Multiset.filter_cons_of_pos _ (by clear * - hu2_3; omega), Multiset.filter_zero] at h1
      simpa [Multiset.count_cons, Multiset.count_singleton] using h1
  have hv_cn2 : v ∈ c_n2 := Multiset.mem_filter.mpr ⟨hv_mem, by clear * - hv3; omega⟩
  let b_rem := b_n2 - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)
  let c_rem := c_n2.erase v
  have hbrem_eq : b_rem + (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4) = b_n2 := tsub_add_cancel_of_le hres_le
  have hcrem_eq : v ::ₘ c_rem = c_n2 := Multiset.cons_erase hv_cn2
  have hbrem_ge3 : ∀ x ∈ b_rem, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self b_n2 _) hx) with ⟨hxb, hne⟩
    have := hb2 x hxb; omega
  have hcrem_ge3 : ∀ y ∈ c_rem, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy) with ⟨hyc, hne⟩
    have := hc2 y hyc; omega
  let MB := 4 * b.count 2 + 17
  let MC := 4 * c.count 2 - 15
  rcases even_chunks_filtered_strong b_rem MB hbrem_ge3 with ⟨mB, hmB_le, hlbB, hmB_prop⟩
  rcases even_chunks_filtered_strong c_rem MC hcrem_ge3 with ⟨mC, hmC_le, hlbC, hmC_prop⟩
  let wF : Multiset ℕ → ℕ := fun t => t.sum + 2 * t.card
  let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card
  let X₀ := 2 * p - 2 - u₁ - u₂
  let Y₀ := 2 * p - 6 + u₁ + u₂
  have hmB_ge2t : ∀ t ∈ mB, 2 * t.card ≤ t.sum := fun t ht =>
    multiset_sum_ge_mul_card_comm (fun x hx => by have := (hmB_prop t ht).2.2.2.2 x hx; omega)
  have hmC_ge2t : ∀ t ∈ mC, 2 * t.card ≤ t.sum := fun t ht =>
    multiset_sum_ge_mul_card_comm (fun y hy => by have := (hmC_prop t ht).2.2.2.2 y hy; omega)
  have hmB_w : (mB.map wF).sum = mB.join.sum + 2 * mB.join.card := multiset_join_map_w mB
  have hmC_w : (mC.map wF).sum = mC.join.sum + 2 * mC.join.card := multiset_join_map_w mC
  have hmB_d : (mB.map dF).sum ≤ b_rem.sum - 2 * b_rem.card := by
    have hdB : (mB.map dF).sum + 2 * mB.join.card = mB.join.sum := multiset_join_map_d mB hmB_ge2t
    have hreq := tsub_add_cancel_of_le hmB_le
    have hc := congrArg Multiset.card hreq; simp only [Multiset.card_add] at hc
    have hs := congrArg Multiset.sum hreq; simp only [Multiset.sum_add] at hs
    have h2r : 2 * (b_rem - mB.join).card ≤ (b_rem - mB.join).sum :=
      multiset_sum_ge_mul_card_comm (fun x hx => by have := hbrem_ge3 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx); omega)
    clear * - hdB hc hs h2r; omega
  have hmC_d : (mC.map dF).sum ≤ c_rem.sum - 2 * c_rem.card := by
    have hdC : (mC.map dF).sum + 2 * mC.join.card = mC.join.sum := multiset_join_map_d mC hmC_ge2t
    have hreq := tsub_add_cancel_of_le hmC_le
    have hc := congrArg Multiset.card hreq; simp only [Multiset.card_add] at hc
    have hs := congrArg Multiset.sum hreq; simp only [Multiset.sum_add] at hs
    have h2r : 2 * (c_rem - mC.join).card ≤ (c_rem - mC.join).sum :=
      multiset_sum_ge_mul_card_comm (fun y hy => by have := hcrem_ge3 y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy); omega)
    clear * - hdC hc hs h2r; omega
  rcases pingpong_2d mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2 + 20) 4 (4 * c.count 2 - 12)
      (by omega) (by clear * - hc2_ge5; omega)
      (by dsimp only [X₀]; clear * - hX₀ hp6; omega) (by dsimp only [Y₀]; clear * - hp6 hu1_3 hu2_3; omega)
      (fun t ht => by have := (hmB_prop t ht).2.2.2.1; dsimp only [wF, MB] at this ⊢; clear * - this; omega)
      (fun t ht => by have := (hmC_prop t ht).2.2.2.1; dsimp only [wF, MC] at this ⊢; clear * - this hc2_ge5; omega)
      (by dsimp only [X₀, MB, b_rem, c_rem, b_n2, c_n2] at hmB_w hlbB hmC_d hsupB ⊢; clear * - hmB_w hlbB hmC_d hsupB; omega)
      (by dsimp only [Y₀, MC, b_rem, c_rem, b_n2, c_n2] at hmC_w hlbC hmB_d hsupC ⊢; clear * - hmC_w hlbC hmB_d hsupC; omega) with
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
  have hXY_eq : X + Y + 4 * (S.join.card + Sc.join.card) = 4 * (p - 2) := by
    dsimp only [X, Y, X₀, Y₀]; clear * - hLX hLY hX₀ hSw hSd hScw hScd hp6 hu1_3 hu2_3; omega
  have hX_even : 2 ∣ X := by
    rcases hS_ev with ⟨ks, hks⟩; rcases hSc_ev with ⟨ksc, hksc⟩
    dsimp only [X, X₀]; clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hu2_odd hu1_3 hu2_3 hp6; omega
  rcases even_frob_4_6 hb2_ge2 hX_even (by dsimp only [X]; clear * - hLX; omega)
      (by dsimp only [X]; clear * - hUX hLX; omega) with ⟨kb, k4, hkb, hk4, hXeq⟩
  let kc := (Y + 2 * k4) / 4
  have hkc_b : 1 ≤ kc ∧ kc + 1 ≤ c.count 2 := by
    dsimp only [kc, Y]; clear * - hLY hUY hXeq hXY_eq hk4 hc2_ge5 hp6; omega
  have hS_join_le : S.join ≤ b_rem := le_trans (multiset_join_le_join hS_le) hmB_le
  have hSc_join_le : Sc.join ≤ c_rem := le_trans (multiset_join_le_join hSc_le) hmC_le
  have hSc_no2 : Sc.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hcrem_ge3 2 (Multiset.mem_of_le hSc_join_le h); omega)
  have hb_sub : u₁ ::ₘ (u₂ ::ₘ (S.join + Multiset.replicate k4 4 + Multiset.replicate kb 2)) ≤ b := by
    have h1 : u₁ ::ₘ u₂ ::ₘ (S.join + Multiset.replicate k4 4) ≤ b_n2 := by
      have h := add_le_add hS_join_le (Multiset.cons_le_cons u₁ (Multiset.cons_le_cons u₂ ((Multiset.replicate_le_replicate 4).mpr hk4)))
      rw [hbrem_eq] at h
      have heq : u₁ ::ₘ u₂ ::ₘ (S.join + Multiset.replicate k4 4) = S.join + (u₁ ::ₘ u₂ ::ₘ Multiset.replicate k4 4) := by
        simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have h3 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkb)
    rw [hsplit_b] at h3
    have heq : u₁ ::ₘ (u₂ ::ₘ (S.join + Multiset.replicate k4 4 + Multiset.replicate kb 2)) =
        (u₁ ::ₘ u₂ ::ₘ (S.join + Multiset.replicate k4 4)) + Multiset.replicate kb 2 := by
      simp only [← Multiset.singleton_add]; abel
    rwa [heq]
  have hc_sub : v ::ₘ (Sc.join + Multiset.replicate kc 2) ≤ c := by
    have h1 : v ::ₘ Sc.join ≤ c_n2 := by rw [← hcrem_eq]; exact Multiset.cons_le_cons v hSc_join_le
    have h3 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by clear * - hkc_b; omega))
    rw [hsplit_c] at h3; simpa [Multiset.cons_add] using h3
  have h2_c1 : 2 ∈ Sc.join + Multiset.replicate kc 2 :=
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hkc_b; omega, rfl⟩))
  have h2_c2 : 2 ∈ c - (v ::ₘ (Sc.join + Multiset.replicate kc 2)) := by
    rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by clear * - hv3; omega),
      Multiset.count_add, hSc_no2, Multiset.count_replicate_self]; clear * - hkc_b; omega
  exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
    hu1_odd hu1_3 hv_odd hv3 hb_sub hc_sub (multiset_ne_zero_of_mem h2_c1)
    (by simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]; dsimp only [kc]; clear * - hXY_eq hXeq hp6; omega)
    (by simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        dsimp only [kc, X, Y, X₀, Y₀] at hLX hLY hXY_eq hXeq ⊢
        clear * - hLX hLY hX₀ hSw hSd hScw hScd hXY_eq hXeq hu1_3 hu2_3 hp6; omega)
    (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

/-- Filtered 4-cycle Even-Frobenius engine (`2 ≤ b2`, `4 ≤ b4`, `5 ≤ c2`), mode B (`2 ≤ o(c)`):
    `WB(u₁, v₁; v₂ ∈ S_c)` with `X ∈ [4, 4*b2 + 20], Y ∈ [4, 4*c2 - 12]`. -/
private lemma realizable_b5_4cyc_oc2 {d p q s u₁ v₁ v₂ : ℕ} {b c : Multiset ℕ}
    (hp6 : 6 ≤ p) (hq5 : 5 ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hu1_odd : ¬ 2 ∣ u₁) (hu1_3 : 3 ≤ u₁)
    (hv1_odd : ¬ 2 ∣ v₁) (hv1_3 : 3 ≤ v₁)
    (hv2_odd : ¬ 2 ∣ v₂) (hv2_3 : 3 ≤ v₂)
    (hu1_mem : u₁ ∈ b) (hv12_sub : v₁ ::ₘ v₂ ::ₘ 0 ≤ c)
    (hb2_ge2 : 2 ≤ b.count 2) (hb4_ge4 : 4 ≤ b.count 4) (hc2_ge5 : 5 ≤ c.count 2)
    (hX₀ : 4 + u₁ ≤ 2 * p - 2 + v₂) (hY₀ : 4 + v₂ ≤ 2 * p - 6 + u₁)
    (hsupB :
      let b_rem := b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4)
      let c_rem := c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0)
      (2 * p - 2 + v₂ - u₁) + (c_rem.sum - 2 * c_rem.card) ≤
        (4 * b.count 2 + 20) + evenChunkLb b_rem (4 * b.count 2 + 17))
    (hsupC :
      let b_rem := b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4)
      let c_rem := c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0)
      (2 * p - 6 + u₁ - v₂) + (b_rem.sum - 2 * b_rem.card) ≤
        (4 * c.count 2 - 12) + evenChunkLb c_rem (4 * c.count 2 - 15)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let b_n2 := b.filter (· ≠ 2)
  let c_n2 := c.filter (· ≠ 2)
  have hsplit_b : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsplit_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hres_le : u₁ ::ₘ Multiset.replicate 4 4 ≤ b_n2 := by
    rw [Multiset.le_iff_count]; intro x
    by_cases hx4 : x = 4
    · subst hx4
      rw [Multiset.count_cons_of_ne (by clear * - hu1_odd; omega : (4 : ℕ) ≠ u₁), Multiset.count_replicate_self]
      dsimp only [b_n2]; rw [Multiset.count_filter_of_pos (by decide)]; exact hb4_ge4
    · simp only [Multiset.count_cons, Multiset.count_replicate, if_neg (Ne.symm hx4)]
      by_cases hxu : x = u₁
      · subst hxu; simp only [↓reduceIte, zero_add]
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hu1_mem, by clear * - hu1_3; omega⟩))
      · simp [hxu]
  have hv12_cn2 : v₁ ::ₘ v₂ ::ₘ 0 ≤ c_n2 := by
    have h1 := Multiset.filter_le_filter (· ≠ 2) hv12_sub
    rw [Multiset.filter_cons_of_pos _ (by clear * - hv1_3; omega),
      Multiset.filter_cons_of_pos _ (by clear * - hv2_3; omega), Multiset.filter_zero] at h1
    exact h1
  let b_rem := b_n2 - (u₁ ::ₘ Multiset.replicate 4 4)
  let c_rem := c_n2 - (v₁ ::ₘ v₂ ::ₘ 0)
  have hbrem_eq : b_rem + (u₁ ::ₘ Multiset.replicate 4 4) = b_n2 := tsub_add_cancel_of_le hres_le
  have hcrem_eq : c_rem + (v₁ ::ₘ v₂ ::ₘ 0) = c_n2 := tsub_add_cancel_of_le hv12_cn2
  have hbrem_ge3 : ∀ x ∈ b_rem, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self b_n2 _) hx) with ⟨hxb, hne⟩
    have := hb2 x hxb; omega
  have hcrem_ge3 : ∀ y ∈ c_rem, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self c_n2 _) hy) with ⟨hyc, hne⟩
    have := hc2 y hyc; omega
  let MB := 4 * b.count 2 + 17
  let MC := 4 * c.count 2 - 15
  rcases even_chunks_filtered_strong b_rem MB hbrem_ge3 with ⟨mB, hmB_le, hlbB, hmB_prop⟩
  rcases even_chunks_filtered_strong c_rem MC hcrem_ge3 with ⟨mC, hmC_le, hlbC, hmC_prop⟩
  let wF : Multiset ℕ → ℕ := fun t => t.sum + 2 * t.card
  let dF : Multiset ℕ → ℕ := fun t => t.sum - 2 * t.card
  let X₀ := 2 * p - 2 + v₂ - u₁
  let Y₀ := 2 * p - 6 + u₁ - v₂
  have hmB_ge2t : ∀ t ∈ mB, 2 * t.card ≤ t.sum := fun t ht =>
    multiset_sum_ge_mul_card_comm (fun x hx => by have := (hmB_prop t ht).2.2.2.2 x hx; omega)
  have hmC_ge2t : ∀ t ∈ mC, 2 * t.card ≤ t.sum := fun t ht =>
    multiset_sum_ge_mul_card_comm (fun y hy => by have := (hmC_prop t ht).2.2.2.2 y hy; omega)
  have hmB_w : (mB.map wF).sum = mB.join.sum + 2 * mB.join.card := multiset_join_map_w mB
  have hmC_w : (mC.map wF).sum = mC.join.sum + 2 * mC.join.card := multiset_join_map_w mC
  have hmB_d : (mB.map dF).sum ≤ b_rem.sum - 2 * b_rem.card := by
    have hdB : (mB.map dF).sum + 2 * mB.join.card = mB.join.sum := multiset_join_map_d mB hmB_ge2t
    have hreq := tsub_add_cancel_of_le hmB_le
    have hc := congrArg Multiset.card hreq; simp only [Multiset.card_add] at hc
    have hs := congrArg Multiset.sum hreq; simp only [Multiset.sum_add] at hs
    have h2r : 2 * (b_rem - mB.join).card ≤ (b_rem - mB.join).sum :=
      multiset_sum_ge_mul_card_comm (fun x hx => by have := hbrem_ge3 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx); omega)
    clear * - hdB hc hs h2r; omega
  have hmC_d : (mC.map dF).sum ≤ c_rem.sum - 2 * c_rem.card := by
    have hdC : (mC.map dF).sum + 2 * mC.join.card = mC.join.sum := multiset_join_map_d mC hmC_ge2t
    have hreq := tsub_add_cancel_of_le hmC_le
    have hc := congrArg Multiset.card hreq; simp only [Multiset.card_add] at hc
    have hs := congrArg Multiset.sum hreq; simp only [Multiset.sum_add] at hs
    have h2r : 2 * (c_rem - mC.join).card ≤ (c_rem - mC.join).sum :=
      multiset_sum_ge_mul_card_comm (fun y hy => by have := hcrem_ge3 y (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy); omega)
    clear * - hdC hc hs h2r; omega
  rcases pingpong_2d mB mC wF dF wF dF X₀ Y₀ 4 (4 * b.count 2 + 20) 4 (4 * c.count 2 - 12)
      (by omega) (by clear * - hc2_ge5; omega)
      (by dsimp only [X₀]; clear * - hX₀ hp6; omega) (by dsimp only [Y₀]; clear * - hY₀ hp6; omega)
      (fun t ht => by have := (hmB_prop t ht).2.2.2.1; dsimp only [wF, MB] at this ⊢; clear * - this; omega)
      (fun t ht => by have := (hmC_prop t ht).2.2.2.1; dsimp only [wF, MC] at this ⊢; clear * - this hc2_ge5; omega)
      (by dsimp only [X₀, MB, b_rem, c_rem, b_n2, c_n2] at hmB_w hlbB hmC_d hsupB ⊢; clear * - hmB_w hlbB hmC_d hsupB; omega)
      (by dsimp only [Y₀, MC, b_rem, c_rem, b_n2, c_n2] at hmC_w hlbC hmB_d hsupC ⊢; clear * - hmC_w hlbC hmB_d hsupC; omega) with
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
  have hXY_eq : X + Y + 4 * (S.join.card + Sc.join.card) = 4 * (p - 2) := by
    dsimp only [X, Y, X₀, Y₀]; clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hp6 hu1_3 hv2_3; omega
  have hX_even : 2 ∣ X := by
    rcases hS_ev with ⟨ks, hks⟩; rcases hSc_ev with ⟨ksc, hksc⟩
    dsimp only [X, X₀]; clear * - hLX hX₀ hSw hScd hks hksc hu1_odd hv2_odd hu1_3 hv2_3 hp6; omega
  rcases even_frob_4_6 hb2_ge2 hX_even (by dsimp only [X]; clear * - hLX; omega)
      (by dsimp only [X]; clear * - hUX hLX; omega) with ⟨kb, k4, hkb, hk4, hXeq⟩
  let kc := (Y + 2 * k4) / 4
  have hkc_b : 1 ≤ kc ∧ kc + 1 ≤ c.count 2 := by
    dsimp only [kc, Y]; clear * - hLY hUY hXeq hXY_eq hk4 hc2_ge5 hp6; omega
  have hS_join_le : S.join ≤ b_rem := le_trans (multiset_join_le_join hS_le) hmB_le
  have hSc_join_le : Sc.join ≤ c_rem := le_trans (multiset_join_le_join hSc_le) hmC_le
  have hSc_no2 : Sc.join.count 2 = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hcrem_ge3 2 (Multiset.mem_of_le hSc_join_le h); omega)
  have hb_sub : u₁ ::ₘ (S.join + Multiset.replicate k4 4 + Multiset.replicate kb 2) ≤ b := by
    have h1 : u₁ ::ₘ (S.join + Multiset.replicate k4 4) ≤ b_n2 := by
      have h := add_le_add hS_join_le (Multiset.cons_le_cons u₁ ((Multiset.replicate_le_replicate 4).mpr hk4))
      rw [hbrem_eq] at h
      have heq : u₁ ::ₘ (S.join + Multiset.replicate k4 4) = S.join + (u₁ ::ₘ Multiset.replicate k4 4) := by
        simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have h3 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr hkb)
    rw [hsplit_b] at h3
    have heq : u₁ ::ₘ (S.join + Multiset.replicate k4 4 + Multiset.replicate kb 2) =
        (u₁ ::ₘ (S.join + Multiset.replicate k4 4)) + Multiset.replicate kb 2 := by
      simp only [← Multiset.singleton_add]; abel
    rwa [heq]
  have hc_sub : v₁ ::ₘ (v₂ ::ₘ (Sc.join + Multiset.replicate kc 2)) ≤ c := by
    have h1 : v₁ ::ₘ v₂ ::ₘ Sc.join ≤ c_n2 := by
      have h := add_le_add hSc_join_le (le_refl (v₁ ::ₘ v₂ ::ₘ 0)); rw [hcrem_eq] at h
      have heq : v₁ ::ₘ v₂ ::ₘ Sc.join = Sc.join + (v₁ ::ₘ v₂ ::ₘ 0) := by simp only [← Multiset.singleton_add]; abel
      rwa [heq]
    have h3 := add_le_add h1 ((Multiset.replicate_le_replicate 2).mpr (show kc ≤ c.count 2 by clear * - hkc_b; omega))
    rw [hsplit_c] at h3; simpa [Multiset.cons_add] using h3
  have h2_c1 : 2 ∈ v₂ ::ₘ (Sc.join + Multiset.replicate kc 2) :=
    Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by clear * - hkc_b; omega, rfl⟩)))
  have h2_c2 : 2 ∈ c - (v₁ ::ₘ (v₂ ::ₘ (Sc.join + Multiset.replicate kc 2))) := by
    rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_cons_of_ne (by clear * - hv1_3; omega),
      Multiset.count_cons_of_ne (by clear * - hv2_3; omega), Multiset.count_add, hSc_no2, Multiset.count_replicate_self]
    clear * - hkc_b; omega
  exact realizable_WB_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
    hu1_odd hu1_3 hv1_odd hv1_3 hb_sub hc_sub (by simp)
    (by simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_replicate]; dsimp only [kc]; clear * - hXY_eq hXeq hp6; omega)
    (by simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]
        dsimp only [kc, X, Y, X₀, Y₀] at hLX hLY hXY_eq hXeq ⊢
        clear * - hLX hLY hX₀ hY₀ hSw hSd hScw hScd hXY_eq hXeq hu1_3 hv2_3 hp6; omega)
    (Or.inr (Or.inr h2_c1)) (Or.inr (Or.inr h2_c2))

-- ============================================================================
-- Section 4: Complete `p ∈ {5, 6, 7}` coverage for all `s ≥ 9`
-- ============================================================================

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

/-- Explicit `WW0(3, 3)` tree for `p = 8`, `b3 ≥ 3`, `b4 ≥ 1`, `c2 ≥ 6`: `b₁ = {3, 4}`, `c₁ = {2, 2, 2, 2}`. -/
private lemma h2_p8_ww0_34 {d q s : ℕ} {b c : Multiset ℕ}
    (hq5 : 5 ≤ q) (hd : 8 + q + s = d)
    (hcard : b.card + c.card = 8 + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb3_3 : 3 ≤ b.count 3) (hb4_1 : 1 ≤ b.count 4) (hc2_6 : 6 ≤ c.count 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 8 ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_sub : 3 ::ₘ 3 ::ₘ ({3, 4} : Multiset ℕ) ≤ b := by
    have h := multiset_sub_234 0 3 1 (Nat.zero_le _) hb3_3 hb4_1
    have heq : 3 ::ₘ 3 ::ₘ ({3, 4} : Multiset ℕ) = Multiset.replicate 0 2 + Multiset.replicate 3 3 + Multiset.replicate 1 4 := by decide
    rwa [heq]
  have hc_sub : 2 ::ₘ 2 ::ₘ ({2, 2, 2, 2} : Multiset ℕ) ≤ c := by
    have h := (Multiset.le_count_iff_replicate_le).mp hc2_6; simpa [Multiset.replicate_succ] using h
  exact realizable_WW0_gen (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
    (by decide) (by omega) (by decide) (by omega) hb_sub hc_sub (by simp) (by simp) (by simp)
    (Or.inl rfl) (Or.inl rfl)

/-- Div-free linear keep bound for Frobenius / Mod-5 (`x + 2 ≤ M`, weight `x + 2`). -/
private lemma frob_keep_lin {m : Multiset ℕ} {M K : ℕ}
    (hm3 : ∀ x ∈ m, 3 ≤ x) (hKM : K + 3 ≤ M) :
    let md := m.filter (fun x => ¬ x + 2 ≤ M)
    K * md.card + m.card ≤ (m.sum - 2 * m.card) + md.card ∧
    md.card ≤ m.card ∧
    5 * (m.card - md.card) ≤ (m.sum + 2 * m.card) - (md.sum + 2 * md.card) ∧
    (md.card = 0 → (m.sum + 2 * m.card) - (md.sum + 2 * md.card) = m.sum + 2 * m.card) ∧
    (5 + (m.sum - 2 * m.card) ≤ M + m.card → md.card = 0) := by
  intro md
  have hsp : m.filter (fun x => x + 2 ≤ M) + md = m := Multiset.filter_add_not _ m
  have hc := congrArg Multiset.card hsp; simp only [Multiset.card_add] at hc
  have hs := congrArg Multiset.sum hsp; simp only [Multiset.sum_add] at hs
  have hkeep3 : 3 * (m.filter (fun x => x + 2 ≤ M)).card ≤ (m.filter (fun x => x + 2 ≤ M)).sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hm3 x (Multiset.mem_filter.mp hx).1)
  have hmdK : (K + 2) * md.card ≤ md.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => by have := (Multiset.mem_filter.mp hx).2; clear * - this hKM; omega)
  have h2m : 2 * m.card ≤ m.sum := multiset_sum_ge_mul_card_comm (fun x hx => by have := hm3 x hx; omega)
  have hK2 : K * md.card + 2 * md.card = (K + 2) * md.card := by rw [Nat.add_mul]
  refine ⟨by clear * - hc hs hkeep3 hmdK hK2 h2m; omega,
    Multiset.card_le_card (Multiset.filter_le _ _), by clear * - hc hs hkeep3; omega, ?_, ?_⟩
  · intro h0; have hm0 : md = 0 := Multiset.card_eq_zero.mp h0; rw [hm0]; simp
  · intro hmax
    have hm0 : md = 0 := Multiset.filter_eq_nil.mpr (fun x hx => by
      have hle := multiset_elem_le_excess hm3 hx; omega)
    rw [hm0]; simp

/-- Div-free linear lower bounds for `evenChunkLb m M` (general `m`, `∀ x ∈ m, 3 ≤ x`). -/
private lemma evenChunkLb_general {m : Multiset ℕ} {M K : ℕ}
    (hm3 : ∀ x ∈ m, 3 ≤ x) (_hK : 1 ≤ K) (hKM : 2 * K + 6 ≤ M) :
    ∃ k : ℕ, K * k + m.card ≤ (m.sum - 2 * m.card) + k ∧ k ≤ m.card ∧
      5 * (m.card - 1 - k) ≤ evenChunkLb m M ∧
      (k = 0 → (m.sum + 2 * m.card) - M / 2 ≤ evenChunkLb m M) := by
  let keepPred : ℕ → Prop := fun x => (x % 2 = 0 ∧ x + 2 ≤ M) ∨ (x % 2 = 1 ∧ 2 * x + 4 ≤ M)
  let mEv := m.filter (fun x => x % 2 = 0 ∧ x + 2 ≤ M)
  let mOd := m.filter (fun x => x % 2 = 1 ∧ 2 * x + 4 ≤ M)
  let mKeep := m.filter keepPred
  let mDrop := m.filter (fun x => ¬ keepPred x)
  have hkeep_eq : mEv + mOd = mKeep := by
    rw [Multiset.ext]; intro x
    simp only [mEv, mOd, mKeep, keepPred, Multiset.count_add, Multiset.count_filter]
    by_cases h1 : x % 2 = 0 ∧ x + 2 ≤ M
    · simp [h1]
    · by_cases h2 : x % 2 = 1 ∧ 2 * x + 4 ≤ M
      · simp [h2]
      · simp [h1, h2]
  have hsplit : mKeep + mDrop = m := Multiset.filter_add_not keepPred m
  have hcK := congrArg Multiset.card hkeep_eq; simp only [Multiset.card_add] at hcK
  have hsK := congrArg Multiset.sum hkeep_eq; simp only [Multiset.sum_add] at hsK
  have hcS := congrArg Multiset.card hsplit; simp only [Multiset.card_add] at hcS
  have hsS := congrArg Multiset.sum hsplit; simp only [Multiset.sum_add] at hsS
  have h3Ev : 3 * mEv.card ≤ mEv.sum := multiset_sum_ge_mul_card_comm (fun x hx => hm3 x (Multiset.mem_filter.mp hx).1)
  have h3K : 3 * mKeep.card ≤ mKeep.sum := multiset_sum_ge_mul_card_comm (fun x hx => hm3 x (Multiset.mem_filter.mp hx).1)
  have hDK : (K + 2) * mDrop.card ≤ mDrop.sum := multiset_sum_ge_mul_card_comm (fun x hx => by
    have hnot := (Multiset.mem_filter.mp hx).2; dsimp only [keepPred] at hnot; clear * - hnot hKM; omega)
  have h2m : 2 * m.card ≤ m.sum := multiset_sum_ge_mul_card_comm (fun x hx => by have := hm3 x hx; omega)
  have hK2 : K * mDrop.card + 2 * mDrop.card = (K + 2) * mDrop.card := by rw [Nat.add_mul]
  refine ⟨mDrop.card, by clear * - hcS hsS h3K hDK hK2 h2m; omega, by clear * - hcS; omega, ?_, ?_⟩
  · have h1 : 5 * (mOd.card - mOd.card % 2) ≤
        max (5 * (mOd.card - mOd.card % 2)) (mOd.sum + 2 * mOd.card - if mOd.card % 2 = 1 then M / 2 else 0) :=
      le_max_left _ _
    dsimp only [evenChunkLb]
    change _ ≤ (mEv.sum + 2 * mEv.card) +
      max (5 * (mOd.card - mOd.card % 2)) (mOd.sum + 2 * mOd.card - if mOd.card % 2 = 1 then M / 2 else 0)
    clear * - h1 h3Ev hcK hcS; omega
  · intro hk0
    have hD0 : mDrop = 0 := Multiset.card_eq_zero.mp hk0
    rw [hD0, Multiset.card_zero, add_zero] at hcS
    rw [hD0, Multiset.sum_zero, add_zero] at hsS
    have h2 : mOd.sum + 2 * mOd.card - (if mOd.card % 2 = 1 then M / 2 else 0) ≤
        max (5 * (mOd.card - mOd.card % 2)) (mOd.sum + 2 * mOd.card - if mOd.card % 2 = 1 then M / 2 else 0) :=
      le_max_right _ _
    dsimp only [evenChunkLb]
    change _ ≤ (mEv.sum + 2 * mEv.card) +
      max (5 * (mOd.card - mOd.card % 2)) (mOd.sum + 2 * mOd.card - if mOd.card % 2 = 1 then M / 2 else 0)
    by_cases hodd : mOd.card % 2 = 1
    · simp only [if_pos hodd] at h2 ⊢; clear * - h2 hcK hsK hcS hsS; omega
    · simp only [if_neg hodd] at h2 ⊢; clear * - h2 hcK hsK hcS hsS; omega

/-- Sharp linear lower bound for `evenChunkLb m M` when `m` has ZERO odd elements (`∀ x ∈ m, 3 ≤ x`, `K + 3 ≤ M`). -/
private lemma evenChunkLb_all_even {m : Multiset ℕ} {M K : ℕ}
    (hm3 : ∀ x ∈ m, 3 ≤ x) (hno_odd : (m.filter (fun x => x % 2 = 1)).card = 0) (hKM : K + 3 ≤ M) :
    ∃ k : ℕ, K * k + 2 * m.card ≤ (m.sum - 2 * m.card) + 2 * k ∧ k ≤ m.card ∧
      6 * (m.card - k) ≤ evenChunkLb m M ∧
      (k = 0 → m.sum + 2 * m.card ≤ evenChunkLb m M) := by
  have hall_ev : ∀ x ∈ m, x % 2 = 0 := fun x hx => by
    by_contra hodd
    have hmem : x ∈ m.filter (fun y => y % 2 = 1) := Multiset.mem_filter.mpr ⟨hx, by omega⟩
    have hpos : 1 ≤ (m.filter (fun y => y % 2 = 1)).card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem)
    omega
  let mEv := m.filter (fun x => x % 2 = 0 ∧ x + 2 ≤ M)
  let mDrop := m.filter (fun x => ¬ (x % 2 = 0 ∧ x + 2 ≤ M))
  have hsplit : mEv + mDrop = m := Multiset.filter_add_not _ m
  have hcS := congrArg Multiset.card hsplit; simp only [Multiset.card_add] at hcS
  have hsS := congrArg Multiset.sum hsplit; simp only [Multiset.sum_add] at hsS
  have h4Ev : 4 * mEv.card ≤ mEv.sum := multiset_sum_ge_mul_card_comm (fun x hx => by
    have hxm := (Multiset.mem_filter.mp hx).1; have := hm3 x hxm; have := hall_ev x hxm; omega)
  have hDK : (K + 2) * mDrop.card ≤ mDrop.sum := multiset_sum_ge_mul_card_comm (fun x hx => by
    rcases Multiset.mem_filter.mp hx with ⟨hxm, hnot⟩
    have hev := hall_ev x hxm; clear * - hev hnot hKM; omega)
  have h2m : 2 * m.card ≤ m.sum := multiset_sum_ge_mul_card_comm (fun x hx => by have := hm3 x hx; omega)
  have hK2 : K * mDrop.card + 2 * mDrop.card = (K + 2) * mDrop.card := by rw [Nat.add_mul]
  refine ⟨mDrop.card, by clear * - hcS hsS h4Ev hDK hK2 h2m; omega, by clear * - hcS; omega, ?_, ?_⟩
  · dsimp only [evenChunkLb]; change _ ≤ (mEv.sum + 2 * mEv.card) + _
    clear * - h4Ev hcS; omega
  · intro hk0
    have hD0 : mDrop = 0 := Multiset.card_eq_zero.mp hk0
    rw [hD0, Multiset.card_zero, add_zero] at hcS
    rw [hD0, Multiset.sum_zero, add_zero] at hsS
    dsimp only [evenChunkLb]; change _ ≤ (mEv.sum + 2 * mEv.card) + _
    clear * - hcS hsS; omega

/-- Universal Frobenius `K3 = 3, K4 = 0, K5 = 0, LX = 12` call when `6 ≤ b2, 6 ≤ c2, 4 ≤ b3, 8 ≤ p ≤ q, 9 ≤ s ≤ 29`. -/
private lemma call_frob45_ge6 {d p q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hs29 : s ≤ 29) (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hC_lo : s + 2 ≤ c.card)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_6 : 6 ≤ b.count 2) (hc2_6 : 6 ≤ c.count 2) (hb3_4 : 4 ≤ b.count 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases exists_max_odd hc2 hcgcd with ⟨vl, hvl_odd, hvl3, hvl_c, _⟩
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
  have hEb_pos : 2 * b.card + 1 ≤ d := hbsum ▸ sum_ge_two_card_add_one hb2 hbgcd
  have hEc_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  let resB := 3 ::ₘ (Multiset.replicate 3 3 + Multiset.replicate 0 4 + Multiset.replicate 0 5)
  have hres : resB ≤ b_n2 := by
    have heq : resB = Multiset.replicate 4 3 := by decide
    rw [heq, ← Multiset.le_count_iff_replicate_le]
    dsimp only [b_n2]; rw [Multiset.count_filter_of_pos (by decide)]; exact hb3_4
  let b_left := b_n2 - resB
  let c_left := c_n2.erase vl
  have hbl_eq : b_left + resB = b_n2 := tsub_add_cancel_of_le hres
  have hcl_eq : vl ::ₘ c_left = c_n2 := Multiset.cons_erase (Multiset.mem_filter.mpr ⟨hvl_c, by omega⟩)
  have hbl_c : b_left.card + 4 = b_n2.card := by
    have := congrArg Multiset.card hbl_eq; have hr : resB.card = 4 := by decide
    simp only [Multiset.card_add, hr] at this; exact this
  have hbl_s : b_left.sum + 12 = b_n2.sum := by
    have := congrArg Multiset.sum hbl_eq; have hr : resB.sum = 12 := by decide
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
  have ⟨hKB, hBd_le, hBkeep, hBdrop0, _⟩ := frob_keep_lin hbl_ge3
    (M := (4 * b.count 2 + 5 * 3 + 6 * 0 + 7 * 0 - 12) - 12 + 1) (K := 13) (by clear * - hb2_6; omega)
  have ⟨hKC, hCd_le, hCkeep, _, _⟩ := frob_keep_lin hcl_ge3
    (M := (4 * c.count 2 - 4 - (3 + 2 * 0 + 3 * 0)) - 3) (K := 11) (by clear * - hc2_6; omega)
  let bd := b_left.filter (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * 3 + 6 * 0 + 7 * 0 - 12) - 12 + 1)
  let cd := c_left.filter (fun y => ¬ y + 2 ≤ (4 * c.count 2 - 4 - (3 + 2 * 0 + 3 * 0)) - 3)
  have hbd_le_s : bd.sum + 2 * bd.card ≤ b_left.sum + 2 * b_left.card := by
    have hsp := Multiset.filter_add_not (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * 3 + 6 * 0 + 7 * 0 - 12) - 12 + 1) b_left
    have hc := congrArg Multiset.card hsp; have hs := congrArg Multiset.sum hsp
    simp only [Multiset.card_add, Multiset.sum_add] at hc hs
    change bd.card + _ = b_left.card at hc; change bd.sum + _ = b_left.sum at hs; omega
  have hcd_le_s : cd.sum + 2 * cd.card ≤ c_left.sum + 2 * c_left.card := by
    have hsp := Multiset.filter_add_not (fun y => ¬ y + 2 ≤ (4 * c.count 2 - 4 - (3 + 2 * 0 + 3 * 0)) - 3) c_left
    have hc := congrArg Multiset.card hsp; have hs := congrArg Multiset.sum hsp
    simp only [Multiset.card_add, Multiset.sum_add] at hc hs
    change cd.card + _ = c_left.card at hc; change cd.sum + _ = c_left.sum at hs; omega
  change 13 * bd.card + b_left.card ≤ (b_left.sum - 2 * b_left.card) + bd.card at hKB
  change bd.card ≤ b_left.card at hBd_le
  change 5 * (b_left.card - bd.card) ≤ (b_left.sum + 2 * b_left.card) - (bd.sum + 2 * bd.card) at hBkeep
  change bd.card = 0 → (b_left.sum + 2 * b_left.card) - (bd.sum + 2 * bd.card) = b_left.sum + 2 * b_left.card at hBdrop0
  change 11 * cd.card + c_left.card ≤ (c_left.sum - 2 * c_left.card) + cd.card at hKC
  change cd.card ≤ c_left.card at hCd_le
  change 5 * (c_left.card - cd.card) ≤ (c_left.sum + 2 * c_left.card) - (cd.sum + 2 * cd.card) at hCkeep
  have heb_ec : (d - 2 * b.card) + (d - 2 * c.card) = 2 * s := by clear * - hd hcard h2b_le h2c_le; omega
  have h2p_ub : 2 * p ≤ b.card + c.card := by clear * - hcard hpq; omega
  have hBC_e : 2 * b.card + (d - 2 * b.card) = 2 * c.card + (d - 2 * c.card) := by clear * - h2b_le h2c_le; omega
  have h2pec : 2 * p + (d - 2 * c.card) ≤ 2 * b.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
  have h2peb : 2 * p + (d - 2 * b.card) ≤ 2 * c.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
  exact realizable_frob_pp (K3 := 3) (K4 := 0) (K5 := 0) (LX := 12) (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
    (by decide) (by omega) hvl_odd hvl3 hres hvl_c (by omega) (by omega) (by omega)
    (fun X hlo hhi => frob_cov_45 (by omega) (by omega) hlo (by omega))
    (by dsimp only
        rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl]
        change _ ≤ _ + (b_left.sum + 2 * b_left.card) - (bd.sum + 2 * bd.card)
        rw [Nat.add_sub_assoc hbd_le_s]
        have hLHS : (2 * (p - 1) - (3 - 2)) + c_left.sum - 2 * c_left.card + 4 ≤ 2 * b.card + s := by
          clear_value bd cd b_left c_left resB b_n2 c_n2
          clear * - h2pec hcl_c hcl_s hcn_c hcn_s h2c_le h2cl hp8 hvl3; omega
        have hEb_ub : (b_left.sum - 2 * b_left.card) + 5 ≤ 2 * s := by
          clear_value bd cd b_left c_left resB b_n2 c_n2
          clear * - hbl_c hbl_s hbn_c hbn_s h2b_le h2bl heb_ec hEc_pos h2c_le; omega
        have hB_eq : b_left.card + b.count 2 + 4 = b.card := by
          clear_value bd cd b_left c_left resB b_n2 c_n2; clear * - hbl_c hbn_c; omega
        by_cases hk0 : bd.card = 0
        · have h0 := hBdrop0 hk0
          clear_value bd cd b_left c_left resB b_n2 c_n2
          clear * - h0 hLHS hB_eq h2bl hB_lo hs9 hs29 hb2_6; omega
        · clear_value bd cd b_left c_left resB b_n2 c_n2
          clear * - hKB hBd_le hBkeep hk0 hLHS hEb_ub hB_eq h2bl hB_lo hs9 hs29 hb2_6; omega)
    (by dsimp only
        rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl]
        change _ ≤ _ + (c_left.sum + 2 * c_left.card) - (cd.sum + 2 * cd.card)
        rw [Nat.add_sub_assoc hcd_le_s]
        have hLHS : (2 * (p - 1) + (3 - 2)) + (b_left.sum - 2 * b_left.card) + 5 ≤ 2 * c.card + s := by
          clear_value bd cd b_left c_left resB b_n2 c_n2
          clear * - h2peb hbl_c hbl_s hbn_c hbn_s h2b_le h2bl hp8; omega
        have hEc_ub : (c_left.sum - 2 * c_left.card) + 5 ≤ 2 * s := by
          clear_value bd cd b_left c_left resB b_n2 c_n2
          clear * - hcl_c hcl_s hcn_c hcn_s h2c_le h2cl hbl_c hbl_s hbn_c hbn_s h2b_le h2bl heb_ec hvl3; omega
        have hC_eq : c_left.card + c.count 2 + 1 = c.card := by
          clear_value bd cd b_left c_left resB b_n2 c_n2; clear * - hcl_c hcn_c; omega
        clear_value bd cd b_left c_left resB b_n2 c_n2
        clear * - hKC hCd_le hCkeep hLHS hEc_ub hC_eq h2cl hC_lo hs9 hs29 hc2_6; omega)

/-- Div-free bound on `(m.filter (K ≤ ·)).sum + 2 * (m.filter (K ≤ ·)).card` and `(m.filter (K ≤ ·)).card`. -/
private lemma filter_ge_bound {m : Multiset ℕ} {K : ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x) (hK3 : 3 ≤ K) :
    (K - 2) * (m.filter (K ≤ ·)).card ≤ m.sum - 2 * m.card ∧
    (m.filter (K ≤ ·)).sum + 2 * (m.filter (K ≤ ·)).card ≤ (m.sum - 2 * m.card) + 4 * (m.filter (K ≤ ·)).card := by
  have h1 : (K - 2) * (m.filter (K ≤ ·)).card ≤ m.sum - 2 * m.card :=
    multiset_filter_card_mul_le hm2 (fun _ _ hx => by omega)
  have hsp : m.filter (K ≤ ·) + m.filter (fun x => ¬ K ≤ x) = m := Multiset.filter_add_not _ m
  have hc := congrArg Multiset.card hsp; simp only [Multiset.card_add] at hc
  have hs := congrArg Multiset.sum hsp; simp only [Multiset.sum_add] at hs
  have h2 : 2 * (m.filter (fun x => ¬ K ≤ x)).card ≤ (m.filter (fun x => ¬ K ≤ x)).sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => hm2 x (Multiset.mem_filter.mp hx).1)
  have h3 : 2 * m.card ≤ m.sum := multiset_sum_ge_mul_card_comm hm2
  exact ⟨h1, by clear * - hc hs h2 h3; omega⟩

/-- Sharp `2`/`3`/`≥4` decomposition bound for `m.filter (K ≤ ·)` when `5 ≤ K`. -/
private lemma filter_ge_n23_bound {m : Multiset ℕ} {K : ℕ} (hm2 : ∀ x ∈ m, 2 ≤ x) (hK5 : 5 ≤ K) :
    let mD := m.filter (K ≤ ·)
    m.count 2 + m.count 3 + mD.card ≤ m.card ∧
    2 * m.card + (K - 4) * mD.card ≤ (m.sum - 2 * m.card) + 2 * m.count 2 + m.count 3 ∧
    mD.sum + 2 * mD.card + 2 * m.card ≤ (m.sum - 2 * m.card) + 2 * m.count 2 + m.count 3 + 6 * mD.card := by
  let m_n2 := m.filter (· ≠ 2)
  let m_ge4 := m_n2.filter (· ≠ 3)
  have hsp2 : m_n2 + Multiset.replicate (m.count 2) 2 = m := multiset_filter_add_replicate 2
  have hsp3 : m_ge4 + Multiset.replicate (m_n2.count 3) 3 = m_n2 := multiset_filter_add_replicate 3
  have hc3 : m_n2.count 3 = m.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
  have hmD_eq : m.filter (K ≤ ·) = m_ge4.filter (K ≤ ·) := by
    rw [Multiset.ext]; intro x; dsimp only [m_ge4, m_n2]; simp only [Multiset.count_filter]
    by_cases hK : K ≤ x
    · have h2 : x ≠ 2 := by clear * - hK hK5; omega
      have h3 : x ≠ 3 := by clear * - hK hK5; omega
      simp [hK, h2, h3]
    · simp [hK]
  let mD := m_ge4.filter (K ≤ ·)
  let mK := m_ge4.filter (fun x => ¬ K ≤ x)
  have hDK : mD + mK = m_ge4 := Multiset.filter_add_not _ m_ge4
  have hc2 := congrArg Multiset.card hsp2; simp only [Multiset.card_add, Multiset.card_replicate] at hc2
  have hs2 := congrArg Multiset.sum hsp2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs2
  have hc3' := congrArg Multiset.card hsp3; simp only [Multiset.card_add, Multiset.card_replicate, hc3] at hc3'
  have hs3' := congrArg Multiset.sum hsp3; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hc3] at hs3'
  have hcDK := congrArg Multiset.card hDK; simp only [Multiset.card_add] at hcDK
  have hsDK := congrArg Multiset.sum hDK; simp only [Multiset.sum_add] at hsDK
  have h4K : 4 * mK.card ≤ mK.sum := multiset_sum_ge_mul_card_comm (fun x hx => by
    rcases Multiset.mem_filter.mp (Multiset.mem_filter.mp hx).1 with ⟨h1, hne3⟩
    rcases Multiset.mem_filter.mp h1 with ⟨hxm, hne2⟩; have := hm2 x hxm; clear * - this hne2 hne3; omega)
  have hKD : K * mD.card ≤ mD.sum := multiset_sum_ge_mul_card_comm (fun x hx => (Multiset.mem_filter.mp hx).2)
  have hK4 : (K - 4) * mD.card + 4 * mD.card = K * mD.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by clear * - hK5; omega)]
  have h2m : 2 * m.card ≤ m.sum := multiset_sum_ge_mul_card_comm hm2
  dsimp only [mD] at hcDK hsDK hKD hK4
  dsimp only; rw [hmD_eq]
  exact ⟨by clear * - hc2 hc3' hcDK; omega,
    by clear * - hc2 hs2 hc3' hs3' hcDK hsDK h4K hKD hK4 h2m; omega,
    by clear * - hc2 hs2 hc3' hs3' hcDK hsDK h4K h2m; omega⟩

/-- Universal `Mod5_b2ge2` call when `2 ≤ b2 ≤ 5`, `5 ≤ b3`, `5 ≤ c2`, `8 ≤ p ≤ q`, `9 ≤ s ≤ 29`. -/
private lemma call_mod5_b2_2to5 {d p q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hs29 : s ≤ 29) (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hC_lo : s + 2 ≤ c.card)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (_hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_2 : 2 ≤ b.count 2) (hb2_5 : b.count 2 ≤ 5) (hb3_5 : 5 ≤ b.count 3) (hc2_5 : 5 ≤ c.count 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEc_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  let b_n2 := b.filter (· ≠ 2)
  let b_ge4 := b_n2.filter (· ≠ 3)
  let c_n2 := c.filter (· ≠ 2)
  have hsp_b2 : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_b3 : b_ge4 + Multiset.replicate (b_n2.count 3) 3 = b_n2 := multiset_filter_add_replicate 3
  have hb_c3 : b_n2.count 3 = b.count 3 := Multiset.count_filter_of_pos (p := (· ≠ 2)) (by decide)
  have hsp_c2 : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hbn_c : b_n2.card + b.count 2 = b.card := by
    have := congrArg Multiset.card hsp_b2; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hbn_s : b_n2.sum + 2 * b.count 2 = d := by
    have := congrArg Multiset.sum hsp_b2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; clear * - this; omega
  have hb4_c : b_ge4.card + b.count 3 = b_n2.card := by
    have := congrArg Multiset.card hsp_b3; simp only [Multiset.card_add, Multiset.card_replicate, hb_c3] at this; exact this
  have hb4_s : b_ge4.sum + 3 * b.count 3 = b_n2.sum := by
    have := congrArg Multiset.sum hsp_b3; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hb_c3] at this; clear * - this; omega
  have hcn_c : c_n2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hsp_c2; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hcn_s : c_n2.sum + 2 * c.count 2 = d := by
    have := congrArg Multiset.sum hsp_c2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at this; clear * - this; omega
  have hb4_ge4 : ∀ x ∈ b_ge4, 4 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp hx with ⟨h1, hne3⟩
    rcases Multiset.mem_filter.mp h1 with ⟨hxb, hne2⟩; have h := hb2 x hxb; clear * - h hne2 hne3; omega
  have hcn_ge3 : ∀ y ∈ c_n2, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp hy with ⟨hyc, hne2⟩; have h := hc2 y hyc; clear * - h hne2; omega
  have h4_bge4 : 4 * b_ge4.card ≤ b_ge4.sum := multiset_sum_ge_mul_card_comm hb4_ge4
  have h3_cn2 : 3 * c_n2.card ≤ c_n2.sum := multiset_sum_ge_mul_card_comm hcn_ge3
  -- Exact `b_drop = b.filter (5 * b3 - 16 ≤ ·) = b_ge4.filter (5 * b3 - 16 ≤ ·)`
  have hbdrop_eq : b.filter (fun x => 5 * b.count 3 - 16 ≤ x) = b_ge4.filter (fun x => 5 * b.count 3 - 16 ≤ x) := by
    rw [Multiset.ext]; intro x; dsimp only [b_ge4, b_n2]; simp only [Multiset.count_filter]
    by_cases h5 : 5 * b.count 3 - 16 ≤ x
    · have hne2 : x ≠ 2 := by clear * - h5 hb3_5; omega
      have hne3 : x ≠ 3 := by clear * - h5 hb3_5; omega
      simp [h5, hne2, hne3]
    · simp [h5]
  have hcdrop_eq : c.filter (fun y => 5 * c.count 2 - 17 ≤ y) = c_n2.filter (fun y => 5 * c.count 2 - 17 ≤ y) := by
    rw [Multiset.ext]; intro y; dsimp only [c_n2]; simp only [Multiset.count_filter]
    by_cases h5 : 5 * c.count 2 - 17 ≤ y
    · have hne2 : y ≠ 2 := by clear * - h5 hc2_5; omega
      simp [h5, hne2]
    · simp [h5]
  let bD := b_ge4.filter (fun x => 5 * b.count 3 - 16 ≤ x)
  let bK := b_ge4.filter (fun x => ¬ 5 * b.count 3 - 16 ≤ x)
  have hbDK_sp : bD + bK = b_ge4 := Multiset.filter_add_not _ b_ge4
  have hbDK_c : bD.card + bK.card = b_ge4.card := by
    have := congrArg Multiset.card hbDK_sp; simp only [Multiset.card_add] at this; exact this
  have hbDK_s : bD.sum + bK.sum = b_ge4.sum := by
    have := congrArg Multiset.sum hbDK_sp; simp only [Multiset.sum_add] at this; exact this
  have h4_bK : 4 * bK.card ≤ bK.sum := multiset_sum_ge_mul_card_comm (fun x hx => hb4_ge4 x (Multiset.mem_filter.mp hx).1)
  have hB_D_mul : (5 * b.count 3 - 16) * bD.card ≤ bD.sum :=
    multiset_sum_ge_mul_card_comm (fun x hx => (Multiset.mem_filter.mp hx).2)
  have hB_D_lin : (b.count 3 = 5 → 9 * bD.card ≤ bD.sum) ∧ (6 ≤ b.count 3 → 14 * bD.card ≤ bD.sum) :=
    ⟨fun h => le_trans (Nat.mul_le_mul_right _ (by clear * - h; omega)) hB_D_mul,
     fun h => le_trans (Nat.mul_le_mul_right _ (by clear * - h; omega)) hB_D_mul⟩
  let cD := c_n2.filter (fun y => 5 * c.count 2 - 17 ≤ y)
  let cK := c_n2.filter (fun y => ¬ 5 * c.count 2 - 17 ≤ y)
  have hcDK_sp : cD + cK = c_n2 := Multiset.filter_add_not _ c_n2
  have hcDK_c : cD.card + cK.card = c_n2.card := by
    have := congrArg Multiset.card hcDK_sp; simp only [Multiset.card_add] at this; exact this
  have hcDK_s : cD.sum + cK.sum = c_n2.sum := by
    have := congrArg Multiset.sum hcDK_sp; simp only [Multiset.sum_add] at this; exact this
  have h3_cK : 3 * cK.card ≤ cK.sum := multiset_sum_ge_mul_card_comm (fun y hy => hcn_ge3 y (Multiset.mem_filter.mp hy).1)
  have hC_D_mul : (5 * c.count 2 - 17) * cD.card ≤ cD.sum :=
    multiset_sum_ge_mul_card_comm (fun y hy => (Multiset.mem_filter.mp hy).2)
  have hC_D_lin : (c.count 2 = 5 → 8 * cD.card ≤ cD.sum) ∧ (6 ≤ c.count 2 → 13 * cD.card ≤ cD.sum) :=
    ⟨fun h => le_trans (Nat.mul_le_mul_right _ (by clear * - h; omega)) hC_D_mul,
     fun h => le_trans (Nat.mul_le_mul_right _ (by clear * - h; omega)) hC_D_mul⟩
  obtain ⟨mb, hmb_def⟩ : ∃ mb : ℕ, mb = min (b.count 2 - 2) ((2 * p - 11) / 4) := ⟨_, rfl⟩
  have hmb_cases : (mb + 2 = b.count 2) ∨ (p ≤ 11 ∧ 2 * p ≤ 4 * mb + 14 ∧ mb + 2 ≤ b.count 2) := by
    clear * - hmb_def hp8 hb2_2 hb2_5; omega
  obtain ⟨eb, heb_def⟩ : ∃ eb : ℕ, eb = d - 2 * b.card := ⟨_, rfl⟩
  obtain ⟨ec, hec_def⟩ : ∃ ec : ℕ, ec = d - 2 * c.card := ⟨_, rfl⟩
  have heb_ec : eb + ec = 2 * s := by clear * - heb_def hec_def hd hcard h2b_le h2c_le; omega
  have hec_pos : 1 ≤ ec := by clear * - hec_def hEc_pos h2c_le; omega
  have hdiff_BC : 2 * b.card + eb = 2 * c.card + ec := by clear * - heb_def hec_def h2b_le h2c_le; omega
  have hB_ge : b.count 2 + b.count 3 + b_ge4.card = b.card := by clear * - hbn_c hb4_c; omega
  have heb_eq : b.count 3 + (b_ge4.sum - 2 * b_ge4.card) = eb := by
    clear * - heb_def hbn_c hbn_s hb4_c hb4_s h4_bge4 h2b_le; omega
  have hC_ge : c.count 2 + c_n2.card = c.card := by clear * - hcn_c; omega
  have hec_eq : c_n2.sum - 2 * c_n2.card = ec := by
    clear * - hec_def hcn_c hcn_s h3_cn2 h2c_le; omega
  have hsupC_ok : 3 * p + (d - 2 * b.card) + 10 + 5 * cD.card ≤ 5 * c.card + mb := by
    rw [← heb_def]
    have hcD_bound : 5 * cD.card + c_n2.card ≤ ec ∧ (6 ≤ c.count 2 → 10 * cD.card + c_n2.card ≤ ec) := by
      have h1 : cD.card + cK.card = c_n2.card := hcDK_c
      have h2 : cD.sum + cK.sum = ec + 2 * c_n2.card := by clear * - hcDK_s hec_eq h3_cn2; omega
      refine ⟨?_, fun hc6 => ?_⟩
      · have h8 : 8 * cD.card ≤ cD.sum := by
          by_cases hc5 : c.count 2 = 5
          · exact hC_D_lin.1 hc5
          · have h := hC_D_lin.2 (by clear * - hc2_5 hc5; omega); clear * - h; omega
        clear * - h1 h2 h3_cK h8; omega
      · have h13 := hC_D_lin.2 hc6
        clear * - h1 h2 h3_cK h13; omega
    have hB_eb : b.count 3 + 2 * b_ge4.card ≤ eb := by clear * - heb_eq h4_bge4; omega
    have hB_ub : b.card ≤ eb + b.count 2 := by clear * - hB_ge hB_eb; omega
    have heb5 : 5 ≤ eb := by clear * - hB_eb hb3_5; omega
    have h2p_le : 2 * p ≤ b.card + c.card := by clear * - hcard hpq; omega
    have h4p_le : 4 * p + eb ≤ 4 * c.card + ec := by clear * - h2p_le hdiff_BC; omega
    have h2B_le : 2 * b.card ≤ eb + 2 * b.count 2 + b.count 3 := by clear * - hB_ge hB_eb; omega
    have h2C_lb : 2 * s + 4 + eb ≤ 2 * c.card + ec := by clear * - hdiff_BC hB_lo; omega
    have hcn_pos : 1 ≤ c_n2.card := by
      by_contra h0
      have hc0 : c_n2.card = 0 := by clear * - h0; omega
      have hs0 : c_n2.sum = 0 := by rw [Multiset.card_eq_zero.mp hc0]; rfl
      clear * - hec_eq hec_pos hc0 hs0; omega
    have hcD5 := hcD_bound.1
    rcases hmb_cases with hme | ⟨hp11, hml, _⟩
    · by_cases hc5 : c.count 2 = 5
      · have h5cD : 5 * cD.card + c.card ≤ ec + 5 := by clear * - hc5 hcD5 hC_ge; omega
        clear * - hme h5cD hdiff_BC h2p_le hB_lo hB_ub heb5 heb_ec hec_pos hC_lo hp8 hs9 hs29 hb2_2 hb2_5; omega
      · have hc10 := hcD_bound.2 (by clear * - hc2_5 hc5; omega)
        have h10cD : 10 * cD.card + 1 ≤ ec := by clear * - hc10 hcn_pos; omega
        by_cases hcD0 : cD.card = 0
        · clear * - hcD0 hme hdiff_BC h2p_le hB_lo hB_ub heb5 heb_ec hec_pos hC_lo hp8 hs9 hs29 hb2_2 hb2_5; omega
        · clear * - hcD0 hme h10cD hdiff_BC h2p_le hB_lo hB_ub heb5 heb_ec hec_pos hC_lo hp8 hs9 hs29 hb2_2 hb2_5; omega
    · by_cases hc5 : c.count 2 = 5
      · have h5cD : 5 * cD.card + c.card ≤ ec + 5 := by clear * - hc5 hcD5 hC_ge; omega
        clear * - hp11 hml h5cD h4p_le h2C_lb heb5 heb_ec hec_pos hC_lo hp8 hs9 hs29; omega
      · have hc10 := hcD_bound.2 (by clear * - hc2_5 hc5; omega)
        have h10cD : 10 * cD.card + 1 ≤ ec := by clear * - hc10 hcn_pos; omega
        clear * - hp11 hml h10cD h4p_le h2C_lb heb5 heb_ec hec_pos hC_lo hp8 hs9 hs29; omega
  by_cases hsupB_ok : 4 * (b.count 2 - mb) + 5 + bD.sum + 2 * bD.card ≤ 2 * q
  · exact realizable_mod5_b2ge2 (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hcgcd hb2 hc2 hb2_2 hb3_5 hc2_5
      (by dsimp only; rw [← hmb_def, hbdrop_eq]; exact hsupB_ok)
      (by dsimp only; rw [← hmb_def, hcdrop_eq]; exact hsupC_ok)
  · -- The unique residual point `s = 10, p = 16, q = 17, b2 = 5, b3 = 5, B = 12, C = 21, eb = 19, ec = 1, bD.card = 2`:
    -- Here `b = {2^5, 3^5, 9, 9}`, `c = {2^20, 3}`, solved directly by `realizable_frob_pp (K3 = 3, LX = 12)`!
    have hmb_le_b2 : mb + 2 ≤ b.count 2 := by clear * - hmb_def hb2_2; omega
    have hnotB : 2 * q + 1 + 4 * mb ≤ 4 * b.count 2 + 5 + bD.sum + 2 * bD.card := by
      clear * - hsupB_ok hmb_le_b2; omega
    have hbD_le_bge4 : bD.card ≤ b_ge4.card := by clear * - hbDK_c; omega
    have hDsum_lin : bD.sum + 2 * bD.card + b.count 3 + 2 * b_ge4.card ≤ eb + 6 * bD.card := by
      clear * - hbDK_c hbDK_s h4_bK heb_eq h4_bge4; omega
    have h4q_ge : 4 * b.card + eb ≤ 4 * q + ec := by
      have h1 : b.card + c.card ≤ 2 * q := by clear * - hcard hpq; omega
      clear * - h1 hdiff_BC; omega
    have hD_pos : 1 ≤ bD.card := by
      by_contra h0
      have hDc0 : bD.card = 0 := by clear * - h0; omega
      have hDs0 : bD.sum = 0 := by rw [Multiset.card_eq_zero.mp hDc0]; rfl
      have hq_lo : s + 2 ≤ q := by clear * - hcard hB_lo hC_lo hpq; omega
      rcases hmb_cases with hmb | ⟨hp11, hmb_lo, _⟩
      · clear * - hnotB hDc0 hDs0 hmb hq_lo hs9; omega
      · have hq_lo2 : 2 * s + 4 ≤ p + q := by clear * - hcard hB_lo hC_lo; omega
        clear * - hnotB hDc0 hDs0 hp11 hmb_lo hq_lo2 hs9 hb2_5; omega
    have hstep4_gen : 4 * b.count 2 + 4 * b.count 3 + 8 * b_ge4.card + 8 * mb + 2 + 2 * b.count 3 ≤
        2 * s + 8 * b.count 2 + 12 * bD.card + 10 := by
      clear * - hnotB hDsum_lin h4q_ge hB_ge heb_ec; omega
    have h2s_ub : 2 * s + 4 ≤ 2 * b.count 2 + 2 * b.count 3 + 2 * b_ge4.card := by
      clear * - hB_lo hB_ge; omega
    have hb3_e5 : b.count 3 = 5 := by
      by_contra hne
      have h14 := hB_D_lin.2 (by clear * - hb3_5 hne; omega)
      have h6 : 10 * bD.card + 2 * b_ge4.card + b.count 3 ≤ eb := by
        clear * - h14 hbDK_c hbDK_s h4_bK heb_eq h4_bge4; omega
      have h6s : 10 * bD.card + 2 * b_ge4.card + b.count 3 + 1 ≤ 2 * s := by
        clear * - h6 heb_ec hec_pos; omega
      -- From `h6s` and `h2s_ub`: `10 * bD.card + 5 ≤ 2 * b2 + b3`
      have hbD_le : 10 * bD.card + 5 ≤ 2 * b.count 2 + b.count 3 := by clear * - h6s h2s_ub; omega
      rcases hmb_cases with hmb | ⟨hp11, hmb_lo, _⟩
      · -- `mb + 2 = b2` ⇒ `4 * b2 + 6 * b3 + 8 * b_ge4.card ≤ 2 * s + 12 * bD.card + 24`
        have hA : 4 * b.count 2 + 6 * b.count 3 + 8 * b_ge4.card ≤ 2 * s + 12 * bD.card + 24 := by
          clear * - hstep4_gen hmb; omega
        clear * - hA h6s h2s_ub hbD_le hD_pos hbD_le_bge4 hb2_5 hb3_5 hne hs9; omega
      · -- `p ≤ 11`: use `2 * p + 2 * q + ec = 4 * b.card + eb`
        have h2pq : 2 * p + 2 * q + ec = 4 * b.card + eb := by clear * - hcard hdiff_BC; omega
        have hB_not : 2 * q + 1 + 4 * mb + b.count 3 + 2 * b_ge4.card ≤ 4 * b.count 2 + 5 + eb + 6 * bD.card := by
          clear * - hnotB hDsum_lin; omega
        clear * - hB_not h2pq hB_lo hB_ge hp11 hmb_lo h6 heb_ec hec_pos h2s_ub hD_pos hbD_le_bge4 hb2_5 hb3_5 hne hs9; omega
    have h5 : 5 * bD.card + 2 * b_ge4.card + 5 ≤ eb := by
      have h9 := hB_D_lin.1 hb3_e5
      clear * - h9 hbDK_c hbDK_s h4_bK heb_eq h4_bge4 hb3_e5; omega
    have h5s : 5 * bD.card + 2 * b_ge4.card + 6 ≤ 2 * s := by clear * - h5 heb_ec hec_pos; omega
    have hbD_le2 : bD.card ≤ 2 := by clear * - h5s h2s_ub hb3_e5 hb2_5; omega
    have hmb_eq_b2 : mb + 2 = b.count 2 := by
      rcases hmb_cases with hmb | ⟨hp11, hmb_lo, _⟩
      · exact hmb
      · exfalso
        have h2pq : 2 * p + 2 * q + ec = 4 * b.card + eb := by clear * - hcard hdiff_BC; omega
        have hB_not : 2 * q + 1 + 4 * mb + 5 + 2 * b_ge4.card ≤ 4 * b.count 2 + 5 + eb + 6 * bD.card := by
          clear * - hnotB hDsum_lin hb3_e5; omega
        clear * - hB_not h2pq hB_lo hB_ge hp11 hmb_lo h5 heb_ec hec_pos h2s_ub hD_pos hbD_le2 hbD_le_bge4 hb2_5 hb3_e5 hs9; omega
    have hstep4 : 4 * b.count 2 + 6 + 8 * b_ge4.card ≤ 2 * s + 12 * bD.card := by
      clear * - hstep4_gen hmb_eq_b2 hb3_e5; omega
    have hbDc2 : bD.card = 2 := by
      clear * - hstep4 h5s h2s_ub hD_pos hbD_le2 hb2_5 hb3_e5 hs9; omega
    have hb2_e5 : b.count 2 = 5 := by
      clear * - h5s h2s_ub hbDc2 hb2_5 hb3_e5; omega
    have hb4c_eq : b_ge4.card + 8 = s := by
      clear * - h5s h2s_ub hbDc2 hb2_e5 hb3_e5; omega
    have hs10 : s = 10 := by
      clear * - hstep4 hb4c_eq hbDc2 hb2_e5 hbD_le_bge4 hs9; omega
    have hb4c2 : b_ge4.card = 2 := by clear * - hb4c_eq hs10; omega
    have hB12 : b.card = 12 := by clear * - hB_ge hb2_e5 hb3_e5 hb4c2; omega
    have heb19 : eb = 19 := by clear * - h5 hbDc2 hb4c2 heb_ec hec_pos hs10; omega
    have hec1 : ec = 1 := by clear * - heb_ec hs10 heb19; omega
    have hC21 : c.card = 21 := by clear * - hdiff_BC hB12 heb19 hec1; omega
    have hp16 : p = 16 := by
      have hB_sum_ub : 2 * q + 1 + 2 * b_ge4.card ≤ eb + 6 * bD.card + 8 := by
        clear * - hnotB hDsum_lin hmb_eq_b2 hb3_e5; omega
      clear * - hB_sum_ub hbDc2 hb4c2 hB12 hC21 heb19 hcard hpq; omega
    have hq17 : q = 17 := by clear * - hcard hB12 hC21 hp16; omega
    have hcn1 : c_n2.card = 1 := by
      by_cases h0 : c_n2.card = 0
      · have hs0 : c_n2.sum = 0 := by rw [Multiset.card_eq_zero.mp h0]; rfl
        clear * - hec_eq hec1 h0 hs0; omega
      · clear * - hec_eq hec1 h3_cn2 h0; omega
    have hcns3 : c_n2.sum = 3 := by clear * - hec_eq hec1 hcn1 h3_cn2; omega
    have hc2_20 : c.count 2 = 20 := by clear * - hcn_c hcn1 hC21; omega
    have hb4s18 : b_ge4.sum = 18 := by clear * - heb_eq heb19 hb3_e5 hb4c2 h4_bge4; omega
    have hbDs18 : bD.sum = 18 := by
      have hbK0 : bK = 0 := Multiset.card_eq_zero.mp (by clear * - hbDK_c hb4c2 hbDc2; omega)
      rw [hbK0, Multiset.sum_zero, add_zero] at hbDK_s; clear * - hbDK_s hb4s18; omega
    have hc_n2_eq : c_n2 = {3} := by
      rcases Multiset.card_eq_one.mp hcn1 with ⟨y, hy⟩
      have hy3 : y = 3 := by rw [hy] at hcns3; simpa using hcns3
      rw [hy, hy3]
    have h3c : 3 ∈ c := (Multiset.mem_filter.mp (hc_n2_eq.symm ▸ Multiset.mem_singleton_self 3)).1
    have hbK0 : bK = 0 := Multiset.card_eq_zero.mp (by clear * - hbDK_c hb4c2 hbDc2; omega)
    have hbD_eq_bge4 : bD = b_ge4 := by rw [hbK0, add_zero] at hbDK_sp; exact hbDK_sp
    have hbge4_le9 : ∀ x ∈ b_ge4, x ≤ 9 := fun x hx => by
      have hx_bD : x ∈ bD := hbD_eq_bge4.symm ▸ hx
      have hce := Multiset.cons_erase hx_bD
      have hc1 := congrArg Multiset.card hce; simp only [Multiset.card_cons] at hc1
      have hs1 := congrArg Multiset.sum hce; simp only [Multiset.sum_cons] at hs1
      have h9r : 9 * (bD.erase x).card ≤ (bD.erase x).sum :=
        multiset_sum_ge_mul_card_comm (fun z hz => by
          have hz' := (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hz)).2
          clear * - hz' hb3_e5; omega)
      clear * - hc1 hs1 h9r hbDc2 hbDs18; omega
    let resB : Multiset ℕ := 3 ::ₘ (Multiset.replicate 3 3 + Multiset.replicate 0 4 + Multiset.replicate 0 5)
    have hres_eq : resB = Multiset.replicate 4 3 := by decide
    have hres : resB ≤ b_n2 := by
      rw [hres_eq, ← Multiset.le_count_iff_replicate_le, hb_c3]; clear * - hb3_e5; omega
    let b_left := b_n2 - resB
    have hbl_eq : b_left + resB = b_n2 := tsub_add_cancel_of_le hres
    have hbl_c : b_left.card + 4 = b_n2.card := by
      have h := congrArg Multiset.card hbl_eq; rw [hres_eq] at h; simp only [Multiset.card_add, Multiset.card_replicate] at h; clear * - h; omega
    have hbl_s : b_left.sum + 12 = b_n2.sum := by
      have h := congrArg Multiset.sum hbl_eq; rw [hres_eq] at h; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h; clear * - h; omega
    have hbd0 : b_left.filter (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * 3 + 6 * 0 + 7 * 0 - 12) - 12 + 1) = 0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => by
        have hx_n2 : x ∈ b_n2 := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
        by_cases hx3 : x = 3
        · clear * - hx3 hb2_e5; omega
        · have hx4 : x ∈ b_ge4 := Multiset.mem_filter.mpr ⟨hx_n2, hx3⟩
          have h9 := hbge4_le9 x hx4; clear * - h9 hb2_e5; omega)
    have hcl0 : c_n2.erase 3 = 0 := by rw [hc_n2_eq]; decide
    exact realizable_frob_pp (K3 := 3) (K4 := 0) (K5 := 0) (LX := 12)
      (by clear * - hp16; omega) (by clear * - hq17; omega) hd hcard hbsum hcsum hb2 hc2
      (by decide) (by decide) (by decide) (by decide) hres h3c
      (by clear * - hb2_e5; omega) (by clear * - hc2_20; omega) (by clear * - hp16; omega)
      (fun X hlo hhi => frob_cov_45 (by clear * - hb2_e5; omega) (by decide) hlo (by clear * - hhi; omega))
      (by dsimp only; rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase 3 = 0 from hcl0, hbd0]
          simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero, tsub_zero]
          clear * - hbl_c hbl_s hbn_c hbn_s hB12 hb2_e5 hp16 hd hq17 hs10; omega)
      (by dsimp only; rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase 3 = 0 from hcl0]
          simp only [Multiset.filter_zero, Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero, tsub_zero]
          clear * - hbl_c hbl_s hbn_c hbn_s hB12 hb2_e5 hc2_20 hp16 hd hq17 hs10; omega)

/-- Branch 1 (`5 ≤ b.count 3 ∧ 5 ≤ c.count 3`, `9 ≤ s ≤ 29`, `8 ≤ p ≤ q`). -/
private lemma h2_s_ge9_b1 {d p q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hs29 : s ≤ 29) (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hc2_ge3 : 3 ≤ c.count 2)
    (hb3_5 : 5 ≤ b.count 3) (hc3_5 : 5 ≤ c.count 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEb_pos : 2 * b.card + 1 ≤ d := hbsum ▸ sum_ge_two_card_add_one hb2 hbgcd
  have hEc_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  have hEc_le_s : d - 2 * c.card ≤ s := by clear * - hd hcard hBC h2b_le h2c_le; omega
  have hC_lo : s + 2 ≤ c.card := by omega
  by_cases h66 : 6 ≤ b.count 2 ∧ 6 ≤ c.count 2
  · exact call_frob45_ge6 hs9 hs29 hp8 hpq hd hB_lo hC_lo hcard hbsum hcsum hbgcd hcgcd hb2 hc2
      h66.1 h66.2 (by omega)
  · by_cases h5c : 5 ≤ b.count 2 ∧ c.count 2 ≤ 5
    · exact realizable_swap_bc (call_mod5_b2_2to5 hs9 hs29 hp8 hpq hd hC_lo hB_lo (by omega) hcsum hbsum
        hcgcd hbgcd hc2 hb2 (by omega) h5c.2 hc3_5 h5c.1)
    · by_cases h25 : 2 ≤ b.count 2 ∧ b.count 2 ≤ 5 ∧ 5 ≤ c.count 2
      · exact call_mod5_b2_2to5 hs9 hs29 hp8 hpq hd hB_lo hC_lo hcard hbsum hcsum hbgcd hcgcd hb2 hc2
          h25.1 h25.2.1 hb3_5 h25.2.2
      · by_cases hb1_mod5 : b.count 2 = 1 ∧ 6 ≤ b.count 3 ∧ 6 ≤ c.count 2
        · rcases exists_max_odd hc2 hcgcd with ⟨vl, hvl_odd, hvl3, hvl_c, _⟩
          have h3_crem : 3 ∈ (c.filter (· ≠ 2)).erase vl := by
            rw [← Multiset.count_pos]
            have hc3n : (c.filter (· ≠ 2)).count 3 = c.count 3 := Multiset.count_filter_of_pos (by decide)
            by_cases hv3 : vl = 3
            · rw [hv3, Multiset.count_erase_self, hc3n]; omega
            · rw [Multiset.count_erase_of_ne (Ne.symm hv3), hc3n]; omega
          have ⟨hB0, hB1, hB2⟩ := filter_ge_n23_bound (K := 5 * b.count 3 - 14) hb2 (by clear * - hb1_mod5; omega)
          have ⟨hC0, hC1, _⟩ := filter_ge_n23_bound (K := 5 * c.count 2 - 20) hc2 (by clear * - hb1_mod5; omega)
          rw [hbsum] at hB1 hB2; rw [hcsum] at hC1
          have hB1' : 2 * b.card + 12 * (b.filter (5 * b.count 3 - 14 ≤ ·)).card ≤
              (d - 2 * b.card) + 2 * b.count 2 + b.count 3 :=
            le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by clear * - hb1_mod5; omega)) _) hB1
          have hC1' : 2 * c.card + 6 * (c.filter (5 * c.count 2 - 20 ≤ ·)).card ≤
              (d - 2 * c.card) + 2 * c.count 2 + c.count 3 :=
            le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by clear * - hb1_mod5; omega)) _) hC1
          have hC_ge : c.count 2 + c.count 3 ≤ c.card := by clear * - hC0; omega
          have hB_eb : b.card ≤ b.count 2 + (d - 2 * b.card) := by clear * - hB0 hB1; omega
          exact realizable_mod5_b2eq1_tog (t := 3) (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hcgcd hb2 hc2
            hb2_pos hb1_mod5.2.1 (by clear * - hb1_mod5; omega) (Or.inl rfl) ⟨vl, hvl_c, hvl_odd, hvl3, h3_crem⟩
            (by clear * - hB0 hB1' hB2 h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb1_mod5; omega)
            (by clear * - hC0 hC1' hC_ge hB_eb h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb1_mod5 hc3_5; omega)
        · -- Remaining in Branch 1: `(2 ≤ b2 ≤ 4 ∧ c2 ≤ 4)` OR `(b2 = 1 ∧ (b3 = 5 ∨ c2 ≤ 5))`: `realizable_frob6_pp`!
          have hb_dec := decomp_2345 hb2; rw [hbsum] at hb_dec
          have hc_dec := decomp_2345 hc2; rw [hcsum] at hc_dec
          obtain ⟨eb, heb_def⟩ : ∃ eb : ℕ, eb = d - 2 * b.card := ⟨_, rfl⟩
          obtain ⟨ec, hec_def⟩ : ∃ ec : ℕ, ec = d - 2 * c.card := ⟨_, rfl⟩
          have heb_ec : eb + ec = 2 * s := by clear * - heb_def hec_def hd hcard h2b_le h2c_le; omega
          have hec_pos : 1 ≤ ec := by clear * - hec_def hEc_pos h2c_le; omega
          have hB_e : b.card + b.count 4 + 2 * (b.filter (5 ≤ ·)).card + ((b.filter (5 ≤ ·)).map (· - 5)).sum = b.count 2 + eb := by
            clear * - hb_dec heb_def h2b_le; omega
          have hC_e : c.card + c.count 4 + 2 * (c.filter (5 ≤ ·)).card + ((c.filter (5 ≤ ·)).map (· - 5)).sum = c.count 2 + ec := by
            clear * - hc_dec hec_def h2c_le; omega
          have hbud : b.count 4 + c.count 4 + 2 * (b.filter (5 ≤ ·)).card + 2 * (c.filter (5 ≤ ·)).card +
              ((b.filter (5 ≤ ·)).map (· - 5)).sum + ((c.filter (5 ≤ ·)).map (· - 5)).sum + 4 ≤ b.count 2 + c.count 2 := by
            clear * - hB_e hC_e heb_ec hB_lo hC_lo; omega
          by_cases hb2_ge2 : 2 ≤ b.count 2
          · have hb2_le4 : b.count 2 ≤ 4 := by clear * - h66 h5c h25 hb2_ge2; omega
            have hc2_le4 : c.count 2 ≤ 4 := by clear * - h66 h5c h25 hb2_ge2; omega
            obtain ⟨mc, hmc_def⟩ : ∃ mc : ℕ, mc = min (c.count 2 - 3) ((3 * p - 17) / 5) := ⟨_, rfl⟩
            obtain ⟨mb, hmb_def⟩ : ∃ mb : ℕ, mb = min (b.count 2 - 2) ((3 * p - 14 - mc) / 5) := ⟨_, rfl⟩
            have hmc_val : mc = c.count 2 - 3 := by clear * - hmc_def hc2_le4 hp8; omega
            have hmb_le : mb ≤ b.count 2 - 2 := by clear * - hmb_def; omega
            have hmb_p : 5 * mb + mc + 14 ≤ 3 * p := by clear * - hmb_def hmc_val hc2_le4 hp8; omega
            have hmb_ge : mb = b.count 2 - 2 ∨ (mb = 1 ∧ b.count 2 = 4 ∧ c.count 2 = 4 ∧ p = 8) := by
              clear * - hmb_def hmc_val hb2_le4 hc2_le4 hp8; omega
            have hstepB : ∀ x ∈ b, 4 ≤ x → x + 3 ≤ 6 * b.count 3 - 15 := fun x hxb hx4 => by
              by_cases hx5 : 5 ≤ x
              · have hle := elem_le_of_E5 hxb hx5
                have h5p : 1 ≤ (b.filter (5 ≤ ·)).card :=
                  Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hxb, hx5⟩))
                clear * - hle h5p hbud hb2_le4 hc2_le4 hb3_5; omega
              · clear * - hx4 hx5 hb3_5; omega
            have hstepC : ∀ y ∈ c, 4 ≤ y → y + 3 ≤ 6 * c.count 3 - 20 := fun y hyc hy4 => by
              by_cases hy5 : 5 ≤ y
              · have hle := elem_le_of_E5 hyc hy5
                have h5p : 1 ≤ (c.filter (5 ≤ ·)).card :=
                  Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hyc, hy5⟩))
                clear * - hle h5p hbud hb2_le4 hc2_le4 hc3_5; omega
              · clear * - hy4 hy5 hc3_5; omega
            exact realizable_frob6_pp (mb := mb) (mc := mc) hp8 (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hb2 hc2 hb3_5 hc3_5
              (Or.inl ⟨by clear * - hmb_le hb2_ge2; omega, by clear * - hmc_val hc2_ge3; omega,
                by clear * - hmb_p hp8; omega,
                by clear * - hmb_le hmc_val hb2_le4 hc2_le4 hp8; omega, hstepB, hstepC⟩)
              (by rcases hmb_ge with hme | ⟨hmb1, hb4, hc4, hp8e⟩
                  · clear * - hme hmc_val hb2_ge2 hc2_ge3 hB_lo hC_lo hcard hpq hs9; omega
                  · clear * - hmb1 hb4 hc4 hp8e hmc_val hB_lo hC_lo hcard hpq hs9; omega)
              (by rcases hmb_ge with hme | ⟨hmb1, hb4, hc4, hp8e⟩
                  · clear * - hme hmc_val hb2_ge2 hc2_ge3 hB_lo hC_lo hcard hpq hs9; omega
                  · clear * - hmb1 hb4 hc4 hp8e hmc_val hB_lo hC_lo hcard hpq hs9; omega)
          · have hb2_eq1 : b.count 2 = 1 := by clear * - hb2_pos hb2_ge2; omega
            have h2BC_e : 2 * b.card + eb = 2 * c.card + ec := by clear * - heb_def hec_def h2b_le h2c_le; omega
            -- `b2 = 1` implies `eb ≥ B - 1 ≥ s + 1 > s ≥ ec`, so `C ≥ B + 1 ≥ s + 3`, and `b3 = 5` is impossible since `c3 ≥ 5`!
            have hC_ge3 : s + 3 ≤ c.card := by clear * - hB_e h2BC_e heb_ec hB_lo hb2_eq1; omega
            have hbud5 : b.count 4 + c.count 4 + 2 * (b.filter (5 ≤ ·)).card + 2 * (c.filter (5 ≤ ·)).card +
                ((b.filter (5 ≤ ·)).map (· - 5)).sum + ((c.filter (5 ≤ ·)).map (· - 5)).sum + 5 ≤ b.count 2 + c.count 2 := by
              clear * - hB_e hC_e heb_ec hB_lo hC_ge3; omega
            have hc2_ge4 : 4 ≤ c.count 2 := by clear * - hbud5 hb2_eq1; omega
            have hb3_ge6 : 6 ≤ b.count 3 := by
              by_contra hlt
              have hb35 : b.count 3 = 5 := by clear * - hb3_5 hlt; omega
              have heb_lb : 2 * b.card - 7 ≤ eb := by clear * - hb_dec heb_def h2b_le hb2_eq1 hb35; omega
              have hec_lb : 5 ≤ ec := by clear * - hc_dec hec_def h2c_le hc3_5; omega
              clear * - heb_lb hec_lb heb_ec hB_lo; omega
            have hc2_le5 : c.count 2 ≤ 5 := by clear * - hb1_mod5 hb2_eq1 hb3_ge6; omega
            have hc3_ge6 : 6 ≤ c.count 3 := by
              have hC_s : c.count 2 + c.count 3 + c.count 4 + (c.filter (5 ≤ ·)).card = c.card := hc_dec.1
              clear * - hC_s hbud5 hb2_eq1 hc2_le5 hC_ge3 hs9; omega
            obtain ⟨mc, hmc_def⟩ : ∃ mc : ℕ, mc = min (c.count 2 - 4) ((3 * p - 22) / 5) := ⟨_, rfl⟩
            have hmc_le : mc ≤ c.count 2 - 4 := by clear * - hmc_def; omega
            have hmc_p : 5 * mc + 22 ≤ 3 * p := by clear * - hmc_def hp8; omega
            have hstepB : ∀ x ∈ b, 4 ≤ x → x + 3 ≤ 6 * b.count 3 - 10 := fun x hxb hx4 => by
              by_cases hx5 : 5 ≤ x
              · exfalso
                have h5p : 1 ≤ (b.filter (5 ≤ ·)).card :=
                  Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hxb, hx5⟩))
                clear * - h5p hbud5 hb2_eq1 hc2_le5; omega
              · clear * - hx4 hx5 hb3_ge6; omega
            have hstepC : ∀ y ∈ c, 4 ≤ y → y + 3 ≤ 6 * c.count 3 - 25 := fun y hyc hy4 => by
              by_cases hy5 : 5 ≤ y
              · exfalso
                have h5p : 1 ≤ (c.filter (5 ≤ ·)).card :=
                  Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hyc, hy5⟩))
                clear * - h5p hbud5 hb2_eq1 hc2_le5; omega
              · clear * - hy4 hy5 hc3_ge6; omega
            exact realizable_frob6_pp (mb := 0) (mc := mc) hp8 (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hb2 hc2 hb3_5 hc3_5
              (Or.inr ⟨rfl, hb2_pos, by clear * - hmc_le hc2_ge4; omega, by clear * - hmc_p hp8; omega, by clear * - hmc_p; omega, hstepB, hstepC⟩)
              (by clear * - hmc_le hc2_le5 hc2_ge4 hb2_eq1 hB_lo hC_lo hcard hpq hs9; omega)
              (by clear * - hmc_le hc2_le5 hc2_ge4 hb2_eq1 hB_lo hC_lo hcard hpq hs9; omega)

/-- Branch 2 (`5 ≤ b.count 3 ∧ c.count 3 ≤ 4`, `9 ≤ s ≤ 29`, `8 ≤ p ≤ q`). -/
private lemma h2_s_ge9_b2 {d p q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hs29 : s ≤ 29) (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (_hc2_ge3 : 3 ≤ c.count 2)
    (hb3_5 : 5 ≤ b.count 3) (hc3_4 : c.count 3 ≤ 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_dec := decomp_2345 hb2; rw [hbsum] at hb_dec
  have hc_dec := decomp_2345 hc2; rw [hcsum] at hc_dec
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEb_pos : 2 * b.card + 1 ≤ d := hbsum ▸ sum_ge_two_card_add_one hb2 hbgcd
  have hEc_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  have hEc_le_s : d - 2 * c.card ≤ s := by clear * - hd hcard hBC h2b_le h2c_le; omega
  have hC_lo : s + 2 ≤ c.card := by omega
  have hc2_5 : 5 ≤ c.count 2 := by
    clear * - hb_dec hc_dec hd hcard hB_lo hBC h2b_le h2c_le hs9 hc3_4; omega
  by_cases h66 : 6 ≤ b.count 2 ∧ 6 ≤ c.count 2
  · exact call_frob45_ge6 hs9 hs29 hp8 hpq hd hB_lo hC_lo hcard hbsum hcsum hbgcd hcgcd hb2 hc2
      h66.1 h66.2 (by omega)
  · by_cases hb2_ge2 : 2 ≤ b.count 2
    · by_cases hb2_le5 : b.count 2 ≤ 5
      · exact call_mod5_b2_2to5 hs9 hs29 hp8 hpq hd hB_lo hC_lo hcard hbsum hcsum hbgcd hcgcd hb2 hc2
          hb2_ge2 hb2_le5 hb3_5 hc2_5
      · -- `6 ≤ b.count 2 ∧ c.count 2 = 5 ∧ c.count 3 ≤ 4` (forces `s ≤ 10` and `b_drop = c_drop = 0`!): `Mod5_b2ge2`.
        have hc2_eq5 : c.count 2 = 5 := by clear * - h66 hb2_le5 hc2_5; omega
        obtain ⟨eb, heb_def⟩ : ∃ eb : ℕ, eb = d - 2 * b.card := ⟨_, rfl⟩
        obtain ⟨ec, hec_def⟩ : ∃ ec : ℕ, ec = d - 2 * c.card := ⟨_, rfl⟩
        have heb_ec : eb + ec = 2 * s := by clear * - heb_def hec_def hd hcard h2b_le h2c_le; omega
        have hec_le_s' : ec ≤ s := by clear * - hec_def hEc_le_s; omega
        have hec_lb : 2 * c.card - 14 ≤ ec := by clear * - hc_dec hec_def h2c_le hc2_eq5 hc3_4; omega
        have hs10 : s ≤ 10 := by clear * - hec_lb hec_le_s' hC_lo; omega
        have heb_le10 : eb ≤ 10 := by clear * - hec_lb heb_ec hC_lo; omega
        have hbd0 : b.filter (fun x => 5 * b.count 3 - 16 ≤ x) = 0 := by
          have ⟨hB0, hB1, _⟩ := filter_ge_n23_bound (K := 5 * b.count 3 - 16) hb2 (by clear * - hb3_5; omega)
          rw [hbsum] at hB1
          have hB1' : 2 * b.card + 5 * (b.filter (5 * b.count 3 - 16 ≤ ·)).card ≤
              eb + 2 * b.count 2 + b.count 3 := by
            rw [heb_def]; exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by clear * - hb3_5; omega)) _) hB1
          exact Multiset.card_eq_zero.mp (by clear * - hB1' hB0 heb_le10 hb3_5; omega)
        have hcd0 : c.filter (fun y => 5 * c.count 2 - 17 ≤ y) = 0 := by
          have ⟨_, hC1, _⟩ := filter_ge_n23_bound (K := 5 * c.count 2 - 17) hc2 (by clear * - hc2_eq5; omega)
          rw [hcsum] at hC1; rw [hc2_eq5] at hC1 ⊢
          exact Multiset.card_eq_zero.mp (by clear * - hC1 hec_def hec_le_s' hC_lo hc3_4 hs9; omega)
        obtain ⟨mb, hmb_def⟩ : ∃ mb : ℕ, mb = min (b.count 2 - 2) ((2 * p - 11) / 4) := ⟨_, rfl⟩
        have hmb_cases : mb + 2 = b.count 2 ∨ (2 * p ≤ 4 * mb + 14 ∧ mb + 2 ≤ b.count 2) := by
          clear * - hmb_def hp8 hb2_ge2; omega
        exact realizable_mod5_b2ge2 (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hcgcd hb2 hc2 hb2_ge2 hb3_5 hc2_5
          (by dsimp only; rw [← hmb_def, hbd0]; simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero]
              rcases hmb_cases with hme | ⟨hmp, hml⟩
              · clear * - hme hB_lo hC_lo hcard hpq hs9; omega
              · have hB_ge : b.count 2 + b.count 3 ≤ b.card := by clear * - hb_dec; omega
                clear * - hmp hml hB_ge hB_lo hC_lo hBC hcard hp8 hpq hs9 hs10 hb3_5; omega)
          (by dsimp only; rw [← hmb_def, hcd0, ← heb_def]; simp only [Multiset.card_zero, mul_zero, add_zero]
              rcases hmb_cases with hme | ⟨hmp, hml⟩
              · clear * - hme heb_le10 hB_lo hC_lo hBC hcard hp8 hpq hs9 hs10 hb2_le5; omega
              · clear * - hmp hml heb_le10 hB_lo hC_lo hBC hcard hp8 hpq hs9 hs10 hb2_le5; omega)
    · -- `b.count 2 = 1` in Branch 2
      have hb2_eq1 : b.count 2 = 1 := by omega
      rcases exists_max_odd hc2 hcgcd with ⟨vl, hvl_odd, hvl3, hvl_c, _⟩
      by_cases hb3_6 : 6 ≤ b.count 3
      · let c_rem := (c.filter (· ≠ 2)).erase vl
        by_cases htog : 3 ∈ c_rem ∨ 4 ∈ c_rem
        · have ⟨hB0, hB1, hB2⟩ := filter_ge_n23_bound (K := 5 * b.count 3 - 14) hb2 (by clear * - hb3_6; omega)
          have ⟨hC0, hC1, _⟩ := filter_ge_n23_bound (K := 5 * c.count 2 - 20) hc2 (by clear * - hc2_5; omega)
          rw [hbsum] at hB1 hB2; rw [hcsum] at hC1
          have hB1' : 2 * b.card + 12 * (b.filter (5 * b.count 3 - 14 ≤ ·)).card ≤
              (d - 2 * b.card) + 2 * b.count 2 + b.count 3 :=
            le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by clear * - hb3_6; omega)) _) hB1
          have hB_eb : b.card ≤ b.count 2 + (d - 2 * b.card) := by clear * - hB0 hB1; omega
          have hsupB_tog : 4 * b.count 2 + 5 +
              (b.filter (fun x => 5 * b.count 3 - 14 ≤ x)).sum +
              2 * (b.filter (fun x => 5 * b.count 3 - 14 ≤ x)).card ≤ 2 * q := by
            clear * - hB0 hB1' hB2 h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb2_eq1 hb3_6; omega
          have hsupC_tog : 3 * p + (d - 2 * b.card) + 17 +
              5 * (c.filter (fun y => 5 * c.count 2 - 20 ≤ y)).card ≤ 5 * c.card := by
            by_cases hc5 : c.count 2 = 5
            · rw [hc5] at hC0 hC1 ⊢
              clear * - hC0 hC1 hB_eb h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb2_eq1 hc3_4; omega
            · by_cases hc6 : c.count 2 = 6
              · rw [hc6] at hC0 hC1 ⊢
                clear * - hC0 hC1 hB_eb h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb2_eq1 hc3_4; omega
              · by_cases hc7 : c.count 2 = 7
                · rw [hc7] at hC0 hC1 ⊢
                  clear * - hC0 hC1 hB_eb h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb2_eq1 hc3_4; omega
                · have hC1' : 2 * c.card + 16 * (c.filter (5 * c.count 2 - 20 ≤ ·)).card ≤
                      (d - 2 * c.card) + 2 * c.count 2 + c.count 3 :=
                    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by clear * - hc2_5 hc5 hc6 hc7; omega)) _) hC1
                  clear * - hC0 hC1' hB_eb h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb2_eq1 hc2_5 hc5 hc6 hc7 hc3_4; omega
          rcases htog with h3m | h4m
          · exact realizable_mod5_b2eq1_tog (t := 3) (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hcgcd hb2 hc2
              hb2_pos hb3_6 hc2_5 (Or.inl rfl) ⟨vl, hvl_c, hvl_odd, hvl3, h3m⟩ hsupB_tog hsupC_tog
          · exact realizable_mod5_b2eq1_tog (t := 4) (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hcgcd hb2 hc2
              hb2_pos hb3_6 hc2_5 (Or.inr rfl) ⟨vl, hvl_c, hvl_odd, hvl3, h4m⟩ hsupB_tog hsupC_tog
        · -- Neither `3` nor `4` is in `c_rem`, so every element of `c_rem` is `≥ 5`, forcing `c.count 2 ≥ 9`!
          have hcrem_eq : vl ::ₘ c_rem = c.filter (· ≠ 2) := Multiset.cons_erase (Multiset.mem_filter.mpr ⟨hvl_c, by omega⟩)
          have hsp_c : c.filter (· ≠ 2) + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
          have hcr_ge5 : ∀ y ∈ c_rem, 5 ≤ y := fun y hy => by
            rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy) with ⟨hyc, hne2⟩
            have h2 := hc2 y hyc
            have hne3 : y ≠ 3 := fun h => htog (Or.inl (h ▸ hy))
            have hne4 : y ≠ 4 := fun h => htog (Or.inr (h ▸ hy))
            omega
          have h5cr : 5 * c_rem.card ≤ c_rem.sum := multiset_sum_ge_mul_card_comm hcr_ge5
          have hcn_c : c_rem.card + 1 + c.count 2 = c.card := by
            have h1 := congrArg Multiset.card hcrem_eq; have h2 := congrArg Multiset.card hsp_c
            simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate] at h1 h2; omega
          have hcn_s : c_rem.sum + vl + 2 * c.count 2 = d := by
            have h1 := congrArg Multiset.sum hcrem_eq; have h2 := congrArg Multiset.sum hsp_c
            simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at h1 h2; omega
          have hc2_ge9 : 9 ≤ c.count 2 := by
            have hB_eb : b.card ≤ 1 + (d - 2 * b.card) := by clear * - hb_dec h2b_le hb2_eq1; omega
            clear * - h5cr hcn_c hcn_s hB_eb h2b_le h2c_le hd hcard hB_lo hBC hs9 hvl3; omega
          have ⟨hB0, hB1, hB2⟩ := filter_ge_n23_bound (K := 5 * b.count 3 - 20) hb2 (by clear * - hb3_6; omega)
          have ⟨hC1, _⟩ := filter_ge_bound (K := 5 * c.count 2 - 31) hc2 (by clear * - hc2_ge9; omega)
          rw [hbsum] at hB1 hB2; rw [hcsum] at hC1
          have hB1' : 2 * b.card + 6 * (b.filter (5 * b.count 3 - 20 ≤ ·)).card ≤
              (d - 2 * b.card) + 2 * b.count 2 + b.count 3 :=
            le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by clear * - hb3_6; omega)) _) hB1
          have hC1' : 12 * (c.filter (5 * c.count 2 - 31 ≤ ·)).card ≤ d - 2 * c.card :=
            le_trans (Nat.mul_le_mul_right _ (by clear * - hc2_ge9; omega)) hC1
          have hB_eb : b.card ≤ b.count 2 + (d - 2 * b.card) := by clear * - hB0 hB1; omega
          exact realizable_mod5_b2eq1_ww1 (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hcgcd hb2 hc2
            hb2_pos hb3_6 hc2_ge9
            (by clear * - hB0 hB1' hB2 h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb2_eq1 hb3_6; omega)
            (by clear * - hB0 hB1' hB_eb hC1' h5cr hcn_c hcn_s h2b_le h2c_le hd hcard hB_lo hBC hp8 hpq hs9 hs29 hb2_eq1 hb3_6 hc2_ge9 hvl3; omega)
      · -- `b.count 2 = 1 ∧ b.count 3 = 5` (forces `b5p + Eb5 + Ec ≤ 3`, `b4 ≥ 3`, `c2 ≥ 12`)
        have hb3_eq5 : b.count 3 = 5 := by clear * - hb3_5 hb3_6; omega
        have hB_e : 2 * b.card + (b.filter (5 ≤ ·)).card + ((b.filter (5 ≤ ·)).map (· - 5)).sum = 7 + (d - 2 * b.card) := by
          clear * - hb_dec h2b_le hb2_eq1 hb3_eq5; omega
        have hbud : (b.filter (5 ≤ ·)).card + ((b.filter (5 ≤ ·)).map (· - 5)).sum + (d - 2 * c.card) ≤ 3 := by
          clear * - hB_e hd hcard hB_lo h2b_le h2c_le; omega
        have hb4_ge3 : 3 ≤ b.count 4 := by
          clear * - hb_dec hbud hB_lo hEc_pos h2c_le hs9 hb2_eq1 hb3_eq5; omega
        have hc2_ge12 : 12 ≤ c.count 2 := by
          have hC_ec : c.card ≤ c.count 2 + (d - 2 * c.card) := by clear * - hc_dec h2c_le; omega
          clear * - hC_ec hbud hB_e hd hcard hB_lo h2b_le h2c_le hs9; omega
        by_cases hp8e : p = 8
        · subst hp8e
          exact h2_p8_ww0_34 (by clear * - hpq; omega) hd hcard hbsum hcsum hb2 hc2 (by clear * - hb3_eq5; omega) (by clear * - hb4_ge3; omega) (by clear * - hc2_ge12; omega)
        · have hp9 : 9 ≤ p := by clear * - hp8 hp8e; omega
          let b_n2 := b.filter (· ≠ 2); let c_n2 := c.filter (· ≠ 2)
          have hsp_b : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
          have hsp_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
          let resB := 3 ::ₘ (Multiset.replicate 4 3 + Multiset.replicate 3 4 + Multiset.replicate 0 5)
          have hres : resB ≤ b_n2 := by
            have h := multiset_sub_234 (m := b) 0 5 3 (Nat.zero_le _) (by clear * - hb3_eq5; omega) hb4_ge3
            have h1 := Multiset.filter_le_filter (· ≠ 2) h
            have heq : (Multiset.replicate 0 2 + Multiset.replicate 5 3 + Multiset.replicate 3 4).filter (· ≠ 2) = resB := by decide
            rwa [heq] at h1
          let b_left := b_n2 - resB; let c_left := c_n2.erase vl
          have hbl_eq : b_left + resB = b_n2 := tsub_add_cancel_of_le hres
          have hcl_eq : vl ::ₘ c_left = c_n2 := Multiset.cons_erase (Multiset.mem_filter.mpr ⟨hvl_c, by clear * - hvl3; omega⟩)
          have hbn_c : b_n2.card + b.count 2 = b.card := by
            have := congrArg Multiset.card hsp_b; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
          have hbn_s : b_n2.sum + 2 * b.count 2 = d := by
            have := congrArg Multiset.sum hsp_b; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; clear * - this; omega
          have hcn_c : c_n2.card + c.count 2 = c.card := by
            have := congrArg Multiset.card hsp_c; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
          have hcn_s : c_n2.sum + 2 * c.count 2 = d := by
            have := congrArg Multiset.sum hsp_c; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at this; clear * - this; omega
          have hbl_c : b_left.card + 8 = b_n2.card := by
            have := congrArg Multiset.card hbl_eq; have hr : resB.card = 8 := by decide
            simp only [Multiset.card_add, hr] at this; exact this
          have hbl_s : b_left.sum + 27 = b_n2.sum := by
            have := congrArg Multiset.sum hbl_eq; have hr : resB.sum = 27 := by decide
            simp only [Multiset.sum_add, hr] at this; exact this
          have hcl_c : c_left.card + 1 = c_n2.card := by
            have := congrArg Multiset.card hcl_eq; simp only [Multiset.card_cons] at this; clear * - this; omega
          have hcl_s : c_left.sum + vl = c_n2.sum := by
            have := congrArg Multiset.sum hcl_eq; simp only [Multiset.sum_cons] at this; clear * - this; omega
          have hbl_ge3 : ∀ x ∈ b_left, 3 ≤ x := fun x hx => by
            rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx) with ⟨hxb, hne⟩
            have := hb2 x hxb; clear * - this hne; omega
          have hcl_ge3 : ∀ y ∈ c_left, 3 ≤ y := fun y hy => by
            rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy) with ⟨hyc, hne⟩
            have := hc2 y hyc; clear * - this hne; omega
          have h2bl : 2 * b_left.card ≤ b_left.sum := multiset_sum_ge_mul_card_comm (fun x hx => by have := hbl_ge3 x hx; omega)
          have h2cl : 2 * c_left.card ≤ c_left.sum := multiset_sum_ge_mul_card_comm (fun y hy => by have := hcl_ge3 y hy; omega)
          have hbd0 : b_left.filter (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * 4 + 6 * 3 + 7 * 0 - 14) - 14 + 1) = 0 :=
            Multiset.filter_eq_nil.mpr (fun x hx => by
              by_cases hx5 : 5 ≤ x
              · have hle := elem_le_of_E5 (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).1 hx5
                clear * - hle hbud hEc_pos h2c_le hb2_eq1; omega
              · clear * - hx5 hb2_eq1; omega)
          have hcd0 : c_left.filter (fun y => ¬ y + 2 ≤ (4 * c.count 2 - 4 - (4 + 2 * 3 + 3 * 0)) - 3) = 0 :=
            Multiset.filter_eq_nil.mpr (fun y hy => by
              have hle := multiset_elem_le_excess hcl_ge3 hy
              have hy_c : 1 ≤ c_left.card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hy)
              clear * - hle hy_c hcl_c hcl_s hcn_c hcn_s hbud h2c_le hc2_ge12 hvl3; omega)
          exact realizable_frob_pp (K3 := 4) (K4 := 3) (K5 := 0) (LX := 14) (by clear * - hp9; omega) (by clear * - hp9 hpq; omega) hd hcard hbsum hcsum hb2 hc2
            (by decide) (by decide) hvl_odd hvl3 hres hvl_c (by clear * - hb2_eq1; omega) (by clear * - hc2_ge12; omega) (by clear * - hp9; omega)
            (fun X hlo hhi => by
              have hX : X ≤ 28 := by clear * - hhi hb2_eq1; omega
              interval_cases X
              · exact ⟨1, 2, 0, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 3, 0, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 0, 2, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 1, 2, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 0, 3, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 3, 0, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 4, 0, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 1, 2, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 2, 2, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 1, 3, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 4, 0, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 3, 1, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 4, 1, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨1, 1, 3, 0, by omega, by decide, by decide, by decide, by decide⟩
              · exact ⟨0, 2, 3, 0, by omega, by decide, by decide, by decide, by decide⟩)
            (by dsimp only; rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl, hbd0]
                simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero, tsub_zero]
                clear * - hbl_c hbl_s hcl_c hcl_s hbn_c hbn_s hcn_c hcn_s h2b_le h2c_le h2bl h2cl
                  hB_e hbud hd hcard hB_lo hBC hp9 hpq hs9 hb2_eq1 hc2_ge12 hvl3; omega)
            (by dsimp only; rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl, hcd0]
                simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero, tsub_zero]
                clear * - hbl_c hbl_s hcl_c hcl_s hbn_c hbn_s hcn_c hcn_s h2b_le h2c_le h2bl h2cl
                  hB_e hbud hd hcard hB_lo hBC hp9 hpq hs9 hb2_eq1 hc2_ge12 hvl3; omega)

-- ============================================================================
-- Section 5D: Branches 3, 4C, 4AB, `h2_r1_h2_main`, and `OMA.solution`
-- ============================================================================

/-- Generic helper to build `u ::ₘ (K3*3 + K4*4 + K5*5) ≤ b.filter (· ≠ 2)` from counts. -/
private lemma multiset_resB_le {b : Multiset ℕ} {u K3 K4 K5 : ℕ}
    (hu3 : 3 ≤ u) (hu_b : u ∈ b)
    (h3 : K3 + (if u = 3 then 1 else 0) ≤ b.count 3)
    (h4 : K4 + (if u = 4 then 1 else 0) ≤ b.count 4)
    (h5 : K5 + (if u = 5 then 1 else 0) ≤ b.count 5) :
    u ::ₘ (Multiset.replicate K3 3 + Multiset.replicate K4 4 + Multiset.replicate K5 5) ≤ b.filter (· ≠ 2) := by
  rw [Multiset.le_iff_count]; intro x
  simp only [Multiset.count_cons, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hx2 : x = 2
  · subst hx2; have h2u : 2 ≠ u := by omega
    simp [h2u]
  · simp only [if_pos hx2]
    by_cases hx3 : x = 3
    · subst hx3; by_cases hu : u = 3
      · subst hu; simp at h3 ⊢; omega
      · simp [hu, Ne.symm hu] at h3 ⊢; exact h3
    · by_cases hx4 : x = 4
      · subst hx4; by_cases hu : u = 4
        · subst hu; simp at h4 ⊢; omega
        · simp [hu, Ne.symm hu] at h4 ⊢; exact h4
      · by_cases hx5 : x = 5
        · subst hx5; by_cases hu : u = 5
          · subst hu; simp at h5 ⊢; omega
          · simp [hu, Ne.symm hu] at h5 ⊢; exact h5
        · by_cases hxu : x = u
          · subst hxu; simp [Ne.symm hx3, Ne.symm hx4, Ne.symm hx5]; exact Multiset.count_pos.mpr hu_b
          · simp [Ne.symm hx3, Ne.symm hx4, Ne.symm hx5, hxu]

/-- Unified 4-cycle Even-Frobenius caller (`2 ≤ b2 ≤ 5, 4 ≤ b4, 8 ≤ c2`), picking `o(b) ≥ 2` or `o(c) ≥ 2`. -/
private lemma call_b5_4cyc_any {d p q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hs29 : s ≤ 29) (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hnot_o11 : ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1))
    (hb2_2 : 2 ≤ b.count 2) (hb2_5 : b.count 2 ≤ 5) (_hb3_4 : b.count 3 ≤ 4) (hb4_4 : 4 ≤ b.count 4) (hc2_8 : 8 ≤ c.count 2)
    (h2b2_cap : 2 * b.count 2 + 8 < 2 * p + (d - 2 * c.card)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hC_lo : s + 2 ≤ c.card := by omega
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEb_pos : 2 * b.card + 1 ≤ d := hbsum ▸ sum_ge_two_card_add_one hb2 hbgcd
  have hEc_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  have hEc_le : d - 2 * c.card ≤ s := by clear * - hd hcard hBC h2b_le h2c_le; omega
  let b_n2 := b.filter (· ≠ 2); let c_n2 := c.filter (· ≠ 2)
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
  by_cases hob2 : 2 ≤ (b.filter (fun n => n % 2 = 1)).card
  · rcases exists_two_min_odds hb2 hob2 with ⟨u₁, u₂, hu1o, hu13, hu2o, hu23, hu12_le, hu12_sub, hu1_min, hu2_min⟩
    rcases exists_max_odd hc2 hcgcd with ⟨vl, hvlo, hvl3, hvl_c, _⟩
    have hu12_bn2 : u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4 ≤ b_n2 := by
      rw [Multiset.le_iff_count]; intro x
      have h1 := Multiset.le_iff_count.mp (Multiset.filter_le_filter (· ≠ 2) hu12_sub) x
      by_cases hx4 : x = 4
      · subst hx4
        rw [Multiset.count_cons_of_ne (by clear * - hu1o; omega : (4 : ℕ) ≠ u₁),
          Multiset.count_cons_of_ne (by clear * - hu2o; omega : (4 : ℕ) ≠ u₂), Multiset.count_replicate_self]
        dsimp only [b_n2]; rw [Multiset.count_filter_of_pos (by decide)]; exact hb4_4
      · simp only [Multiset.count_cons, Multiset.count_replicate, if_neg (Ne.symm hx4), zero_add]
        rw [Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_zero] at h1
        simpa [Multiset.count_cons, Multiset.count_singleton] using h1
    let b_rem := b_n2 - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4)
    let c_rem := c_n2.erase vl
    have hbrem_eq : b_rem + (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4) = b_n2 := tsub_add_cancel_of_le hu12_bn2
    have hcrem_eq : vl ::ₘ c_rem = c_n2 := Multiset.cons_erase (Multiset.mem_filter.mpr ⟨hvl_c, by omega⟩)
    have hbr_c : b_rem.card + 6 = b_n2.card := by
      have := congrArg Multiset.card hbrem_eq; simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_replicate] at this; omega
    have hbr_s : b_rem.sum + u₁ + u₂ + 16 = b_n2.sum := by
      have := congrArg Multiset.sum hbrem_eq; simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this; omega
    have hcr_c : c_rem.card + 1 = c_n2.card := by
      have := congrArg Multiset.card hcrem_eq; simp only [Multiset.card_cons] at this; omega
    have hcr_s : c_rem.sum + vl = c_n2.sum := by
      have := congrArg Multiset.sum hcrem_eq; simp only [Multiset.sum_cons] at this; omega
    have hbr_ge3 : ∀ x ∈ b_rem, 3 ≤ x := fun x hx => by
      rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx) with ⟨hxb, hne⟩; have := hb2 x hxb; omega
    have hcr_ge3 : ∀ y ∈ c_rem, 3 ≤ y := fun y hy => by
      rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy) with ⟨hyc, hne⟩; have := hc2 y hyc; omega
    have h3br : 3 * b_rem.card ≤ b_rem.sum := multiset_sum_ge_mul_card_comm hbr_ge3
    have h3cr : 3 * c_rem.card ≤ c_rem.sum := multiset_sum_ge_mul_card_comm hcr_ge3
    have hX₀ : 4 + u₁ + u₂ ≤ 2 * p - 2 := by
      by_contra hlt
      have hu2_ge7 : 7 ≤ u₂ := by clear * - hlt hp8 hu12_le hu2o; omega
      have hbr_ge4 : ∀ x ∈ b_rem, 4 ≤ x := fun x hx => by
        have hx3 := hbr_ge3 x hx
        by_contra hxlt
        have hx_eq3 : x = 3 := by clear * - hx3 hxlt; omega
        have h3_b : 3 ∈ b := hx_eq3 ▸ (Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).1
        have hu1_eq3 : u₁ = 3 := by have := hu1_min 3 h3_b (by decide); clear * - this hu13; omega
        have h3_cnt : 2 ≤ b.count 3 := by
          have hle : b_rem + (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4) ≤ b := hbrem_eq.symm ▸ Multiset.filter_le _ _
          have hc := Multiset.le_iff_count.mp hle 3
          have hx3_rem : 1 ≤ b_rem.count 3 := Multiset.count_pos.mpr (hx_eq3 ▸ hx)
          rw [Multiset.count_add, Multiset.count_cons, if_pos hu1_eq3.symm] at hc
          clear * - hc hx3_rem; omega
        have hu2_eq3 := hu2_min h3_cnt
        clear * - hu2_eq3 hu2_ge7; omega
      have h4br : 4 * b_rem.card ≤ b_rem.sum := multiset_sum_ge_mul_card_comm hbr_ge4
      clear * - hlt h4br hbr_c hbr_s hbn_c hbn_s h2b_le h2c_le hd hcard hB_lo h2b2_cap hu1o hu2o hp8; omega
    rcases evenChunkLb_general hbr_ge3 (M := 4 * b.count 2 + 17) (K := 9) (by decide) (by clear * - hb2_2; omega) with ⟨kB, hKB, hBle, hBlb1, hBlb2⟩
    have heb_ec : (d - 2 * b.card) + (d - 2 * c.card) = 2 * s := by clear * - hd hcard h2b_le h2c_le; omega
    have h2p_ub : 2 * p ≤ b.card + c.card := by clear * - hcard hpq; omega
    have hBC_e : 2 * b.card + (d - 2 * b.card) = 2 * c.card + (d - 2 * c.card) := by clear * - h2b_le h2c_le; omega
    have h2pec : 2 * p + (d - 2 * c.card) ≤ 2 * b.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
    have h2peb : 2 * p + (d - 2 * b.card) ≤ 2 * c.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
    have heb_ge_s : s ≤ d - 2 * b.card := by clear * - hBC hBC_e heb_ec; omega
    have heb_ub : d - 2 * b.card + 1 ≤ 2 * s := by clear * - hEc_pos h2c_le heb_ec; omega
    have hC_ec : 2 * s + 2 ≤ c.card + (d - 2 * c.card) := by clear * - hB_lo hBC_e heb_ec; omega
    have hLHS_B : (2 * p - 2 - u₁ - u₂) + (c_rem.sum - 2 * c_rem.card) + vl + u₁ + u₂ ≤ 2 * b.card + s := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - h2pec hX₀ hcr_c hcr_s hcn_c hcn_s h3cr h2c_le hp8 hu13 hu23 hvl3; omega
    have hLHS_C : (2 * p - 6 + u₁ + u₂) + (b_rem.sum - 2 * b_rem.card) + 10 ≤ 2 * c.card + s := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - h2peb hbr_c hbr_s hbn_c hbn_s h3br h2b_le hp8 hu13 hu23; omega
    have hec_ub10 : (d - 2 * c.card) + 10 ≤ 2 * s := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hbr_c hbr_s hbn_c hbn_s h3br h2b_le heb_ec hu13 hu23; omega
    have hB_eq : b_rem.card + 6 + b.count 2 = b.card := by clear * - hbr_c hbn_c; omega
    have hC_eq : c_rem.card + 1 + c.count 2 = c.card := by clear * - hcr_c hcn_c; omega
    have hEbr_eq : (b_rem.sum - 2 * b_rem.card) + u₁ + u₂ + 4 = d - 2 * b.card := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hbr_c hbr_s hbn_c hbn_s h3br h2b_le hu13 hu23; omega
    have hEcr_le : (c_rem.sum - 2 * c_rem.card) + 1 ≤ d - 2 * c.card := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hcr_c hcr_s hcn_c hcn_s h3cr h2c_le hvl3; omega
    have hsupC_ob2 : (2 * p - 6 + u₁ + u₂) + (b_rem.sum - 2 * b_rem.card) ≤
        (4 * c.count 2 - 12) + evenChunkLb c_rem (4 * c.count 2 - 15) := by
      by_cases hc10 : 10 ≤ c.count 2
      · rcases evenChunkLb_general hcr_ge3 (M := 4 * c.count 2 - 15) (K := 9) (by decide) (by clear * - hc10; omega) with ⟨kC, hKC, hCle, hClb1, hClb2⟩
        clear_value b_rem c_rem b_n2 c_n2
        by_cases hk0 : kC = 0
        · have h2 := hClb2 hk0; clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc10; omega
        · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc10; omega
      · by_cases hc9 : c.count 2 = 9
        · rcases evenChunkLb_general hcr_ge3 (M := 4 * c.count 2 - 15) (K := 7) (by decide) (by clear * - hc9; omega) with ⟨kC, hKC, hCle, hClb1, hClb2⟩
          clear_value b_rem c_rem b_n2 c_n2
          by_cases hk0 : kC = 0
          · have h2 := hClb2 hk0; clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc9; omega
          · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc9; omega
        · have hc8 : c.count 2 = 8 := by clear * - hc2_8 hc10 hc9; omega
          rcases evenChunkLb_general hcr_ge3 (M := 4 * c.count 2 - 15) (K := 5) (by decide) (by clear * - hc8; omega) with ⟨kC, hKC, hCle, hClb1, hClb2⟩
          clear_value b_rem c_rem b_n2 c_n2
          by_cases hk0 : kC = 0
          · have h2 := hClb2 hk0; clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc8; omega
          · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_le h3cr hEc_le hec_ub10 hC_lo hC_ec hs9 hs29 hc8; omega
    exact realizable_b5_4cyc_ob2 (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hb2 hc2
      hu1o hu13 hu2o hu23 hvlo hvl3 hu12_sub hvl_c hb2_2 hb4_4 (by clear * - hc2_8; omega) hX₀
      (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4) = b_rem from rfl, show (c.filter (· ≠ 2)).erase vl = c_rem from rfl]
          clear_value b_rem c_rem b_n2 c_n2
          by_cases hk0 : kB = 0
          · have h2 := hBlb2 hk0
            clear * - h2 hBlb1 hk0 hLHS_B hB_eq hEbr_eq h3br heb_ge_s heb_ub hB_lo hs9 hs29 hb2_2 hb2_5 hu13 hu23 hvl3; omega
          · clear * - hKB hBle hBlb1 hk0 hLHS_B hB_eq hEbr_eq h3br heb_ge_s heb_ub hB_lo hs9 hs29 hb2_2 hb2_5 hu13 hu23 hvl3; omega)
      (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ u₂ ::ₘ Multiset.replicate 4 4) = b_rem from rfl, show (c.filter (· ≠ 2)).erase vl = c_rem from rfl]
          exact hsupC_ob2)
  · rcases exists_min_odd hb2 hbgcd with ⟨u₁, hu1o, hu13, hu1_b, _⟩
    have hob1 : (b.filter (fun n => n % 2 = 1)).card = 1 := by
      have hpos : 1 ≤ (b.filter (fun n => n % 2 = 1)).card :=
        Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hu1_b, by omega⟩))
      omega
    have hoc2 : 2 ≤ (c.filter (fun n => n % 2 = 1)).card := by
      rcases exists_min_odd hc2 hcgcd with ⟨v0, hv0o, _, hv0_c, _⟩
      have hpos : 1 ≤ (c.filter (fun n => n % 2 = 1)).card :=
        Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hv0_c, by omega⟩))
      by_contra hlt; exact hnot_o11 ⟨hob1, by omega⟩
    rcases exists_min_max_odds hc2 hoc2 with ⟨v₂, v₁, hv2o, hv23, hv1o, hv13, hv21, hv21_sub, _, _⟩
    have hv12_sub : v₁ ::ₘ v₂ ::ₘ 0 ≤ c := by
      have heq : v₁ ::ₘ v₂ ::ₘ 0 = v₂ ::ₘ v₁ ::ₘ 0 := Multiset.cons_swap v₁ v₂ 0
      rwa [heq]
    have hu14_bn2 : u₁ ::ₘ Multiset.replicate 4 4 ≤ b_n2 := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx4 : x = 4
      · subst hx4
        rw [Multiset.count_cons_of_ne (by clear * - hu1o; omega : (4 : ℕ) ≠ u₁), Multiset.count_replicate_self]
        dsimp only [b_n2]; rw [Multiset.count_filter_of_pos (by decide)]; exact hb4_4
      · simp only [Multiset.count_cons, Multiset.count_replicate, if_neg (Ne.symm hx4), zero_add]
        by_cases hxu : x = u₁
        · subst hxu; simp
          exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hu1_b, by omega⟩))
        · simp [hxu]
    have hv12_cn2 : v₁ ::ₘ v₂ ::ₘ 0 ≤ c_n2 := by
      have h1 := Multiset.filter_le_filter (· ≠ 2) hv12_sub
      rw [Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_zero] at h1
      exact h1
    let b_rem := b_n2 - (u₁ ::ₘ Multiset.replicate 4 4)
    let c_rem := c_n2 - (v₁ ::ₘ v₂ ::ₘ 0)
    have hbrem_eq : b_rem + (u₁ ::ₘ Multiset.replicate 4 4) = b_n2 := tsub_add_cancel_of_le hu14_bn2
    have hcrem_eq : c_rem + (v₁ ::ₘ v₂ ::ₘ 0) = c_n2 := tsub_add_cancel_of_le hv12_cn2
    have hbr_c : b_rem.card + 5 = b_n2.card := by
      have := congrArg Multiset.card hbrem_eq; simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_replicate] at this; omega
    have hbr_s : b_rem.sum + u₁ + 16 = b_n2.sum := by
      have := congrArg Multiset.sum hbrem_eq; simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this; omega
    have hcr_c : c_rem.card + 2 = c_n2.card := by
      have := congrArg Multiset.card hcrem_eq; simp only [Multiset.card_add, Multiset.card_cons, Multiset.card_zero] at this; omega
    have hcr_s : c_rem.sum + v₁ + v₂ = c_n2.sum := by
      have := congrArg Multiset.sum hcrem_eq; simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero] at this; omega
    have hbr_ge3 : ∀ x ∈ b_rem, 3 ≤ x := fun x hx => by
      rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx) with ⟨hxb, hne⟩; have := hb2 x hxb; omega
    have hcr_ge3 : ∀ y ∈ c_rem, 3 ≤ y := fun y hy => by
      rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy) with ⟨hyc, hne⟩; have := hc2 y hyc; omega
    have h2cr : 2 * c_rem.card ≤ c_rem.sum := multiset_sum_ge_mul_card_comm (fun y hy => by have := hcr_ge3 y hy; omega)
    have hbr_no_odd : (b_rem.filter (fun x => x % 2 = 1)).card = 0 := by
      have h1 := congrArg (fun m => (m.filter (fun x => x % 2 = 1)).card) hbrem_eq
      rw [Multiset.filter_add, Multiset.card_add,
        Multiset.filter_cons_of_pos (p := fun x => x % 2 = 1) (Multiset.replicate 4 4) (by omega), Multiset.card_cons] at h1
      have h4f : ((Multiset.replicate 4 4).filter (fun x => x % 2 = 1)).card = 0 := by decide
      rw [h4f] at h1
      have h2 : (b_n2.filter (fun x => x % 2 = 1)).card = (b.filter (fun x => x % 2 = 1)).card := by
        conv_rhs => rw [← hsp_b]
        rw [Multiset.filter_add, Multiset.card_add]
        have hf2 : (Multiset.replicate (b.count 2) 2).filter (fun x => x % 2 = 1) = 0 :=
          Multiset.filter_eq_nil.mpr (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; decide)
        rw [hf2]; simp
      omega
    have h4br : 4 * b_rem.card ≤ b_rem.sum := multiset_sum_ge_mul_card_comm (fun x hx => by
      have hx3 := hbr_ge3 x hx
      by_contra hlt
      have hx3e : x = 3 := by omega
      have hmem : x ∈ b_rem.filter (fun z => z % 2 = 1) := Multiset.mem_filter.mpr ⟨hx, by omega⟩
      have hpos : 1 ≤ (b_rem.filter (fun z => z % 2 = 1)).card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem)
      omega)
    have h3cr : 3 * c_rem.card ≤ c_rem.sum := multiset_sum_ge_mul_card_comm hcr_ge3
    rcases evenChunkLb_all_even hbr_ge3 hbr_no_odd (M := 4 * b.count 2 + 17) (K := 22) (by clear * - hb2_2; omega) with ⟨kB, hKB, hBle, hBlb1, hBlb2⟩
    rcases evenChunkLb_general hcr_ge3 (M := 4 * c.count 2 - 15) (K := 5) (by decide) (by clear * - hc2_8; omega) with ⟨kC, hKC, hCle, hClb1, hClb2⟩
    have heb_ec : (d - 2 * b.card) + (d - 2 * c.card) = 2 * s := by clear * - hd hcard h2b_le h2c_le; omega
    have h2p_ub : 2 * p ≤ b.card + c.card := by clear * - hcard hpq; omega
    have hBC_e : 2 * b.card + (d - 2 * b.card) = 2 * c.card + (d - 2 * c.card) := by clear * - h2b_le h2c_le; omega
    have h2pec : 2 * p + (d - 2 * c.card) ≤ 2 * b.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
    have h2peb : 2 * p + (d - 2 * b.card) ≤ 2 * c.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
    have heb_ge_s : s ≤ d - 2 * b.card := by clear * - hBC hBC_e heb_ec; omega
    have hB_eq : b_rem.card + 5 + b.count 2 = b.card := by clear * - hbr_c hbn_c; omega
    have hC_eq : c_rem.card + 2 + c.count 2 = c.card := by clear * - hcr_c hcn_c; omega
    have hEbr_eq : (b_rem.sum - 2 * b_rem.card) + u₁ + 6 = d - 2 * b.card := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hbr_c hbr_s hbn_c hbn_s h4br h2b_le hu13; omega
    have hEcr_eq : (c_rem.sum - 2 * c_rem.card) + v₁ + v₂ = (d - 2 * c.card) + 4 := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hcr_c hcr_s hcn_c hcn_s h3cr h2c_le hv13 hv23; omega
    have hec_u1 : (d - 2 * c.card) + u₁ ≤ 10 := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hB_eq hEbr_eq h4br heb_ec hB_lo hb2_5; omega
    have hec_ge2 : 2 ≤ d - 2 * c.card := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hEcr_eq hv13 hv23; omega
    have heb_ub2 : d - 2 * b.card + 2 ≤ 2 * s := by clear * - hec_ge2 heb_ec; omega
    have hC_ec : 2 * s + 2 ≤ c.card + (d - 2 * c.card) := by clear * - hB_lo hBC_e heb_ec; omega
    have hX₀_oc2 : 4 + u₁ ≤ 2 * p - 2 + v₂ := by clear * - hec_u1 hec_ge2 hp8 hv23; omega
    have hY₀_oc2 : 4 + v₂ ≤ 2 * p - 6 + u₁ := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - hEcr_eq hec_u1 hv21 hp8 hu13; omega
    have hLHS_B : (2 * p - 2 + v₂ - u₁) + (c_rem.sum - 2 * c_rem.card) + u₁ + 1 ≤ 2 * b.card + s := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - h2pec hX₀_oc2 hEcr_eq hp8 hu13 hv13 hv23; omega
    have hLHS_C : (2 * p - 6 + u₁ - v₂) + (b_rem.sum - 2 * b_rem.card) + 15 ≤ 2 * c.card + s := by
      clear_value b_rem c_rem b_n2 c_n2
      clear * - h2peb hY₀_oc2 hEbr_eq hp8 hu13 hv23; omega
    exact realizable_b5_4cyc_oc2 (by clear * - hp8; omega) (by clear * - hp8 hpq; omega) hd hcard hbsum hcsum hb2 hc2
      hu1o hu13 hv1o hv13 hv2o hv23 hu1_b hv12_sub hb2_2 hb4_4 (by clear * - hc2_8; omega)
      hX₀_oc2 hY₀_oc2
      (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4) = b_rem from rfl, show c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0) = c_rem from rfl]
          clear_value b_rem c_rem b_n2 c_n2
          by_cases hk0 : kB = 0
          · have h2 := hBlb2 hk0
            clear * - h2 hBlb1 hk0 hLHS_B hB_eq hEbr_eq h4br heb_ge_s heb_ub2 hB_lo hs9 hs29 hb2_2 hb2_5 hu13; omega
          · clear * - hKB hBle hBlb1 hk0 hLHS_B hB_eq hEbr_eq h4br heb_ge_s heb_ub2 hB_lo hs9 hs29 hb2_2 hb2_5 hu13; omega)
      (by rw [show b.filter (· ≠ 2) - (u₁ ::ₘ Multiset.replicate 4 4) = b_rem from rfl, show c.filter (· ≠ 2) - (v₁ ::ₘ v₂ ::ₘ 0) = c_rem from rfl]
          clear_value b_rem c_rem b_n2 c_n2
          by_cases hk0 : kC = 0
          · have h2 := hClb2 hk0
            clear * - h2 hClb1 hk0 hLHS_C hC_eq hEcr_eq h3cr hEc_le hec_u1 hec_ge2 hC_lo hC_ec hs9 hs29 hc2_8 hu13 hv13 hv23; omega
          · clear * - hKC hCle hClb1 hk0 hLHS_C hC_eq hEcr_eq h3cr hEc_le hec_u1 hec_ge2 hC_lo hC_ec hs9 hs29 hc2_8 hu13 hv13 hv23; omega)

/-- Generic Frobenius small-`b2` helper: given `u ∈ b`, `(K3, K4, K5, LX)`, `hcov`, and linear keep constants `(KB, KC)`. -/
private lemma call_frob_param {d p q s u K3 K4 K5 LX KB KC : ℕ} {b c : Multiset ℕ}
    (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hu_odd : ¬ 2 ∣ u) (hu3 : 3 ≤ u) (hu_b : u ∈ b)
    (h3 : K3 + (if u = 3 then 1 else 0) ≤ b.count 3)
    (h4 : K4 + (if u = 4 then 1 else 0) ≤ b.count 4)
    (h5 : K5 + (if u = 5 then 1 else 0) ≤ b.count 5)
    (hUX_ge : LX ≤ 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX)
    (hUY_ge : 4 ≤ 4 * c.count 2 - 4 - (K3 + 2 * K4 + 3 * K5))
    (hX₀ : LX + (u - 2) ≤ 2 * (p - 1))
    (hKB : KB + 3 ≤ (4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX) - LX + 1)
    (hKC : KC + 3 ≤ (4 * c.count 2 - 4 - (K3 + 2 * K4 + 3 * K5)) - 3)
    (hcov : ∀ X : ℕ, LX ≤ X → X ≤ 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX →
      ∃ kb k3 k4 k5 : ℕ, kb ≤ b.count 2 ∧ k3 ≤ K3 ∧ k4 ≤ K4 ∧ k5 ≤ K5 ∧
        4 * kb + 5 * k3 + 6 * k4 + 7 * k5 = X)
    (hsupB_lin : ∀ eb ec Eb_l lB kB : ℕ,
      eb + 2 * b.card = d → ec + 2 * c.card = d → eb + ec = 2 * s →
      Eb_l + u + K3 + 2 * K4 + 3 * K5 = eb + 2 →
      lB + b.count 2 + 1 + K3 + K4 + K5 = b.card →
      KB * kB + lB ≤ Eb_l + kB → kB ≤ lB →
      (kB = 0 → 2 * b.card + s + LX ≤ u + 1 + 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 + Eb_l + 4 * lB) ∧
      (1 ≤ kB → 2 * b.card + s + LX + 5 * kB ≤ u + 1 + 4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 + 5 * lB))
    (hsupC_lin : ∀ eb ec lC kC : ℕ,
      eb + 2 * b.card = d → ec + 2 * c.card = d → eb + ec = 2 * s →
      lC + c.count 2 + 1 = c.card →
      KC * kC + lC + 1 ≤ ec + kC → kC ≤ lC →
      2 * c.card + s + 2 + 5 * kC ≤ 4 * c.count 2 + 5 * lC) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases exists_max_odd hc2 hcgcd with ⟨vl, hvlo, hvl3, hvl_c, _⟩
  let b_n2 := b.filter (· ≠ 2); let c_n2 := c.filter (· ≠ 2)
  have hsp_b : b_n2 + Multiset.replicate (b.count 2) 2 = b := multiset_filter_add_replicate 2
  have hsp_c : c_n2 + Multiset.replicate (c.count 2) 2 = c := multiset_filter_add_replicate 2
  have hres := multiset_resB_le hu3 hu_b h3 h4 h5
  let resB := u ::ₘ (Multiset.replicate K3 3 + Multiset.replicate K4 4 + Multiset.replicate K5 5)
  let b_left := b_n2 - resB; let c_left := c_n2.erase vl
  have hbl_eq : b_left + resB = b_n2 := tsub_add_cancel_of_le hres
  have hcl_eq : vl ::ₘ c_left = c_n2 := Multiset.cons_erase (Multiset.mem_filter.mpr ⟨hvl_c, by omega⟩)
  have hbn_c : b_n2.card + b.count 2 = b.card := by
    have := congrArg Multiset.card hsp_b; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hbn_s : b_n2.sum + 2 * b.count 2 = d := by
    have := congrArg Multiset.sum hsp_b; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hbsum] at this; omega
  have hcn_c : c_n2.card + c.count 2 = c.card := by
    have := congrArg Multiset.card hsp_c; simp only [Multiset.card_add, Multiset.card_replicate] at this; exact this
  have hcn_s : c_n2.sum + 2 * c.count 2 = d := by
    have := congrArg Multiset.sum hsp_c; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hcsum] at this; omega
  have hbl_c : b_left.card + 1 + K3 + K4 + K5 = b_n2.card := by
    have := congrArg Multiset.card hbl_eq
    simp only [resB, Multiset.card_add, Multiset.card_cons, Multiset.card_replicate] at this; omega
  have hbl_s : b_left.sum + u + 3 * K3 + 4 * K4 + 5 * K5 = b_n2.sum := by
    have := congrArg Multiset.sum hbl_eq
    simp only [resB, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul] at this; omega
  have hcl_c : c_left.card + 1 = c_n2.card := by
    have := congrArg Multiset.card hcl_eq; simp only [Multiset.card_cons] at this; omega
  have hcl_s : c_left.sum + vl = c_n2.sum := by
    have := congrArg Multiset.sum hcl_eq; simp only [Multiset.sum_cons] at this; omega
  have hbl_ge3 : ∀ x ∈ b_left, 3 ≤ x := fun x hx => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx) with ⟨hxb, hne⟩; have := hb2 x hxb; omega
  have hcl_ge3 : ∀ y ∈ c_left, 3 ≤ y := fun y hy => by
    rcases Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hy) with ⟨hyc, hne⟩; have := hc2 y hyc; omega
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have h2bl : 2 * b_left.card ≤ b_left.sum := multiset_sum_ge_mul_card_comm (fun x hx => by have := hbl_ge3 x hx; omega)
  have h2cl : 2 * c_left.card ≤ c_left.sum := multiset_sum_ge_mul_card_comm (fun y hy => by have := hcl_ge3 y hy; omega)
  have ⟨hKB', hBd_le, hBkeep, hB0, _⟩ := frob_keep_lin hbl_ge3 hKB
  have ⟨hKC', hCd_le, hCkeep, _, _⟩ := frob_keep_lin hcl_ge3 hKC
  have heb_eq : (d - 2 * b.card) + 2 * b.card = d := Nat.sub_add_cancel h2b_le
  have hec_eq : (d - 2 * c.card) + 2 * c.card = d := Nat.sub_add_cancel h2c_le
  have heb_ec : (d - 2 * b.card) + (d - 2 * c.card) = 2 * s := by clear * - hd hcard h2b_le h2c_le; omega
  have hBC_e : 2 * b.card + (d - 2 * b.card) = 2 * c.card + (d - 2 * c.card) := by clear * - h2b_le h2c_le; omega
  have h2p_ub : 2 * p ≤ b.card + c.card := by clear * - hcard hpq; omega
  have h2pec : 2 * p + (d - 2 * c.card) ≤ 2 * b.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
  have h2peb : 2 * p + (d - 2 * b.card) ≤ 2 * c.card + s := by clear * - h2p_ub hBC_e heb_ec; omega
  have hEbl_eq : (b_left.sum - 2 * b_left.card) + u + K3 + 2 * K4 + 3 * K5 = (d - 2 * b.card) + 2 := by
    clear * - hbl_c hbl_s hbn_c hbn_s h2b_le h2bl hu3; omega
  have hlB_eq : b_left.card + b.count 2 + 1 + K3 + K4 + K5 = b.card := by clear * - hbl_c hbn_c; omega
  have hlC_eq : c_left.card + c.count 2 + 1 = c.card := by clear * - hcl_c hcn_c; omega
  have hbd_le_s : (b_left.filter (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX) - LX + 1)).sum ≤ b_left.sum :=
    multiset_sum_le_sum_of_le (Multiset.filter_le _ _)
  have hcd_le_s : (c_left.filter (fun y => ¬ y + 2 ≤ (4 * c.count 2 - 4 - (K3 + 2 * K4 + 3 * K5)) - 3)).sum ≤ c_left.sum :=
    multiset_sum_le_sum_of_le (Multiset.filter_le _ _)
  have hc_le : c_left.sum - 2 * c_left.card + 1 ≤ d - 2 * c.card := by
    clear * - hcl_c hcl_s hcn_c hcn_s h2c_le h2cl hvl3; omega
  exact realizable_frob_pp (K3 := K3) (K4 := K4) (K5 := K5) (LX := LX) (by omega) (by omega) hd hcard hbsum hcsum hb2 hc2
    hu_odd hu3 hvlo hvl3 hres hvl_c hUX_ge hUY_ge hX₀ hcov
    (by dsimp only
        rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl]
        conv_rhs => rw [Nat.add_sub_assoc (by clear * - hbd_le_s hBd_le; omega)]
        have hstep := hsupB_lin (d - 2 * b.card) (d - 2 * c.card) (b_left.sum - 2 * b_left.card) b_left.card
          (b_left.filter (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX) - LX + 1)).card
          heb_eq hec_eq heb_ec hEbl_eq hlB_eq hKB' hBd_le
        clear_value b_left c_left resB b_n2 c_n2
        by_cases hk0 : (b_left.filter (fun x => ¬ x + 2 ≤ (4 * b.count 2 + 5 * K3 + 6 * K4 + 7 * K5 - LX) - LX + 1)).card = 0
        · rw [hB0 hk0]; have h1 := hstep.1 hk0
          clear * - h1 h2pec hp8 hUX_ge hX₀ hc_le h2bl hu3; omega
        · refine le_trans ?_ (Nat.add_le_add_left hBkeep _)
          have h1 := hstep.2 (by omega)
          clear * - h1 h2pec hp8 hUX_ge hX₀ hBd_le hc_le hu3; omega)
    (by dsimp only
        rw [show b.filter (· ≠ 2) - resB = b_left from rfl, show (c.filter (· ≠ 2)).erase vl = c_left from rfl]
        conv_rhs => rw [Nat.add_sub_assoc (by clear * - hcd_le_s hCd_le; omega)]
        refine le_trans ?_ (Nat.add_le_add_left hCkeep _)
        have h1 := hsupC_lin (d - 2 * b.card) (d - 2 * c.card) c_left.card
          (c_left.filter (fun y => ¬ y + 2 ≤ (4 * c.count 2 - 4 - (K3 + 2 * K4 + 3 * K5)) - 3)).card
          heb_eq hec_eq heb_ec hlC_eq (by clear * - hKC' hc_le; omega) hCd_le
        clear_value b_left c_left resB b_n2 c_n2
        clear * - h1 h2peb hEbl_eq hp8 hUY_ge hCd_le hu3; omega)

/-- Branch 3 sub-helper (`b.count 4 ≤ 3 ∧ 3 ≤ b.count 2 ≤ 5 ∧ b.count 3 ≤ 4 ∧ 5 ≤ c.count 3`). -/
private lemma h2_s_ge9_b3_b4le3 {d p q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hs29 : s ≤ 29) (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_ge3 : 3 ≤ b.count 2) (hb2_le5 : b.count 2 ≤ 5)
    (hb3_4 : b.count 3 ≤ 4) (hb4_3 : b.count 4 ≤ 3) (hc3_5 : 5 ≤ c.count 3)
    (h5_or_c2 : b.count 2 ≤ 4 ∨ 6 ≤ c.count 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_dec := decomp_2345 hb2; rw [hbsum] at hb_dec
  have hc_dec := decomp_2345 hc2; rw [hcsum] at hc_dec
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hC_lo : s + 2 ≤ c.card := by omega
  have hEc_ge5 : 5 ≤ d - 2 * c.card := by clear * - hc_dec h2c_le hc3_5; omega
  have hB_e : ∀ eb, eb + 2 * b.card = d →
      3 * b.card ≤ eb + 3 * b.count 2 + 2 * b.count 3 + b.count 4 ∧ b.count 3 + 2 * b.count 4 ≤ eb :=
    fun eb heb => by clear * - hb_dec heb; omega
  have hC_e1 : ∀ ec, ec + 2 * c.card = d → c.card ≤ ec + c.count 2 :=
    fun ec hec => by clear * - hc_dec hec; omega
  have hEc_le_s : ∀ ec, ec + 2 * c.card = d → ec ≤ s :=
    fun ec hec => by clear * - hd hcard hBC h2b_le hec; omega
  have hEb_le : ∀ eb, eb + 2 * b.card = d → eb + 5 ≤ 2 * s :=
    fun eb heb => by clear * - hd hcard h2c_le hEc_ge5 heb; omega
  have hB_c : b.count 2 + b.count 3 + b.count 4 + (b.filter (5 ≤ ·)).card = b.card := hb_dec.1
  have hEb_eq : b.count 3 + 2 * b.count 4 + 3 * (b.filter (5 ≤ ·)).card + ((b.filter (5 ≤ ·)).map (· - 5)).sum = d - 2 * b.card := by
    clear * - hb_dec h2b_le; omega
  have hEb_ec : (d - 2 * b.card) + (d - 2 * c.card) = 2 * s := by clear * - hd hcard h2b_le h2c_le; omega
  have hEc_le_eb : d - 2 * c.card ≤ d - 2 * b.card := by clear * - hBC h2b_le h2c_le; omega
  have hBC_c2 : 2 * b.card + (d - 2 * b.card) ≤ 2 * c.count 2 + 3 * (d - 2 * c.card) := by
    clear * - hc_dec h2b_le h2c_le; omega
  have hEb5_budget : (b.filter (5 ≤ ·)).card + ((b.filter (5 ≤ ·)).map (· - 5)).sum + (d - 2 * c.card) + 4 ≤
      2 * b.count 2 + b.count 3 := by
    clear * - hB_c hEb_eq hEb_ec hB_lo; omega
  have hc2_ge4 : 4 ≤ c.count 2 := by
    clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge5 hb2_le5 hb3_4 hb4_3 h5_or_c2; omega
  by_cases hb32_41 : 2 ≤ b.count 3 ∧ 1 ≤ b.count 4
  · have hcall32 : ∀ KB KC : ℕ, KB + 3 ≤ 4 * b.count 2 - 4 → KC + 3 ≤ 4 * c.count 2 - 10 →
        (∀ eb ec Eb_l lB kB, eb + 2 * b.card = d → ec + 2 * c.card = d → eb + ec = 2 * s →
          Eb_l + 6 = eb + 2 → lB + b.count 2 + 3 = b.card →
          KB * kB + lB ≤ Eb_l + kB → kB ≤ lB →
          (kB = 0 → 2 * b.card + s + 8 ≤ 4 + 4 * b.count 2 + 11 + Eb_l + 4 * lB) ∧
          (1 ≤ kB → 2 * b.card + s + 8 + 5 * kB ≤ 4 + 4 * b.count 2 + 11 + 5 * lB)) →
        (∀ eb ec lC kC, eb + 2 * b.card = d → ec + 2 * c.card = d → eb + ec = 2 * s →
          lC + c.count 2 + 1 = c.card →
          KC * kC + lC + 1 ≤ ec + kC → kC ≤ lC →
          2 * c.card + s + 2 + 5 * kC ≤ 4 * c.count 2 + 5 * lC) →
        ∃ x y z : Perm (Fin d), fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
          fullCycleType y = b ∧ fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z :=
      fun KB KC hKB hKC hB hC =>
        call_frob_param (u := 3) (K3 := 1) (K4 := 1) (K5 := 0) (LX := 8) (KB := KB) (KC := KC)
          hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (Multiset.count_pos.mp (by clear * - hb32_41; omega))
          (by simp; clear * - hb32_41; omega) (by simp; clear * - hb32_41; omega) (by simp)
          (by clear * - hb2_ge3; omega) (by clear * - hc2_ge4; omega) (by clear * - hp8; omega)
          (by clear * - hKB; omega) (by clear * - hKC; omega)
          (fun X hlo hhi => frob_cov_456 (Or.inl ⟨hb2_ge3, le_rfl, le_rfl⟩) hlo (by clear * - hhi; omega))
          hB hC
    by_cases hc6 : 6 ≤ c.count 2
    · by_cases hb5 : b.count 2 = 5
      · exact hcall32 13 8 (by clear * - hb5; omega) (by clear * - hc6; omega)
          (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
            have ⟨hB1, hB2⟩ := hB_e eb heb
            have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 11 := by clear * - hB1 hb3_4 hb4_3; omega
            have hB2' : 4 ≤ eb := by clear * - hB2 hb32_41; omega
            have hEb := hEb_le eb heb
            ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb5; omega,
             fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb5; omega⟩)
          (fun _ ec lC kC _ hec _ hlC hkC hle =>
            have hC1 := hC_e1 ec hec; have hEc := hEc_le_s ec hec
            by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc6; omega)
      · by_cases hb4 : b.count 2 = 4
        · exact hcall32 9 8 (by clear * - hb4; omega) (by clear * - hc6; omega)
            (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
              have ⟨hB1, hB2⟩ := hB_e eb heb
              have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 11 := by clear * - hB1 hb3_4 hb4_3; omega
              have hB2' : 4 ≤ eb := by clear * - hB2 hb32_41; omega
              have hEb := hEb_le eb heb
              ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb4; omega,
               fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb4; omega⟩)
            (fun _ ec lC kC _ hec _ hlC hkC hle =>
              have hC1 := hC_e1 ec hec; have hEc := hEc_le_s ec hec
              by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc6; omega)
        · have hb3 : b.count 2 = 3 := by clear * - hb2_ge3 hb2_le5 hb5 hb4; omega
          exact hcall32 5 8 (by clear * - hb3; omega) (by clear * - hc6; omega)
            (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
              have ⟨hB1, hB2⟩ := hB_e eb heb
              have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 11 := by clear * - hB1 hb3_4 hb4_3; omega
              have hB2' : 4 ≤ eb := by clear * - hB2 hb32_41; omega
              have hEb := hEb_le eb heb
              ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb3; omega,
               fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb3; omega⟩)
            (fun _ ec lC kC _ hec _ hlC hkC hle =>
              have hC1 := hC_e1 ec hec; have hEc := hEc_le_s ec hec
              by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc6; omega)
    · have hb2_le4 : b.count 2 ≤ 4 := by clear * - h5_or_c2 hc6; omega
      have hc2_le5 : c.count 2 ≤ 5 := by clear * - hc6; omega
      exact hcall32 5 2 (by clear * - hb2_ge3; omega) (by clear * - hc2_ge4; omega)
        (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
          have ⟨hB1, hB2⟩ := hB_e eb heb
          have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 11 := by clear * - hB1 hb3_4 hb4_3; omega
          have hB2' : 4 ≤ eb := by clear * - hB2 hb32_41; omega
          have hEb := hEb_le eb heb
          ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb2_ge3 hb2_le4; omega,
           fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_ge3 hb2_le4; omega⟩)
        (fun eb ec lC kC heb hec hsum2 hlC hkC hle =>
          have hC1 := hC_e1 ec hec
          have hEc : ec + s ≤ 17 := by have hB1 := (hB_e eb heb).1; clear * - hB1 hsum2 hB_lo hb2_le4 hb3_4 hb4_3; omega
          by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge4 hc2_le5; omega)
  · by_cases hb3_4e : b.count 3 = 4
    · have hb4_0 : b.count 4 = 0 := by clear * - hb32_41 hb3_4e; omega
      have hb2_ge4 : 4 ≤ b.count 2 := by
        clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge5 hb3_4e hb4_0; omega
      have hc2_ge6 : 6 ≤ c.count 2 := by
        clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge5 hb2_le5 hb3_4e hb4_0 h5_or_c2; omega
      by_cases hb5 : b.count 2 = 5
      · exact call_frob_param (u := 3) (K3 := 3) (K4 := 0) (K5 := 0) (LX := 12) (KB := 9) (KC := 10)
          hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (Multiset.count_pos.mp (by clear * - hb3_4e; omega))
          (by simp; clear * - hb3_4e; omega) (by simp) (by simp)
          (by clear * - hb5; omega) (by clear * - hc2_ge6; omega) (by clear * - hp8; omega) (by clear * - hb5; omega) (by clear * - hc2_ge6; omega)
          (fun X hlo hhi => frob_cov_45 hb2_ge4 (by decide) hlo (by clear * - hhi; omega))
          (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
            have ⟨hB1, hB2⟩ := hB_e eb heb
            have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 8 := by clear * - hB1 hb3_4e hb4_0; omega
            have hB2' : 4 ≤ eb := by clear * - hB2 hb3_4e; omega
            have hEb := hEb_le eb heb
            ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb5; omega,
             fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb5; omega⟩)
          (fun _ ec lC kC _ hec _ hlC hkC hle =>
            have hC1 := hC_e1 ec hec; have hEc := hEc_le_s ec hec
            by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6; omega)
      · have hb4 : b.count 2 = 4 := by clear * - hb2_ge4 hb2_le5 hb5; omega
        exact call_frob_param (u := 3) (K3 := 3) (K4 := 0) (K5 := 0) (LX := 12) (KB := 5) (KC := 10)
          hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (Multiset.count_pos.mp (by clear * - hb3_4e; omega))
          (by simp; clear * - hb3_4e; omega) (by simp) (by simp)
          (by clear * - hb4; omega) (by clear * - hc2_ge6; omega) (by clear * - hp8; omega) (by clear * - hb4; omega) (by clear * - hc2_ge6; omega)
          (fun X hlo hhi => frob_cov_45 hb2_ge4 (by decide) hlo (by clear * - hhi; omega))
          (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
            have ⟨hB1, hB2⟩ := hB_e eb heb
            have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 8 := by clear * - hB1 hb3_4e hb4_0; omega
            have hB2' : 4 ≤ eb := by clear * - hB2 hb3_4e; omega
            have hEb := hEb_le eb heb
            ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb4; omega,
             fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb4; omega⟩)
          (fun _ ec lC kC _ hec _ hlC hkC hle =>
            have hC1 := hC_e1 ec hec; have hEc := hEc_le_s ec hec
            by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6; omega)
    · have hb3_3 : b.count 3 ≤ 3 := by clear * - hb3_4 hb3_4e; omega
      have hc5_ge := count5_ge_sub_E5 (m := b)
      have hb2_ge4 : 4 ≤ b.count 2 := by
        clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge5 hb3_3 hb4_3 hb32_41; omega
      have hc2_ge6 : 6 ≤ c.count 2 := by
        clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge5 hb2_le5 hb3_3 hb4_3 hb32_41 h5_or_c2; omega
      by_cases hb3_2 : 2 ≤ b.count 3
      · have hb4_0 : b.count 4 = 0 := by clear * - hb32_41 hb3_2; omega
        have hb5_2 : 2 ≤ b.count 5 := by
          clear * - hc5_ge hB_c hEb5_budget hB_lo hs9 hEc_ge5 hb2_le5 hb3_3 hb4_0; omega
        exact call_frob_param (u := 3) (K3 := 1) (K4 := 0) (K5 := 2) (LX := 12) (KB := 8) (KC := 4)
          hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (Multiset.count_pos.mp (by clear * - hb3_2; omega))
          (by simp; clear * - hb3_2; omega) (by simp) (by simp; clear * - hb5_2; omega)
          (by clear * - hb2_ge4; omega) (by clear * - hc2_ge6; omega) (by clear * - hp8; omega) (by clear * - hb2_ge4; omega) (by clear * - hc2_ge6; omega)
          (fun X hlo hhi => frob_cov_457 (Or.inr ⟨hb2_ge4, rfl, rfl⟩) hlo (by clear * - hhi; omega))
          (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
            have ⟨hB1, hB2⟩ := hB_e eb heb
            have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 6 := by clear * - hB1 hb3_3 hb4_0; omega
            have hB2' : 2 ≤ eb := by clear * - hB2 hb3_2; omega
            have hEb := hEb_le eb heb
            ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb2_ge4 hb2_le5; omega,
             fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_ge4 hb2_le5; omega⟩)
          (fun eb ec lC kC heb hec hsum2 hlC hkC hle =>
            have hC1 := hC_e1 ec hec
            have hEc : ec + s ≤ 15 := by have hB1 := (hB_e eb heb).1; clear * - hB1 hsum2 hB_lo hb2_le5 hb3_3 hb4_0; omega
            by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6; omega)
      · have hb3_1 : b.count 3 ≤ 1 := by clear * - hb3_2; omega
        have hb3_eq1 : b.count 3 = 1 := by clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge5 hb2_le5 hb3_1 hb4_3; omega
        have hb4_2 : 2 ≤ b.count 4 := by clear * - hB_c hEb5_budget hB_lo hs9 hEc_ge5 hb2_le5 hb3_eq1 hb4_3; omega
        have hb5_2 : 2 ≤ b.count 5 := by clear * - hc5_ge hB_c hEb5_budget hB_lo hs9 hEc_ge5 hb2_le5 hb3_eq1 hb4_3; omega
        exact call_frob_param (u := 3) (K3 := 0) (K4 := 2) (K5 := 2) (LX := 12) (KB := 10) (KC := 4)
          hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (Multiset.count_pos.mp (by clear * - hb3_eq1; omega))
          (by simp; clear * - hb3_eq1; omega) (by simp; exact hb4_2) (by simp; exact hb5_2)
          (by clear * - hb2_ge4; omega) (by clear * - hc2_ge6; omega) (by clear * - hp8; omega) (by clear * - hb2_ge4; omega) (by clear * - hc2_ge6; omega)
          (fun X hlo hhi => frob_cov_467 hb2_ge4 hlo (by clear * - hhi; omega))
          (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
            have ⟨hB1, hB2⟩ := hB_e eb heb
            have hB1' : 3 * b.card ≤ eb + 3 * b.count 2 + 5 := by clear * - hB1 hb3_1 hb4_3; omega
            have hB2' : 4 ≤ eb := by clear * - hB2 hb4_2; omega
            have hEb := hEb_le eb heb
            ⟨fun _ => by clear * - hB1' hB2' hEb hEbl hlB hB_lo hs9 hs29 hb2_ge4 hb2_le5; omega,
             fun _ => by clear * - hB1' hB2' hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_ge4 hb2_le5; omega⟩)
          (fun eb ec lC kC heb hec hsum2 hlC hkC hle =>
            have hC1 := hC_e1 ec hec
            have hEc : ec + s ≤ 14 := by have hB1 := (hB_e eb heb).1; clear * - hB1 hsum2 hB_lo hb2_le5 hb3_1 hb4_3; omega
            by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_ge6; omega)

/-- Branch 3 (`b.count 3 ≤ 4 ∧ 5 ≤ c.count 3`, `9 ≤ s ≤ 29`, `8 ≤ p ≤ q`). -/
private lemma h2_s_ge9_b3 {d p q s : ℕ} {b c : Multiset ℕ}
    (hs9 : 9 ≤ s) (hs29 : s ≤ 29) (hp8 : 8 ≤ p) (hpq : p ≤ q) (hd : p + q + s = d)
    (hB_lo : s + 2 ≤ b.card) (hBC : b.card ≤ c.card)
    (hcard : b.card + c.card = p + q)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hbgcd : b.gcd = 1) (hcgcd : c.gcd = 1)
    (hb2 : ∀ x ∈ b, 2 ≤ x) (hc2 : ∀ y ∈ c, 2 ≤ y)
    (hb2_pos : 1 ≤ b.count 2) (hc2_ge3 : 3 ≤ c.count 2)
    (hnot_o11 : ¬ ((b.filter (fun n => n % 2 = 1)).card = 1 ∧ (c.filter (fun n => n % 2 = 1)).card = 1))
    (hb3_4 : b.count 3 ≤ 4) (hc3_5 : 5 ≤ c.count 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hb_dec := decomp_2345 hb2; rw [hbsum] at hb_dec
  have hc_dec := decomp_2345 hc2; rw [hcsum] at hc_dec
  have h2b_le : 2 * b.card ≤ d := hbsum ▸ multiset_sum_ge_mul_card_comm hb2
  have h2c_le : 2 * c.card ≤ d := hcsum ▸ multiset_sum_ge_mul_card_comm hc2
  have hEb_pos : 2 * b.card + 1 ≤ d := hbsum ▸ sum_ge_two_card_add_one hb2 hbgcd
  have hEc_pos : 2 * c.card + 1 ≤ d := hcsum ▸ sum_ge_two_card_add_one hc2 hcgcd
  have hC_lo : s + 2 ≤ c.card := by omega
  have hEc_ge5 : 5 ≤ d - 2 * c.card := by clear * - hc_dec h2c_le hc3_5; omega
  have hB_e : ∀ eb, eb + 2 * b.card = d →
      3 * b.card ≤ eb + 3 * b.count 2 + 2 * b.count 3 + b.count 4 ∧ b.count 3 + 2 * b.count 4 ≤ eb :=
    fun eb heb => by clear * - hb_dec heb; omega
  have hB_e2 : ∀ eb, eb + 2 * b.card = d → 2 * b.card ≤ eb + 2 * b.count 2 + 4 :=
    fun eb heb => by clear * - hb_dec hb3_4 heb; omega
  have hC_e1 : ∀ ec, ec + 2 * c.card = d → c.card ≤ ec + c.count 2 :=
    fun ec hec => by clear * - hc_dec hec; omega
  have hEc_le_s : ∀ ec, ec + 2 * c.card = d → ec ≤ s :=
    fun ec hec => by clear * - hd hcard hBC h2b_le hec; omega
  have hEb_le : ∀ eb, eb + 2 * b.card = d → eb + 5 ≤ 2 * s :=
    fun eb heb => by clear * - hd hcard h2c_le hEc_ge5 heb; omega
  have hB_c : b.count 2 + b.count 3 + b.count 4 + (b.filter (5 ≤ ·)).card = b.card := hb_dec.1
  have hEb_eq : b.count 3 + 2 * b.count 4 + 3 * (b.filter (5 ≤ ·)).card + ((b.filter (5 ≤ ·)).map (· - 5)).sum = d - 2 * b.card := by
    clear * - hb_dec h2b_le; omega
  have hEb_ec : (d - 2 * b.card) + (d - 2 * c.card) = 2 * s := by clear * - hd hcard h2b_le h2c_le; omega
  have hEc_le_eb : d - 2 * c.card ≤ d - 2 * b.card := by clear * - hBC h2b_le h2c_le; omega
  have hBC_c2 : 2 * b.card + (d - 2 * b.card) ≤ 2 * c.count 2 + 3 * (d - 2 * c.card) := by
    clear * - hc_dec h2b_le h2c_le; omega
  have hEb5_budget : (b.filter (5 ≤ ·)).card + ((b.filter (5 ≤ ·)).map (· - 5)).sum + (d - 2 * c.card) + 4 ≤
      2 * b.count 2 + b.count 3 := by
    clear * - hB_c hEb_eq hEb_ec hB_lo; omega
  by_cases h66 : 6 ≤ b.count 2 ∧ 6 ≤ c.count 2
  · exact realizable_swap_bc (call_frob45_ge6 hs9 hs29 hp8 hpq hd hC_lo hB_lo (by omega) hcsum hbsum
      hcgcd hbgcd hc2 hb2 h66.2 h66.1 (by omega))
  · by_cases h55 : 5 ≤ b.count 2 ∧ c.count 2 ≤ 5
    · exact realizable_swap_bc (call_mod5_b2_2to5 hs9 hs29 hp8 hpq hd hC_lo hB_lo (by omega) hcsum hbsum
        hcgcd hbgcd hc2 hb2 (by omega) h55.2 hc3_5 h55.1)
    · have hb2_le5 : b.count 2 ≤ 5 := by omega
      have hb2_ge3 : 3 ≤ b.count 2 := by clear * - hEb5_budget hEc_ge5 hb3_4; omega
      have h5_or_c2 : b.count 2 ≤ 4 ∨ 6 ≤ c.count 2 := by omega
      by_cases hb4_4 : 4 ≤ b.count 4
      · by_cases hc2_8 : 8 ≤ c.count 2
        · exact call_b5_4cyc_any hs9 hs29 hp8 hpq hd hB_lo hBC hcard hbsum hcsum hbgcd hcgcd hb2 hc2
            hnot_o11 (by omega) hb2_le5 hb3_4 hb4_4 hc2_8 (by clear * - hb2_le5 hp8 hEc_ge5; omega)
        · -- `4 ≤ b.count 4 ∧ c.count 2 ≤ 7`
          have hc2_7 : c.count 2 ≤ 7 := by clear * - hc2_8; omega
          have hc2_5 : 5 ≤ c.count 2 := by
            clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge5 hb2_le5 hb3_4 hb4_4 h5_or_c2; omega
          by_cases hb3_2 : 2 ≤ b.count 3
          · by_cases hc2_6 : 6 ≤ c.count 2
            · exact call_frob_param (u := 3) (K3 := 1) (K4 := 2) (K5 := 0) (LX := 8) (KB := 10) (KC := 8)
                hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (Multiset.count_pos.mp (by clear * - hb3_2; omega))
                (by simp; clear * - hb3_2; omega) (by simp; clear * - hb4_4; omega) (by simp)
                (by clear * - hb2_ge3; omega) (by clear * - hc2_6; omega) (by clear * - hp8; omega) (by clear * - hb2_ge3; omega) (by clear * - hc2_6; omega)
                (fun X hlo hhi => frob_cov_456 (Or.inl ⟨hb2_ge3, le_rfl, by decide⟩) hlo (by clear * - hhi; omega))
                (fun eb ec Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
                  have hB1 := hB_e2 eb heb
                  have hB2 : 10 ≤ eb := by have := (hB_e eb heb).2; clear * - this hb3_2 hb4_4; omega
                  have hEb := hEb_le eb heb
                  ⟨fun _ => by clear * - hB1 hB2 hEb hEbl hlB hB_lo hs9 hs29 hb2_ge3 hb2_le5; omega,
                   fun _ => by clear * - hB1 hB2 hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_ge3 hb2_le5; omega⟩)
                (fun _ ec lC kC _ hec _ hlC hkC hle =>
                  have hC1 := hC_e1 ec hec; have hEc := hEc_le_s ec hec
                  by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_6 hc2_7; omega)
            · have hc2_eq5 : c.count 2 = 5 := by clear * - hc2_5 hc2_6; omega
              have hb2_le4 : b.count 2 ≤ 4 := by clear * - h5_or_c2 hc2_6; omega
              exact call_frob_param (u := 3) (K3 := 1) (K4 := 2) (K5 := 0) (LX := 8) (KB := 10) (KC := 4)
                hp8 hpq hd hcard hbsum hcsum hcgcd hb2 hc2 (by decide) (by decide) (Multiset.count_pos.mp (by clear * - hb3_2; omega))
                (by simp; clear * - hb3_2; omega) (by simp; clear * - hb4_4; omega) (by simp)
                (by clear * - hb2_ge3; omega) (by clear * - hc2_5; omega) (by clear * - hp8; omega) (by clear * - hb2_ge3; omega) (by clear * - hc2_5; omega)
                (fun X hlo hhi => frob_cov_456 (Or.inl ⟨hb2_ge3, le_rfl, by decide⟩) hlo (by clear * - hhi; omega))
                (fun eb _ Eb_l lB kB heb _ _ hEbl hlB hkB hle =>
                  have hB1 := hB_e2 eb heb
                  have hB2 : 10 ≤ eb := by have := (hB_e eb heb).2; clear * - this hb3_2 hb4_4; omega
                  have hEb := hEb_le eb heb
                  ⟨fun _ => by clear * - hB1 hB2 hEb hEbl hlB hB_lo hs9 hs29 hb2_ge3 hb2_le4; omega,
                   fun _ => by clear * - hB1 hB2 hEb hEbl hlB hkB hle hB_lo hs9 hs29 hb2_ge3 hb2_le4; omega⟩)
                (fun eb ec lC kC heb hec hsum2 hlC hkC hle =>
                  have hC1 := hC_e1 ec hec
                  have hEc : ec ≤ 8 := by have hB1 := hB_e2 eb heb; clear * - hB1 hsum2 hB_lo hb2_le4; omega
                  by clear * - hC1 hEc hlC hkC hle hC_lo hs9 hs29 hc2_eq5; omega)
          · -- Unique residual `s = 9, B = 11, C = 13, b = {2^5, 3, 4^5}, c2 ∈ {6, 7}, c3 ≥ 5`: swapped `Mod5_b2ge2` with `drop = 0`!
            have hpts_b : s = 9 ∧ b.card = 11 ∧ b.count 2 = 5 ∧ 6 ≤ c.count 2 ∧ c.count 2 ≤ 7 ∧
                d - 2 * c.card = 7 ∧ (b.filter (5 ≤ ·)).card = 0 := by
              clear * - hB_c hEb_eq hEb_ec hEc_le_eb hBC_c2 hB_lo hs9 hEc_ge5 hb2_le5 hb3_2 hb4_4 hc2_8 h5_or_c2; omega
            have hpts : s = 9 ∧ b.card = 11 ∧ c.card = 13 ∧ b.count 2 = 5 ∧ 6 ≤ c.count 2 ∧ c.count 2 ≤ 7 ∧
                d - 2 * c.card = 7 ∧ (b.filter (5 ≤ ·)).card = 0 ∧ (c.filter (5 ≤ ·)).card = 0 := by
              have hC13 : c.card = 13 := by clear * - hpts_b hEb_ec h2b_le h2c_le; omega
              have hc50 : (c.filter (5 ≤ ·)).card = 0 := by clear * - hc_dec h2c_le hpts_b hC13 hc3_5; omega
              exact ⟨hpts_b.1, hpts_b.2.1, hC13, hpts_b.2.2.1, hpts_b.2.2.2.1, hpts_b.2.2.2.2.1, hpts_b.2.2.2.2.2.1, hpts_b.2.2.2.2.2.2, hc50⟩
            have hcd0 : c.filter (fun x => 5 * c.count 3 - 16 ≤ x) = 0 :=
              Multiset.filter_eq_nil.mpr (fun x hx => by
                have hx5 : ¬ 5 ≤ x := fun h5 => by
                  have hpos : 1 ≤ (c.filter (5 ≤ ·)).card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hx, h5⟩))
                  clear * - hpos hpts; omega
                clear * - hx5 hc3_5; omega)
            have hbd0 : b.filter (fun y => 5 * b.count 2 - 17 ≤ y) = 0 :=
              Multiset.filter_eq_nil.mpr (fun y hy => by
                have hy5 : ¬ 5 ≤ y := fun h5 => by
                  have hpos : 1 ≤ (b.filter (5 ≤ ·)).card := Multiset.card_pos.mpr (multiset_ne_zero_of_mem (Multiset.mem_filter.mpr ⟨hy, h5⟩))
                  clear * - hpos hpts; omega
                clear * - hy5 hpts; omega)
            exact realizable_swap_bc (realizable_mod5_b2ge2 (by omega) (by omega) hd (by omega) hcsum hbsum hbgcd hc2 hb2
              (by clear * - hpts; omega) hc3_5 (by clear * - hpts; omega)
              (by dsimp only; rw [hcd0]; simp only [Multiset.sum_zero, Multiset.card_zero, mul_zero, add_zero]
                  clear * - hpts hcard hp8 hpq; omega)
              (by dsimp only; rw [hbd0]; simp only [Multiset.card_zero, mul_zero, add_zero]
                  clear * - hpts hcard hp8 hpq; omega))
      · exact h2_s_ge9_b3_b4le3 hs9 hs29 hp8 hpq hd hB_lo hBC hcard hbsum hcsum hcgcd hb2 hc2
          hb2_ge3 hb2_le5 hb3_4 (by clear * - hb4_4; omega) hc3_5 h5_or_c2

/-- Master theorem proving `H2` of `H2.R1.H2.R1` (`9 ≤ s ≤ 29`, `8 ≤ p`, `5 ≤ b.count 3 ∨ 5 ≤ c.count 3`). -/
private lemma h2_r1_h2_r1_h2_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro d hd10 a b c ha hb hc ha11 ha31 hab hbc hsum hc6 hr2 h2a hno1 h2b hc2_3 hb2_or_c2 hge4 hnot_o11 hp8_all hnot1t h3big _ _ _ _
  have ha_ge5 : 5 ≤ a.card := by omega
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
  have hs9 : 9 ≤ s := by omega
  have hp8 : 8 ≤ p := hp8_all p q (by rw [hacard, ha_eq]; simp) hpq
  by_cases hb3_5 : 5 ≤ b.count 3
  · by_cases hc3_5 : 5 ≤ c.count 3
    · exact h2_s_ge9_b1 hs9 hs29 hp8 hpq hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
        hb2_pos hc2_3 hb3_5 hc3_5
    · exact h2_s_ge9_b2 hs9 hs29 hp8 hpq hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
        hb2_pos hc2_3 hb3_5 (by omega)
  · have hc3_5 : 5 ≤ c.count 3 := h3big.resolve_left hb3_5
    exact h2_s_ge9_b3 hs9 hs29 hp8 hpq hpqs hB_lo hbc hcard hb.2.1 hc.2.1 hb.2.2.2 hc.2.2.2 hb2 hc2
      hb2_pos hc2_3 hnot_o11 (by omega) hc3_5

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2.h2_r1_h2_r1_h2_main
