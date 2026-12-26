import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R5.H2.R2.H2.R2.H2.R1.H3.R1.H1`.
The only unitary perfect numbers `n ≤ 300` are `6, 60, 90` (verified in O(√n) depth `18`),
and for each of `6, 60, 90` the closure of `{2}` under `q ↦ (1 + q ^ v_q(n)).primeFactors`
contains all prime factors of `n`.
-/

namespace OMA.P_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1_H1

open Erdos1052

private def addIf (c : Bool) (x : ℕ) (l : List ℕ) : List ℕ :=
  if c && decide (x ∉ l) then x :: l else l

private lemma addIf_nodup (c : Bool) (x : ℕ) (l : List ℕ) (h : l.Nodup) : (addIf c x l).Nodup := by
  unfold addIf
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact List.nodup_cons.mpr ⟨hcond.2, h⟩
  · exact h

private lemma addIf_mem_old (c : Bool) (x y : ℕ) (l : List ℕ) (hy : y ∈ l) : y ∈ addIf c x l := by
  unfold addIf
  split_ifs <;> simp [hy]

private lemma addIf_mem_new (c : Bool) (x : ℕ) (l : List ℕ) (hc : c = true) : x ∈ addIf c x l := by
  unfold addIf
  by_cases hmem : x ∈ l
  · split_ifs <;> simp [hmem]
  · rw [if_pos (by simp [hc, hmem])]; simp

private lemma addIf_mem_imp (c : Bool) (x y : ℕ) (l : List ℕ) (hy : y ∈ addIf c x l) :
    (y = x ∧ c = true) ∨ y ∈ l := by
  unfold addIf at hy
  split_ifs at hy with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Or.inl ⟨rfl, hcond.1⟩
    · exact Or.inr hmem
  · exact Or.inr hy

private def udivListAux (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 =>
    if n % (d + 1) = 0 then
      addIf (decide (n / (d + 1) < n) && decide (Nat.Coprime (n / (d + 1)) (d + 1))) (n / (d + 1))
        (addIf (decide (d + 1 < n) && decide (Nat.Coprime (d + 1) (n / (d + 1)))) (d + 1)
          (udivListAux n d))
    else udivListAux n d

private lemma udivListAux_props (n : ℕ) (hn0 : 0 < n) :
    ∀ D, (udivListAux n D).Nodup ∧
      (∀ x ∈ udivListAux n D, 1 ≤ x ∧ x < n ∧ x ∣ n ∧ x.Coprime (n / x)) ∧
      (∀ x, x ∣ n → x < n → x.Coprime (n / x) → (x ≤ D ∨ n / x ≤ D) → x ∈ udivListAux n D)
  | 0 => by
    refine ⟨List.nodup_nil, fun x hx => by simp [udivListAux] at hx, ?_⟩
    intro x hdvd _ _ hle
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hdvd hn0
    rcases hle with h1 | h2
    · omega
    · rcases hdvd with ⟨e, he⟩
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · simp at he; omega
        · exact hpos
      have hdiv : n / x = e := by rw [he, Nat.mul_div_cancel_left e hxpos]
      omega
  | D + 1 => by
    obtain ⟨hnodup, hok, hcov⟩ := udivListAux_props n hn0 D
    simp only [udivListAux]
    by_cases hmod : n % (D + 1) = 0
    · rw [if_pos hmod]
      have ha_dvd : D + 1 ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hb_dvd : n / (D + 1) ∣ n := ⟨D + 1, by rw [mul_comm]; exact (Nat.mul_div_cancel' ha_dvd).symm⟩
      have hb_pos : 0 < n / (D + 1) := Nat.pos_of_dvd_of_pos hb_dvd hn0
      have hnb : n / (n / (D + 1)) = D + 1 := by
        have hmul : n = n / (D + 1) * (D + 1) := by rw [mul_comm]; exact (Nat.mul_div_cancel' ha_dvd).symm
        calc n / (n / (D + 1)) = (n / (D + 1) * (D + 1)) / (n / (D + 1)) := congrArg (· / (n / (D + 1))) hmul
          _ = D + 1 := Nat.mul_div_cancel_left (D + 1) hb_pos
      refine ⟨addIf_nodup _ _ _ (addIf_nodup _ _ _ hnodup), ?_, ?_⟩
      · intro x hx
        rcases addIf_mem_imp _ _ _ _ hx with ⟨rfl, hb⟩ | hx1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          exact ⟨hb_pos, hb.1, hb_dvd, by rw [hnb]; exact hb.2⟩
        · rcases addIf_mem_imp _ _ _ _ hx1 with ⟨rfl, ha⟩ | hx0
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
            exact ⟨by omega, ha.1, ha_dvd, ha.2⟩
          · exact hok x hx0
      · intro x hdvd hxlt hcop hle
        rcases hle with h1 | h2
        · by_cases hlt : x ≤ D
          · exact addIf_mem_old _ _ _ _ (addIf_mem_old _ _ _ _ (hcov x hdvd hxlt hcop (Or.inl hlt)))
          · have hxeq : x = D + 1 := by omega
            subst hxeq
            exact addIf_mem_old _ _ _ _ (addIf_mem_new _ _ _ ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true hxlt, decide_eq_true hcop⟩))
        · by_cases hlt : n / x ≤ D
          · exact addIf_mem_old _ _ _ _ (addIf_mem_old _ _ _ _ (hcov x hdvd hxlt hcop (Or.inr hlt)))
          · have hdiv_eq : n / x = D + 1 := by omega
            have hxeq : x = n / (D + 1) := by
              have hmul : x * (D + 1) = n := by rw [← hdiv_eq]; exact Nat.mul_div_cancel' hdvd
              rw [← hmul, Nat.mul_div_cancel x (by omega)]
            subst hxeq
            rw [hdiv_eq] at hcop
            exact addIf_mem_new _ _ _ ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true hxlt, decide_eq_true hcop⟩)
    · rw [if_neg hmod]
      refine ⟨hnodup, hok, ?_⟩
      intro x hdvd hxlt hcop hle
      rcases hle with h1 | h2
      · by_cases hlt : x ≤ D
        · exact hcov x hdvd hxlt hcop (Or.inl hlt)
        · have heq : x = D + 1 := by omega
          rw [heq] at hdvd; exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
      · by_cases hlt : n / x ≤ D
        · exact hcov x hdvd hxlt hcop (Or.inr hlt)
        · have hdiv_eq : n / x = D + 1 := by omega
          have hmul : (D + 1) * x = n := by rw [mul_comm, ← hdiv_eq]; exact Nat.mul_div_cancel' hdvd
          exact absurd (Nat.mod_eq_zero_of_dvd ⟨x, hmul.symm⟩) hmod

private lemma sum_toFinset_of_nodup : ∀ l : List ℕ, l.Nodup → ∑ x ∈ l.toFinset, x = l.sum
  | [], _ => by simp
  | a :: tl, h => by
    rw [List.nodup_cons] at h
    have hcons : (a :: tl).toFinset = insert a tl.toFinset := by ext x; simp
    rw [hcons, Finset.sum_insert (by simp [h.1]), sum_toFinset_of_nodup tl h.2, List.sum_cons]

private lemma sum_unitary_eq (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 300) :
    ∑ i ∈ properUnitaryDivisors n, i = (udivListAux n 18).sum := by
  have hprops := udivListAux_props n hn0 18
  have hfin : properUnitaryDivisors n = (udivListAux n 18).toFinset := by
    ext x
    unfold properUnitaryDivisors
    simp only [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset]
    constructor
    · rintro ⟨⟨_, hxlt⟩, hdvd, hcop⟩
      refine hprops.2.2 x hdvd hxlt hcop ?_
      by_contra h
      push Not at h
      have hmul : 19 * 19 ≤ x * (n / x) := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_div_cancel' hdvd] at hmul
      omega
    · intro hx
      obtain ⟨h1, h2, h3, h4⟩ := hprops.2.1 x hx
      exact ⟨⟨h1, h2⟩, h3, h4⟩
  rw [hfin, sum_toFinset_of_nodup _ hprops.1]

private def chk (n : ℕ) : Bool :=
  decide (n = 0) || decide (n = 6) || decide (n = 60) || decide (n = 90) ||
    decide ((udivListAux n 18).sum ≠ n)

private def chkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chk lo && chkRange (lo + 1) n

private lemma chkRange_sound (lo n : ℕ) (h : chkRange lo n = true) :
    ∀ m, lo ≤ m → m < lo + n → chk m = true := by
  induction n generalizing lo with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    simp only [chkRange, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases heq : m = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk_0 : chkRange 0 20 = true := by decide
private lemma chk_1 : chkRange 20 20 = true := by decide
private lemma chk_2 : chkRange 40 20 = true := by decide
private lemma chk_3 : chkRange 60 20 = true := by decide
private lemma chk_4 : chkRange 80 20 = true := by decide
private lemma chk_5 : chkRange 100 20 = true := by decide
private lemma chk_6 : chkRange 120 20 = true := by decide
private lemma chk_7 : chkRange 140 20 = true := by decide
private lemma chk_8 : chkRange 160 20 = true := by decide
private lemma chk_9 : chkRange 180 20 = true := by decide
private lemma chk_10 : chkRange 200 20 = true := by decide
private lemma chk_11 : chkRange 220 20 = true := by decide
private lemma chk_12 : chkRange 240 20 = true := by decide
private lemma chk_13 : chkRange 260 20 = true := by decide
private lemma chk_14 : chkRange 280 20 = true := by decide
private lemma chk_15 : chkRange 300 1 = true := by decide

private lemma chk_all (m : ℕ) (hlo : 0 ≤ m) (hm : m < 301) : chk m = true := by
  if h0 : m < 20 then
    exact chkRange_sound 0 20 chk_0 m (by omega) h0
  else
  if h1 : m < 40 then
    exact chkRange_sound 20 20 chk_1 m (by omega) h1
  else
  if h2 : m < 60 then
    exact chkRange_sound 40 20 chk_2 m (by omega) h2
  else
  if h3 : m < 80 then
    exact chkRange_sound 60 20 chk_3 m (by omega) h3
  else
  if h4 : m < 100 then
    exact chkRange_sound 80 20 chk_4 m (by omega) h4
  else
  if h5 : m < 120 then
    exact chkRange_sound 100 20 chk_5 m (by omega) h5
  else
  if h6 : m < 140 then
    exact chkRange_sound 120 20 chk_6 m (by omega) h6
  else
  if h7 : m < 160 then
    exact chkRange_sound 140 20 chk_7 m (by omega) h7
  else
  if h8 : m < 180 then
    exact chkRange_sound 160 20 chk_8 m (by omega) h8
  else
  if h9 : m < 200 then
    exact chkRange_sound 180 20 chk_9 m (by omega) h9
  else
  if h10 : m < 220 then
    exact chkRange_sound 200 20 chk_10 m (by omega) h10
  else
  if h11 : m < 240 then
    exact chkRange_sound 220 20 chk_11 m (by omega) h11
  else
  if h12 : m < 260 then
    exact chkRange_sound 240 20 chk_12 m (by omega) h12
  else
  if h13 : m < 280 then
    exact chkRange_sound 260 20 chk_13 m (by omega) h13
  else
  if h14 : m < 300 then
    exact chkRange_sound 280 20 chk_14 m (by omega) h14
  else
    exact chkRange_sound 300 1 chk_15 m (by omega) hm

private lemma fac_eq (n p e r : ℕ) (hp : p.Prime) (hr0 : r ≠ 0) (hr : ¬ p ∣ r)
    (heq : n = p ^ e * r) : n.factorization p = e := by
  rw [heq, Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp.pos)) hr0, Finsupp.add_apply,
      Nat.factorization_pow_self hp]
  have h0 : r.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization, Nat.mem_primeFactors]; intro h; exact hr h.2.1)
  omega

theorem solve : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro n hle hup S h2 hcl
  have hc := chk_all n (Nat.zero_le _) (by omega)
  unfold chk at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (((h0 | rfl) | rfl) | rfl) | hne
  · have := hup.2; omega
  · have hf2 : (6 : ℕ).factorization 2 = 1 := fac_eq 6 2 1 3 (by decide) (by decide) (by decide) rfl
    have h3 : 3 ∈ S := hcl 2 h2 (by rw [hf2]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
    intro p hp
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have h23 : p = 2 ∨ p = 3 := by
      have h6 : p ∣ 2 * 3 := hdvd
      rcases hpr.dvd_mul.mp h6 with h | h
      · left; exact (Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
      · right; exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
    rcases h23 with rfl | rfl <;> assumption
  · have hf2 : (60 : ℕ).factorization 2 = 2 := fac_eq 60 2 2 15 (by decide) (by decide) (by decide) rfl
    have h5 : 5 ∈ S := hcl 2 h2 (by rw [hf2]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
    have hf5 : (60 : ℕ).factorization 5 = 1 := fac_eq 60 5 1 12 (by decide) (by decide) (by decide) rfl
    have h3 : 3 ∈ S := hcl 5 h5 (by rw [hf5]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
    intro p hp
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hple : p ≤ 60 := Nat.le_of_dvd (by decide) hdvd
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h60 : p ∣ 2 * (2 * (3 * 5)) := hdvd
      rcases hpr.dvd_mul.mp h60 with h | h
      · left; exact (Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
      · rcases hpr.dvd_mul.mp h with h | h
        · left; exact (Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
        · rcases hpr.dvd_mul.mp h with h | h
          · right; left; exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
          · right; right; exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
    rcases hcases with rfl | rfl | rfl <;> assumption
  · have hf2 : (90 : ℕ).factorization 2 = 1 := fac_eq 90 2 1 45 (by decide) (by decide) (by decide) rfl
    have h3 : 3 ∈ S := hcl 2 h2 (by rw [hf2]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
    have hf3 : (90 : ℕ).factorization 3 = 2 := fac_eq 90 3 2 10 (by decide) (by decide) (by decide) rfl
    have h5 : 5 ∈ S := hcl 3 h3 (by rw [hf3]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
    intro p hp
    obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h90 : p ∣ 2 * (3 * (3 * 5)) := hdvd
      rcases hpr.dvd_mul.mp h90 with h | h
      · left; exact (Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
      · rcases hpr.dvd_mul.mp h with h | h
        · right; left; exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
        · rcases hpr.dvd_mul.mp h with h | h
          · right; left; exact ((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
          · right; right; exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd p h).resolve_left hpr.ne_one
    rcases hcases with rfl | rfl | rfl <;> assumption
  · exfalso
    have hs := hup.1
    rw [sum_unitary_eq n hup.2 hle] at hs
    exact hne hs

end OMA.P_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1.H1 :=
  OMA.P_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R2_H2_R1_H3_R1_H1.solve
