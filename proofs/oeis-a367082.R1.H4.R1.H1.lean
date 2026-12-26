import OMAReductions.R_oeis_a367082_R1_H4_R1

/-
Proof of `oeis-a367082.R1.H4.R1.H1`: for `1 ≤ i ≤ 300`, `1 ≤ j`,
`(a i).Prime → (a j).Prime → a i < a j → i < j`.
Method:
1. If `300 < j`, then `i < j` immediately since `i ≤ 300`.
2. For `1 ≤ i, j ≤ 300`, `terms k` grows only by appending, so `a n = (terms 298).getD (n - 1) 0`
   for every `1 ≤ n ≤ 300`.
3. A 298-step certificate `(q_k, c_k)` verified via `decide +kernel` proves `terms 298 = seq300`
   and checks `a i < a j → i < j` over all prime pairs `1 ≤ i, j ≤ 300`.
-/

namespace OeisA367082R1H4R1H1Proof

open OMA.S_oeis_a367082

private def hasDivSmall (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivSmall n (d + 1) f

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && !hasDivSmall n 2 48

private theorem hasDivSmall_false_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → hasDivSmall p d fuel = false := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    unfold hasDivSmall
    by_cases hgt : d * d > p
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hndvd : ¬ d ∣ p := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · rw [hself] at hgt
          have : p * p > p := by nlinarith [hp.two_le]
          exact hgt this
      have hrem : (p % d == 0) = false := by
        simp [Nat.dvd_iff_mod_eq_zero.mpr.mt hndvd]
      simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      exact ih (d + 1) (by omega)

private theorem hasDivSmall_true_of_not_prime {n : ℕ} (hn2 : 2 ≤ n) (hnlt : n < 2304)
    (hnp : ¬ n.Prime) : hasDivSmall n 2 48 = true := by
  have hmf : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmsq : n.minFac * n.minFac ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : n.minFac < 48 := by nlinarith
  have hm_ge : 2 ≤ n.minFac := hmf.two_le
  suffices ∀ fuel d, 2 ≤ d → d ≤ n.minFac → n.minFac < d + fuel →
      hasDivSmall n d fuel = true from this 48 2 (by decide) hm_ge (by omega)
  intro fuel
  induction fuel with
  | zero => intro d _ _ h; omega
  | succ f ih =>
    intro d hd hle hlt
    unfold hasDivSmall
    have hnotgt : ¬ d * d > n := by nlinarith
    simp only [hnotgt, ↓reduceIte]
    by_cases hdiv : n % d == 0
    · simp [hdiv]
    · simp only [hdiv, Bool.false_eq_true, ↓reduceIte]
      have hdne : d ≠ n.minFac := by
        intro heq
        subst heq
        have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmdvd
        simp [h0] at hdiv
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeFast_iff {n : ℕ} (hnlt : n < 2304) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hn2, hnd⟩
    by_contra hnp
    have ht := hasDivSmall_true_of_not_prime hn2 hnlt hnp
    rw [hnd] at ht
    simp at ht
  · intro hp
    exact ⟨hp.two_le, hasDivSmall_false_of_prime hp 48 2 (by decide)⟩

private def checkNoSymAbove (x y lo : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 =>
    let p := lo + f
    (((x % p == 0) == (y % p == 0)) || !isPrimeFast p) && checkNoSymAbove x y lo f

private theorem checkNoSymAbove_sound (x y lo : ℕ) :
    ∀ f : ℕ, checkNoSymAbove x y lo f = true →
      ∀ p, lo ≤ p → p < lo + f → p < 2304 → p.Prime → (p ∣ x ↔ p ∣ y) := by
  intro f
  induction f with
  | zero => intro _ p h1 h2; omega
  | succ f ih =>
    intro hchk p hlo hlt h2304 hp
    unfold checkNoSymAbove at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hcur, hrest⟩ := hchk
    by_cases heq : p = lo + f
    · subst heq
      rw [Bool.or_eq_true] at hcur
      rcases hcur with hmod | hnp
      · simp only [beq_iff_eq] at hmod
        have hx : (x % (lo + f) == 0) = true ↔ lo + f ∣ x := by
          simp [Nat.dvd_iff_mod_eq_zero]
        have hy : (y % (lo + f) == 0) = true ↔ lo + f ∣ y := by
          simp [Nat.dvd_iff_mod_eq_zero]
        rw [← hx, ← hy, hmod]
      · have hpt := (isPrimeFast_iff h2304).mpr hp
        simp [hpt] at hnp
    · exact ih hrest p hlo (by omega) h2304 hp

private def checkNoFreshBelow (x y : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 =>
    (!isPrimeFast f || (x % f == 0) || (y % f == 0)) && checkNoFreshBelow x y f

private theorem checkNoFreshBelow_sound (x y : ℕ) :
    ∀ f : ℕ, checkNoFreshBelow x y f = true →
      ∀ p, p < f → p < 2304 → p.Prime → p ∣ x ∨ p ∣ y := by
  intro f
  induction f with
  | zero => intro _ p hp; omega
  | succ f ih =>
    intro hchk p hlt h2304 hp
    unfold checkNoFreshBelow at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hcur, hrest⟩ := hchk
    by_cases heq : p = f
    · subst heq
      have hpt := (isPrimeFast_iff h2304).mpr hp
      simp only [hpt, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hcur
      rcases hcur with hx | hy
      · exact Or.inl (Nat.dvd_of_mod_eq_zero hx)
      · exact Or.inr (Nat.dvd_of_mod_eq_zero hy)
    · exact ih hrest p (by omega) h2304 hp

private def checkQ (x y qv : ℕ) : Bool :=
  let hi := max x y
  decide (0 < x) && decide (0 < y) && decide (hi < 2300) && decide (qv < 2300) &&
  isPrimeFast qv &&
  if (x % qv == 0) != (y % qv == 0) then
    checkNoSymAbove x y (qv + 1) (hi + 1 - (qv + 1))
  else
    (x % qv != 0) && (y % qv != 0) &&
    checkNoSymAbove x y 0 (hi + 1) &&
    checkNoFreshBelow x y qv

private theorem checkQ_sound {x y qv : ℕ} (h : checkQ x y qv = true) :
    q x y = qv := by
  unfold checkQ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hx0, hy0⟩, hhi⟩, hqv_lt⟩, hqp_b⟩, hbranch⟩ := h
  have hqp : qv.Prime := (isPrimeFast_iff (by omega)).mp hqp_b
  unfold q
  by_cases hsym : (x % qv == 0) != (y % qv == 0)
  · simp only [hsym, ↓reduceIte] at hbranch
    have hqv_sym : qv ∣ x ↔ ¬ qv ∣ y := by
      have hx : (x % qv == 0) = true ↔ qv ∣ x := by simp [Nat.dvd_iff_mod_eq_zero]
      have hy : (y % qv == 0) = true ↔ qv ∣ y := by simp [Nat.dvd_iff_mod_eq_zero]
      cases hxb : (x % qv == 0) <;> cases hyb : (y % qv == 0) <;> simp_all
    have hex : ∃ p : ℕ, p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y) := ⟨qv, hqp, hqv_sym⟩
    rw [if_pos hex]
    have hle : ∀ p ∈ {p : ℕ | p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y)}, p ≤ qv := by
      intro p ⟨hp, hpsym⟩
      by_contra hgt
      have hp_le_hi : p ≤ max x y := by
        by_cases hpx : p ∣ x
        · exact (Nat.le_of_dvd hx0 hpx).trans (le_max_left x y)
        · have hpy : p ∣ y := by tauto
          exact (Nat.le_of_dvd hy0 hpy).trans (le_max_right x y)
      have heqv := checkNoSymAbove_sound x y (qv + 1) (max x y + 1 - (qv + 1)) hbranch
        p (by omega) (by omega) (by omega) hp
      tauto
    have hbdd : BddAbove {p : ℕ | p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y)} := ⟨qv, hle⟩
    exact le_antisymm (csSup_le ⟨qv, hqp, hqv_sym⟩ hle) (le_csSup hbdd ⟨hqp, hqv_sym⟩)
  · simp only [hsym, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hbranch
    obtain ⟨⟨⟨hxnd, hynd⟩, hnosym⟩, hnofresh⟩ := hbranch
    have hnotex : ¬ ∃ p : ℕ, p.Prime ∧ (p ∣ x ↔ ¬ p ∣ y) := by
      rintro ⟨p, hp, hpsym⟩
      have hp_le_hi : p ≤ max x y := by
        by_cases hpx : p ∣ x
        · exact (Nat.le_of_dvd hx0 hpx).trans (le_max_left x y)
        · have hpy : p ∣ y := by tauto
          exact (Nat.le_of_dvd hy0 hpy).trans (le_max_right x y)
      have heqv := checkNoSymAbove_sound x y 0 (max x y + 1) hnosym
        p (by omega) (by omega) (by omega) hp
      tauto
    rw [if_neg hnotex]
    have hqv_mem : qv ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y} :=
      ⟨hqp, Nat.dvd_iff_mod_eq_zero.mp.mt hxnd, Nat.dvd_iff_mod_eq_zero.mp.mt hynd⟩
    have hge : ∀ p ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ x ∧ ¬ p ∣ y}, qv ≤ p := by
      intro p ⟨hp, hpx, hpy⟩
      by_contra hlt
      rcases checkNoFreshBelow_sound x y qv hnofresh p (by omega) (by omega) hp with hd | hd
      · exact hpx hd
      · exact hpy hd
    exact le_antisymm (Nat.sInf_le hqv_mem) (le_csInf ⟨qv, hqv_mem⟩ hge)

private def checkMinMultK (L : List ℕ) (qv : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    (if k == 0 then true else L.contains (k * qv)) && checkMinMultK L qv k

private theorem checkMinMultK_sound (L : List ℕ) (qv : ℕ) :
    ∀ n : ℕ, checkMinMultK L qv n = true →
      ∀ k, 0 < k → k < n → k * qv ∈ L := by
  intro n
  induction n with
  | zero => intro _ k _ hlt; omega
  | succ n ih =>
    intro hchk k hk0 hlt
    unfold checkMinMultK at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hcur, hrest⟩ := hchk
    by_cases heq : k = n
    · subst heq
      have hne0 : (k == 0) = false := beq_false_of_ne (by omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcur
      exact List.contains_iff_mem.mp hcur
    · exact ih hrest k hk0 (by omega)

private def checkStep (L : List ℕ) (qv cv : ℕ) : Bool :=
  let x := L.getLastD 0
  let y := L.dropLast.getLastD 0
  checkQ x y qv &&
  decide (0 < cv) &&
  !L.contains cv &&
  (cv % qv == 0) &&
  checkMinMultK L qv (cv / qv)

private theorem checkStep_sound {L : List ℕ} {qv cv : ℕ} (h : checkStep L qv cv = true) :
    next L = cv := by
  unfold checkStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hq, hcv0⟩, hnotmem⟩, hdvd0⟩, hmin⟩ := h
  have hq_eq : q (L.getLastD 0) (L.dropLast.getLastD 0) = qv := checkQ_sound hq
  unfold next
  rw [hq_eq]
  have hcv_notmem : cv ∉ L := fun hm => by
    have := List.contains_iff_mem.mpr hm
    rw [hnotmem] at this
    simp at this
  have hcv_dvd : qv ∣ cv := Nat.dvd_of_mod_eq_zero hdvd0
  have hcv_mem : cv ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ qv ∣ m} :=
    ⟨hcv0, hcv_notmem, hcv_dvd⟩
  have hqv_pos : 0 < qv := by
    by_contra h0
    have hq0 : qv = 0 := by omega
    rw [hq0, zero_dvd_iff] at hcv_dvd
    omega
  have hge : ∀ m ∈ {m : ℕ | 0 < m ∧ m ∉ L ∧ qv ∣ m}, cv ≤ m := by
    intro m ⟨hm0, hmnm, hmdvd⟩
    by_contra hlt
    obtain ⟨k, hk⟩ := hmdvd
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [mul_zero] at hk; omega
      · exact hpos
    have hcv_eq : cv / qv * qv = cv := Nat.div_mul_cancel hcv_dvd
    have hklt : k < cv / qv := by
      have : k * qv < cv / qv * qv := by rw [hcv_eq, mul_comm]; omega
      exact (Nat.mul_lt_mul_right hqv_pos).mp this
    have hmem := checkMinMultK_sound L qv (cv / qv) hmin k hk0 hklt
    rw [mul_comm, ← hk] at hmem
    exact hmnm hmem
  exact le_antisymm (Nat.sInf_le hcv_mem) (le_csInf ⟨cv, hcv_mem⟩ hge)

private def checkAllSteps : List ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | L, [], target => L == target
  | L, (qv, cv) :: rest, target =>
    checkStep L qv cv && checkAllSteps (L ++ [cv]) rest target

private theorem checkAllSteps_sound :
    ∀ (steps : List (ℕ × ℕ)) (k : ℕ) (target : List ℕ),
      checkAllSteps (terms k) steps target = true →
      terms (k + steps.length) = target := by
  intro steps
  induction steps with
  | nil =>
    intro k target h
    unfold checkAllSteps at h
    simpa using beq_iff_eq.mp h
  | cons qc rest ih =>
    intro k target h
    rcases qc with ⟨qv, cv⟩
    unfold checkAllSteps at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hstep, hrest⟩ := h
    have hnext : next (terms k) = cv := checkStep_sound hstep
    have htk1 : terms (k + 1) = terms k ++ [cv] := by
      simp [terms, hnext]
    rw [← htk1] at hrest
    have hres := ih (k + 1) target hrest
    simpa [List.length_cons, show k + 1 + rest.length = k + (rest.length + 1) by omega] using hres

private def steps298 : List (ℕ × ℕ) :=
  [(2, 4), (3, 3), (3, 6), (2, 8), (3, 9), (3, 12), (2, 10), (5, 5), (2, 14), (7, 7), (2, 16), (7, 21), (7, 28), (3, 15), (7, 35), (7, 42), (5, 20), (7, 49), (7, 56), (2, 18), (7, 63), (7, 70), (5, 25), (7, 77), (11, 11), (7, 84), (11, 22), (11, 33), (3, 24), (11, 44), (11, 55), (5, 30), (11, 66), (11, 88), (3, 27), (11, 99), (11, 110), (5, 40), (11, 121), (11, 132), (3, 36), (11, 143), (13, 13), (11, 154), (13, 26), (13, 39), (3, 45), (13, 52), (13, 65), (5, 50), (13, 78), (13, 91), (7, 98), (13, 104), (13, 117), (3, 48), (13, 130), (13, 156), (5, 60), (13, 169), (13, 182), (7, 105), (13, 195), (13, 208), (5, 75), (13, 221), (17, 17), (13, 234), (17, 34), (17, 51), (3, 54), (17, 68), (17, 85), (5, 80), (17, 102), (17, 119), (7, 112), (17, 136), (17, 153), (3, 57), (19, 19), (3, 69), (23, 23), (3, 72), (23, 46), (23, 92), (3, 81), (23, 115), (23, 138), (5, 90), (23, 161), (23, 184), (7, 126), (23, 207), (23, 230), (5, 95), (23, 253), (23, 276), (11, 165), (23, 299), (23, 322), (13, 247), (23, 345), (23, 368), (5, 100), (23, 391), (23, 414), (17, 170), (23, 437), (23, 460), (19, 38), (23, 483), (23, 506), (11, 176), (23, 529), (23, 552), (3, 87), (29, 29), (3, 93), (31, 31), (3, 96), (31, 62), (31, 124), (3, 108), (31, 155), (31, 186), (5, 120), (31, 217), (31, 248), (7, 133), (31, 279), (31, 310), (5, 125), (31, 341), (31, 372), (11, 187), (31, 403), (31, 434), (13, 260), (31, 465), (31, 496), (5, 135), (31, 527), (31, 558), (17, 204), (31, 589), (31, 620), (19, 76), (31, 651), (31, 682), (11, 198), (31, 713), (31, 744), (23, 575), (31, 775), (31, 806), (13, 273), (31, 837), (31, 868), (7, 140), (31, 899), (31, 930), (29, 58), (31, 961), (31, 992), (2, 32), (31, 1023), (31, 1054), (17, 238), (31, 1085), (31, 1116), (7, 147), (31, 1147), (37, 37), (31, 1178), (37, 74), (37, 111), (3, 114), (37, 148), (37, 185), (5, 145), (37, 222), (37, 259), (7, 168), (37, 296), (37, 333), (3, 123), (41, 41), (3, 129), (43, 43), (3, 141), (47, 47), (3, 144), (47, 94), (47, 188), (3, 150), (47, 235), (47, 282), (5, 160), (47, 329), (47, 376), (7, 175), (47, 423), (47, 470), (5, 180), (47, 517), (47, 564), (11, 209), (47, 611), (47, 658), (13, 286), (47, 705), (47, 752), (5, 190), (47, 799), (47, 846), (17, 255), (47, 893), (47, 940), (19, 152), (47, 987), (47, 1034), (11, 220), (47, 1081), (47, 1128), (23, 598), (47, 1175), (47, 1222), (13, 312), (47, 1269), (47, 1316), (7, 189), (47, 1363), (47, 1410), (29, 116), (47, 1457), (47, 1504), (31, 1209), (47, 1551), (47, 1598), (17, 272), (47, 1645), (47, 1692), (7, 196), (47, 1739), (47, 1786), (37, 370), (47, 1833), (47, 1880), (13, 325), (47, 1927), (47, 1974), (41, 82), (47, 2021), (47, 2068), (43, 86), (47, 2115), (47, 2162), (23, 621), (47, 2209), (47, 2256), (3, 159), (53, 53), (3, 162), (53, 106), (53, 212), (3, 171), (53, 265), (53, 318), (5, 200), (53, 371), (53, 424), (7, 203), (53, 477), (53, 530), (5, 205), (53, 583), (53, 636), (11, 231), (53, 689), (53, 742), (13, 338), (53, 795), (53, 848), (5, 210), (53, 901), (53, 954), (17, 289), (53, 1007), (53, 1060), (19, 228), (53, 1113), (53, 1166), (11, 242), (53, 1219), (53, 1272), (23, 644), (53, 1325)]

private def seq300 : List ℕ :=
  [1, 2, 4, 3, 6, 8, 9, 12, 10, 5, 14, 7, 16, 21, 28, 15, 35, 42, 20, 49, 56, 18, 63, 70, 25, 77, 11, 84, 22, 33, 24, 44, 55, 30, 66, 88, 27, 99, 110, 40, 121, 132, 36, 143, 13, 154, 26, 39, 45, 52, 65, 50, 78, 91, 98, 104, 117, 48, 130, 156, 60, 169, 182, 105, 195, 208, 75, 221, 17, 234, 34, 51, 54, 68, 85, 80, 102, 119, 112, 136, 153, 57, 19, 69, 23, 72, 46, 92, 81, 115, 138, 90, 161, 184, 126, 207, 230, 95, 253, 276, 165, 299, 322, 247, 345, 368, 100, 391, 414, 170, 437, 460, 38, 483, 506, 176, 529, 552, 87, 29, 93, 31, 96, 62, 124, 108, 155, 186, 120, 217, 248, 133, 279, 310, 125, 341, 372, 187, 403, 434, 260, 465, 496, 135, 527, 558, 204, 589, 620, 76, 651, 682, 198, 713, 744, 575, 775, 806, 273, 837, 868, 140, 899, 930, 58, 961, 992, 32, 1023, 1054, 238, 1085, 1116, 147, 1147, 37, 1178, 74, 111, 114, 148, 185, 145, 222, 259, 168, 296, 333, 123, 41, 129, 43, 141, 47, 144, 94, 188, 150, 235, 282, 160, 329, 376, 175, 423, 470, 180, 517, 564, 209, 611, 658, 286, 705, 752, 190, 799, 846, 255, 893, 940, 152, 987, 1034, 220, 1081, 1128, 598, 1175, 1222, 312, 1269, 1316, 189, 1363, 1410, 116, 1457, 1504, 1209, 1551, 1598, 272, 1645, 1692, 196, 1739, 1786, 370, 1833, 1880, 325, 1927, 1974, 82, 2021, 2068, 86, 2115, 2162, 621, 2209, 2256, 159, 53, 162, 106, 212, 171, 265, 318, 200, 371, 424, 203, 477, 530, 205, 583, 636, 231, 689, 742, 338, 795, 848, 210, 901, 954, 289, 1007, 1060, 228, 1113, 1166, 242, 1219, 1272, 644, 1325]

private theorem checkAllSteps_true : checkAllSteps [1, 2] steps298 seq300 = true := by
  decide +kernel

private theorem terms_298_eq : terms 298 = seq300 := by
  have hlen : steps298.length = 298 := by decide +kernel
  have h := checkAllSteps_sound steps298 0 seq300 (by simpa [terms] using checkAllSteps_true)
  simpa [hlen] using h

private theorem terms_length : ∀ k : ℕ, (terms k).length = k + 2 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem terms_getD_mono :
    ∀ (d k idx : ℕ), idx < k + 2 → (terms (k + d)).getD idx 0 = (terms k).getD idx 0 := by
  intro d
  induction d with
  | zero => intro k idx _; rfl
  | succ d ih =>
    intro k idx hlt
    have h1 : terms (k + (d + 1)) = terms (k + d) ++ [next (terms (k + d))] := rfl
    have hlen : idx < (terms (k + d)).length := by rw [terms_length]; omega
    rw [h1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlen,
      ← List.getD_eq_getElem _ _ hlen]
    exact ih k idx hlt

private theorem a_eq_seq300 {n : ℕ} (hn1 : 1 ≤ n) (hn300 : n ≤ 300) :
    a n = seq300.getD (n - 1) 0 := by
  unfold a
  rw [← terms_298_eq]
  by_cases hle : n ≤ 298
  · have h := terms_getD_mono (298 - n) n (n - 1) (by omega)
    rw [show n + (298 - n) = 298 by omega] at h
    exact h.symm
  · have h := terms_getD_mono (n - 298) 298 (n - 1) (by omega)
    rw [show 298 + (n - 298) = n by omega] at h
    exact h

private def seqPairs : List (ℕ × ℕ) :=
  seq300.zipIdx.map fun p => (p.2, p.1)

private def checkOrder : Bool :=
  let ps := seqPairs.filter fun p => isPrimeFast p.2
  ps.all fun p => ps.all fun q => !(p.2 < q.2) || (p.1 < q.1)

private def checkBound300 : Bool :=
  seq300.all fun x => x < 2304

private theorem checkOrder_true : checkOrder = true := by
  decide +kernel

private theorem checkBound300_true : checkBound300 = true := by
  decide +kernel

private theorem mem_seqPairs {k : ℕ} (hk : k < seq300.length) :
    (k, seq300.getD k 0) ∈ seqPairs := by
  unfold seqPairs
  rw [List.mem_map]
  refine ⟨(seq300.getD k 0, k), ?_, rfl⟩
  rw [List.getD_eq_getElem _ _ hk]
  rw [List.mem_iff_getElem]
  refine ⟨k, by simp [hk], by simp⟩

end OeisA367082R1H4R1H1Proof

theorem OMA.solution : OMA.R_oeis_a367082_R1_H4_R1.H1 := by
  intro i j hi300 hi1 hj1 hip hjp hlt
  by_cases hj300 : j ≤ 300
  · rw [OeisA367082R1H4R1H1Proof.a_eq_seq300 hi1 hi300] at hip hlt
    rw [OeisA367082R1H4R1H1Proof.a_eq_seq300 hj1 hj300] at hjp hlt
    have hlen : OeisA367082R1H4R1H1Proof.seq300.length = 300 := by decide +kernel
    have hi_lt2304 : OeisA367082R1H4R1H1Proof.seq300.getD (i - 1) 0 < 2304 := by
      have hmem : OeisA367082R1H4R1H1Proof.seq300.getD (i - 1) 0 ∈
          OeisA367082R1H4R1H1Proof.seq300 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem (by omega)
      exact decide_eq_true_eq.mp (List.all_eq_true.mp OeisA367082R1H4R1H1Proof.checkBound300_true _ hmem)
    have hj_lt2304 : OeisA367082R1H4R1H1Proof.seq300.getD (j - 1) 0 < 2304 := by
      have hmem : OeisA367082R1H4R1H1Proof.seq300.getD (j - 1) 0 ∈
          OeisA367082R1H4R1H1Proof.seq300 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem (by omega)
      exact decide_eq_true_eq.mp (List.all_eq_true.mp OeisA367082R1H4R1H1Proof.checkBound300_true _ hmem)
    have hip_b : OeisA367082R1H4R1H1Proof.isPrimeFast
        (OeisA367082R1H4R1H1Proof.seq300.getD (i - 1) 0) = true :=
      (OeisA367082R1H4R1H1Proof.isPrimeFast_iff hi_lt2304).mpr hip
    have hjp_b : OeisA367082R1H4R1H1Proof.isPrimeFast
        (OeisA367082R1H4R1H1Proof.seq300.getD (j - 1) 0) = true :=
      (OeisA367082R1H4R1H1Proof.isPrimeFast_iff hj_lt2304).mpr hjp
    have hmi : (i - 1, OeisA367082R1H4R1H1Proof.seq300.getD (i - 1) 0) ∈
        OeisA367082R1H4R1H1Proof.seqPairs.filter (fun p => OeisA367082R1H4R1H1Proof.isPrimeFast p.2) :=
      List.mem_filter.mpr ⟨OeisA367082R1H4R1H1Proof.mem_seqPairs (by omega), hip_b⟩
    have hmj : (j - 1, OeisA367082R1H4R1H1Proof.seq300.getD (j - 1) 0) ∈
        OeisA367082R1H4R1H1Proof.seqPairs.filter (fun p => OeisA367082R1H4R1H1Proof.isPrimeFast p.2) :=
      List.mem_filter.mpr ⟨OeisA367082R1H4R1H1Proof.mem_seqPairs (by omega), hjp_b⟩
    have h1 := List.all_eq_true.mp OeisA367082R1H4R1H1Proof.checkOrder_true _ hmi
    have h2 := List.all_eq_true.mp h1 _ hmj
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
    rcases h2 with hnotlt | hij
    · exact absurd hlt hnotlt
    · omega
  · omega
