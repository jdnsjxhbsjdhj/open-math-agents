import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H3.R1.H1.

Covers all 16 residue classes mod 162 in (258280326, 774840978] = (2 * 3 ^ 17, 2 * 3 ^ 18]
using a 3-adic lifting tree modulo 3 ^ 39 (62-bit unboxed arithmetic) with bottom-level
skipping of t = 0 and a 44-element exception table checked modulo 3 ^ 56.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1 (valDigit0_15)

private def K : ℕ := 39
private def M : ℕ := 4052555153018976267
private def S17 : ℕ := 3093073079603786119
private def M56 : ℕ := 3 ^ 56

private theorem M_eq : M = 3 ^ K := by decide +kernel

private def powTwoMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powTwoMod m fuel (n / 2)
    (t * t * (if n % 2 = 0 then 1 else 2)) % m

private theorem powTwoMod_eq (m fuel n : ℕ) (h : n < 2 ^ fuel) :
    powTwoMod m fuel n = 2 ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powTwoMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powTwoMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else 2) = (2 : ℕ) ^ (n % 2) := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh <;> simp [hh]
    rw [hbit]
    calc
      _ = (2 ^ (n / 2) * 2 ^ (n / 2) * 2 ^ (n % 2)) % m :=
        ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul (Nat.ModEq.refl _)
      _ = 2 ^ n % m := by rw [← pow_add, ← pow_add]; congr 2; omega

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private def memList (w : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => (w == a) || memList w l

private theorem memList_sound (w : ℕ) : ∀ l : List ℕ, memList w l = true → w ∈ l
  | [], h => by simp [memList] at h
  | a :: l, h => by
    simp only [memList, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (memList_sound w l h)

private theorem pow2_period_exists (k : ℕ) : ∃ c, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * c := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3, ?_⟩
    have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← pow_mul]; congr 1; rw [pow_succ]; ring
    rw [hpow, hc, show 2 * k + 1 = k + (k + 1) by omega, pow_add 3 k (k + 1)]
    simp only [pow_succ]
    ring

private theorem pow2_mod_period (k n : ℕ) :
    2 ^ n % 3 ^ (k + 1) = 2 ^ (n % (2 * 3 ^ k)) % 3 ^ (k + 1) := by
  obtain ⟨c, hc⟩ := pow2_period_exists k
  have h1 : 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k + 1)] := by
    change 2 ^ (2 * 3 ^ k) % 3 ^ (k + 1) = 1 % 3 ^ (k + 1)
    rw [hc, Nat.add_mul_mod_self_left]
  have hq : 2 ^ (2 * 3 ^ k * (n / (2 * 3 ^ k))) ≡ 1 [MOD 3 ^ (k + 1)] := by
    rw [pow_mul]
    simpa only [one_pow] using h1.pow (n / (2 * 3 ^ k))
  have hfull : 2 ^ n ≡ 2 ^ (n % (2 * 3 ^ k)) [MOD 3 ^ (k + 1)] := by
    conv_lhs => rw [← Nat.div_add_mod n (2 * 3 ^ k), pow_add]
    simpa only [one_mul] using hq.mul (Nat.ModEq.refl (2 ^ (n % (2 * 3 ^ k))))
  exact hfull

private def stepPow : ℕ → ℕ
  | 0 => 4 % M
  | j + 1 => let t := stepPow j; ((t * t) % M * t) % M

private theorem stepPow_eq (j : ℕ) : stepPow j = 2 ^ (2 * 3 ^ j) % M := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [stepPow, ih]
    have hpow : 2 ^ (2 * 3 ^ (j + 1)) = 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
    rw [hpow]
    change ((2 ^ (2 * 3 ^ j) % M * (2 ^ (2 * 3 ^ j) % M)) % M * (2 ^ (2 * 3 ^ j) % M)) % M = _
    have h1 : (2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M) ≡
        2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
      (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    have h2 : ((2 ^ (2 * 3 ^ j) % M) * (2 ^ (2 * 3 ^ j) % M)) % M ≡
        2 ^ (2 * 3 ^ j) * 2 ^ (2 * 3 ^ j) [MOD M] :=
      (Nat.mod_modEq _ _).trans h1
    exact h2.mul (Nat.mod_modEq _ _)

private theorem S17_eq : S17 = 2 ^ 258280326 % M := by
  have h1 : S17 = stepPow 17 := by decide +kernel
  rw [h1, stepPow_eq 17]
  norm_num

private theorem mul_step_eq (r d x s : ℕ) (hx : x = 2 ^ r % M) (hs : s = 2 ^ d % M) :
    (x * s) % M = 2 ^ (r + d) % M := by
  rw [hx, hs, pow_add]
  exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))

private theorem digit_from_period (k r x n : ℕ) (hk : k < K) (hx : x = 2 ^ r % M)
    (hmod : n % (2 * 3 ^ k) = r) (hdig : x / 3 ^ k % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  apply digitTwo (i := k)
  rw [digitModPow (2 ^ n) (k + 1) k (by omega), pow2_mod_period k n, hmod,
    ← digitModPow (2 ^ r) (k + 1) k (by omega), digitModPow (2 ^ r) K k hk,
    ← M_eq, ← hx]
  exact hdig

private def treeOk (leaf : ℕ → ℕ → Bool) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], r, x => leaf r x
  | (p, stepExp, s) :: rest, r, x =>
    let x1 := (x * s) % M
    let x2 := (x1 * s) % M
    ((x / p % 3 == 2) || treeOk leaf rest r x) &&
    ((x1 / p % 3 == 2) || treeOk leaf rest (r + stepExp) x1) &&
    ((x2 / p % 3 == 2) || treeOk leaf rest (r + 2 * stepExp) x2)

private def levelsValid : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | k, (p, stepExp, s) :: rest =>
    decide (1 ≤ k) && decide (k < K) && (p == 3 ^ k) && (stepExp == 2 * 3 ^ (k - 1)) &&
    (s == stepPow (k - 1)) && levelsValid (k + 1) rest

private theorem treeOk_sound (leaf : ℕ → ℕ → Bool) (P : ℕ → Prop) :
    ∀ (lvls : List (ℕ × ℕ × ℕ)) (k r x n : ℕ),
      levelsValid k lvls = true →
      x = 2 ^ r % M →
      n % (2 * 3 ^ (k - 1)) = r →
      treeOk leaf lvls r x = true →
      (∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + lvls.length - 1)) = r' →
        leaf r' x' = true → P n) →
      2 ∈ Nat.digits 3 (2 ^ n) ∨ P n
  | [], k, r, x, n, _, hx, hmod, hok, hleaf => by
    simp only [treeOk] at hok
    exact Or.inr (hleaf r x hx (by simpa using hmod) hok)
  | (p, stepExp, s) :: rest, k, r, x, n, hval, hx, hmod, hok, hleaf => by
    simp only [levelsValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hval
    rcases hval with ⟨hk1, hk_lt, hp, hse, hs0, hrest⟩
    have hs : s = 2 ^ (2 * 3 ^ (k - 1)) % M := hs0.trans (stepPow_eq (k - 1))
    simp only [treeOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨h0, h1⟩, h2⟩
    have hperiod_eq : 2 * 3 ^ k = 3 * (2 * 3 ^ (k - 1)) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hdiv_mod : n % (2 * 3 ^ k) =
        r + (n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1))) * (2 * 3 ^ (k - 1)) := by
      have hdvd : 2 * 3 ^ (k - 1) ∣ 2 * 3 ^ k := ⟨3, by rw [hperiod_eq]; ring⟩
      have hm : (n % (2 * 3 ^ k)) % (2 * 3 ^ (k - 1)) = r := by
        rw [Nat.mod_mod_of_dvd n hdvd]; exact hmod
      have hda := Nat.div_add_mod (n % (2 * 3 ^ k)) (2 * 3 ^ (k - 1))
      rw [hm, mul_comm] at hda
      omega
    have ht_lt : n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1)) < 3 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc
        n % (2 * 3 ^ k) < 2 * 3 ^ k := Nat.mod_lt _ (by positivity)
        _ = 3 * (2 * 3 ^ (k - 1)) := hperiod_eq
    have hx1 : (x * s) % M = 2 ^ (r + stepExp) % M := by
      rw [hse]; exact mul_step_eq r (2 * 3 ^ (k - 1)) x s hx hs
    have hx2 : (((x * s) % M) * s) % M = 2 ^ (r + 2 * stepExp) % M := by
      have hr2 : r + 2 * stepExp = (r + stepExp) + 2 * 3 ^ (k - 1) := by rw [hse]; omega
      rw [hr2]
      exact mul_step_eq (r + stepExp) (2 * 3 ^ (k - 1)) ((x * s) % M) s hx1 hs
    have hleaf' : ∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + 1 + rest.length - 1)) = r' →
        leaf r' x' = true → P n := by
      intro r' x' hx' hm' hl'
      apply hleaf r' x' hx'
      · have hexp : k + ((p, stepExp, s) :: rest).length - 1 = k + 1 + rest.length - 1 := by
          simp only [List.length_cons]; omega
        rw [hexp]
        exact hm'
      · exact hl'
    set t := n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1))
    interval_cases t
    · have hm0 : n % (2 * 3 ^ k) = r := by simpa using hdiv_mod
      rcases h0 with hd | hsub
      · exact Or.inl (digit_from_period k r x n hk_lt hx hm0 (hp ▸ hd))
      · exact treeOk_sound leaf P rest (k + 1) r x n hrest hx hm0 hsub hleaf'
    · have hm1 : n % (2 * 3 ^ k) = r + stepExp := by rw [hse]; simpa using hdiv_mod
      rcases h1 with hd | hsub
      · exact Or.inl (digit_from_period k (r + stepExp) ((x * s) % M) n hk_lt hx1 hm1 (hp ▸ hd))
      · exact treeOk_sound leaf P rest (k + 1) (r + stepExp) ((x * s) % M) n hrest hx1 hm1 hsub hleaf'
    · have hm2 : n % (2 * 3 ^ k) = r + 2 * stepExp := by rw [hse]; exact hdiv_mod
      rcases h2 with hd | hsub
      · exact Or.inl (digit_from_period k (r + 2 * stepExp) (((x * s) % M) * s % M) n
          hk_lt hx2 hm2 (hp ▸ hd))
      · exact treeOk_sound leaf P rest (k + 1) (r + 2 * stepExp) (((x * s) % M) * s % M) n
          hrest hx2 hm2 hsub hleaf'

private def allExc : List ℕ := [324336474, 385245072, 644076362, 705736640, 390142496, 711998912, 423197630, 683964668, 402053078, 407831618, 301897878, 507460812, 679245776, 275662790, 491317218, 705462104, 306557192, 363479618, 359103518, 316327256, 666685466, 715442930, 410351256, 453991626, 752487318, 648229304, 764618366, 461834862, 574769274, 516448302, 408492800, 644605370, 629708984, 501708750, 475056996, 734299602, 603329760, 337593222, 607386078, 280947654, 315188784, 684094236, 343571532, 349782936]

private theorem allExc_ok : allExc.all (fun r => hasTwo 56 (powTwoMod M56 30 r)) = true := by
  decide +kernel

private theorem exc_sound (r : ℕ) (hr : r ∈ allExc) (hlt : r < 2 ^ 30) :
    2 ∈ Nat.digits 3 (2 ^ r) := by
  have h := List.all_eq_true.mp allExc_ok r hr
  rw [powTwoMod_eq M56 30 r hlt] at h
  obtain ⟨i, hi, hdig⟩ := hasTwoSound 56 _ h
  apply digitTwo (i := i)
  rw [digitModPow (2 ^ r) 56 i hi]
  exact hdig

private def leaf18 (exc : List ℕ) (r x : ℕ) : Bool :=
  let x1 := (x * S17) % M
  let x2 := (x1 * S17) % M
  (hasTwo 21 (x1 / 387420489) || memList (r + 258280326) exc) &&
  (hasTwo 21 (x2 / 387420489) || memList (r + 516560652) exc)

private def levels5 : List (ℕ × ℕ × ℕ) := [(243, 162, 1501126079983288264), (729, 486, 3654079207732200961), (2187, 1458, 3722143408108805701), (6561, 4374, 2728063732663164484), (19683, 13122, 1054179768019053061), (59049, 39366, 144479310983436295)]
private def levels11 : List (ℕ × ℕ × ℕ) := [(177147, 118098, 1102574928067805899), (531441, 354294, 2957421310799409640), (1594323, 1062882, 3868365503099167264), (4782969, 3188646, 1692155305103741218), (14348907, 9565938, 963653290965880111), (43046721, 28697814, 2348642630960334865), (129140163, 86093442, 2165072715445255399)]

private theorem levels5_valid : levelsValid 5 levels5 = true := by
  decide +kernel

private theorem levels11_valid : levelsValid 11 levels11 = true := by
  decide +kernel

private def sub11 (exc : List ℕ) (r : ℕ) : Prop :=
  (treeOk (leaf18 exc) levels11 r (powTwoMod M 17 r) &&
    exc.all (fun e => memList e allExc)) = true

private theorem sub11_sound (exc : List ℕ) (r n : ℕ) (hr : r < 118098) (hmod : n % 118098 = r)
    (hlo : 258280326 < n) (hhi : n < 774840978) (hok : sub11 exc r) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  simp only [sub11, Bool.and_eq_true] at hok
  rcases hok with ⟨htree, hsub⟩
  have hx : powTwoMod M 17 r = 2 ^ r % M := powTwoMod_eq M 17 r (by omega)
  have hm : n % (2 * 3 ^ (11 - 1)) = r := by
    rw [show 2 * 3 ^ (11 - 1) = 118098 by norm_num]; exact hmod
  have hres := treeOk_sound (leaf18 exc) (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    levels11 11 r (powTwoMod M 17 r) n levels11_valid hx hm htree (by
      intro r' x' hx' hm' hlf
      have h258 : 2 * 3 ^ (11 + levels11.length - 1) = 258280326 := by simp [levels11]
      rw [h258] at hm'
      simp only [leaf18, Bool.and_eq_true, Bool.or_eq_true] at hlf
      rcases hlf with ⟨h1, h2⟩
      have hx1 : (x' * S17) % M = 2 ^ (r' + 258280326) % M :=
        mul_step_eq r' 258280326 x' S17 hx' S17_eq
      have hx2 : ((x' * S17) % M * S17) % M = 2 ^ (r' + 516560652) % M := by
        have : r' + 516560652 = (r' + 258280326) + 258280326 := by omega
        rw [this]
        exact mul_step_eq (r' + 258280326) 258280326 ((x' * S17) % M) S17 hx1 S17_eq
      have hq : n / 258280326 = 1 ∨ n / 258280326 = 2 := by omega
      rcases hq with hq1 | hq2
      · have hn : n = r' + 258280326 := by omega
        rcases h1 with hht | hmem
        · obtain ⟨i, hi, hdig⟩ := hasTwoSound 21 _ hht
          apply digitTwo (i := 18 + i)
          rw [digitModPow (2 ^ n) K (18 + i) (by unfold K; omega),
            ← M_eq, hn, ← hx1, pow_add, ← Nat.div_div_eq_div_mul,
            show (3 : ℕ) ^ 18 = 387420489 by norm_num]
          exact hdig
        · have he1 : n ∈ exc := hn ▸ memList_sound _ exc hmem
          have he2 : n ∈ allExc := memList_sound n allExc (List.all_eq_true.mp hsub n he1)
          exact exc_sound n he2 (by omega)
      · have hn : n = r' + 516560652 := by omega
        rcases h2 with hht | hmem
        · obtain ⟨i, hi, hdig⟩ := hasTwoSound 21 _ hht
          apply digitTwo (i := 18 + i)
          rw [digitModPow (2 ^ n) K (18 + i) (by unfold K; omega),
            ← M_eq, hn, ← hx2, pow_add, ← Nat.div_div_eq_div_mul,
            show (3 : ℕ) ^ 18 = 387420489 by norm_num]
          exact hdig
        · have he1 : n ∈ exc := hn ▸ memList_sound _ exc hmem
          have he2 : n ∈ allExc := memList_sound n allExc (List.all_eq_true.mp hsub n he1)
          exact exc_sound n he2 (by omega))
  rcases hres with h | h <;> exact h

private theorem row_sound (c : ℕ) (hc : c < 2 ^ 8) (roots : List ℕ)
    (hlift : treeOk (fun r _ => decide (r ∈ roots)) levels5 c (powTwoMod M 8 c) = true)
    (hall : ∀ r ∈ roots, ∃ exc, sub11 exc r)
    (n : ℕ) (hmod : n % 162 = c) (hlo : 258280326 < n) (hhi : n < 774840978) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 c = 2 ^ c % M := powTwoMod_eq M 8 c hc
  have hm : n % (2 * 3 ^ (5 - 1)) = c := by
    rw [show 2 * 3 ^ (5 - 1) = 162 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r ∈ roots)) (fun m => m % 118098 ∈ roots)
    levels5 5 c (powTwoMod M 8 c) n levels5_valid hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h118 : 2 * 3 ^ (5 + levels5.length - 1) = 118098 := by simp [levels5]
      rw [h118] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · obtain ⟨exc, hsub⟩ := hall _ hmem
    exact sub11_sound exc (n % 118098) n (Nat.mod_lt _ (by decide)) rfl hlo hhi hsub

private theorem mem_cons_ok {a : ℕ} {l : List ℕ} {exc : List ℕ}
    (ha : sub11 exc a) (hl : ∀ r ∈ l, ∃ e, sub11 e r) :
    ∀ r ∈ a :: l, ∃ e, sub11 e r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨exc, ha⟩
  · exact hl r hr

private theorem mem_nil_ok : ∀ r ∈ ([] : List ℕ), ∃ e, sub11 e r := by
  intro r hr; cases hr

private theorem endpoint_774840978 : 2 ∈ Nat.digits 3 (2 ^ 774840978) := by
  have hpow : 774840978 = 2 * (3 ^ 18 * 1) := by norm_num
  rw [hpow]
  exact valDigit0_15 18 1 1 (by decide) (by decide) (by decide +kernel)

private theorem t_0 : sub11 [] 0 := by unfold sub11; decide +kernel
private theorem t_39366 : sub11 [324336474] 39366 := by unfold sub11; decide +kernel
private theorem t_52488 : sub11 [] 52488 := by unfold sub11; decide +kernel
private theorem t_91854 : sub11 [] 91854 := by unfold sub11; decide +kernel
private theorem t_17496 : sub11 [] 17496 := by unfold sub11; decide +kernel
private theorem t_96228 : sub11 [] 96228 := by unfold sub11; decide +kernel
private theorem t_30618 : sub11 [] 30618 := by unfold sub11; decide +kernel
private theorem t_69984 : sub11 [] 69984 := by unfold sub11; decide +kernel
private theorem t_45198 : sub11 [] 45198 := by unfold sub11; decide +kernel
private theorem t_84564 : sub11 [] 84564 := by unfold sub11; decide +kernel
private theorem t_32076 : sub11 [] 32076 := by unfold sub11; decide +kernel
private theorem t_110808 : sub11 [] 110808 := by unfold sub11; decide +kernel
private theorem t_10206 : sub11 [] 10206 := by unfold sub11; decide +kernel
private theorem t_88938 : sub11 [] 88938 := by unfold sub11; decide +kernel
private theorem t_23328 : sub11 [] 23328 := by unfold sub11; decide +kernel
private theorem t_62694 : sub11 [] 62694 := by unfold sub11; decide +kernel
private theorem t_54432 : sub11 [] 54432 := by unfold sub11; decide +kernel
private theorem t_93798 : sub11 [] 93798 := by unfold sub11; decide +kernel
private theorem t_28188 : sub11 [] 28188 := by unfold sub11; decide +kernel
private theorem t_106920 : sub11 [] 106920 := by unfold sub11; decide +kernel
private theorem t_10692 : sub11 [] 10692 := by unfold sub11; decide +kernel
private theorem t_50058 : sub11 [] 50058 := by unfold sub11; decide +kernel
private theorem t_76302 : sub11 [] 76302 := by unfold sub11; decide +kernel
private theorem t_115668 : sub11 [] 115668 := by unfold sub11; decide +kernel
private theorem t_3402 : sub11 [] 3402 := by unfold sub11; decide +kernel
private theorem t_42768 : sub11 [] 42768 := by unfold sub11; decide +kernel
private theorem t_69012 : sub11 [] 69012 := by unfold sub11; decide +kernel
private theorem t_108378 : sub11 [] 108378 := by unfold sub11; decide +kernel
private theorem t_47142 : sub11 [] 47142 := by unfold sub11; decide +kernel
private theorem t_86508 : sub11 [] 86508 := by unfold sub11; decide +kernel
private theorem t_20898 : sub11 [] 20898 := by unfold sub11; decide +kernel
private theorem t_99630 : sub11 [] 99630 := by unfold sub11; decide +kernel
private theorem t_57510 : sub11 [] 57510 := by unfold sub11; decide +kernel
private theorem t_96876 : sub11 [] 96876 := by unfold sub11; decide +kernel
private theorem t_31266 : sub11 [] 31266 := by unfold sub11; decide +kernel
private theorem t_109998 : sub11 [] 109998 := by unfold sub11; decide +kernel
private theorem t_9396 : sub11 [385245072] 9396 := by unfold sub11; decide +kernel
private theorem t_88128 : sub11 [] 88128 := by unfold sub11; decide +kernel
private theorem t_35640 : sub11 [] 35640 := by unfold sub11; decide +kernel
private theorem t_75006 : sub11 [] 75006 := by unfold sub11; decide +kernel
private theorem t_42930 : sub11 [] 42930 := by unfold sub11; decide +kernel
private theorem t_82296 : sub11 [] 82296 := by unfold sub11; decide +kernel
private theorem t_16686 : sub11 [] 16686 := by unfold sub11; decide +kernel
private theorem t_95418 : sub11 [] 95418 := by unfold sub11; decide +kernel
private theorem t_64800 : sub11 [] 64800 := by unfold sub11; decide +kernel
private theorem t_104166 : sub11 [] 104166 := by unfold sub11; decide +kernel
private theorem t_38556 : sub11 [] 38556 := by unfold sub11; decide +kernel
private theorem t_117288 : sub11 [] 117288 := by unfold sub11; decide +kernel
private theorem t_1134 : sub11 [] 1134 := by unfold sub11; decide +kernel
private theorem t_40500 : sub11 [] 40500 := by unfold sub11; decide +kernel
private theorem t_53622 : sub11 [] 53622 := by unfold sub11; decide +kernel
private theorem t_92988 : sub11 [] 92988 := by unfold sub11; decide +kernel
private theorem t_23004 : sub11 [] 23004 := by unfold sub11; decide +kernel
private theorem t_62370 : sub11 [] 62370 := by unfold sub11; decide +kernel
private theorem t_75492 : sub11 [] 75492 := by unfold sub11; decide +kernel
private theorem t_114858 : sub11 [] 114858 := by unfold sub11; decide +kernel
private theorem t_15714 : sub11 [] 15714 := by unfold sub11; decide +kernel
private theorem t_55080 : sub11 [] 55080 := by unfold sub11; decide +kernel
private theorem t_68202 : sub11 [] 68202 := by unfold sub11; decide +kernel
private theorem t_107568 : sub11 [] 107568 := by unfold sub11; decide +kernel
private theorem t_46332 : sub11 [] 46332 := by unfold sub11; decide +kernel
private theorem t_85698 : sub11 [] 85698 := by unfold sub11; decide +kernel
private theorem t_33210 : sub11 [] 33210 := by unfold sub11; decide +kernel
private theorem t_111942 : sub11 [] 111942 := by unfold sub11; decide +kernel
private def R_0 : List ℕ := [0, 39366, 52488, 91854, 17496, 96228, 30618, 69984, 45198, 84564, 32076, 110808, 10206, 88938, 23328, 62694, 54432, 93798, 28188, 106920, 10692, 50058, 76302, 115668, 3402, 42768, 69012, 108378, 47142, 86508, 20898, 99630, 57510, 96876, 31266, 109998, 9396, 88128, 35640, 75006, 42930, 82296, 16686, 95418, 64800, 104166, 38556, 117288, 1134, 40500, 53622, 92988, 23004, 62370, 75492, 114858, 15714, 55080, 68202, 107568, 46332, 85698, 33210, 111942]
private theorem lift_0 : treeOk (fun r _ => decide (r ∈ R_0)) levels5 0 (powTwoMod M 8 0) = true := by unfold R_0; decide +kernel
private theorem all_0 : ∀ r ∈ R_0, ∃ e, sub11 e r := mem_cons_ok t_0 (mem_cons_ok t_39366 (mem_cons_ok t_52488 (mem_cons_ok t_91854 (mem_cons_ok t_17496 (mem_cons_ok t_96228 (mem_cons_ok t_30618 (mem_cons_ok t_69984 (mem_cons_ok t_45198 (mem_cons_ok t_84564 (mem_cons_ok t_32076 (mem_cons_ok t_110808 (mem_cons_ok t_10206 (mem_cons_ok t_88938 (mem_cons_ok t_23328 (mem_cons_ok t_62694 (mem_cons_ok t_54432 (mem_cons_ok t_93798 (mem_cons_ok t_28188 (mem_cons_ok t_106920 (mem_cons_ok t_10692 (mem_cons_ok t_50058 (mem_cons_ok t_76302 (mem_cons_ok t_115668 (mem_cons_ok t_3402 (mem_cons_ok t_42768 (mem_cons_ok t_69012 (mem_cons_ok t_108378 (mem_cons_ok t_47142 (mem_cons_ok t_86508 (mem_cons_ok t_20898 (mem_cons_ok t_99630 (mem_cons_ok t_57510 (mem_cons_ok t_96876 (mem_cons_ok t_31266 (mem_cons_ok t_109998 (mem_cons_ok t_9396 (mem_cons_ok t_88128 (mem_cons_ok t_35640 (mem_cons_ok t_75006 (mem_cons_ok t_42930 (mem_cons_ok t_82296 (mem_cons_ok t_16686 (mem_cons_ok t_95418 (mem_cons_ok t_64800 (mem_cons_ok t_104166 (mem_cons_ok t_38556 (mem_cons_ok t_117288 (mem_cons_ok t_1134 (mem_cons_ok t_40500 (mem_cons_ok t_53622 (mem_cons_ok t_92988 (mem_cons_ok t_23004 (mem_cons_ok t_62370 (mem_cons_ok t_75492 (mem_cons_ok t_114858 (mem_cons_ok t_15714 (mem_cons_ok t_55080 (mem_cons_ok t_68202 (mem_cons_ok t_107568 (mem_cons_ok t_46332 (mem_cons_ok t_85698 (mem_cons_ok t_33210 (mem_cons_ok t_111942 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_2 : sub11 [] 2 := by unfold sub11; decide +kernel
private theorem t_39368 : sub11 [] 39368 := by unfold sub11; decide +kernel
private theorem t_13124 : sub11 [] 13124 := by unfold sub11; decide +kernel
private theorem t_52490 : sub11 [] 52490 := by unfold sub11; decide +kernel
private theorem t_4376 : sub11 [] 4376 := by unfold sub11; decide +kernel
private theorem t_83108 : sub11 [] 83108 := by unfold sub11; decide +kernel
private theorem t_17498 : sub11 [] 17498 := by unfold sub11; decide +kernel
private theorem t_96230 : sub11 [] 96230 := by unfold sub11; decide +kernel
private theorem t_40826 : sub11 [] 40826 := by unfold sub11; decide +kernel
private theorem t_80192 : sub11 [] 80192 := by unfold sub11; decide +kernel
private theorem t_27704 : sub11 [] 27704 := by unfold sub11; decide +kernel
private theorem t_67070 : sub11 [] 67070 := by unfold sub11; decide +kernel
private theorem t_5834 : sub11 [] 5834 := by unfold sub11; decide +kernel
private theorem t_45200 : sub11 [] 45200 := by unfold sub11; decide +kernel
private theorem t_32078 : sub11 [] 32078 := by unfold sub11; decide +kernel
private theorem t_110810 : sub11 [] 110810 := by unfold sub11; decide +kernel
private theorem t_13610 : sub11 [] 13610 := by unfold sub11; decide +kernel
private theorem t_52976 : sub11 [] 52976 := by unfold sub11; decide +kernel
private theorem t_26732 : sub11 [] 26732 := by unfold sub11; decide +kernel
private theorem t_66098 : sub11 [] 66098 := by unfold sub11; decide +kernel
private theorem t_48602 : sub11 [] 48602 := by unfold sub11; decide +kernel
private theorem t_87968 : sub11 [644076362] 87968 := by unfold sub11; decide +kernel
private theorem t_61724 : sub11 [] 61724 := by unfold sub11; decide +kernel
private theorem t_101090 : sub11 [705736640] 101090 := by unfold sub11; decide +kernel
private theorem t_41312 : sub11 [] 41312 := by unfold sub11; decide +kernel
private theorem t_80678 : sub11 [] 80678 := by unfold sub11; decide +kernel
private theorem t_54434 : sub11 [] 54434 := by unfold sub11; decide +kernel
private theorem t_93800 : sub11 [] 93800 := by unfold sub11; decide +kernel
private theorem t_10694 : sub11 [] 10694 := by unfold sub11; decide +kernel
private theorem t_89426 : sub11 [] 89426 := by unfold sub11; decide +kernel
private theorem t_76304 : sub11 [] 76304 := by unfold sub11; decide +kernel
private theorem t_115670 : sub11 [] 115670 := by unfold sub11; decide +kernel
private theorem t_43904 : sub11 [] 43904 := by unfold sub11; decide +kernel
private theorem t_83270 : sub11 [] 83270 := by unfold sub11; decide +kernel
private theorem t_57026 : sub11 [] 57026 := by unfold sub11; decide +kernel
private theorem t_96392 : sub11 [] 96392 := by unfold sub11; decide +kernel
private theorem t_8912 : sub11 [] 8912 := by unfold sub11; decide +kernel
private theorem t_48278 : sub11 [] 48278 := by unfold sub11; decide +kernel
private theorem t_22034 : sub11 [] 22034 := by unfold sub11; decide +kernel
private theorem t_61400 : sub11 [] 61400 := by unfold sub11; decide +kernel
private theorem t_16202 : sub11 [] 16202 := by unfold sub11; decide +kernel
private theorem t_55568 : sub11 [] 55568 := by unfold sub11; decide +kernel
private theorem t_29324 : sub11 [] 29324 := by unfold sub11; decide +kernel
private theorem t_68690 : sub11 [] 68690 := by unfold sub11; decide +kernel
private theorem t_20576 : sub11 [] 20576 := by unfold sub11; decide +kernel
private theorem t_99308 : sub11 [] 99308 := by unfold sub11; decide +kernel
private theorem t_33698 : sub11 [] 33698 := by unfold sub11; decide +kernel
private theorem t_112430 : sub11 [] 112430 := by unfold sub11; decide +kernel
private theorem t_13772 : sub11 [] 13772 := by unfold sub11; decide +kernel
private theorem t_92504 : sub11 [] 92504 := by unfold sub11; decide +kernel
private theorem t_26894 : sub11 [] 26894 := by unfold sub11; decide +kernel
private theorem t_105626 : sub11 [] 105626 := by unfold sub11; decide +kernel
private theorem t_57512 : sub11 [] 57512 := by unfold sub11; decide +kernel
private theorem t_96878 : sub11 [] 96878 := by unfold sub11; decide +kernel
private theorem t_70634 : sub11 [] 70634 := by unfold sub11; decide +kernel
private theorem t_110000 : sub11 [] 110000 := by unfold sub11; decide +kernel
private theorem t_42932 : sub11 [] 42932 := by unfold sub11; decide +kernel
private theorem t_82298 : sub11 [] 82298 := by unfold sub11; decide +kernel
private theorem t_29810 : sub11 [] 29810 := by unfold sub11; decide +kernel
private theorem t_69176 : sub11 [] 69176 := by unfold sub11; decide +kernel
private theorem t_64802 : sub11 [390142496] 64802 := by unfold sub11; decide +kernel
private theorem t_104168 : sub11 [711998912] 104168 := by unfold sub11; decide +kernel
private theorem t_77924 : sub11 [] 77924 := by unfold sub11; decide +kernel
private theorem t_117290 : sub11 [] 117290 := by unfold sub11; decide +kernel
private def R_2 : List ℕ := [2, 39368, 13124, 52490, 4376, 83108, 17498, 96230, 40826, 80192, 27704, 67070, 5834, 45200, 32078, 110810, 13610, 52976, 26732, 66098, 48602, 87968, 61724, 101090, 41312, 80678, 54434, 93800, 10694, 89426, 76304, 115670, 43904, 83270, 57026, 96392, 8912, 48278, 22034, 61400, 16202, 55568, 29324, 68690, 20576, 99308, 33698, 112430, 13772, 92504, 26894, 105626, 57512, 96878, 70634, 110000, 42932, 82298, 29810, 69176, 64802, 104168, 77924, 117290]
private theorem lift_2 : treeOk (fun r _ => decide (r ∈ R_2)) levels5 2 (powTwoMod M 8 2) = true := by unfold R_2; decide +kernel
private theorem all_2 : ∀ r ∈ R_2, ∃ e, sub11 e r := mem_cons_ok t_2 (mem_cons_ok t_39368 (mem_cons_ok t_13124 (mem_cons_ok t_52490 (mem_cons_ok t_4376 (mem_cons_ok t_83108 (mem_cons_ok t_17498 (mem_cons_ok t_96230 (mem_cons_ok t_40826 (mem_cons_ok t_80192 (mem_cons_ok t_27704 (mem_cons_ok t_67070 (mem_cons_ok t_5834 (mem_cons_ok t_45200 (mem_cons_ok t_32078 (mem_cons_ok t_110810 (mem_cons_ok t_13610 (mem_cons_ok t_52976 (mem_cons_ok t_26732 (mem_cons_ok t_66098 (mem_cons_ok t_48602 (mem_cons_ok t_87968 (mem_cons_ok t_61724 (mem_cons_ok t_101090 (mem_cons_ok t_41312 (mem_cons_ok t_80678 (mem_cons_ok t_54434 (mem_cons_ok t_93800 (mem_cons_ok t_10694 (mem_cons_ok t_89426 (mem_cons_ok t_76304 (mem_cons_ok t_115670 (mem_cons_ok t_43904 (mem_cons_ok t_83270 (mem_cons_ok t_57026 (mem_cons_ok t_96392 (mem_cons_ok t_8912 (mem_cons_ok t_48278 (mem_cons_ok t_22034 (mem_cons_ok t_61400 (mem_cons_ok t_16202 (mem_cons_ok t_55568 (mem_cons_ok t_29324 (mem_cons_ok t_68690 (mem_cons_ok t_20576 (mem_cons_ok t_99308 (mem_cons_ok t_33698 (mem_cons_ok t_112430 (mem_cons_ok t_13772 (mem_cons_ok t_92504 (mem_cons_ok t_26894 (mem_cons_ok t_105626 (mem_cons_ok t_57512 (mem_cons_ok t_96878 (mem_cons_ok t_70634 (mem_cons_ok t_110000 (mem_cons_ok t_42932 (mem_cons_ok t_82298 (mem_cons_ok t_29810 (mem_cons_ok t_69176 (mem_cons_ok t_64802 (mem_cons_ok t_104168 (mem_cons_ok t_77924 (mem_cons_ok t_117290 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_8 : sub11 [] 8 := by unfold sub11; decide +kernel
private theorem t_39374 : sub11 [] 39374 := by unfold sub11; decide +kernel
private theorem t_13130 : sub11 [] 13130 := by unfold sub11; decide +kernel
private theorem t_52496 : sub11 [423197630] 52496 := by unfold sub11; decide +kernel
private theorem t_43748 : sub11 [] 43748 := by unfold sub11; decide +kernel
private theorem t_83114 : sub11 [] 83114 := by unfold sub11; decide +kernel
private theorem t_56870 : sub11 [] 56870 := by unfold sub11; decide +kernel
private theorem t_96236 : sub11 [] 96236 := by unfold sub11; decide +kernel
private theorem t_53954 : sub11 [] 53954 := by unfold sub11; decide +kernel
private theorem t_93320 : sub11 [] 93320 := by unfold sub11; decide +kernel
private theorem t_67076 : sub11 [] 67076 := by unfold sub11; decide +kernel
private theorem t_106442 : sub11 [] 106442 := by unfold sub11; decide +kernel
private theorem t_18962 : sub11 [] 18962 := by unfold sub11; decide +kernel
private theorem t_97694 : sub11 [] 97694 := by unfold sub11; decide +kernel
private theorem t_32084 : sub11 [] 32084 := by unfold sub11; decide +kernel
private theorem t_110816 : sub11 [] 110816 := by unfold sub11; decide +kernel
private theorem t_17990 : sub11 [] 17990 := by unfold sub11; decide +kernel
private theorem t_96722 : sub11 [] 96722 := by unfold sub11; decide +kernel
private theorem t_31112 : sub11 [] 31112 := by unfold sub11; decide +kernel
private theorem t_109844 : sub11 [] 109844 := by unfold sub11; decide +kernel
private theorem t_22364 : sub11 [] 22364 := by unfold sub11; decide +kernel
private theorem t_61730 : sub11 [] 61730 := by unfold sub11; decide +kernel
private theorem t_35486 : sub11 [] 35486 := by unfold sub11; decide +kernel
private theorem t_74852 : sub11 [] 74852 := by unfold sub11; decide +kernel
private theorem t_45692 : sub11 [] 45692 := by unfold sub11; decide +kernel
private theorem t_85058 : sub11 [] 85058 := by unfold sub11; decide +kernel
private theorem t_32570 : sub11 [] 32570 := by unfold sub11; decide +kernel
private theorem t_71936 : sub11 [] 71936 := by unfold sub11; decide +kernel
private theorem t_10700 : sub11 [] 10700 := by unfold sub11; decide +kernel
private theorem t_89432 : sub11 [] 89432 := by unfold sub11; decide +kernel
private theorem t_76310 : sub11 [] 76310 := by unfold sub11; decide +kernel
private theorem t_115676 : sub11 [] 115676 := by unfold sub11; decide +kernel
private theorem t_332 : sub11 [] 332 := by unfold sub11; decide +kernel
private theorem t_39698 : sub11 [] 39698 := by unfold sub11; decide +kernel
private theorem t_13454 : sub11 [] 13454 := by unfold sub11; decide +kernel
private theorem t_52820 : sub11 [] 52820 := by unfold sub11; decide +kernel
private theorem t_44072 : sub11 [] 44072 := by unfold sub11; decide +kernel
private theorem t_83438 : sub11 [] 83438 := by unfold sub11; decide +kernel
private theorem t_57194 : sub11 [] 57194 := by unfold sub11; decide +kernel
private theorem t_96560 : sub11 [] 96560 := by unfold sub11; decide +kernel
private theorem t_3248 : sub11 [] 3248 := by unfold sub11; decide +kernel
private theorem t_42614 : sub11 [] 42614 := by unfold sub11; decide +kernel
private theorem t_29492 : sub11 [] 29492 := by unfold sub11; decide +kernel
private theorem t_108224 : sub11 [] 108224 := by unfold sub11; decide +kernel
private theorem t_64484 : sub11 [] 64484 := by unfold sub11; decide +kernel
private theorem t_103850 : sub11 [] 103850 := by unfold sub11; decide +kernel
private theorem t_77606 : sub11 [] 77606 := by unfold sub11; decide +kernel
private theorem t_116972 : sub11 [] 116972 := by unfold sub11; decide +kernel
private theorem t_7136 : sub11 [] 7136 := by unfold sub11; decide +kernel
private theorem t_85868 : sub11 [] 85868 := by unfold sub11; decide +kernel
private theorem t_20258 : sub11 [] 20258 := by unfold sub11; decide +kernel
private theorem t_98990 : sub11 [] 98990 := by unfold sub11; decide +kernel
private theorem t_11510 : sub11 [] 11510 := by unfold sub11; decide +kernel
private theorem t_50876 : sub11 [] 50876 := by unfold sub11; decide +kernel
private theorem t_24632 : sub11 [] 24632 := by unfold sub11; decide +kernel
private theorem t_63998 : sub11 [] 63998 := by unfold sub11; decide +kernel
private theorem t_21716 : sub11 [] 21716 := by unfold sub11; decide +kernel
private theorem t_61082 : sub11 [] 61082 := by unfold sub11; decide +kernel
private theorem t_34838 : sub11 [] 34838 := by unfold sub11; decide +kernel
private theorem t_74204 : sub11 [] 74204 := by unfold sub11; decide +kernel
private theorem t_65456 : sub11 [] 65456 := by unfold sub11; decide +kernel
private theorem t_104822 : sub11 [] 104822 := by unfold sub11; decide +kernel
private theorem t_78578 : sub11 [] 78578 := by unfold sub11; decide +kernel
private theorem t_117944 : sub11 [] 117944 := by unfold sub11; decide +kernel
private def R_8 : List ℕ := [8, 39374, 13130, 52496, 43748, 83114, 56870, 96236, 53954, 93320, 67076, 106442, 18962, 97694, 32084, 110816, 17990, 96722, 31112, 109844, 22364, 61730, 35486, 74852, 45692, 85058, 32570, 71936, 10700, 89432, 76310, 115676, 332, 39698, 13454, 52820, 44072, 83438, 57194, 96560, 3248, 42614, 29492, 108224, 64484, 103850, 77606, 116972, 7136, 85868, 20258, 98990, 11510, 50876, 24632, 63998, 21716, 61082, 34838, 74204, 65456, 104822, 78578, 117944]
private theorem lift_8 : treeOk (fun r _ => decide (r ∈ R_8)) levels5 8 (powTwoMod M 8 8) = true := by unfold R_8; decide +kernel
private theorem all_8 : ∀ r ∈ R_8, ∃ e, sub11 e r := mem_cons_ok t_8 (mem_cons_ok t_39374 (mem_cons_ok t_13130 (mem_cons_ok t_52496 (mem_cons_ok t_43748 (mem_cons_ok t_83114 (mem_cons_ok t_56870 (mem_cons_ok t_96236 (mem_cons_ok t_53954 (mem_cons_ok t_93320 (mem_cons_ok t_67076 (mem_cons_ok t_106442 (mem_cons_ok t_18962 (mem_cons_ok t_97694 (mem_cons_ok t_32084 (mem_cons_ok t_110816 (mem_cons_ok t_17990 (mem_cons_ok t_96722 (mem_cons_ok t_31112 (mem_cons_ok t_109844 (mem_cons_ok t_22364 (mem_cons_ok t_61730 (mem_cons_ok t_35486 (mem_cons_ok t_74852 (mem_cons_ok t_45692 (mem_cons_ok t_85058 (mem_cons_ok t_32570 (mem_cons_ok t_71936 (mem_cons_ok t_10700 (mem_cons_ok t_89432 (mem_cons_ok t_76310 (mem_cons_ok t_115676 (mem_cons_ok t_332 (mem_cons_ok t_39698 (mem_cons_ok t_13454 (mem_cons_ok t_52820 (mem_cons_ok t_44072 (mem_cons_ok t_83438 (mem_cons_ok t_57194 (mem_cons_ok t_96560 (mem_cons_ok t_3248 (mem_cons_ok t_42614 (mem_cons_ok t_29492 (mem_cons_ok t_108224 (mem_cons_ok t_64484 (mem_cons_ok t_103850 (mem_cons_ok t_77606 (mem_cons_ok t_116972 (mem_cons_ok t_7136 (mem_cons_ok t_85868 (mem_cons_ok t_20258 (mem_cons_ok t_98990 (mem_cons_ok t_11510 (mem_cons_ok t_50876 (mem_cons_ok t_24632 (mem_cons_ok t_63998 (mem_cons_ok t_21716 (mem_cons_ok t_61082 (mem_cons_ok t_34838 (mem_cons_ok t_74204 (mem_cons_ok t_65456 (mem_cons_ok t_104822 (mem_cons_ok t_78578 (mem_cons_ok t_117944 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_1478 : sub11 [] 1478 := by unfold sub11; decide +kernel
private theorem t_40844 : sub11 [] 40844 := by unfold sub11; decide +kernel
private theorem t_14600 : sub11 [] 14600 := by unfold sub11; decide +kernel
private theorem t_53966 : sub11 [] 53966 := by unfold sub11; decide +kernel
private theorem t_49592 : sub11 [] 49592 := by unfold sub11; decide +kernel
private theorem t_88958 : sub11 [] 88958 := by unfold sub11; decide +kernel
private theorem t_36470 : sub11 [] 36470 := by unfold sub11; decide +kernel
private theorem t_75836 : sub11 [] 75836 := by unfold sub11; decide +kernel
private theorem t_2936 : sub11 [] 2936 := by unfold sub11; decide +kernel
private theorem t_42302 : sub11 [] 42302 := by unfold sub11; decide +kernel
private theorem t_29180 : sub11 [] 29180 := by unfold sub11; decide +kernel
private theorem t_107912 : sub11 [] 107912 := by unfold sub11; decide +kernel
private theorem t_24806 : sub11 [] 24806 := by unfold sub11; decide +kernel
private theorem t_64172 : sub11 [] 64172 := by unfold sub11; decide +kernel
private theorem t_37928 : sub11 [] 37928 := by unfold sub11; decide +kernel
private theorem t_77294 : sub11 [] 77294 := by unfold sub11; decide +kernel
private theorem t_992 : sub11 [] 992 := by unfold sub11; decide +kernel
private theorem t_79724 : sub11 [] 79724 := by unfold sub11; decide +kernel
private theorem t_14114 : sub11 [] 14114 := by unfold sub11; decide +kernel
private theorem t_92846 : sub11 [] 92846 := by unfold sub11; decide +kernel
private theorem t_44732 : sub11 [] 44732 := by unfold sub11; decide +kernel
private theorem t_84098 : sub11 [] 84098 := by unfold sub11; decide +kernel
private theorem t_57854 : sub11 [] 57854 := by unfold sub11; decide +kernel
private theorem t_97220 : sub11 [] 97220 := by unfold sub11; decide +kernel
private theorem t_2450 : sub11 [] 2450 := by unfold sub11; decide +kernel
private theorem t_81182 : sub11 [] 81182 := by unfold sub11; decide +kernel
private theorem t_68060 : sub11 [] 68060 := by unfold sub11; decide +kernel
private theorem t_107426 : sub11 [] 107426 := by unfold sub11; decide +kernel
private theorem t_46190 : sub11 [] 46190 := by unfold sub11; decide +kernel
private theorem t_85556 : sub11 [] 85556 := by unfold sub11; decide +kernel
private theorem t_33068 : sub11 [] 33068 := by unfold sub11; decide +kernel
private theorem t_72434 : sub11 [] 72434 := by unfold sub11; decide +kernel
private theorem t_54776 : sub11 [] 54776 := by unfold sub11; decide +kernel
private theorem t_94142 : sub11 [] 94142 := by unfold sub11; decide +kernel
private theorem t_67898 : sub11 [] 67898 := by unfold sub11; decide +kernel
private theorem t_107264 : sub11 [] 107264 := by unfold sub11; decide +kernel
private theorem t_19784 : sub11 [] 19784 := by unfold sub11; decide +kernel
private theorem t_59150 : sub11 [683964668] 59150 := by unfold sub11; decide +kernel
private theorem t_32906 : sub11 [] 32906 := by unfold sub11; decide +kernel
private theorem t_72272 : sub11 [] 72272 := by unfold sub11; decide +kernel
private theorem t_43112 : sub11 [] 43112 := by unfold sub11; decide +kernel
private theorem t_82478 : sub11 [] 82478 := by unfold sub11; decide +kernel
private theorem t_56234 : sub11 [] 56234 := by unfold sub11; decide +kernel
private theorem t_95600 : sub11 [] 95600 := by unfold sub11; decide +kernel
private theorem t_8120 : sub11 [] 8120 := by unfold sub11; decide +kernel
private theorem t_47486 : sub11 [402053078] 47486 := by unfold sub11; decide +kernel
private theorem t_21242 : sub11 [] 21242 := by unfold sub11; decide +kernel
private theorem t_60608 : sub11 [] 60608 := by unfold sub11; decide +kernel
private theorem t_15896 : sub11 [] 15896 := by unfold sub11; decide +kernel
private theorem t_94628 : sub11 [] 94628 := by unfold sub11; decide +kernel
private theorem t_29018 : sub11 [] 29018 := by unfold sub11; decide +kernel
private theorem t_107750 : sub11 [] 107750 := by unfold sub11; decide +kernel
private theorem t_11522 : sub11 [] 11522 := by unfold sub11; decide +kernel
private theorem t_50888 : sub11 [] 50888 := by unfold sub11; decide +kernel
private theorem t_24644 : sub11 [] 24644 := by unfold sub11; decide +kernel
private theorem t_64010 : sub11 [] 64010 := by unfold sub11; decide +kernel
private theorem t_4232 : sub11 [] 4232 := by unfold sub11; decide +kernel
private theorem t_82964 : sub11 [] 82964 := by unfold sub11; decide +kernel
private theorem t_17354 : sub11 [] 17354 := by unfold sub11; decide +kernel
private theorem t_96086 : sub11 [] 96086 := by unfold sub11; decide +kernel
private theorem t_12980 : sub11 [] 12980 := by unfold sub11; decide +kernel
private theorem t_52346 : sub11 [] 52346 := by unfold sub11; decide +kernel
private theorem t_39224 : sub11 [407831618] 39224 := by unfold sub11; decide +kernel
private theorem t_117956 : sub11 [] 117956 := by unfold sub11; decide +kernel
private def R_20 : List ℕ := [1478, 40844, 14600, 53966, 49592, 88958, 36470, 75836, 2936, 42302, 29180, 107912, 24806, 64172, 37928, 77294, 992, 79724, 14114, 92846, 44732, 84098, 57854, 97220, 2450, 81182, 68060, 107426, 46190, 85556, 33068, 72434, 54776, 94142, 67898, 107264, 19784, 59150, 32906, 72272, 43112, 82478, 56234, 95600, 8120, 47486, 21242, 60608, 15896, 94628, 29018, 107750, 11522, 50888, 24644, 64010, 4232, 82964, 17354, 96086, 12980, 52346, 39224, 117956]
private theorem lift_20 : treeOk (fun r _ => decide (r ∈ R_20)) levels5 20 (powTwoMod M 8 20) = true := by unfold R_20; decide +kernel
private theorem all_20 : ∀ r ∈ R_20, ∃ e, sub11 e r := mem_cons_ok t_1478 (mem_cons_ok t_40844 (mem_cons_ok t_14600 (mem_cons_ok t_53966 (mem_cons_ok t_49592 (mem_cons_ok t_88958 (mem_cons_ok t_36470 (mem_cons_ok t_75836 (mem_cons_ok t_2936 (mem_cons_ok t_42302 (mem_cons_ok t_29180 (mem_cons_ok t_107912 (mem_cons_ok t_24806 (mem_cons_ok t_64172 (mem_cons_ok t_37928 (mem_cons_ok t_77294 (mem_cons_ok t_992 (mem_cons_ok t_79724 (mem_cons_ok t_14114 (mem_cons_ok t_92846 (mem_cons_ok t_44732 (mem_cons_ok t_84098 (mem_cons_ok t_57854 (mem_cons_ok t_97220 (mem_cons_ok t_2450 (mem_cons_ok t_81182 (mem_cons_ok t_68060 (mem_cons_ok t_107426 (mem_cons_ok t_46190 (mem_cons_ok t_85556 (mem_cons_ok t_33068 (mem_cons_ok t_72434 (mem_cons_ok t_54776 (mem_cons_ok t_94142 (mem_cons_ok t_67898 (mem_cons_ok t_107264 (mem_cons_ok t_19784 (mem_cons_ok t_59150 (mem_cons_ok t_32906 (mem_cons_ok t_72272 (mem_cons_ok t_43112 (mem_cons_ok t_82478 (mem_cons_ok t_56234 (mem_cons_ok t_95600 (mem_cons_ok t_8120 (mem_cons_ok t_47486 (mem_cons_ok t_21242 (mem_cons_ok t_60608 (mem_cons_ok t_15896 (mem_cons_ok t_94628 (mem_cons_ok t_29018 (mem_cons_ok t_107750 (mem_cons_ok t_11522 (mem_cons_ok t_50888 (mem_cons_ok t_24644 (mem_cons_ok t_64010 (mem_cons_ok t_4232 (mem_cons_ok t_82964 (mem_cons_ok t_17354 (mem_cons_ok t_96086 (mem_cons_ok t_12980 (mem_cons_ok t_52346 (mem_cons_ok t_39224 (mem_cons_ok t_117956 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_39390 : sub11 [301897878] 39390 := by unfold sub11; decide +kernel
private theorem t_78756 : sub11 [] 78756 := by unfold sub11; decide +kernel
private theorem t_13146 : sub11 [] 13146 := by unfold sub11; decide +kernel
private theorem t_91878 : sub11 [] 91878 := by unfold sub11; decide +kernel
private theorem t_21894 : sub11 [] 21894 := by unfold sub11; decide +kernel
private theorem t_100626 : sub11 [] 100626 := by unfold sub11; decide +kernel
private theorem t_35016 : sub11 [] 35016 := by unfold sub11; decide +kernel
private theorem t_74382 : sub11 [] 74382 := by unfold sub11; decide +kernel
private theorem t_40848 : sub11 [] 40848 := by unfold sub11; decide +kernel
private theorem t_80214 : sub11 [] 80214 := by unfold sub11; decide +kernel
private theorem t_14604 : sub11 [] 14604 := by unfold sub11; decide +kernel
private theorem t_93336 : sub11 [] 93336 := by unfold sub11; decide +kernel
private theorem t_18978 : sub11 [] 18978 := by unfold sub11; decide +kernel
private theorem t_97710 : sub11 [] 97710 := by unfold sub11; decide +kernel
private theorem t_32100 : sub11 [] 32100 := by unfold sub11; decide +kernel
private theorem t_71466 : sub11 [] 71466 := by unfold sub11; decide +kernel
private theorem t_2454 : sub11 [] 2454 := by unfold sub11; decide +kernel
private theorem t_81186 : sub11 [] 81186 := by unfold sub11; decide +kernel
private theorem t_15576 : sub11 [] 15576 := by unfold sub11; decide +kernel
private theorem t_54942 : sub11 [] 54942 := by unfold sub11; decide +kernel
private theorem t_19950 : sub11 [] 19950 := by unfold sub11; decide +kernel
private theorem t_59316 : sub11 [] 59316 := by unfold sub11; decide +kernel
private theorem t_72438 : sub11 [] 72438 := by unfold sub11; decide +kernel
private theorem t_111804 : sub11 [507460812] 111804 := by unfold sub11; decide +kernel
private theorem t_21408 : sub11 [] 21408 := by unfold sub11; decide +kernel
private theorem t_60774 : sub11 [] 60774 := by unfold sub11; decide +kernel
private theorem t_73896 : sub11 [] 73896 := by unfold sub11; decide +kernel
private theorem t_113262 : sub11 [] 113262 := by unfold sub11; decide +kernel
private theorem t_12660 : sub11 [] 12660 := by unfold sub11; decide +kernel
private theorem t_52026 : sub11 [] 52026 := by unfold sub11; decide +kernel
private theorem t_78270 : sub11 [] 78270 := by unfold sub11; decide +kernel
private theorem t_117636 : sub11 [] 117636 := by unfold sub11; decide +kernel
private theorem t_186 : sub11 [] 186 := by unfold sub11; decide +kernel
private theorem t_78918 : sub11 [] 78918 := by unfold sub11; decide +kernel
private theorem t_26430 : sub11 [] 26430 := by unfold sub11; decide +kernel
private theorem t_65796 : sub11 [] 65796 := by unfold sub11; decide +kernel
private theorem t_8934 : sub11 [] 8934 := by unfold sub11; decide +kernel
private theorem t_87666 : sub11 [] 87666 := by unfold sub11; decide +kernel
private theorem t_22056 : sub11 [] 22056 := by unfold sub11; decide +kernel
private theorem t_61422 : sub11 [] 61422 := by unfold sub11; decide +kernel
private theorem t_1644 : sub11 [] 1644 := by unfold sub11; decide +kernel
private theorem t_80376 : sub11 [] 80376 := by unfold sub11; decide +kernel
private theorem t_27888 : sub11 [] 27888 := by unfold sub11; decide +kernel
private theorem t_67254 : sub11 [] 67254 := by unfold sub11; decide +kernel
private theorem t_6018 : sub11 [] 6018 := by unfold sub11; decide +kernel
private theorem t_84750 : sub11 [] 84750 := by unfold sub11; decide +kernel
private theorem t_19140 : sub11 [] 19140 := by unfold sub11; decide +kernel
private theorem t_58506 : sub11 [] 58506 := by unfold sub11; decide +kernel
private theorem t_41496 : sub11 [] 41496 := by unfold sub11; decide +kernel
private theorem t_80862 : sub11 [] 80862 := by unfold sub11; decide +kernel
private theorem t_28374 : sub11 [] 28374 := by unfold sub11; decide +kernel
private theorem t_107106 : sub11 [] 107106 := by unfold sub11; decide +kernel
private theorem t_45870 : sub11 [] 45870 := by unfold sub11; decide +kernel
private theorem t_85236 : sub11 [] 85236 := by unfold sub11; decide +kernel
private theorem t_19626 : sub11 [] 19626 := by unfold sub11; decide +kernel
private theorem t_98358 : sub11 [] 98358 := by unfold sub11; decide +kernel
private theorem t_47328 : sub11 [] 47328 := by unfold sub11; decide +kernel
private theorem t_86694 : sub11 [] 86694 := by unfold sub11; decide +kernel
private theorem t_21084 : sub11 [] 21084 := by unfold sub11; decide +kernel
private theorem t_99816 : sub11 [] 99816 := by unfold sub11; decide +kernel
private theorem t_25458 : sub11 [] 25458 := by unfold sub11; decide +kernel
private theorem t_104190 : sub11 [] 104190 := by unfold sub11; decide +kernel
private theorem t_38580 : sub11 [] 38580 := by unfold sub11; decide +kernel
private theorem t_77946 : sub11 [] 77946 := by unfold sub11; decide +kernel
private def R_24 : List ℕ := [39390, 78756, 13146, 91878, 21894, 100626, 35016, 74382, 40848, 80214, 14604, 93336, 18978, 97710, 32100, 71466, 2454, 81186, 15576, 54942, 19950, 59316, 72438, 111804, 21408, 60774, 73896, 113262, 12660, 52026, 78270, 117636, 186, 78918, 26430, 65796, 8934, 87666, 22056, 61422, 1644, 80376, 27888, 67254, 6018, 84750, 19140, 58506, 41496, 80862, 28374, 107106, 45870, 85236, 19626, 98358, 47328, 86694, 21084, 99816, 25458, 104190, 38580, 77946]
private theorem lift_24 : treeOk (fun r _ => decide (r ∈ R_24)) levels5 24 (powTwoMod M 8 24) = true := by unfold R_24; decide +kernel
private theorem all_24 : ∀ r ∈ R_24, ∃ e, sub11 e r := mem_cons_ok t_39390 (mem_cons_ok t_78756 (mem_cons_ok t_13146 (mem_cons_ok t_91878 (mem_cons_ok t_21894 (mem_cons_ok t_100626 (mem_cons_ok t_35016 (mem_cons_ok t_74382 (mem_cons_ok t_40848 (mem_cons_ok t_80214 (mem_cons_ok t_14604 (mem_cons_ok t_93336 (mem_cons_ok t_18978 (mem_cons_ok t_97710 (mem_cons_ok t_32100 (mem_cons_ok t_71466 (mem_cons_ok t_2454 (mem_cons_ok t_81186 (mem_cons_ok t_15576 (mem_cons_ok t_54942 (mem_cons_ok t_19950 (mem_cons_ok t_59316 (mem_cons_ok t_72438 (mem_cons_ok t_111804 (mem_cons_ok t_21408 (mem_cons_ok t_60774 (mem_cons_ok t_73896 (mem_cons_ok t_113262 (mem_cons_ok t_12660 (mem_cons_ok t_52026 (mem_cons_ok t_78270 (mem_cons_ok t_117636 (mem_cons_ok t_186 (mem_cons_ok t_78918 (mem_cons_ok t_26430 (mem_cons_ok t_65796 (mem_cons_ok t_8934 (mem_cons_ok t_87666 (mem_cons_ok t_22056 (mem_cons_ok t_61422 (mem_cons_ok t_1644 (mem_cons_ok t_80376 (mem_cons_ok t_27888 (mem_cons_ok t_67254 (mem_cons_ok t_6018 (mem_cons_ok t_84750 (mem_cons_ok t_19140 (mem_cons_ok t_58506 (mem_cons_ok t_41496 (mem_cons_ok t_80862 (mem_cons_ok t_28374 (mem_cons_ok t_107106 (mem_cons_ok t_45870 (mem_cons_ok t_85236 (mem_cons_ok t_19626 (mem_cons_ok t_98358 (mem_cons_ok t_47328 (mem_cons_ok t_86694 (mem_cons_ok t_21084 (mem_cons_ok t_99816 (mem_cons_ok t_25458 (mem_cons_ok t_104190 (mem_cons_ok t_38580 (mem_cons_ok t_77946 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_39392 : sub11 [] 39392 := by unfold sub11; decide +kernel
private theorem t_78758 : sub11 [] 78758 := by unfold sub11; decide +kernel
private theorem t_26270 : sub11 [] 26270 := by unfold sub11; decide +kernel
private theorem t_65636 : sub11 [] 65636 := by unfold sub11; decide +kernel
private theorem t_21896 : sub11 [] 21896 := by unfold sub11; decide +kernel
private theorem t_100628 : sub11 [] 100628 := by unfold sub11; decide +kernel
private theorem t_35018 : sub11 [] 35018 := by unfold sub11; decide +kernel
private theorem t_113750 : sub11 [] 113750 := by unfold sub11; decide +kernel
private theorem t_7316 : sub11 [] 7316 := by unfold sub11; decide +kernel
private theorem t_86048 : sub11 [] 86048 := by unfold sub11; decide +kernel
private theorem t_20438 : sub11 [] 20438 := by unfold sub11; decide +kernel
private theorem t_99170 : sub11 [] 99170 := by unfold sub11; decide +kernel
private theorem t_11690 : sub11 [] 11690 := by unfold sub11; decide +kernel
private theorem t_51056 : sub11 [] 51056 := by unfold sub11; decide +kernel
private theorem t_24812 : sub11 [] 24812 := by unfold sub11; decide +kernel
private theorem t_64178 : sub11 [679245776] 64178 := by unfold sub11; decide +kernel
private theorem t_2456 : sub11 [] 2456 := by unfold sub11; decide +kernel
private theorem t_81188 : sub11 [] 81188 := by unfold sub11; decide +kernel
private theorem t_15578 : sub11 [] 15578 := by unfold sub11; decide +kernel
private theorem t_94310 : sub11 [] 94310 := by unfold sub11; decide +kernel
private theorem t_6830 : sub11 [] 6830 := by unfold sub11; decide +kernel
private theorem t_46196 : sub11 [] 46196 := by unfold sub11; decide +kernel
private theorem t_19952 : sub11 [] 19952 := by unfold sub11; decide +kernel
private theorem t_59318 : sub11 [] 59318 := by unfold sub11; decide +kernel
private theorem t_17036 : sub11 [] 17036 := by unfold sub11; decide +kernel
private theorem t_95768 : sub11 [] 95768 := by unfold sub11; decide +kernel
private theorem t_30158 : sub11 [] 30158 := by unfold sub11; decide +kernel
private theorem t_108890 : sub11 [] 108890 := by unfold sub11; decide +kernel
private theorem t_21410 : sub11 [] 21410 := by unfold sub11; decide +kernel
private theorem t_60776 : sub11 [] 60776 := by unfold sub11; decide +kernel
private theorem t_34532 : sub11 [] 34532 := by unfold sub11; decide +kernel
private theorem t_73898 : sub11 [] 73898 := by unfold sub11; decide +kernel
private theorem t_13310 : sub11 [] 13310 := by unfold sub11; decide +kernel
private theorem t_52676 : sub11 [] 52676 := by unfold sub11; decide +kernel
private theorem t_26432 : sub11 [] 26432 := by unfold sub11; decide +kernel
private theorem t_65798 : sub11 [] 65798 := by unfold sub11; decide +kernel
private theorem t_8936 : sub11 [] 8936 := by unfold sub11; decide +kernel
private theorem t_87668 : sub11 [] 87668 := by unfold sub11; decide +kernel
private theorem t_22058 : sub11 [275662790] 22058 := by unfold sub11; decide +kernel
private theorem t_100790 : sub11 [] 100790 := by unfold sub11; decide +kernel
private theorem t_41012 : sub11 [] 41012 := by unfold sub11; decide +kernel
private theorem t_80378 : sub11 [] 80378 := by unfold sub11; decide +kernel
private theorem t_27890 : sub11 [] 27890 := by unfold sub11; decide +kernel
private theorem t_67256 : sub11 [] 67256 := by unfold sub11; decide +kernel
private theorem t_23516 : sub11 [] 23516 := by unfold sub11; decide +kernel
private theorem t_102248 : sub11 [] 102248 := by unfold sub11; decide +kernel
private theorem t_36638 : sub11 [] 36638 := by unfold sub11; decide +kernel
private theorem t_115370 : sub11 [] 115370 := by unfold sub11; decide +kernel
private theorem t_18656 : sub11 [] 18656 := by unfold sub11; decide +kernel
private theorem t_97388 : sub11 [] 97388 := by unfold sub11; decide +kernel
private theorem t_31778 : sub11 [] 31778 := by unfold sub11; decide +kernel
private theorem t_110510 : sub11 [] 110510 := by unfold sub11; decide +kernel
private theorem t_23030 : sub11 [] 23030 := by unfold sub11; decide +kernel
private theorem t_62396 : sub11 [] 62396 := by unfold sub11; decide +kernel
private theorem t_36152 : sub11 [] 36152 := by unfold sub11; decide +kernel
private theorem t_75518 : sub11 [] 75518 := by unfold sub11; decide +kernel
private theorem t_4076 : sub11 [] 4076 := by unfold sub11; decide +kernel
private theorem t_82808 : sub11 [] 82808 := by unfold sub11; decide +kernel
private theorem t_17198 : sub11 [] 17198 := by unfold sub11; decide +kernel
private theorem t_95930 : sub11 [] 95930 := by unfold sub11; decide +kernel
private theorem t_8450 : sub11 [] 8450 := by unfold sub11; decide +kernel
private theorem t_47816 : sub11 [] 47816 := by unfold sub11; decide +kernel
private theorem t_21572 : sub11 [] 21572 := by unfold sub11; decide +kernel
private theorem t_60938 : sub11 [] 60938 := by unfold sub11; decide +kernel
private def R_26 : List ℕ := [39392, 78758, 26270, 65636, 21896, 100628, 35018, 113750, 7316, 86048, 20438, 99170, 11690, 51056, 24812, 64178, 2456, 81188, 15578, 94310, 6830, 46196, 19952, 59318, 17036, 95768, 30158, 108890, 21410, 60776, 34532, 73898, 13310, 52676, 26432, 65798, 8936, 87668, 22058, 100790, 41012, 80378, 27890, 67256, 23516, 102248, 36638, 115370, 18656, 97388, 31778, 110510, 23030, 62396, 36152, 75518, 4076, 82808, 17198, 95930, 8450, 47816, 21572, 60938]
private theorem lift_26 : treeOk (fun r _ => decide (r ∈ R_26)) levels5 26 (powTwoMod M 8 26) = true := by unfold R_26; decide +kernel
private theorem all_26 : ∀ r ∈ R_26, ∃ e, sub11 e r := mem_cons_ok t_39392 (mem_cons_ok t_78758 (mem_cons_ok t_26270 (mem_cons_ok t_65636 (mem_cons_ok t_21896 (mem_cons_ok t_100628 (mem_cons_ok t_35018 (mem_cons_ok t_113750 (mem_cons_ok t_7316 (mem_cons_ok t_86048 (mem_cons_ok t_20438 (mem_cons_ok t_99170 (mem_cons_ok t_11690 (mem_cons_ok t_51056 (mem_cons_ok t_24812 (mem_cons_ok t_64178 (mem_cons_ok t_2456 (mem_cons_ok t_81188 (mem_cons_ok t_15578 (mem_cons_ok t_94310 (mem_cons_ok t_6830 (mem_cons_ok t_46196 (mem_cons_ok t_19952 (mem_cons_ok t_59318 (mem_cons_ok t_17036 (mem_cons_ok t_95768 (mem_cons_ok t_30158 (mem_cons_ok t_108890 (mem_cons_ok t_21410 (mem_cons_ok t_60776 (mem_cons_ok t_34532 (mem_cons_ok t_73898 (mem_cons_ok t_13310 (mem_cons_ok t_52676 (mem_cons_ok t_26432 (mem_cons_ok t_65798 (mem_cons_ok t_8936 (mem_cons_ok t_87668 (mem_cons_ok t_22058 (mem_cons_ok t_100790 (mem_cons_ok t_41012 (mem_cons_ok t_80378 (mem_cons_ok t_27890 (mem_cons_ok t_67256 (mem_cons_ok t_23516 (mem_cons_ok t_102248 (mem_cons_ok t_36638 (mem_cons_ok t_115370 (mem_cons_ok t_18656 (mem_cons_ok t_97388 (mem_cons_ok t_31778 (mem_cons_ok t_110510 (mem_cons_ok t_23030 (mem_cons_ok t_62396 (mem_cons_ok t_36152 (mem_cons_ok t_75518 (mem_cons_ok t_4076 (mem_cons_ok t_82808 (mem_cons_ok t_17198 (mem_cons_ok t_95930 (mem_cons_ok t_8450 (mem_cons_ok t_47816 (mem_cons_ok t_21572 (mem_cons_ok t_60938 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_14796 : sub11 [] 14796 := by unfold sub11; decide +kernel
private theorem t_54162 : sub11 [] 54162 := by unfold sub11; decide +kernel
private theorem t_67284 : sub11 [] 67284 := by unfold sub11; decide +kernel
private theorem t_106650 : sub11 [] 106650 := by unfold sub11; decide +kernel
private theorem t_10422 : sub11 [] 10422 := by unfold sub11; decide +kernel
private theorem t_89154 : sub11 [] 89154 := by unfold sub11; decide +kernel
private theorem t_36666 : sub11 [] 36666 := by unfold sub11; decide +kernel
private theorem t_76032 : sub11 [] 76032 := by unfold sub11; decide +kernel
private theorem t_3132 : sub11 [] 3132 := by unfold sub11; decide +kernel
private theorem t_81864 : sub11 [] 81864 := by unfold sub11; decide +kernel
private theorem t_29376 : sub11 [] 29376 := by unfold sub11; decide +kernel
private theorem t_68742 : sub11 [] 68742 := by unfold sub11; decide +kernel
private theorem t_7506 : sub11 [] 7506 := by unfold sub11; decide +kernel
private theorem t_46872 : sub11 [] 46872 := by unfold sub11; decide +kernel
private theorem t_59994 : sub11 [] 59994 := by unfold sub11; decide +kernel
private theorem t_99360 : sub11 [] 99360 := by unfold sub11; decide +kernel
private theorem t_44928 : sub11 [] 44928 := by unfold sub11; decide +kernel
private theorem t_84294 : sub11 [] 84294 := by unfold sub11; decide +kernel
private theorem t_31806 : sub11 [] 31806 := by unfold sub11; decide +kernel
private theorem t_110538 : sub11 [] 110538 := by unfold sub11; decide +kernel
private theorem t_9936 : sub11 [] 9936 := by unfold sub11; decide +kernel
private theorem t_88668 : sub11 [] 88668 := by unfold sub11; decide +kernel
private theorem t_23058 : sub11 [] 23058 := by unfold sub11; decide +kernel
private theorem t_62424 : sub11 [] 62424 := by unfold sub11; decide +kernel
private theorem t_17226 : sub11 [] 17226 := by unfold sub11; decide +kernel
private theorem t_95958 : sub11 [] 95958 := by unfold sub11; decide +kernel
private theorem t_30348 : sub11 [] 30348 := by unfold sub11; decide +kernel
private theorem t_69714 : sub11 [] 69714 := by unfold sub11; decide +kernel
private theorem t_52218 : sub11 [] 52218 := by unfold sub11; decide +kernel
private theorem t_91584 : sub11 [] 91584 := by unfold sub11; decide +kernel
private theorem t_39096 : sub11 [] 39096 := by unfold sub11; decide +kernel
private theorem t_117828 : sub11 [] 117828 := by unfold sub11; decide +kernel
private theorem t_4752 : sub11 [] 4752 := by unfold sub11; decide +kernel
private theorem t_44118 : sub11 [] 44118 := by unfold sub11; decide +kernel
private theorem t_57240 : sub11 [] 57240 := by unfold sub11; decide +kernel
private theorem t_96606 : sub11 [] 96606 := by unfold sub11; decide +kernel
private theorem t_22248 : sub11 [] 22248 := by unfold sub11; decide +kernel
private theorem t_100980 : sub11 [] 100980 := by unfold sub11; decide +kernel
private theorem t_35370 : sub11 [] 35370 := by unfold sub11; decide +kernel
private theorem t_74736 : sub11 [] 74736 := by unfold sub11; decide +kernel
private theorem t_42660 : sub11 [] 42660 := by unfold sub11; decide +kernel
private theorem t_82026 : sub11 [] 82026 := by unfold sub11; decide +kernel
private theorem t_29538 : sub11 [491317218] 29538 := by unfold sub11; decide +kernel
private theorem t_108270 : sub11 [] 108270 := by unfold sub11; decide +kernel
private theorem t_12042 : sub11 [] 12042 := by unfold sub11; decide +kernel
private theorem t_51408 : sub11 [] 51408 := by unfold sub11; decide +kernel
private theorem t_64530 : sub11 [] 64530 := by unfold sub11; decide +kernel
private theorem t_103896 : sub11 [] 103896 := by unfold sub11; decide +kernel
private theorem t_864 : sub11 [] 864 := by unfold sub11; decide +kernel
private theorem t_79596 : sub11 [] 79596 := by unfold sub11; decide +kernel
private theorem t_27108 : sub11 [] 27108 := by unfold sub11; decide +kernel
private theorem t_66474 : sub11 [] 66474 := by unfold sub11; decide +kernel
private theorem t_48978 : sub11 [] 48978 := by unfold sub11; decide +kernel
private theorem t_88344 : sub11 [] 88344 := by unfold sub11; decide +kernel
private theorem t_22734 : sub11 [] 22734 := by unfold sub11; decide +kernel
private theorem t_101466 : sub11 [] 101466 := by unfold sub11; decide +kernel
private theorem t_41688 : sub11 [] 41688 := by unfold sub11; decide +kernel
private theorem t_81054 : sub11 [] 81054 := by unfold sub11; decide +kernel
private theorem t_15444 : sub11 [] 15444 := by unfold sub11; decide +kernel
private theorem t_94176 : sub11 [] 94176 := by unfold sub11; decide +kernel
private theorem t_19818 : sub11 [] 19818 := by unfold sub11; decide +kernel
private theorem t_59184 : sub11 [] 59184 := by unfold sub11; decide +kernel
private theorem t_72306 : sub11 [] 72306 := by unfold sub11; decide +kernel
private theorem t_111672 : sub11 [] 111672 := by unfold sub11; decide +kernel
private def R_54 : List ℕ := [14796, 54162, 67284, 106650, 10422, 89154, 36666, 76032, 3132, 81864, 29376, 68742, 7506, 46872, 59994, 99360, 44928, 84294, 31806, 110538, 9936, 88668, 23058, 62424, 17226, 95958, 30348, 69714, 52218, 91584, 39096, 117828, 4752, 44118, 57240, 96606, 22248, 100980, 35370, 74736, 42660, 82026, 29538, 108270, 12042, 51408, 64530, 103896, 864, 79596, 27108, 66474, 48978, 88344, 22734, 101466, 41688, 81054, 15444, 94176, 19818, 59184, 72306, 111672]
private theorem lift_54 : treeOk (fun r _ => decide (r ∈ R_54)) levels5 54 (powTwoMod M 8 54) = true := by unfold R_54; decide +kernel
private theorem all_54 : ∀ r ∈ R_54, ∃ e, sub11 e r := mem_cons_ok t_14796 (mem_cons_ok t_54162 (mem_cons_ok t_67284 (mem_cons_ok t_106650 (mem_cons_ok t_10422 (mem_cons_ok t_89154 (mem_cons_ok t_36666 (mem_cons_ok t_76032 (mem_cons_ok t_3132 (mem_cons_ok t_81864 (mem_cons_ok t_29376 (mem_cons_ok t_68742 (mem_cons_ok t_7506 (mem_cons_ok t_46872 (mem_cons_ok t_59994 (mem_cons_ok t_99360 (mem_cons_ok t_44928 (mem_cons_ok t_84294 (mem_cons_ok t_31806 (mem_cons_ok t_110538 (mem_cons_ok t_9936 (mem_cons_ok t_88668 (mem_cons_ok t_23058 (mem_cons_ok t_62424 (mem_cons_ok t_17226 (mem_cons_ok t_95958 (mem_cons_ok t_30348 (mem_cons_ok t_69714 (mem_cons_ok t_52218 (mem_cons_ok t_91584 (mem_cons_ok t_39096 (mem_cons_ok t_117828 (mem_cons_ok t_4752 (mem_cons_ok t_44118 (mem_cons_ok t_57240 (mem_cons_ok t_96606 (mem_cons_ok t_22248 (mem_cons_ok t_100980 (mem_cons_ok t_35370 (mem_cons_ok t_74736 (mem_cons_ok t_42660 (mem_cons_ok t_82026 (mem_cons_ok t_29538 (mem_cons_ok t_108270 (mem_cons_ok t_12042 (mem_cons_ok t_51408 (mem_cons_ok t_64530 (mem_cons_ok t_103896 (mem_cons_ok t_864 (mem_cons_ok t_79596 (mem_cons_ok t_27108 (mem_cons_ok t_66474 (mem_cons_ok t_48978 (mem_cons_ok t_88344 (mem_cons_ok t_22734 (mem_cons_ok t_101466 (mem_cons_ok t_41688 (mem_cons_ok t_81054 (mem_cons_ok t_15444 (mem_cons_ok t_94176 (mem_cons_ok t_19818 (mem_cons_ok t_59184 (mem_cons_ok t_72306 (mem_cons_ok t_111672 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_5888 : sub11 [] 5888 := by unfold sub11; decide +kernel
private theorem t_84620 : sub11 [] 84620 := by unfold sub11; decide +kernel
private theorem t_19010 : sub11 [] 19010 := by unfold sub11; decide +kernel
private theorem t_97742 : sub11 [] 97742 := by unfold sub11; decide +kernel
private theorem t_49628 : sub11 [] 49628 := by unfold sub11; decide +kernel
private theorem t_88994 : sub11 [] 88994 := by unfold sub11; decide +kernel
private theorem t_62750 : sub11 [705462104] 62750 := by unfold sub11; decide +kernel
private theorem t_102116 : sub11 [] 102116 := by unfold sub11; decide +kernel
private theorem t_7346 : sub11 [] 7346 := by unfold sub11; decide +kernel
private theorem t_46712 : sub11 [] 46712 := by unfold sub11; decide +kernel
private theorem t_33590 : sub11 [] 33590 := by unfold sub11; decide +kernel
private theorem t_112322 : sub11 [] 112322 := by unfold sub11; decide +kernel
private theorem t_11720 : sub11 [] 11720 := by unfold sub11; decide +kernel
private theorem t_90452 : sub11 [] 90452 := by unfold sub11; decide +kernel
private theorem t_77330 : sub11 [] 77330 := by unfold sub11; decide +kernel
private theorem t_116696 : sub11 [] 116696 := by unfold sub11; decide +kernel
private theorem t_40394 : sub11 [] 40394 := by unfold sub11; decide +kernel
private theorem t_79760 : sub11 [] 79760 := by unfold sub11; decide +kernel
private theorem t_53516 : sub11 [] 53516 := by unfold sub11; decide +kernel
private theorem t_92882 : sub11 [306557192] 92882 := by unfold sub11; decide +kernel
private theorem t_9776 : sub11 [] 9776 := by unfold sub11; decide +kernel
private theorem t_88508 : sub11 [] 88508 := by unfold sub11; decide +kernel
private theorem t_75386 : sub11 [] 75386 := by unfold sub11; decide +kernel
private theorem t_114752 : sub11 [] 114752 := by unfold sub11; decide +kernel
private theorem t_2486 : sub11 [] 2486 := by unfold sub11; decide +kernel
private theorem t_81218 : sub11 [] 81218 := by unfold sub11; decide +kernel
private theorem t_68096 : sub11 [] 68096 := by unfold sub11; decide +kernel
private theorem t_107462 : sub11 [] 107462 := by unfold sub11; decide +kernel
private theorem t_24356 : sub11 [] 24356 := by unfold sub11; decide +kernel
private theorem t_103088 : sub11 [] 103088 := by unfold sub11; decide +kernel
private theorem t_37478 : sub11 [] 37478 := by unfold sub11; decide +kernel
private theorem t_116210 : sub11 [] 116210 := by unfold sub11; decide +kernel
private theorem t_13340 : sub11 [] 13340 := by unfold sub11; decide +kernel
private theorem t_92072 : sub11 [363479618] 92072 := by unfold sub11; decide +kernel
private theorem t_26462 : sub11 [] 26462 := by unfold sub11; decide +kernel
private theorem t_105194 : sub11 [] 105194 := by unfold sub11; decide +kernel
private theorem t_8966 : sub11 [] 8966 := by unfold sub11; decide +kernel
private theorem t_48332 : sub11 [] 48332 := by unfold sub11; decide +kernel
private theorem t_22088 : sub11 [] 22088 := by unfold sub11; decide +kernel
private theorem t_61454 : sub11 [] 61454 := by unfold sub11; decide +kernel
private theorem t_1676 : sub11 [] 1676 := by unfold sub11; decide +kernel
private theorem t_41042 : sub11 [] 41042 := by unfold sub11; decide +kernel
private theorem t_14798 : sub11 [] 14798 := by unfold sub11; decide +kernel
private theorem t_54164 : sub11 [] 54164 := by unfold sub11; decide +kernel
private theorem t_49790 : sub11 [] 49790 := by unfold sub11; decide +kernel
private theorem t_89156 : sub11 [] 89156 := by unfold sub11; decide +kernel
private theorem t_36668 : sub11 [] 36668 := by unfold sub11; decide +kernel
private theorem t_76034 : sub11 [] 76034 := by unfold sub11; decide +kernel
private theorem t_40556 : sub11 [] 40556 := by unfold sub11; decide +kernel
private theorem t_79922 : sub11 [] 79922 := by unfold sub11; decide +kernel
private theorem t_27434 : sub11 [] 27434 := by unfold sub11; decide +kernel
private theorem t_66800 : sub11 [] 66800 := by unfold sub11; decide +kernel
private theorem t_5564 : sub11 [] 5564 := by unfold sub11; decide +kernel
private theorem t_44930 : sub11 [] 44930 := by unfold sub11; decide +kernel
private theorem t_31808 : sub11 [] 31808 := by unfold sub11; decide +kernel
private theorem t_110540 : sub11 [] 110540 := by unfold sub11; decide +kernel
private theorem t_4106 : sub11 [] 4106 := by unfold sub11; decide +kernel
private theorem t_82838 : sub11 [] 82838 := by unfold sub11; decide +kernel
private theorem t_17228 : sub11 [] 17228 := by unfold sub11; decide +kernel
private theorem t_95960 : sub11 [] 95960 := by unfold sub11; decide +kernel
private theorem t_12854 : sub11 [] 12854 := by unfold sub11; decide +kernel
private theorem t_52220 : sub11 [] 52220 := by unfold sub11; decide +kernel
private theorem t_39098 : sub11 [] 39098 := by unfold sub11; decide +kernel
private theorem t_117830 : sub11 [] 117830 := by unfold sub11; decide +kernel
private def R_56 : List ℕ := [5888, 84620, 19010, 97742, 49628, 88994, 62750, 102116, 7346, 46712, 33590, 112322, 11720, 90452, 77330, 116696, 40394, 79760, 53516, 92882, 9776, 88508, 75386, 114752, 2486, 81218, 68096, 107462, 24356, 103088, 37478, 116210, 13340, 92072, 26462, 105194, 8966, 48332, 22088, 61454, 1676, 41042, 14798, 54164, 49790, 89156, 36668, 76034, 40556, 79922, 27434, 66800, 5564, 44930, 31808, 110540, 4106, 82838, 17228, 95960, 12854, 52220, 39098, 117830]
private theorem lift_56 : treeOk (fun r _ => decide (r ∈ R_56)) levels5 56 (powTwoMod M 8 56) = true := by unfold R_56; decide +kernel
private theorem all_56 : ∀ r ∈ R_56, ∃ e, sub11 e r := mem_cons_ok t_5888 (mem_cons_ok t_84620 (mem_cons_ok t_19010 (mem_cons_ok t_97742 (mem_cons_ok t_49628 (mem_cons_ok t_88994 (mem_cons_ok t_62750 (mem_cons_ok t_102116 (mem_cons_ok t_7346 (mem_cons_ok t_46712 (mem_cons_ok t_33590 (mem_cons_ok t_112322 (mem_cons_ok t_11720 (mem_cons_ok t_90452 (mem_cons_ok t_77330 (mem_cons_ok t_116696 (mem_cons_ok t_40394 (mem_cons_ok t_79760 (mem_cons_ok t_53516 (mem_cons_ok t_92882 (mem_cons_ok t_9776 (mem_cons_ok t_88508 (mem_cons_ok t_75386 (mem_cons_ok t_114752 (mem_cons_ok t_2486 (mem_cons_ok t_81218 (mem_cons_ok t_68096 (mem_cons_ok t_107462 (mem_cons_ok t_24356 (mem_cons_ok t_103088 (mem_cons_ok t_37478 (mem_cons_ok t_116210 (mem_cons_ok t_13340 (mem_cons_ok t_92072 (mem_cons_ok t_26462 (mem_cons_ok t_105194 (mem_cons_ok t_8966 (mem_cons_ok t_48332 (mem_cons_ok t_22088 (mem_cons_ok t_61454 (mem_cons_ok t_1676 (mem_cons_ok t_41042 (mem_cons_ok t_14798 (mem_cons_ok t_54164 (mem_cons_ok t_49790 (mem_cons_ok t_89156 (mem_cons_ok t_36668 (mem_cons_ok t_76034 (mem_cons_ok t_40556 (mem_cons_ok t_79922 (mem_cons_ok t_27434 (mem_cons_ok t_66800 (mem_cons_ok t_5564 (mem_cons_ok t_44930 (mem_cons_ok t_31808 (mem_cons_ok t_110540 (mem_cons_ok t_4106 (mem_cons_ok t_82838 (mem_cons_ok t_17228 (mem_cons_ok t_95960 (mem_cons_ok t_12854 (mem_cons_ok t_52220 (mem_cons_ok t_39098 (mem_cons_ok t_117830 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_41372 : sub11 [] 41372 := by unfold sub11; decide +kernel
private theorem t_80738 : sub11 [] 80738 := by unfold sub11; decide +kernel
private theorem t_28250 : sub11 [] 28250 := by unfold sub11; decide +kernel
private theorem t_67616 : sub11 [] 67616 := by unfold sub11; decide +kernel
private theorem t_6380 : sub11 [] 6380 := by unfold sub11; decide +kernel
private theorem t_85112 : sub11 [] 85112 := by unfold sub11; decide +kernel
private theorem t_71990 : sub11 [] 71990 := by unfold sub11; decide +kernel
private theorem t_111356 : sub11 [] 111356 := by unfold sub11; decide +kernel
private theorem t_3464 : sub11 [] 3464 := by unfold sub11; decide +kernel
private theorem t_82196 : sub11 [] 82196 := by unfold sub11; decide +kernel
private theorem t_16586 : sub11 [] 16586 := by unfold sub11; decide +kernel
private theorem t_95318 : sub11 [] 95318 := by unfold sub11; decide +kernel
private theorem t_7838 : sub11 [] 7838 := by unfold sub11; decide +kernel
private theorem t_47204 : sub11 [] 47204 := by unfold sub11; decide +kernel
private theorem t_20960 : sub11 [] 20960 := by unfold sub11; decide +kernel
private theorem t_60326 : sub11 [] 60326 := by unfold sub11; decide +kernel
private theorem t_6866 : sub11 [] 6866 := by unfold sub11; decide +kernel
private theorem t_85598 : sub11 [359103518] 85598 := by unfold sub11; decide +kernel
private theorem t_19988 : sub11 [] 19988 := by unfold sub11; decide +kernel
private theorem t_98720 : sub11 [] 98720 := by unfold sub11; decide +kernel
private theorem t_11240 : sub11 [] 11240 := by unfold sub11; decide +kernel
private theorem t_50606 : sub11 [] 50606 := by unfold sub11; decide +kernel
private theorem t_24362 : sub11 [] 24362 := by unfold sub11; decide +kernel
private theorem t_63728 : sub11 [] 63728 := by unfold sub11; decide +kernel
private theorem t_21446 : sub11 [] 21446 := by unfold sub11; decide +kernel
private theorem t_60812 : sub11 [316327256] 60812 := by unfold sub11; decide +kernel
private theorem t_34568 : sub11 [] 34568 := by unfold sub11; decide +kernel
private theorem t_73934 : sub11 [] 73934 := by unfold sub11; decide +kernel
private theorem t_65186 : sub11 [] 65186 := by unfold sub11; decide +kernel
private theorem t_104552 : sub11 [] 104552 := by unfold sub11; decide +kernel
private theorem t_78308 : sub11 [] 78308 := by unfold sub11; decide +kernel
private theorem t_117674 : sub11 [] 117674 := by unfold sub11; decide +kernel
private theorem t_13508 : sub11 [] 13508 := by unfold sub11; decide +kernel
private theorem t_52874 : sub11 [] 52874 := by unfold sub11; decide +kernel
private theorem t_26630 : sub11 [] 26630 := by unfold sub11; decide +kernel
private theorem t_65996 : sub11 [] 65996 := by unfold sub11; decide +kernel
private theorem t_9134 : sub11 [] 9134 := by unfold sub11; decide +kernel
private theorem t_87866 : sub11 [] 87866 := by unfold sub11; decide +kernel
private theorem t_22256 : sub11 [666685466] 22256 := by unfold sub11; decide +kernel
private theorem t_100988 : sub11 [] 100988 := by unfold sub11; decide +kernel
private theorem t_1844 : sub11 [] 1844 := by unfold sub11; decide +kernel
private theorem t_80576 : sub11 [] 80576 := by unfold sub11; decide +kernel
private theorem t_67454 : sub11 [] 67454 := by unfold sub11; decide +kernel
private theorem t_106820 : sub11 [] 106820 := by unfold sub11; decide +kernel
private theorem t_23714 : sub11 [] 23714 := by unfold sub11; decide +kernel
private theorem t_63080 : sub11 [] 63080 := by unfold sub11; decide +kernel
private theorem t_36836 : sub11 [] 36836 := by unfold sub11; decide +kernel
private theorem t_76202 : sub11 [] 76202 := by unfold sub11; decide +kernel
private theorem t_40238 : sub11 [] 40238 := by unfold sub11; decide +kernel
private theorem t_79604 : sub11 [] 79604 := by unfold sub11; decide +kernel
private theorem t_27116 : sub11 [] 27116 := by unfold sub11; decide +kernel
private theorem t_66482 : sub11 [] 66482 := by unfold sub11; decide +kernel
private theorem t_5246 : sub11 [715442930] 5246 := by unfold sub11; decide +kernel
private theorem t_83978 : sub11 [] 83978 := by unfold sub11; decide +kernel
private theorem t_70856 : sub11 [] 70856 := by unfold sub11; decide +kernel
private theorem t_110222 : sub11 [] 110222 := by unfold sub11; decide +kernel
private theorem t_2330 : sub11 [] 2330 := by unfold sub11; decide +kernel
private theorem t_81062 : sub11 [] 81062 := by unfold sub11; decide +kernel
private theorem t_15452 : sub11 [] 15452 := by unfold sub11; decide +kernel
private theorem t_94184 : sub11 [] 94184 := by unfold sub11; decide +kernel
private theorem t_6704 : sub11 [] 6704 := by unfold sub11; decide +kernel
private theorem t_46070 : sub11 [] 46070 := by unfold sub11; decide +kernel
private theorem t_19826 : sub11 [] 19826 := by unfold sub11; decide +kernel
private theorem t_59192 : sub11 [] 59192 := by unfold sub11; decide +kernel
private def R_62 : List ℕ := [41372, 80738, 28250, 67616, 6380, 85112, 71990, 111356, 3464, 82196, 16586, 95318, 7838, 47204, 20960, 60326, 6866, 85598, 19988, 98720, 11240, 50606, 24362, 63728, 21446, 60812, 34568, 73934, 65186, 104552, 78308, 117674, 13508, 52874, 26630, 65996, 9134, 87866, 22256, 100988, 1844, 80576, 67454, 106820, 23714, 63080, 36836, 76202, 40238, 79604, 27116, 66482, 5246, 83978, 70856, 110222, 2330, 81062, 15452, 94184, 6704, 46070, 19826, 59192]
private theorem lift_62 : treeOk (fun r _ => decide (r ∈ R_62)) levels5 62 (powTwoMod M 8 62) = true := by unfold R_62; decide +kernel
private theorem all_62 : ∀ r ∈ R_62, ∃ e, sub11 e r := mem_cons_ok t_41372 (mem_cons_ok t_80738 (mem_cons_ok t_28250 (mem_cons_ok t_67616 (mem_cons_ok t_6380 (mem_cons_ok t_85112 (mem_cons_ok t_71990 (mem_cons_ok t_111356 (mem_cons_ok t_3464 (mem_cons_ok t_82196 (mem_cons_ok t_16586 (mem_cons_ok t_95318 (mem_cons_ok t_7838 (mem_cons_ok t_47204 (mem_cons_ok t_20960 (mem_cons_ok t_60326 (mem_cons_ok t_6866 (mem_cons_ok t_85598 (mem_cons_ok t_19988 (mem_cons_ok t_98720 (mem_cons_ok t_11240 (mem_cons_ok t_50606 (mem_cons_ok t_24362 (mem_cons_ok t_63728 (mem_cons_ok t_21446 (mem_cons_ok t_60812 (mem_cons_ok t_34568 (mem_cons_ok t_73934 (mem_cons_ok t_65186 (mem_cons_ok t_104552 (mem_cons_ok t_78308 (mem_cons_ok t_117674 (mem_cons_ok t_13508 (mem_cons_ok t_52874 (mem_cons_ok t_26630 (mem_cons_ok t_65996 (mem_cons_ok t_9134 (mem_cons_ok t_87866 (mem_cons_ok t_22256 (mem_cons_ok t_100988 (mem_cons_ok t_1844 (mem_cons_ok t_80576 (mem_cons_ok t_67454 (mem_cons_ok t_106820 (mem_cons_ok t_23714 (mem_cons_ok t_63080 (mem_cons_ok t_36836 (mem_cons_ok t_76202 (mem_cons_ok t_40238 (mem_cons_ok t_79604 (mem_cons_ok t_27116 (mem_cons_ok t_66482 (mem_cons_ok t_5246 (mem_cons_ok t_83978 (mem_cons_ok t_70856 (mem_cons_ok t_110222 (mem_cons_ok t_2330 (mem_cons_ok t_81062 (mem_cons_ok t_15452 (mem_cons_ok t_94184 (mem_cons_ok t_6704 (mem_cons_ok t_46070 (mem_cons_ok t_19826 (mem_cons_ok t_59192 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_72 : sub11 [] 72 := by unfold sub11; decide +kernel
private theorem t_78804 : sub11 [410351256] 78804 := by unfold sub11; decide +kernel
private theorem t_13194 : sub11 [] 13194 := by unfold sub11; decide +kernel
private theorem t_52560 : sub11 [] 52560 := by unfold sub11; decide +kernel
private theorem t_56934 : sub11 [] 56934 := by unfold sub11; decide +kernel
private theorem t_96300 : sub11 [] 96300 := by unfold sub11; decide +kernel
private theorem t_30690 : sub11 [] 30690 := by unfold sub11; decide +kernel
private theorem t_109422 : sub11 [] 109422 := by unfold sub11; decide +kernel
private theorem t_7362 : sub11 [] 7362 := by unfold sub11; decide +kernel
private theorem t_46728 : sub11 [] 46728 := by unfold sub11; decide +kernel
private theorem t_59850 : sub11 [] 59850 := by unfold sub11; decide +kernel
private theorem t_99216 : sub11 [] 99216 := by unfold sub11; decide +kernel
private theorem t_24858 : sub11 [] 24858 := by unfold sub11; decide +kernel
private theorem t_103590 : sub11 [] 103590 := by unfold sub11; decide +kernel
private theorem t_37980 : sub11 [] 37980 := by unfold sub11; decide +kernel
private theorem t_77346 : sub11 [] 77346 := by unfold sub11; decide +kernel
private theorem t_1044 : sub11 [] 1044 := by unfold sub11; decide +kernel
private theorem t_79776 : sub11 [] 79776 := by unfold sub11; decide +kernel
private theorem t_14166 : sub11 [] 14166 := by unfold sub11; decide +kernel
private theorem t_53532 : sub11 [] 53532 := by unfold sub11; decide +kernel
private theorem t_22914 : sub11 [453991626] 22914 := by unfold sub11; decide +kernel
private theorem t_101646 : sub11 [] 101646 := by unfold sub11; decide +kernel
private theorem t_36036 : sub11 [] 36036 := by unfold sub11; decide +kernel
private theorem t_75402 : sub11 [] 75402 := by unfold sub11; decide +kernel
private theorem t_54990 : sub11 [] 54990 := by unfold sub11; decide +kernel
private theorem t_94356 : sub11 [] 94356 := by unfold sub11; decide +kernel
private theorem t_28746 : sub11 [] 28746 := by unfold sub11; decide +kernel
private theorem t_107478 : sub11 [] 107478 := by unfold sub11; decide +kernel
private theorem t_6876 : sub11 [] 6876 := by unfold sub11; decide +kernel
private theorem t_85608 : sub11 [] 85608 := by unfold sub11; decide +kernel
private theorem t_33120 : sub11 [] 33120 := by unfold sub11; decide +kernel
private theorem t_72486 : sub11 [] 72486 := by unfold sub11; decide +kernel
private theorem t_14976 : sub11 [] 14976 := by unfold sub11; decide +kernel
private theorem t_54342 : sub11 [] 54342 := by unfold sub11; decide +kernel
private theorem t_67464 : sub11 [] 67464 := by unfold sub11; decide +kernel
private theorem t_106830 : sub11 [] 106830 := by unfold sub11; decide +kernel
private theorem t_45594 : sub11 [] 45594 := by unfold sub11; decide +kernel
private theorem t_84960 : sub11 [752487318] 84960 := by unfold sub11; decide +kernel
private theorem t_32472 : sub11 [] 32472 := by unfold sub11; decide +kernel
private theorem t_111204 : sub11 [] 111204 := by unfold sub11; decide +kernel
private theorem t_7686 : sub11 [] 7686 := by unfold sub11; decide +kernel
private theorem t_86418 : sub11 [] 86418 := by unfold sub11; decide +kernel
private theorem t_20808 : sub11 [] 20808 := by unfold sub11; decide +kernel
private theorem t_60174 : sub11 [] 60174 := by unfold sub11; decide +kernel
private theorem t_64548 : sub11 [] 64548 := by unfold sub11; decide +kernel
private theorem t_103914 : sub11 [] 103914 := by unfold sub11; decide +kernel
private theorem t_38304 : sub11 [] 38304 := by unfold sub11; decide +kernel
private theorem t_117036 : sub11 [] 117036 := by unfold sub11; decide +kernel
private theorem t_44622 : sub11 [] 44622 := by unfold sub11; decide +kernel
private theorem t_83988 : sub11 [] 83988 := by unfold sub11; decide +kernel
private theorem t_31500 : sub11 [] 31500 := by unfold sub11; decide +kernel
private theorem t_110232 : sub11 [] 110232 := by unfold sub11; decide +kernel
private theorem t_9630 : sub11 [] 9630 := by unfold sub11; decide +kernel
private theorem t_88362 : sub11 [] 88362 := by unfold sub11; decide +kernel
private theorem t_22752 : sub11 [] 22752 := by unfold sub11; decide +kernel
private theorem t_62118 : sub11 [] 62118 := by unfold sub11; decide +kernel
private theorem t_16920 : sub11 [] 16920 := by unfold sub11; decide +kernel
private theorem t_56286 : sub11 [] 56286 := by unfold sub11; decide +kernel
private theorem t_69408 : sub11 [] 69408 := by unfold sub11; decide +kernel
private theorem t_108774 : sub11 [] 108774 := by unfold sub11; decide +kernel
private theorem t_12546 : sub11 [] 12546 := by unfold sub11; decide +kernel
private theorem t_91278 : sub11 [] 91278 := by unfold sub11; decide +kernel
private theorem t_38790 : sub11 [] 38790 := by unfold sub11; decide +kernel
private theorem t_78156 : sub11 [] 78156 := by unfold sub11; decide +kernel
private def R_72 : List ℕ := [72, 78804, 13194, 52560, 56934, 96300, 30690, 109422, 7362, 46728, 59850, 99216, 24858, 103590, 37980, 77346, 1044, 79776, 14166, 53532, 22914, 101646, 36036, 75402, 54990, 94356, 28746, 107478, 6876, 85608, 33120, 72486, 14976, 54342, 67464, 106830, 45594, 84960, 32472, 111204, 7686, 86418, 20808, 60174, 64548, 103914, 38304, 117036, 44622, 83988, 31500, 110232, 9630, 88362, 22752, 62118, 16920, 56286, 69408, 108774, 12546, 91278, 38790, 78156]
private theorem lift_72 : treeOk (fun r _ => decide (r ∈ R_72)) levels5 72 (powTwoMod M 8 72) = true := by unfold R_72; decide +kernel
private theorem all_72 : ∀ r ∈ R_72, ∃ e, sub11 e r := mem_cons_ok t_72 (mem_cons_ok t_78804 (mem_cons_ok t_13194 (mem_cons_ok t_52560 (mem_cons_ok t_56934 (mem_cons_ok t_96300 (mem_cons_ok t_30690 (mem_cons_ok t_109422 (mem_cons_ok t_7362 (mem_cons_ok t_46728 (mem_cons_ok t_59850 (mem_cons_ok t_99216 (mem_cons_ok t_24858 (mem_cons_ok t_103590 (mem_cons_ok t_37980 (mem_cons_ok t_77346 (mem_cons_ok t_1044 (mem_cons_ok t_79776 (mem_cons_ok t_14166 (mem_cons_ok t_53532 (mem_cons_ok t_22914 (mem_cons_ok t_101646 (mem_cons_ok t_36036 (mem_cons_ok t_75402 (mem_cons_ok t_54990 (mem_cons_ok t_94356 (mem_cons_ok t_28746 (mem_cons_ok t_107478 (mem_cons_ok t_6876 (mem_cons_ok t_85608 (mem_cons_ok t_33120 (mem_cons_ok t_72486 (mem_cons_ok t_14976 (mem_cons_ok t_54342 (mem_cons_ok t_67464 (mem_cons_ok t_106830 (mem_cons_ok t_45594 (mem_cons_ok t_84960 (mem_cons_ok t_32472 (mem_cons_ok t_111204 (mem_cons_ok t_7686 (mem_cons_ok t_86418 (mem_cons_ok t_20808 (mem_cons_ok t_60174 (mem_cons_ok t_64548 (mem_cons_ok t_103914 (mem_cons_ok t_38304 (mem_cons_ok t_117036 (mem_cons_ok t_44622 (mem_cons_ok t_83988 (mem_cons_ok t_31500 (mem_cons_ok t_110232 (mem_cons_ok t_9630 (mem_cons_ok t_88362 (mem_cons_ok t_22752 (mem_cons_ok t_62118 (mem_cons_ok t_16920 (mem_cons_ok t_56286 (mem_cons_ok t_69408 (mem_cons_ok t_108774 (mem_cons_ok t_12546 (mem_cons_ok t_91278 (mem_cons_ok t_38790 (mem_cons_ok t_78156 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_560 : sub11 [] 560 := by unfold sub11; decide +kernel
private theorem t_79292 : sub11 [] 79292 := by unfold sub11; decide +kernel
private theorem t_66170 : sub11 [] 66170 := by unfold sub11; decide +kernel
private theorem t_105536 : sub11 [] 105536 := by unfold sub11; decide +kernel
private theorem t_44300 : sub11 [] 44300 := by unfold sub11; decide +kernel
private theorem t_83666 : sub11 [] 83666 := by unfold sub11; decide +kernel
private theorem t_31178 : sub11 [] 31178 := by unfold sub11; decide +kernel
private theorem t_70544 : sub11 [] 70544 := by unfold sub11; decide +kernel
private theorem t_54506 : sub11 [] 54506 := by unfold sub11; decide +kernel
private theorem t_93872 : sub11 [] 93872 := by unfold sub11; decide +kernel
private theorem t_67628 : sub11 [] 67628 := by unfold sub11; decide +kernel
private theorem t_106994 : sub11 [] 106994 := by unfold sub11; decide +kernel
private theorem t_19514 : sub11 [] 19514 := by unfold sub11; decide +kernel
private theorem t_58880 : sub11 [] 58880 := by unfold sub11; decide +kernel
private theorem t_32636 : sub11 [] 32636 := by unfold sub11; decide +kernel
private theorem t_72002 : sub11 [] 72002 := by unfold sub11; decide +kernel
private theorem t_1046 : sub11 [] 1046 := by unfold sub11; decide +kernel
private theorem t_79778 : sub11 [] 79778 := by unfold sub11; decide +kernel
private theorem t_66656 : sub11 [] 66656 := by unfold sub11; decide +kernel
private theorem t_106022 : sub11 [] 106022 := by unfold sub11; decide +kernel
private theorem t_22916 : sub11 [] 22916 := by unfold sub11; decide +kernel
private theorem t_101648 : sub11 [] 101648 := by unfold sub11; decide +kernel
private theorem t_36038 : sub11 [] 36038 := by unfold sub11; decide +kernel
private theorem t_114770 : sub11 [] 114770 := by unfold sub11; decide +kernel
private theorem t_54992 : sub11 [] 54992 := by unfold sub11; decide +kernel
private theorem t_94358 : sub11 [] 94358 := by unfold sub11; decide +kernel
private theorem t_68114 : sub11 [] 68114 := by unfold sub11; decide +kernel
private theorem t_107480 : sub11 [648229304] 107480 := by unfold sub11; decide +kernel
private theorem t_11252 : sub11 [] 11252 := by unfold sub11; decide +kernel
private theorem t_89984 : sub11 [] 89984 := by unfold sub11; decide +kernel
private theorem t_24374 : sub11 [] 24374 := by unfold sub11; decide +kernel
private theorem t_103106 : sub11 [] 103106 := by unfold sub11; decide +kernel
private theorem t_14978 : sub11 [] 14978 := by unfold sub11; decide +kernel
private theorem t_54344 : sub11 [] 54344 := by unfold sub11; decide +kernel
private theorem t_28100 : sub11 [] 28100 := by unfold sub11; decide +kernel
private theorem t_67466 : sub11 [] 67466 := by unfold sub11; decide +kernel
private theorem t_19352 : sub11 [] 19352 := by unfold sub11; decide +kernel
private theorem t_98084 : sub11 [] 98084 := by unfold sub11; decide +kernel
private theorem t_32474 : sub11 [] 32474 := by unfold sub11; decide +kernel
private theorem t_111206 : sub11 [] 111206 := by unfold sub11; decide +kernel
private theorem t_3314 : sub11 [] 3314 := by unfold sub11; decide +kernel
private theorem t_42680 : sub11 [] 42680 := by unfold sub11; decide +kernel
private theorem t_16436 : sub11 [] 16436 := by unfold sub11; decide +kernel
private theorem t_55802 : sub11 [] 55802 := by unfold sub11; decide +kernel
private theorem t_7688 : sub11 [] 7688 := by unfold sub11; decide +kernel
private theorem t_86420 : sub11 [] 86420 := by unfold sub11; decide +kernel
private theorem t_20810 : sub11 [] 20810 := by unfold sub11; decide +kernel
private theorem t_99542 : sub11 [] 99542 := by unfold sub11; decide +kernel
private theorem t_15464 : sub11 [] 15464 := by unfold sub11; decide +kernel
private theorem t_54830 : sub11 [] 54830 := by unfold sub11; decide +kernel
private theorem t_28586 : sub11 [] 28586 := by unfold sub11; decide +kernel
private theorem t_67952 : sub11 [] 67952 := by unfold sub11; decide +kernel
private theorem t_50456 : sub11 [] 50456 := by unfold sub11; decide +kernel
private theorem t_89822 : sub11 [] 89822 := by unfold sub11; decide +kernel
private theorem t_63578 : sub11 [] 63578 := by unfold sub11; decide +kernel
private theorem t_102944 : sub11 [] 102944 := by unfold sub11; decide +kernel
private theorem t_3800 : sub11 [] 3800 := by unfold sub11; decide +kernel
private theorem t_43166 : sub11 [] 43166 := by unfold sub11; decide +kernel
private theorem t_16922 : sub11 [] 16922 := by unfold sub11; decide +kernel
private theorem t_56288 : sub11 [] 56288 := by unfold sub11; decide +kernel
private theorem t_51914 : sub11 [764618366] 51914 := by unfold sub11; decide +kernel
private theorem t_91280 : sub11 [] 91280 := by unfold sub11; decide +kernel
private theorem t_38792 : sub11 [] 38792 := by unfold sub11; decide +kernel
private theorem t_78158 : sub11 [] 78158 := by unfold sub11; decide +kernel
private def R_74 : List ℕ := [560, 79292, 66170, 105536, 44300, 83666, 31178, 70544, 54506, 93872, 67628, 106994, 19514, 58880, 32636, 72002, 1046, 79778, 66656, 106022, 22916, 101648, 36038, 114770, 54992, 94358, 68114, 107480, 11252, 89984, 24374, 103106, 14978, 54344, 28100, 67466, 19352, 98084, 32474, 111206, 3314, 42680, 16436, 55802, 7688, 86420, 20810, 99542, 15464, 54830, 28586, 67952, 50456, 89822, 63578, 102944, 3800, 43166, 16922, 56288, 51914, 91280, 38792, 78158]
private theorem lift_74 : treeOk (fun r _ => decide (r ∈ R_74)) levels5 74 (powTwoMod M 8 74) = true := by unfold R_74; decide +kernel
private theorem all_74 : ∀ r ∈ R_74, ∃ e, sub11 e r := mem_cons_ok t_560 (mem_cons_ok t_79292 (mem_cons_ok t_66170 (mem_cons_ok t_105536 (mem_cons_ok t_44300 (mem_cons_ok t_83666 (mem_cons_ok t_31178 (mem_cons_ok t_70544 (mem_cons_ok t_54506 (mem_cons_ok t_93872 (mem_cons_ok t_67628 (mem_cons_ok t_106994 (mem_cons_ok t_19514 (mem_cons_ok t_58880 (mem_cons_ok t_32636 (mem_cons_ok t_72002 (mem_cons_ok t_1046 (mem_cons_ok t_79778 (mem_cons_ok t_66656 (mem_cons_ok t_106022 (mem_cons_ok t_22916 (mem_cons_ok t_101648 (mem_cons_ok t_36038 (mem_cons_ok t_114770 (mem_cons_ok t_54992 (mem_cons_ok t_94358 (mem_cons_ok t_68114 (mem_cons_ok t_107480 (mem_cons_ok t_11252 (mem_cons_ok t_89984 (mem_cons_ok t_24374 (mem_cons_ok t_103106 (mem_cons_ok t_14978 (mem_cons_ok t_54344 (mem_cons_ok t_28100 (mem_cons_ok t_67466 (mem_cons_ok t_19352 (mem_cons_ok t_98084 (mem_cons_ok t_32474 (mem_cons_ok t_111206 (mem_cons_ok t_3314 (mem_cons_ok t_42680 (mem_cons_ok t_16436 (mem_cons_ok t_55802 (mem_cons_ok t_7688 (mem_cons_ok t_86420 (mem_cons_ok t_20810 (mem_cons_ok t_99542 (mem_cons_ok t_15464 (mem_cons_ok t_54830 (mem_cons_ok t_28586 (mem_cons_ok t_67952 (mem_cons_ok t_50456 (mem_cons_ok t_89822 (mem_cons_ok t_63578 (mem_cons_ok t_102944 (mem_cons_ok t_3800 (mem_cons_ok t_43166 (mem_cons_ok t_16922 (mem_cons_ok t_56288 (mem_cons_ok t_51914 (mem_cons_ok t_91280 (mem_cons_ok t_38792 (mem_cons_ok t_78158 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_39606 : sub11 [] 39606 := by unfold sub11; decide +kernel
private theorem t_78972 : sub11 [] 78972 := by unfold sub11; decide +kernel
private theorem t_13362 : sub11 [] 13362 := by unfold sub11; decide +kernel
private theorem t_92094 : sub11 [] 92094 := by unfold sub11; decide +kernel
private theorem t_22110 : sub11 [] 22110 := by unfold sub11; decide +kernel
private theorem t_100842 : sub11 [] 100842 := by unfold sub11; decide +kernel
private theorem t_35232 : sub11 [] 35232 := by unfold sub11; decide +kernel
private theorem t_74598 : sub11 [] 74598 := by unfold sub11; decide +kernel
private theorem t_41064 : sub11 [] 41064 := by unfold sub11; decide +kernel
private theorem t_80430 : sub11 [] 80430 := by unfold sub11; decide +kernel
private theorem t_14820 : sub11 [] 14820 := by unfold sub11; decide +kernel
private theorem t_93552 : sub11 [] 93552 := by unfold sub11; decide +kernel
private theorem t_19194 : sub11 [] 19194 := by unfold sub11; decide +kernel
private theorem t_97926 : sub11 [] 97926 := by unfold sub11; decide +kernel
private theorem t_32316 : sub11 [] 32316 := by unfold sub11; decide +kernel
private theorem t_71682 : sub11 [461834862] 71682 := by unfold sub11; decide +kernel
private theorem t_2184 : sub11 [] 2184 := by unfold sub11; decide +kernel
private theorem t_80916 : sub11 [] 80916 := by unfold sub11; decide +kernel
private theorem t_15306 : sub11 [] 15306 := by unfold sub11; decide +kernel
private theorem t_54672 : sub11 [] 54672 := by unfold sub11; decide +kernel
private theorem t_19680 : sub11 [] 19680 := by unfold sub11; decide +kernel
private theorem t_59046 : sub11 [] 59046 := by unfold sub11; decide +kernel
private theorem t_72168 : sub11 [] 72168 := by unfold sub11; decide +kernel
private theorem t_111534 : sub11 [] 111534 := by unfold sub11; decide +kernel
private theorem t_21138 : sub11 [] 21138 := by unfold sub11; decide +kernel
private theorem t_60504 : sub11 [] 60504 := by unfold sub11; decide +kernel
private theorem t_73626 : sub11 [] 73626 := by unfold sub11; decide +kernel
private theorem t_112992 : sub11 [] 112992 := by unfold sub11; decide +kernel
private theorem t_12390 : sub11 [] 12390 := by unfold sub11; decide +kernel
private theorem t_51756 : sub11 [] 51756 := by unfold sub11; decide +kernel
private theorem t_78000 : sub11 [] 78000 := by unfold sub11; decide +kernel
private theorem t_117366 : sub11 [] 117366 := by unfold sub11; decide +kernel
private theorem t_54834 : sub11 [] 54834 := by unfold sub11; decide +kernel
private theorem t_94200 : sub11 [] 94200 := by unfold sub11; decide +kernel
private theorem t_28590 : sub11 [] 28590 := by unfold sub11; decide +kernel
private theorem t_107322 : sub11 [] 107322 := by unfold sub11; decide +kernel
private theorem t_46086 : sub11 [] 46086 := by unfold sub11; decide +kernel
private theorem t_85452 : sub11 [] 85452 := by unfold sub11; decide +kernel
private theorem t_32964 : sub11 [] 32964 := by unfold sub11; decide +kernel
private theorem t_111696 : sub11 [] 111696 := by unfold sub11; decide +kernel
private theorem t_47544 : sub11 [] 47544 := by unfold sub11; decide +kernel
private theorem t_86910 : sub11 [] 86910 := by unfold sub11; decide +kernel
private theorem t_34422 : sub11 [] 34422 := by unfold sub11; decide +kernel
private theorem t_113154 : sub11 [] 113154 := by unfold sub11; decide +kernel
private theorem t_51918 : sub11 [] 51918 := by unfold sub11; decide +kernel
private theorem t_91284 : sub11 [] 91284 := by unfold sub11; decide +kernel
private theorem t_25674 : sub11 [] 25674 := by unfold sub11; decide +kernel
private theorem t_104406 : sub11 [574769274] 104406 := by unfold sub11; decide +kernel
private theorem t_14496 : sub11 [] 14496 := by unfold sub11; decide +kernel
private theorem t_93228 : sub11 [] 93228 := by unfold sub11; decide +kernel
private theorem t_27618 : sub11 [] 27618 := by unfold sub11; decide +kernel
private theorem t_66984 : sub11 [] 66984 := by unfold sub11; decide +kernel
private theorem t_5748 : sub11 [516448302] 5748 := by unfold sub11; decide +kernel
private theorem t_84480 : sub11 [] 84480 := by unfold sub11; decide +kernel
private theorem t_31992 : sub11 [] 31992 := by unfold sub11; decide +kernel
private theorem t_71358 : sub11 [] 71358 := by unfold sub11; decide +kernel
private theorem t_8664 : sub11 [] 8664 := by unfold sub11; decide +kernel
private theorem t_87396 : sub11 [] 87396 := by unfold sub11; decide +kernel
private theorem t_34908 : sub11 [] 34908 := by unfold sub11; decide +kernel
private theorem t_74274 : sub11 [] 74274 := by unfold sub11; decide +kernel
private theorem t_13038 : sub11 [] 13038 := by unfold sub11; decide +kernel
private theorem t_91770 : sub11 [] 91770 := by unfold sub11; decide +kernel
private theorem t_26160 : sub11 [] 26160 := by unfold sub11; decide +kernel
private theorem t_65526 : sub11 [] 65526 := by unfold sub11; decide +kernel
private def R_78 : List ℕ := [39606, 78972, 13362, 92094, 22110, 100842, 35232, 74598, 41064, 80430, 14820, 93552, 19194, 97926, 32316, 71682, 2184, 80916, 15306, 54672, 19680, 59046, 72168, 111534, 21138, 60504, 73626, 112992, 12390, 51756, 78000, 117366, 54834, 94200, 28590, 107322, 46086, 85452, 32964, 111696, 47544, 86910, 34422, 113154, 51918, 91284, 25674, 104406, 14496, 93228, 27618, 66984, 5748, 84480, 31992, 71358, 8664, 87396, 34908, 74274, 13038, 91770, 26160, 65526]
private theorem lift_78 : treeOk (fun r _ => decide (r ∈ R_78)) levels5 78 (powTwoMod M 8 78) = true := by unfold R_78; decide +kernel
private theorem all_78 : ∀ r ∈ R_78, ∃ e, sub11 e r := mem_cons_ok t_39606 (mem_cons_ok t_78972 (mem_cons_ok t_13362 (mem_cons_ok t_92094 (mem_cons_ok t_22110 (mem_cons_ok t_100842 (mem_cons_ok t_35232 (mem_cons_ok t_74598 (mem_cons_ok t_41064 (mem_cons_ok t_80430 (mem_cons_ok t_14820 (mem_cons_ok t_93552 (mem_cons_ok t_19194 (mem_cons_ok t_97926 (mem_cons_ok t_32316 (mem_cons_ok t_71682 (mem_cons_ok t_2184 (mem_cons_ok t_80916 (mem_cons_ok t_15306 (mem_cons_ok t_54672 (mem_cons_ok t_19680 (mem_cons_ok t_59046 (mem_cons_ok t_72168 (mem_cons_ok t_111534 (mem_cons_ok t_21138 (mem_cons_ok t_60504 (mem_cons_ok t_73626 (mem_cons_ok t_112992 (mem_cons_ok t_12390 (mem_cons_ok t_51756 (mem_cons_ok t_78000 (mem_cons_ok t_117366 (mem_cons_ok t_54834 (mem_cons_ok t_94200 (mem_cons_ok t_28590 (mem_cons_ok t_107322 (mem_cons_ok t_46086 (mem_cons_ok t_85452 (mem_cons_ok t_32964 (mem_cons_ok t_111696 (mem_cons_ok t_47544 (mem_cons_ok t_86910 (mem_cons_ok t_34422 (mem_cons_ok t_113154 (mem_cons_ok t_51918 (mem_cons_ok t_91284 (mem_cons_ok t_25674 (mem_cons_ok t_104406 (mem_cons_ok t_14496 (mem_cons_ok t_93228 (mem_cons_ok t_27618 (mem_cons_ok t_66984 (mem_cons_ok t_5748 (mem_cons_ok t_84480 (mem_cons_ok t_31992 (mem_cons_ok t_71358 (mem_cons_ok t_8664 (mem_cons_ok t_87396 (mem_cons_ok t_34908 (mem_cons_ok t_74274 (mem_cons_ok t_13038 (mem_cons_ok t_91770 (mem_cons_ok t_26160 (mem_cons_ok t_65526 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_13202 : sub11 [] 13202 := by unfold sub11; decide +kernel
private theorem t_52568 : sub11 [] 52568 := by unfold sub11; decide +kernel
private theorem t_26324 : sub11 [] 26324 := by unfold sub11; decide +kernel
private theorem t_65690 : sub11 [] 65690 := by unfold sub11; decide +kernel
private theorem t_8828 : sub11 [] 8828 := by unfold sub11; decide +kernel
private theorem t_87560 : sub11 [] 87560 := by unfold sub11; decide +kernel
private theorem t_21950 : sub11 [] 21950 := by unfold sub11; decide +kernel
private theorem t_100682 : sub11 [] 100682 := by unfold sub11; decide +kernel
private theorem t_7370 : sub11 [] 7370 := by unfold sub11; decide +kernel
private theorem t_86102 : sub11 [] 86102 := by unfold sub11; decide +kernel
private theorem t_72980 : sub11 [] 72980 := by unfold sub11; decide +kernel
private theorem t_112346 : sub11 [] 112346 := by unfold sub11; decide +kernel
private theorem t_11744 : sub11 [] 11744 := by unfold sub11; decide +kernel
private theorem t_51110 : sub11 [] 51110 := by unfold sub11; decide +kernel
private theorem t_37988 : sub11 [] 37988 := by unfold sub11; decide +kernel
private theorem t_116720 : sub11 [] 116720 := by unfold sub11; decide +kernel
private theorem t_53054 : sub11 [] 53054 := by unfold sub11; decide +kernel
private theorem t_92420 : sub11 [] 92420 := by unfold sub11; decide +kernel
private theorem t_66176 : sub11 [] 66176 := by unfold sub11; decide +kernel
private theorem t_105542 : sub11 [] 105542 := by unfold sub11; decide +kernel
private theorem t_18062 : sub11 [] 18062 := by unfold sub11; decide +kernel
private theorem t_96794 : sub11 [] 96794 := by unfold sub11; decide +kernel
private theorem t_31184 : sub11 [] 31184 := by unfold sub11; decide +kernel
private theorem t_109916 : sub11 [408492800] 109916 := by unfold sub11; decide +kernel
private theorem t_3482 : sub11 [] 3482 := by unfold sub11; decide +kernel
private theorem t_82214 : sub11 [] 82214 := by unfold sub11; decide +kernel
private theorem t_16604 : sub11 [] 16604 := by unfold sub11; decide +kernel
private theorem t_95336 : sub11 [] 95336 := by unfold sub11; decide +kernel
private theorem t_51596 : sub11 [] 51596 := by unfold sub11; decide +kernel
private theorem t_90962 : sub11 [] 90962 := by unfold sub11; decide +kernel
private theorem t_38474 : sub11 [] 38474 := by unfold sub11; decide +kernel
private theorem t_77840 : sub11 [] 77840 := by unfold sub11; decide +kernel
private theorem t_39608 : sub11 [] 39608 := by unfold sub11; decide +kernel
private theorem t_78974 : sub11 [] 78974 := by unfold sub11; decide +kernel
private theorem t_26486 : sub11 [644605370] 26486 := by unfold sub11; decide +kernel
private theorem t_65852 : sub11 [] 65852 := by unfold sub11; decide +kernel
private theorem t_22112 : sub11 [] 22112 := by unfold sub11; decide +kernel
private theorem t_100844 : sub11 [] 100844 := by unfold sub11; decide +kernel
private theorem t_35234 : sub11 [] 35234 := by unfold sub11; decide +kernel
private theorem t_113966 : sub11 [] 113966 := by unfold sub11; decide +kernel
private theorem t_41066 : sub11 [] 41066 := by unfold sub11; decide +kernel
private theorem t_80432 : sub11 [] 80432 := by unfold sub11; decide +kernel
private theorem t_54188 : sub11 [] 54188 := by unfold sub11; decide +kernel
private theorem t_93554 : sub11 [] 93554 := by unfold sub11; decide +kernel
private theorem t_10448 : sub11 [629708984] 10448 := by unfold sub11; decide +kernel
private theorem t_49814 : sub11 [] 49814 := by unfold sub11; decide +kernel
private theorem t_36692 : sub11 [] 36692 := by unfold sub11; decide +kernel
private theorem t_115424 : sub11 [] 115424 := by unfold sub11; decide +kernel
private theorem t_728 : sub11 [] 728 := by unfold sub11; decide +kernel
private theorem t_79460 : sub11 [] 79460 := by unfold sub11; decide +kernel
private theorem t_66338 : sub11 [] 66338 := by unfold sub11; decide +kernel
private theorem t_105704 : sub11 [] 105704 := by unfold sub11; decide +kernel
private theorem t_5102 : sub11 [] 5102 := by unfold sub11; decide +kernel
private theorem t_44468 : sub11 [] 44468 := by unfold sub11; decide +kernel
private theorem t_31346 : sub11 [] 31346 := by unfold sub11; decide +kernel
private theorem t_110078 : sub11 [] 110078 := by unfold sub11; decide +kernel
private theorem t_2186 : sub11 [] 2186 := by unfold sub11; decide +kernel
private theorem t_80918 : sub11 [] 80918 := by unfold sub11; decide +kernel
private theorem t_15308 : sub11 [] 15308 := by unfold sub11; decide +kernel
private theorem t_94040 : sub11 [] 94040 := by unfold sub11; decide +kernel
private theorem t_6560 : sub11 [] 6560 := by unfold sub11; decide +kernel
private theorem t_45926 : sub11 [] 45926 := by unfold sub11; decide +kernel
private theorem t_19682 : sub11 [] 19682 := by unfold sub11; decide +kernel
private theorem t_59048 : sub11 [] 59048 := by unfold sub11; decide +kernel
private def R_80 : List ℕ := [13202, 52568, 26324, 65690, 8828, 87560, 21950, 100682, 7370, 86102, 72980, 112346, 11744, 51110, 37988, 116720, 53054, 92420, 66176, 105542, 18062, 96794, 31184, 109916, 3482, 82214, 16604, 95336, 51596, 90962, 38474, 77840, 39608, 78974, 26486, 65852, 22112, 100844, 35234, 113966, 41066, 80432, 54188, 93554, 10448, 49814, 36692, 115424, 728, 79460, 66338, 105704, 5102, 44468, 31346, 110078, 2186, 80918, 15308, 94040, 6560, 45926, 19682, 59048]
private theorem lift_80 : treeOk (fun r _ => decide (r ∈ R_80)) levels5 80 (powTwoMod M 8 80) = true := by unfold R_80; decide +kernel
private theorem all_80 : ∀ r ∈ R_80, ∃ e, sub11 e r := mem_cons_ok t_13202 (mem_cons_ok t_52568 (mem_cons_ok t_26324 (mem_cons_ok t_65690 (mem_cons_ok t_8828 (mem_cons_ok t_87560 (mem_cons_ok t_21950 (mem_cons_ok t_100682 (mem_cons_ok t_7370 (mem_cons_ok t_86102 (mem_cons_ok t_72980 (mem_cons_ok t_112346 (mem_cons_ok t_11744 (mem_cons_ok t_51110 (mem_cons_ok t_37988 (mem_cons_ok t_116720 (mem_cons_ok t_53054 (mem_cons_ok t_92420 (mem_cons_ok t_66176 (mem_cons_ok t_105542 (mem_cons_ok t_18062 (mem_cons_ok t_96794 (mem_cons_ok t_31184 (mem_cons_ok t_109916 (mem_cons_ok t_3482 (mem_cons_ok t_82214 (mem_cons_ok t_16604 (mem_cons_ok t_95336 (mem_cons_ok t_51596 (mem_cons_ok t_90962 (mem_cons_ok t_38474 (mem_cons_ok t_77840 (mem_cons_ok t_39608 (mem_cons_ok t_78974 (mem_cons_ok t_26486 (mem_cons_ok t_65852 (mem_cons_ok t_22112 (mem_cons_ok t_100844 (mem_cons_ok t_35234 (mem_cons_ok t_113966 (mem_cons_ok t_41066 (mem_cons_ok t_80432 (mem_cons_ok t_54188 (mem_cons_ok t_93554 (mem_cons_ok t_10448 (mem_cons_ok t_49814 (mem_cons_ok t_36692 (mem_cons_ok t_115424 (mem_cons_ok t_728 (mem_cons_ok t_79460 (mem_cons_ok t_66338 (mem_cons_ok t_105704 (mem_cons_ok t_5102 (mem_cons_ok t_44468 (mem_cons_ok t_31346 (mem_cons_ok t_110078 (mem_cons_ok t_2186 (mem_cons_ok t_80918 (mem_cons_ok t_15308 (mem_cons_ok t_94040 (mem_cons_ok t_6560 (mem_cons_ok t_45926 (mem_cons_ok t_19682 (mem_cons_ok t_59048 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_41568 : sub11 [] 41568 := by unfold sub11; decide +kernel
private theorem t_80934 : sub11 [] 80934 := by unfold sub11; decide +kernel
private theorem t_28446 : sub11 [501708750] 28446 := by unfold sub11; decide +kernel
private theorem t_107178 : sub11 [] 107178 := by unfold sub11; decide +kernel
private theorem t_45942 : sub11 [] 45942 := by unfold sub11; decide +kernel
private theorem t_85308 : sub11 [] 85308 := by unfold sub11; decide +kernel
private theorem t_19698 : sub11 [] 19698 := by unfold sub11; decide +kernel
private theorem t_98430 : sub11 [] 98430 := by unfold sub11; decide +kernel
private theorem t_8034 : sub11 [] 8034 := by unfold sub11; decide +kernel
private theorem t_47400 : sub11 [] 47400 := by unfold sub11; decide +kernel
private theorem t_60522 : sub11 [] 60522 := by unfold sub11; decide +kernel
private theorem t_99888 : sub11 [] 99888 := by unfold sub11; decide +kernel
private theorem t_64896 : sub11 [] 64896 := by unfold sub11; decide +kernel
private theorem t_104262 : sub11 [] 104262 := by unfold sub11; decide +kernel
private theorem t_38652 : sub11 [] 38652 := by unfold sub11; decide +kernel
private theorem t_117384 : sub11 [] 117384 := by unfold sub11; decide +kernel
private theorem t_14352 : sub11 [] 14352 := by unfold sub11; decide +kernel
private theorem t_93084 : sub11 [] 93084 := by unfold sub11; decide +kernel
private theorem t_27474 : sub11 [] 27474 := by unfold sub11; decide +kernel
private theorem t_66840 : sub11 [475056996] 66840 := by unfold sub11; decide +kernel
private theorem t_5604 : sub11 [] 5604 := by unfold sub11; decide +kernel
private theorem t_84336 : sub11 [734299602] 84336 := by unfold sub11; decide +kernel
private theorem t_31848 : sub11 [] 31848 := by unfold sub11; decide +kernel
private theorem t_71214 : sub11 [] 71214 := by unfold sub11; decide +kernel
private theorem t_8520 : sub11 [] 8520 := by unfold sub11; decide +kernel
private theorem t_47886 : sub11 [] 47886 := by unfold sub11; decide +kernel
private theorem t_74130 : sub11 [] 74130 := by unfold sub11; decide +kernel
private theorem t_113496 : sub11 [] 113496 := by unfold sub11; decide +kernel
private theorem t_12894 : sub11 [] 12894 := by unfold sub11; decide +kernel
private theorem t_52260 : sub11 [] 52260 := by unfold sub11; decide +kernel
private theorem t_65382 : sub11 [] 65382 := by unfold sub11; decide +kernel
private theorem t_104748 : sub11 [] 104748 := by unfold sub11; decide +kernel
private theorem t_1878 : sub11 [] 1878 := by unfold sub11; decide +kernel
private theorem t_41244 : sub11 [] 41244 := by unfold sub11; decide +kernel
private theorem t_54366 : sub11 [] 54366 := by unfold sub11; decide +kernel
private theorem t_93732 : sub11 [] 93732 := by unfold sub11; decide +kernel
private theorem t_63114 : sub11 [] 63114 := by unfold sub11; decide +kernel
private theorem t_102480 : sub11 [] 102480 := by unfold sub11; decide +kernel
private theorem t_36870 : sub11 [] 36870 := by unfold sub11; decide +kernel
private theorem t_115602 : sub11 [] 115602 := by unfold sub11; decide +kernel
private theorem t_3336 : sub11 [] 3336 := by unfold sub11; decide +kernel
private theorem t_82068 : sub11 [] 82068 := by unfold sub11; decide +kernel
private theorem t_16458 : sub11 [] 16458 := by unfold sub11; decide +kernel
private theorem t_55824 : sub11 [] 55824 := by unfold sub11; decide +kernel
private theorem t_20832 : sub11 [] 20832 := by unfold sub11; decide +kernel
private theorem t_60198 : sub11 [] 60198 := by unfold sub11; decide +kernel
private theorem t_73320 : sub11 [] 73320 := by unfold sub11; decide +kernel
private theorem t_112686 : sub11 [] 112686 := by unfold sub11; decide +kernel
private theorem t_53880 : sub11 [] 53880 := by unfold sub11; decide +kernel
private theorem t_93246 : sub11 [] 93246 := by unfold sub11; decide +kernel
private theorem t_27636 : sub11 [] 27636 := by unfold sub11; decide +kernel
private theorem t_106368 : sub11 [] 106368 := by unfold sub11; decide +kernel
private theorem t_49506 : sub11 [] 49506 := by unfold sub11; decide +kernel
private theorem t_88872 : sub11 [] 88872 := by unfold sub11; decide +kernel
private theorem t_36384 : sub11 [] 36384 := by unfold sub11; decide +kernel
private theorem t_115116 : sub11 [] 115116 := by unfold sub11; decide +kernel
private theorem t_17430 : sub11 [] 17430 := by unfold sub11; decide +kernel
private theorem t_96162 : sub11 [] 96162 := by unfold sub11; decide +kernel
private theorem t_30552 : sub11 [] 30552 := by unfold sub11; decide +kernel
private theorem t_69918 : sub11 [] 69918 := by unfold sub11; decide +kernel
private theorem t_8682 : sub11 [] 8682 := by unfold sub11; decide +kernel
private theorem t_87414 : sub11 [] 87414 := by unfold sub11; decide +kernel
private theorem t_34926 : sub11 [] 34926 := by unfold sub11; decide +kernel
private theorem t_74292 : sub11 [] 74292 := by unfold sub11; decide +kernel
private def R_96 : List ℕ := [41568, 80934, 28446, 107178, 45942, 85308, 19698, 98430, 8034, 47400, 60522, 99888, 64896, 104262, 38652, 117384, 14352, 93084, 27474, 66840, 5604, 84336, 31848, 71214, 8520, 47886, 74130, 113496, 12894, 52260, 65382, 104748, 1878, 41244, 54366, 93732, 63114, 102480, 36870, 115602, 3336, 82068, 16458, 55824, 20832, 60198, 73320, 112686, 53880, 93246, 27636, 106368, 49506, 88872, 36384, 115116, 17430, 96162, 30552, 69918, 8682, 87414, 34926, 74292]
private theorem lift_96 : treeOk (fun r _ => decide (r ∈ R_96)) levels5 96 (powTwoMod M 8 96) = true := by unfold R_96; decide +kernel
private theorem all_96 : ∀ r ∈ R_96, ∃ e, sub11 e r := mem_cons_ok t_41568 (mem_cons_ok t_80934 (mem_cons_ok t_28446 (mem_cons_ok t_107178 (mem_cons_ok t_45942 (mem_cons_ok t_85308 (mem_cons_ok t_19698 (mem_cons_ok t_98430 (mem_cons_ok t_8034 (mem_cons_ok t_47400 (mem_cons_ok t_60522 (mem_cons_ok t_99888 (mem_cons_ok t_64896 (mem_cons_ok t_104262 (mem_cons_ok t_38652 (mem_cons_ok t_117384 (mem_cons_ok t_14352 (mem_cons_ok t_93084 (mem_cons_ok t_27474 (mem_cons_ok t_66840 (mem_cons_ok t_5604 (mem_cons_ok t_84336 (mem_cons_ok t_31848 (mem_cons_ok t_71214 (mem_cons_ok t_8520 (mem_cons_ok t_47886 (mem_cons_ok t_74130 (mem_cons_ok t_113496 (mem_cons_ok t_12894 (mem_cons_ok t_52260 (mem_cons_ok t_65382 (mem_cons_ok t_104748 (mem_cons_ok t_1878 (mem_cons_ok t_41244 (mem_cons_ok t_54366 (mem_cons_ok t_93732 (mem_cons_ok t_63114 (mem_cons_ok t_102480 (mem_cons_ok t_36870 (mem_cons_ok t_115602 (mem_cons_ok t_3336 (mem_cons_ok t_82068 (mem_cons_ok t_16458 (mem_cons_ok t_55824 (mem_cons_ok t_20832 (mem_cons_ok t_60198 (mem_cons_ok t_73320 (mem_cons_ok t_112686 (mem_cons_ok t_53880 (mem_cons_ok t_93246 (mem_cons_ok t_27636 (mem_cons_ok t_106368 (mem_cons_ok t_49506 (mem_cons_ok t_88872 (mem_cons_ok t_36384 (mem_cons_ok t_115116 (mem_cons_ok t_17430 (mem_cons_ok t_96162 (mem_cons_ok t_30552 (mem_cons_ok t_69918 (mem_cons_ok t_8682 (mem_cons_ok t_87414 (mem_cons_ok t_34926 (mem_cons_ok t_74292 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_39492 : sub11 [] 39492 := by unfold sub11; decide +kernel
private theorem t_78858 : sub11 [] 78858 := by unfold sub11; decide +kernel
private theorem t_13248 : sub11 [] 13248 := by unfold sub11; decide +kernel
private theorem t_91980 : sub11 [] 91980 := by unfold sub11; decide +kernel
private theorem t_61362 : sub11 [] 61362 := by unfold sub11; decide +kernel
private theorem t_100728 : sub11 [] 100728 := by unfold sub11; decide +kernel
private theorem t_35118 : sub11 [] 35118 := by unfold sub11; decide +kernel
private theorem t_113850 : sub11 [] 113850 := by unfold sub11; decide +kernel
private theorem t_14706 : sub11 [] 14706 := by unfold sub11; decide +kernel
private theorem t_54072 : sub11 [] 54072 := by unfold sub11; decide +kernel
private theorem t_67194 : sub11 [] 67194 := by unfold sub11; decide +kernel
private theorem t_106560 : sub11 [] 106560 := by unfold sub11; decide +kernel
private theorem t_45324 : sub11 [] 45324 := by unfold sub11; decide +kernel
private theorem t_84690 : sub11 [] 84690 := by unfold sub11; decide +kernel
private theorem t_32202 : sub11 [] 32202 := by unfold sub11; decide +kernel
private theorem t_110934 : sub11 [] 110934 := by unfold sub11; decide +kernel
private theorem t_45810 : sub11 [] 45810 := by unfold sub11; decide +kernel
private theorem t_85176 : sub11 [603329760] 85176 := by unfold sub11; decide +kernel
private theorem t_19566 : sub11 [] 19566 := by unfold sub11; decide +kernel
private theorem t_98298 : sub11 [] 98298 := by unfold sub11; decide +kernel
private theorem t_23940 : sub11 [] 23940 := by unfold sub11; decide +kernel
private theorem t_63306 : sub11 [] 63306 := by unfold sub11; decide +kernel
private theorem t_76428 : sub11 [] 76428 := by unfold sub11; decide +kernel
private theorem t_115794 : sub11 [] 115794 := by unfold sub11; decide +kernel
private theorem t_16650 : sub11 [] 16650 := by unfold sub11; decide +kernel
private theorem t_95382 : sub11 [] 95382 := by unfold sub11; decide +kernel
private theorem t_29772 : sub11 [] 29772 := by unfold sub11; decide +kernel
private theorem t_69138 : sub11 [337593222] 69138 := by unfold sub11; decide +kernel
private theorem t_51642 : sub11 [] 51642 := by unfold sub11; decide +kernel
private theorem t_91008 : sub11 [] 91008 := by unfold sub11; decide +kernel
private theorem t_38520 : sub11 [] 38520 := by unfold sub11; decide +kernel
private theorem t_117252 : sub11 [] 117252 := by unfold sub11; decide +kernel
private theorem t_774 : sub11 [] 774 := by unfold sub11; decide +kernel
private theorem t_79506 : sub11 [] 79506 := by unfold sub11; decide +kernel
private theorem t_27018 : sub11 [] 27018 := by unfold sub11; decide +kernel
private theorem t_66384 : sub11 [] 66384 := by unfold sub11; decide +kernel
private theorem t_48888 : sub11 [] 48888 := by unfold sub11; decide +kernel
private theorem t_88254 : sub11 [] 88254 := by unfold sub11; decide +kernel
private theorem t_22644 : sub11 [] 22644 := by unfold sub11; decide +kernel
private theorem t_101376 : sub11 [] 101376 := by unfold sub11; decide +kernel
private theorem t_16812 : sub11 [] 16812 := by unfold sub11; decide +kernel
private theorem t_95544 : sub11 [] 95544 := by unfold sub11; decide +kernel
private theorem t_29934 : sub11 [] 29934 := by unfold sub11; decide +kernel
private theorem t_69300 : sub11 [] 69300 := by unfold sub11; decide +kernel
private theorem t_8064 : sub11 [607386078] 8064 := by unfold sub11; decide +kernel
private theorem t_47430 : sub11 [] 47430 := by unfold sub11; decide +kernel
private theorem t_73674 : sub11 [] 73674 := by unfold sub11; decide +kernel
private theorem t_113040 : sub11 [] 113040 := by unfold sub11; decide +kernel
private theorem t_1260 : sub11 [] 1260 := by unfold sub11; decide +kernel
private theorem t_79992 : sub11 [] 79992 := by unfold sub11; decide +kernel
private theorem t_14382 : sub11 [] 14382 := by unfold sub11; decide +kernel
private theorem t_53748 : sub11 [] 53748 := by unfold sub11; decide +kernel
private theorem t_58122 : sub11 [] 58122 := by unfold sub11; decide +kernel
private theorem t_97488 : sub11 [] 97488 := by unfold sub11; decide +kernel
private theorem t_31878 : sub11 [] 31878 := by unfold sub11; decide +kernel
private theorem t_110610 : sub11 [280947654] 110610 := by unfold sub11; decide +kernel
private theorem t_7092 : sub11 [] 7092 := by unfold sub11; decide +kernel
private theorem t_85824 : sub11 [] 85824 := by unfold sub11; decide +kernel
private theorem t_33336 : sub11 [] 33336 := by unfold sub11; decide +kernel
private theorem t_72702 : sub11 [] 72702 := by unfold sub11; decide +kernel
private theorem t_11466 : sub11 [] 11466 := by unfold sub11; decide +kernel
private theorem t_50832 : sub11 [] 50832 := by unfold sub11; decide +kernel
private theorem t_63954 : sub11 [] 63954 := by unfold sub11; decide +kernel
private theorem t_103320 : sub11 [315188784] 103320 := by unfold sub11; decide +kernel
private def R_126 : List ℕ := [39492, 78858, 13248, 91980, 61362, 100728, 35118, 113850, 14706, 54072, 67194, 106560, 45324, 84690, 32202, 110934, 45810, 85176, 19566, 98298, 23940, 63306, 76428, 115794, 16650, 95382, 29772, 69138, 51642, 91008, 38520, 117252, 774, 79506, 27018, 66384, 48888, 88254, 22644, 101376, 16812, 95544, 29934, 69300, 8064, 47430, 73674, 113040, 1260, 79992, 14382, 53748, 58122, 97488, 31878, 110610, 7092, 85824, 33336, 72702, 11466, 50832, 63954, 103320]
private theorem lift_126 : treeOk (fun r _ => decide (r ∈ R_126)) levels5 126 (powTwoMod M 8 126) = true := by unfold R_126; decide +kernel
private theorem all_126 : ∀ r ∈ R_126, ∃ e, sub11 e r := mem_cons_ok t_39492 (mem_cons_ok t_78858 (mem_cons_ok t_13248 (mem_cons_ok t_91980 (mem_cons_ok t_61362 (mem_cons_ok t_100728 (mem_cons_ok t_35118 (mem_cons_ok t_113850 (mem_cons_ok t_14706 (mem_cons_ok t_54072 (mem_cons_ok t_67194 (mem_cons_ok t_106560 (mem_cons_ok t_45324 (mem_cons_ok t_84690 (mem_cons_ok t_32202 (mem_cons_ok t_110934 (mem_cons_ok t_45810 (mem_cons_ok t_85176 (mem_cons_ok t_19566 (mem_cons_ok t_98298 (mem_cons_ok t_23940 (mem_cons_ok t_63306 (mem_cons_ok t_76428 (mem_cons_ok t_115794 (mem_cons_ok t_16650 (mem_cons_ok t_95382 (mem_cons_ok t_29772 (mem_cons_ok t_69138 (mem_cons_ok t_51642 (mem_cons_ok t_91008 (mem_cons_ok t_38520 (mem_cons_ok t_117252 (mem_cons_ok t_774 (mem_cons_ok t_79506 (mem_cons_ok t_27018 (mem_cons_ok t_66384 (mem_cons_ok t_48888 (mem_cons_ok t_88254 (mem_cons_ok t_22644 (mem_cons_ok t_101376 (mem_cons_ok t_16812 (mem_cons_ok t_95544 (mem_cons_ok t_29934 (mem_cons_ok t_69300 (mem_cons_ok t_8064 (mem_cons_ok t_47430 (mem_cons_ok t_73674 (mem_cons_ok t_113040 (mem_cons_ok t_1260 (mem_cons_ok t_79992 (mem_cons_ok t_14382 (mem_cons_ok t_53748 (mem_cons_ok t_58122 (mem_cons_ok t_97488 (mem_cons_ok t_31878 (mem_cons_ok t_110610 (mem_cons_ok t_7092 (mem_cons_ok t_85824 (mem_cons_ok t_33336 (mem_cons_ok t_72702 (mem_cons_ok t_11466 (mem_cons_ok t_50832 (mem_cons_ok t_63954 (mem_cons_ok t_103320 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_18132 : sub11 [] 18132 := by unfold sub11; decide +kernel
private theorem t_96864 : sub11 [] 96864 := by unfold sub11; decide +kernel
private theorem t_31254 : sub11 [] 31254 := by unfold sub11; decide +kernel
private theorem t_70620 : sub11 [684094236] 70620 := by unfold sub11; decide +kernel
private theorem t_9384 : sub11 [] 9384 := by unfold sub11; decide +kernel
private theorem t_88116 : sub11 [] 88116 := by unfold sub11; decide +kernel
private theorem t_35628 : sub11 [] 35628 := by unfold sub11; decide +kernel
private theorem t_74994 : sub11 [] 74994 := by unfold sub11; decide +kernel
private theorem t_54582 : sub11 [] 54582 := by unfold sub11; decide +kernel
private theorem t_93948 : sub11 [] 93948 := by unfold sub11; decide +kernel
private theorem t_28338 : sub11 [] 28338 := by unfold sub11; decide +kernel
private theorem t_107070 : sub11 [] 107070 := by unfold sub11; decide +kernel
private theorem t_50208 : sub11 [] 50208 := by unfold sub11; decide +kernel
private theorem t_89574 : sub11 [] 89574 := by unfold sub11; decide +kernel
private theorem t_37086 : sub11 [] 37086 := by unfold sub11; decide +kernel
private theorem t_115818 : sub11 [] 115818 := by unfold sub11; decide +kernel
private theorem t_2580 : sub11 [] 2580 := by unfold sub11; decide +kernel
private theorem t_81312 : sub11 [] 81312 := by unfold sub11; decide +kernel
private theorem t_15702 : sub11 [] 15702 := by unfold sub11; decide +kernel
private theorem t_55068 : sub11 [] 55068 := by unfold sub11; decide +kernel
private theorem t_24450 : sub11 [343571532] 24450 := by unfold sub11; decide +kernel
private theorem t_63816 : sub11 [] 63816 := by unfold sub11; decide +kernel
private theorem t_76938 : sub11 [] 76938 := by unfold sub11; decide +kernel
private theorem t_116304 : sub11 [] 116304 := by unfold sub11; decide +kernel
private theorem t_43404 : sub11 [] 43404 := by unfold sub11; decide +kernel
private theorem t_82770 : sub11 [] 82770 := by unfold sub11; decide +kernel
private theorem t_17160 : sub11 [] 17160 := by unfold sub11; decide +kernel
private theorem t_95892 : sub11 [] 95892 := by unfold sub11; decide +kernel
private theorem t_21534 : sub11 [] 21534 := by unfold sub11; decide +kernel
private theorem t_100266 : sub11 [] 100266 := by unfold sub11; decide +kernel
private theorem t_34656 : sub11 [] 34656 := by unfold sub11; decide +kernel
private theorem t_74022 : sub11 [] 74022 := by unfold sub11; decide +kernel
private theorem t_474 : sub11 [] 474 := by unfold sub11; decide +kernel
private theorem t_79206 : sub11 [] 79206 := by unfold sub11; decide +kernel
private theorem t_26718 : sub11 [] 26718 := by unfold sub11; decide +kernel
private theorem t_66084 : sub11 [] 66084 := by unfold sub11; decide +kernel
private theorem t_9222 : sub11 [] 9222 := by unfold sub11; decide +kernel
private theorem t_87954 : sub11 [] 87954 := by unfold sub11; decide +kernel
private theorem t_22344 : sub11 [] 22344 := by unfold sub11; decide +kernel
private theorem t_61710 : sub11 [] 61710 := by unfold sub11; decide +kernel
private theorem t_41298 : sub11 [] 41298 := by unfold sub11; decide +kernel
private theorem t_80664 : sub11 [] 80664 := by unfold sub11; decide +kernel
private theorem t_28176 : sub11 [] 28176 := by unfold sub11; decide +kernel
private theorem t_106908 : sub11 [] 106908 := by unfold sub11; decide +kernel
private theorem t_45672 : sub11 [] 45672 := by unfold sub11; decide +kernel
private theorem t_85038 : sub11 [] 85038 := by unfold sub11; decide +kernel
private theorem t_19428 : sub11 [] 19428 := by unfold sub11; decide +kernel
private theorem t_98160 : sub11 [] 98160 := by unfold sub11; decide +kernel
private theorem t_42270 : sub11 [] 42270 := by unfold sub11; decide +kernel
private theorem t_81636 : sub11 [] 81636 := by unfold sub11; decide +kernel
private theorem t_16026 : sub11 [] 16026 := by unfold sub11; decide +kernel
private theorem t_94758 : sub11 [349782936] 94758 := by unfold sub11; decide +kernel
private theorem t_20400 : sub11 [] 20400 := by unfold sub11; decide +kernel
private theorem t_99132 : sub11 [] 99132 := by unfold sub11; decide +kernel
private theorem t_33522 : sub11 [] 33522 := by unfold sub11; decide +kernel
private theorem t_72888 : sub11 [] 72888 := by unfold sub11; decide +kernel
private theorem t_61224 : sub11 [] 61224 := by unfold sub11; decide +kernel
private theorem t_100590 : sub11 [] 100590 := by unfold sub11; decide +kernel
private theorem t_34980 : sub11 [] 34980 := by unfold sub11; decide +kernel
private theorem t_113712 : sub11 [] 113712 := by unfold sub11; decide +kernel
private theorem t_52476 : sub11 [] 52476 := by unfold sub11; decide +kernel
private theorem t_91842 : sub11 [] 91842 := by unfold sub11; decide +kernel
private theorem t_39354 : sub11 [] 39354 := by unfold sub11; decide +kernel
private theorem t_118086 : sub11 [] 118086 := by unfold sub11; decide +kernel
private def R_150 : List ℕ := [18132, 96864, 31254, 70620, 9384, 88116, 35628, 74994, 54582, 93948, 28338, 107070, 50208, 89574, 37086, 115818, 2580, 81312, 15702, 55068, 24450, 63816, 76938, 116304, 43404, 82770, 17160, 95892, 21534, 100266, 34656, 74022, 474, 79206, 26718, 66084, 9222, 87954, 22344, 61710, 41298, 80664, 28176, 106908, 45672, 85038, 19428, 98160, 42270, 81636, 16026, 94758, 20400, 99132, 33522, 72888, 61224, 100590, 34980, 113712, 52476, 91842, 39354, 118086]
private theorem lift_150 : treeOk (fun r _ => decide (r ∈ R_150)) levels5 150 (powTwoMod M 8 150) = true := by unfold R_150; decide +kernel
private theorem all_150 : ∀ r ∈ R_150, ∃ e, sub11 e r := mem_cons_ok t_18132 (mem_cons_ok t_96864 (mem_cons_ok t_31254 (mem_cons_ok t_70620 (mem_cons_ok t_9384 (mem_cons_ok t_88116 (mem_cons_ok t_35628 (mem_cons_ok t_74994 (mem_cons_ok t_54582 (mem_cons_ok t_93948 (mem_cons_ok t_28338 (mem_cons_ok t_107070 (mem_cons_ok t_50208 (mem_cons_ok t_89574 (mem_cons_ok t_37086 (mem_cons_ok t_115818 (mem_cons_ok t_2580 (mem_cons_ok t_81312 (mem_cons_ok t_15702 (mem_cons_ok t_55068 (mem_cons_ok t_24450 (mem_cons_ok t_63816 (mem_cons_ok t_76938 (mem_cons_ok t_116304 (mem_cons_ok t_43404 (mem_cons_ok t_82770 (mem_cons_ok t_17160 (mem_cons_ok t_95892 (mem_cons_ok t_21534 (mem_cons_ok t_100266 (mem_cons_ok t_34656 (mem_cons_ok t_74022 (mem_cons_ok t_474 (mem_cons_ok t_79206 (mem_cons_ok t_26718 (mem_cons_ok t_66084 (mem_cons_ok t_9222 (mem_cons_ok t_87954 (mem_cons_ok t_22344 (mem_cons_ok t_61710 (mem_cons_ok t_41298 (mem_cons_ok t_80664 (mem_cons_ok t_28176 (mem_cons_ok t_106908 (mem_cons_ok t_45672 (mem_cons_ok t_85038 (mem_cons_ok t_19428 (mem_cons_ok t_98160 (mem_cons_ok t_42270 (mem_cons_ok t_81636 (mem_cons_ok t_16026 (mem_cons_ok t_94758 (mem_cons_ok t_20400 (mem_cons_ok t_99132 (mem_cons_ok t_33522 (mem_cons_ok t_72888 (mem_cons_ok t_61224 (mem_cons_ok t_100590 (mem_cons_ok t_34980 (mem_cons_ok t_113712 (mem_cons_ok t_52476 (mem_cons_ok t_91842 (mem_cons_ok t_39354 (mem_cons_ok t_118086 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n hlo hhi hr
  by_cases heq : n = 774840978
  · rw [heq]; exact endpoint_774840978
  have hlt : n < 774840978 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h0 | h2 | h8 | h20 | h24 | h26 | h54 | h56 | h62 | h72 | h74 | h78 | h80 | h96 | h126 | h150
  · exact row_sound 0 (by decide) R_0 lift_0 all_0 n h0 hlo hlt
  · exact row_sound 2 (by decide) R_2 lift_2 all_2 n h2 hlo hlt
  · exact row_sound 8 (by decide) R_8 lift_8 all_8 n h8 hlo hlt
  · exact row_sound 20 (by decide) R_20 lift_20 all_20 n h20 hlo hlt
  · exact row_sound 24 (by decide) R_24 lift_24 all_24 n h24 hlo hlt
  · exact row_sound 26 (by decide) R_26 lift_26 all_26 n h26 hlo hlt
  · exact row_sound 54 (by decide) R_54 lift_54 all_54 n h54 hlo hlt
  · exact row_sound 56 (by decide) R_56 lift_56 all_56 n h56 hlo hlt
  · exact row_sound 62 (by decide) R_62 lift_62 all_62 n h62 hlo hlt
  · exact row_sound 72 (by decide) R_72 lift_72 all_72 n h72 hlo hlt
  · exact row_sound 74 (by decide) R_74 lift_74 all_74 n h74 hlo hlt
  · exact row_sound 78 (by decide) R_78 lift_78 all_78 n h78 hlo hlt
  · exact row_sound 80 (by decide) R_80 lift_80 all_80 n h80 hlo hlt
  · exact row_sound 96 (by decide) R_96 lift_96 all_96 n h96 hlo hlt
  · exact row_sound 126 (by decide) R_126 lift_126 all_126 n h126 hlo hlt
  · exact row_sound 150 (by decide) R_150 lift_150 all_150 n h150 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H3_R1_H1.main
