import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H1.R1.H4.
Covers classes [80, 96, 126, 150] mod 162 in (9565938, 86093442] via 256 depth-6 subtrees.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H4

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1 (valDigit0_15)

private def K : ℕ := 43
private def M : ℕ := 3 ^ 43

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

private theorem mul_step_eq (k r x s : ℕ) (hx : x = 2 ^ r % M)
    (hs : s = 2 ^ (2 * 3 ^ (k - 1)) % M) :
    (x * s) % M = 2 ^ (r + 2 * 3 ^ (k - 1)) % M := by
  rw [hx, hs, pow_add]
  exact ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))

private theorem digit_from_period (k r x n : ℕ) (hk : k < K) (hx : x = 2 ^ r % M)
    (hmod : n % (2 * 3 ^ k) = r) (hdig : x / 3 ^ k % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  apply digitTwo (i := k)
  rw [digitModPow (2 ^ n) (k + 1) k (by omega), pow2_mod_period k n, hmod,
    ← digitModPow (2 ^ r) (k + 1) k (by omega), digitModPow (2 ^ r) K k hk,
    show (3 : ℕ) ^ K = M from rfl, ← hx]
  exact hdig

private def treeOk (leaf : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, r, x => leaf r x
  | d + 1, p, stepExp, s, r, x =>
    let x1 := (x * s) % M
    let x2 := (x1 * s) % M
    let s' := ((s * s) % M * s) % M
    let p' := 3 * p
    let stepExp' := 3 * stepExp
    ((x / p % 3 == 2) || treeOk leaf d p' stepExp' s' r x) &&
    ((x1 / p % 3 == 2) || treeOk leaf d p' stepExp' s' (r + stepExp) x1) &&
    ((x2 / p % 3 == 2) || treeOk leaf d p' stepExp' s' (r + 2 * stepExp) x2)

private theorem treeOk_sound (leaf : ℕ → ℕ → Bool) (P : ℕ → Prop) :
    ∀ (d k p stepExp s r x n : ℕ),
      1 ≤ k → k + d ≤ K →
      p = 3 ^ k →
      stepExp = 2 * 3 ^ (k - 1) →
      s = 2 ^ (2 * 3 ^ (k - 1)) % M →
      x = 2 ^ r % M →
      n % (2 * 3 ^ (k - 1)) = r →
      treeOk leaf d p stepExp s r x = true →
      (∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + d - 1)) = r' →
        leaf r' x' = true → P n) →
      2 ∈ Nat.digits 3 (2 ^ n) ∨ P n
  | 0, k, p, stepExp, s, r, x, n, hk1, hkd, hp, hse, hs, hx, hmod, hok, hleaf => by
    simp only [treeOk] at hok
    exact Or.inr (hleaf r x hx (by simpa using hmod) hok)
  | d + 1, k, p, stepExp, s, r, x, n, hk1, hkd, hp, hse, hs, hx, hmod, hok, hleaf => by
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
    have hp' : 3 * p = 3 ^ (k + 1) := by rw [hp, pow_succ]; ring
    have hse' : 3 * stepExp = 2 * 3 ^ k := by rw [hse, hperiod_eq]
    have hs' : ((s * s) % M * s) % M = 2 ^ (2 * 3 ^ k) % M := by
      have hpow : 2 ^ (2 * 3 ^ k) =
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; rw [hperiod_eq]; ring
      rw [hs, hpow]
      have ha : (2 ^ (2 * 3 ^ (k - 1)) % M) * (2 ^ (2 * 3 ^ (k - 1)) % M) ≡
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) [MOD M] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have hb : ((2 ^ (2 * 3 ^ (k - 1)) % M) * (2 ^ (2 * 3 ^ (k - 1)) % M)) % M ≡
          2 ^ (2 * 3 ^ (k - 1)) * 2 ^ (2 * 3 ^ (k - 1)) [MOD M] :=
        (Nat.mod_modEq _ _).trans ha
      exact hb.mul (Nat.mod_modEq _ _)
    have hx1 : (x * s) % M = 2 ^ (r + stepExp) % M := by
      rw [hse]; exact mul_step_eq k r x s hx hs
    have hx2 : (((x * s) % M) * s) % M = 2 ^ (r + 2 * stepExp) % M := by
      have hr2 : r + 2 * stepExp = (r + stepExp) + 2 * 3 ^ (k - 1) := by rw [hse]; omega
      rw [hr2]
      exact mul_step_eq k (r + stepExp) ((x * s) % M) s hx1 hs
    have hleaf' : ∀ r' x', x' = 2 ^ r' % M → n % (2 * 3 ^ (k + 1 + d - 1)) = r' →
        leaf r' x' = true → P n := by
      intro r' x' hx' hm' hl'
      apply hleaf r' x' hx'
      · have hexp : k + (d + 1) - 1 = k + 1 + d - 1 := by omega
        rw [hexp]
        exact hm'
      · exact hl'
    have hk_lt : k < K := by omega
    set t := n % (2 * 3 ^ k) / (2 * 3 ^ (k - 1))
    interval_cases t
    · have hm0 : n % (2 * 3 ^ k) = r := by simpa using hdiv_mod
      rcases h0 with hd | hsub
      · exact Or.inl (digit_from_period k r x n hk_lt hx hm0 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          r x n (by omega) (by omega) hp' hse' hs' hx hm0 hsub hleaf'
    · have hm1 : n % (2 * 3 ^ k) = r + stepExp := by rw [hse]; simpa using hdiv_mod
      rcases h1 with hd | hsub
      · exact Or.inl (digit_from_period k (r + stepExp) ((x * s) % M) n hk_lt hx1 hm1 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          (r + stepExp) ((x * s) % M) n (by omega) (by omega) hp' hse' hs' hx1 hm1 hsub hleaf'
    · have hm2 : n % (2 * 3 ^ k) = r + 2 * stepExp := by rw [hse]; exact hdiv_mod
      rcases h2 with hd | hsub
      · exact Or.inl (digit_from_period k (r + 2 * stepExp) (((x * s) % M * s) % M) n
          hk_lt hx2 hm2 (hp ▸ hd))
      · exact treeOk_sound leaf P d (k + 1) (3 * p) (3 * stepExp) (((s * s) % M * s) % M)
          (r + 2 * stepExp) (((x * s) % M * s) % M) n (by omega) (by omega)
          hp' hse' hs' hx2 hm2 hsub hleaf'

private def leafSmall (r x : ℕ) : Bool :=
  decide (r ≤ 9565938) || hasTwo 26 (x / 129140163)

private def s5 : ℕ := 13658791539040217065
private def s11 : ℕ := 110521564059580165108

private theorem s5_eq : s5 = 2 ^ (2 * 3 ^ 4) % M := by
  rw [← stepPow_eq 4]; unfold s5; decide +kernel

private theorem s11_eq : s11 = 2 ^ (2 * 3 ^ 10) % M := by
  rw [← stepPow_eq 10]; unfold s11; decide +kernel

private def sub11 (r : ℕ) : Prop :=
  treeOk leafSmall 6 177147 118098 s11 r (powTwoMod M 17 r) = true

private theorem sub11_sound (r n : ℕ) (hr : r < 118098) (hmod : n % 118098 = r)
    (hlo : 9565938 < n) (hhi : n < 86093442) (hok : sub11 r) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 17 r = 2 ^ r % M := powTwoMod_eq M 17 r (by omega)
  have hs : s11 = 2 ^ (2 * 3 ^ (11 - 1)) % M := by
    rw [show 11 - 1 = 10 from rfl]; exact s11_eq
  have hm : n % (2 * 3 ^ (11 - 1)) = r := by
    rw [show 2 * 3 ^ (11 - 1) = 118098 by norm_num]; exact hmod
  have hres := treeOk_sound leafSmall (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    6 11 177147 118098 s11 r (powTwoMod M 17 r) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hok (by
      intro r' x' hx' hm' hlf
      have heq : n = r' := by
        have hlt : n < 2 * 3 ^ (11 + 6 - 1) := by
          have : 2 * 3 ^ (11 + 6 - 1) = 86093442 := by norm_num
          omega
        rw [Nat.mod_eq_of_lt hlt] at hm'
        exact hm'
      rw [heq] at hlo ⊢
      simp only [leafSmall, Bool.or_eq_true, decide_eq_true_eq] at hlf
      have hht : hasTwo 26 (x' / 129140163) = true := hlf.resolve_left (by omega)
      obtain ⟨i, hi, hdig⟩ := hasTwoSound 26 _ hht
      apply digitTwo (i := 17 + i)
      rw [digitModPow (2 ^ r') K (17 + i) (by unfold K; omega),
        show (3 : ℕ) ^ K = M from rfl, ← hx', pow_add, ← Nat.div_div_eq_div_mul,
        show (3 : ℕ) ^ 17 = 129140163 by norm_num]
      exact hdig)
  rcases hres with h | h <;> exact h

private theorem row_sound (c : ℕ) (hc : c < 2 ^ 8) (roots : List ℕ)
    (hlift : treeOk (fun r _ => decide (r ∈ roots)) 6 243 162 s5 c (powTwoMod M 8 c) = true)
    (hall : ∀ r ∈ roots, sub11 r)
    (n : ℕ) (hmod : n % 162 = c) (hlo : 9565938 < n) (hhi : n < 86093442) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 c = 2 ^ c % M := powTwoMod_eq M 8 c hc
  have hs : s5 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact s5_eq
  have hm : n % (2 * 3 ^ (5 - 1)) = c := by
    rw [show 2 * 3 ^ (5 - 1) = 162 by norm_num]; exact hmod
  have hres := treeOk_sound (fun r _ => decide (r ∈ roots)) (fun m => m % 118098 ∈ roots)
    6 5 243 162 s5 c (powTwoMod M 8 c) n
    (by decide) (by decide) (by norm_num) (by norm_num) hs hx hm hlift (by
      intro r' x' _ hm' hlf
      simp only [decide_eq_true_eq] at hlf
      have h118 : 2 * 3 ^ (5 + 6 - 1) = 118098 := by norm_num
      rw [h118] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · exact sub11_sound (n % 118098) n (Nat.mod_lt _ (by decide)) rfl hlo hhi (hall _ hmem)

private theorem mem_cons_ok {a : ℕ} {l : List ℕ} (ha : sub11 a) (hl : ∀ r ∈ l, sub11 r) :
    ∀ r ∈ a :: l, sub11 r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ha
  · exact hl r hr

private theorem mem_nil_ok : ∀ r ∈ ([] : List ℕ), sub11 r := by
  intro r hr; cases hr

private theorem endpoint_86093442 : 2 ∈ Nat.digits 3 (2 ^ 86093442) := by
  have hpow : 86093442 = 2 * (3 ^ 16 * 1) := by norm_num
  rw [hpow]
  exact valDigit0_15 16 1 1 (by decide) (by decide) (by decide +kernel)

private theorem t_13202 : sub11 13202 := by unfold sub11; decide +kernel
private theorem t_52568 : sub11 52568 := by unfold sub11; decide +kernel
private theorem t_26324 : sub11 26324 := by unfold sub11; decide +kernel
private theorem t_65690 : sub11 65690 := by unfold sub11; decide +kernel
private theorem t_8828 : sub11 8828 := by unfold sub11; decide +kernel
private theorem t_87560 : sub11 87560 := by unfold sub11; decide +kernel
private theorem t_21950 : sub11 21950 := by unfold sub11; decide +kernel
private theorem t_100682 : sub11 100682 := by unfold sub11; decide +kernel
private theorem t_7370 : sub11 7370 := by unfold sub11; decide +kernel
private theorem t_86102 : sub11 86102 := by unfold sub11; decide +kernel
private theorem t_72980 : sub11 72980 := by unfold sub11; decide +kernel
private theorem t_112346 : sub11 112346 := by unfold sub11; decide +kernel
private theorem t_11744 : sub11 11744 := by unfold sub11; decide +kernel
private theorem t_51110 : sub11 51110 := by unfold sub11; decide +kernel
private theorem t_37988 : sub11 37988 := by unfold sub11; decide +kernel
private theorem t_116720 : sub11 116720 := by unfold sub11; decide +kernel
private theorem t_53054 : sub11 53054 := by unfold sub11; decide +kernel
private theorem t_92420 : sub11 92420 := by unfold sub11; decide +kernel
private theorem t_66176 : sub11 66176 := by unfold sub11; decide +kernel
private theorem t_105542 : sub11 105542 := by unfold sub11; decide +kernel
private theorem t_18062 : sub11 18062 := by unfold sub11; decide +kernel
private theorem t_96794 : sub11 96794 := by unfold sub11; decide +kernel
private theorem t_31184 : sub11 31184 := by unfold sub11; decide +kernel
private theorem t_109916 : sub11 109916 := by unfold sub11; decide +kernel
private theorem t_3482 : sub11 3482 := by unfold sub11; decide +kernel
private theorem t_82214 : sub11 82214 := by unfold sub11; decide +kernel
private theorem t_16604 : sub11 16604 := by unfold sub11; decide +kernel
private theorem t_95336 : sub11 95336 := by unfold sub11; decide +kernel
private theorem t_51596 : sub11 51596 := by unfold sub11; decide +kernel
private theorem t_90962 : sub11 90962 := by unfold sub11; decide +kernel
private theorem t_38474 : sub11 38474 := by unfold sub11; decide +kernel
private theorem t_77840 : sub11 77840 := by unfold sub11; decide +kernel
private theorem t_39608 : sub11 39608 := by unfold sub11; decide +kernel
private theorem t_78974 : sub11 78974 := by unfold sub11; decide +kernel
private theorem t_26486 : sub11 26486 := by unfold sub11; decide +kernel
private theorem t_65852 : sub11 65852 := by unfold sub11; decide +kernel
private theorem t_22112 : sub11 22112 := by unfold sub11; decide +kernel
private theorem t_100844 : sub11 100844 := by unfold sub11; decide +kernel
private theorem t_35234 : sub11 35234 := by unfold sub11; decide +kernel
private theorem t_113966 : sub11 113966 := by unfold sub11; decide +kernel
private theorem t_41066 : sub11 41066 := by unfold sub11; decide +kernel
private theorem t_80432 : sub11 80432 := by unfold sub11; decide +kernel
private theorem t_54188 : sub11 54188 := by unfold sub11; decide +kernel
private theorem t_93554 : sub11 93554 := by unfold sub11; decide +kernel
private theorem t_10448 : sub11 10448 := by unfold sub11; decide +kernel
private theorem t_49814 : sub11 49814 := by unfold sub11; decide +kernel
private theorem t_36692 : sub11 36692 := by unfold sub11; decide +kernel
private theorem t_115424 : sub11 115424 := by unfold sub11; decide +kernel
private theorem t_728 : sub11 728 := by unfold sub11; decide +kernel
private theorem t_79460 : sub11 79460 := by unfold sub11; decide +kernel
private theorem t_66338 : sub11 66338 := by unfold sub11; decide +kernel
private theorem t_105704 : sub11 105704 := by unfold sub11; decide +kernel
private theorem t_5102 : sub11 5102 := by unfold sub11; decide +kernel
private theorem t_44468 : sub11 44468 := by unfold sub11; decide +kernel
private theorem t_31346 : sub11 31346 := by unfold sub11; decide +kernel
private theorem t_110078 : sub11 110078 := by unfold sub11; decide +kernel
private theorem t_2186 : sub11 2186 := by unfold sub11; decide +kernel
private theorem t_80918 : sub11 80918 := by unfold sub11; decide +kernel
private theorem t_15308 : sub11 15308 := by unfold sub11; decide +kernel
private theorem t_94040 : sub11 94040 := by unfold sub11; decide +kernel
private theorem t_6560 : sub11 6560 := by unfold sub11; decide +kernel
private theorem t_45926 : sub11 45926 := by unfold sub11; decide +kernel
private theorem t_19682 : sub11 19682 := by unfold sub11; decide +kernel
private theorem t_59048 : sub11 59048 := by unfold sub11; decide +kernel
private def R_80 : List ℕ := [13202, 52568, 26324, 65690, 8828, 87560, 21950, 100682, 7370, 86102, 72980, 112346, 11744, 51110, 37988, 116720, 53054, 92420, 66176, 105542, 18062, 96794, 31184, 109916, 3482, 82214, 16604, 95336, 51596, 90962, 38474, 77840, 39608, 78974, 26486, 65852, 22112, 100844, 35234, 113966, 41066, 80432, 54188, 93554, 10448, 49814, 36692, 115424, 728, 79460, 66338, 105704, 5102, 44468, 31346, 110078, 2186, 80918, 15308, 94040, 6560, 45926, 19682, 59048]
private theorem lift_80 : treeOk (fun r _ => decide (r ∈ R_80)) 6 243 162 s5 80 (powTwoMod M 8 80) = true := by unfold R_80; decide +kernel
private theorem all_80 : ∀ r ∈ R_80, sub11 r := mem_cons_ok t_13202 (mem_cons_ok t_52568 (mem_cons_ok t_26324 (mem_cons_ok t_65690 (mem_cons_ok t_8828 (mem_cons_ok t_87560 (mem_cons_ok t_21950 (mem_cons_ok t_100682 (mem_cons_ok t_7370 (mem_cons_ok t_86102 (mem_cons_ok t_72980 (mem_cons_ok t_112346 (mem_cons_ok t_11744 (mem_cons_ok t_51110 (mem_cons_ok t_37988 (mem_cons_ok t_116720 (mem_cons_ok t_53054 (mem_cons_ok t_92420 (mem_cons_ok t_66176 (mem_cons_ok t_105542 (mem_cons_ok t_18062 (mem_cons_ok t_96794 (mem_cons_ok t_31184 (mem_cons_ok t_109916 (mem_cons_ok t_3482 (mem_cons_ok t_82214 (mem_cons_ok t_16604 (mem_cons_ok t_95336 (mem_cons_ok t_51596 (mem_cons_ok t_90962 (mem_cons_ok t_38474 (mem_cons_ok t_77840 (mem_cons_ok t_39608 (mem_cons_ok t_78974 (mem_cons_ok t_26486 (mem_cons_ok t_65852 (mem_cons_ok t_22112 (mem_cons_ok t_100844 (mem_cons_ok t_35234 (mem_cons_ok t_113966 (mem_cons_ok t_41066 (mem_cons_ok t_80432 (mem_cons_ok t_54188 (mem_cons_ok t_93554 (mem_cons_ok t_10448 (mem_cons_ok t_49814 (mem_cons_ok t_36692 (mem_cons_ok t_115424 (mem_cons_ok t_728 (mem_cons_ok t_79460 (mem_cons_ok t_66338 (mem_cons_ok t_105704 (mem_cons_ok t_5102 (mem_cons_ok t_44468 (mem_cons_ok t_31346 (mem_cons_ok t_110078 (mem_cons_ok t_2186 (mem_cons_ok t_80918 (mem_cons_ok t_15308 (mem_cons_ok t_94040 (mem_cons_ok t_6560 (mem_cons_ok t_45926 (mem_cons_ok t_19682 (mem_cons_ok t_59048 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_41568 : sub11 41568 := by unfold sub11; decide +kernel
private theorem t_80934 : sub11 80934 := by unfold sub11; decide +kernel
private theorem t_28446 : sub11 28446 := by unfold sub11; decide +kernel
private theorem t_107178 : sub11 107178 := by unfold sub11; decide +kernel
private theorem t_45942 : sub11 45942 := by unfold sub11; decide +kernel
private theorem t_85308 : sub11 85308 := by unfold sub11; decide +kernel
private theorem t_19698 : sub11 19698 := by unfold sub11; decide +kernel
private theorem t_98430 : sub11 98430 := by unfold sub11; decide +kernel
private theorem t_8034 : sub11 8034 := by unfold sub11; decide +kernel
private theorem t_47400 : sub11 47400 := by unfold sub11; decide +kernel
private theorem t_60522 : sub11 60522 := by unfold sub11; decide +kernel
private theorem t_99888 : sub11 99888 := by unfold sub11; decide +kernel
private theorem t_64896 : sub11 64896 := by unfold sub11; decide +kernel
private theorem t_104262 : sub11 104262 := by unfold sub11; decide +kernel
private theorem t_38652 : sub11 38652 := by unfold sub11; decide +kernel
private theorem t_117384 : sub11 117384 := by unfold sub11; decide +kernel
private theorem t_14352 : sub11 14352 := by unfold sub11; decide +kernel
private theorem t_93084 : sub11 93084 := by unfold sub11; decide +kernel
private theorem t_27474 : sub11 27474 := by unfold sub11; decide +kernel
private theorem t_66840 : sub11 66840 := by unfold sub11; decide +kernel
private theorem t_5604 : sub11 5604 := by unfold sub11; decide +kernel
private theorem t_84336 : sub11 84336 := by unfold sub11; decide +kernel
private theorem t_31848 : sub11 31848 := by unfold sub11; decide +kernel
private theorem t_71214 : sub11 71214 := by unfold sub11; decide +kernel
private theorem t_8520 : sub11 8520 := by unfold sub11; decide +kernel
private theorem t_47886 : sub11 47886 := by unfold sub11; decide +kernel
private theorem t_74130 : sub11 74130 := by unfold sub11; decide +kernel
private theorem t_113496 : sub11 113496 := by unfold sub11; decide +kernel
private theorem t_12894 : sub11 12894 := by unfold sub11; decide +kernel
private theorem t_52260 : sub11 52260 := by unfold sub11; decide +kernel
private theorem t_65382 : sub11 65382 := by unfold sub11; decide +kernel
private theorem t_104748 : sub11 104748 := by unfold sub11; decide +kernel
private theorem t_1878 : sub11 1878 := by unfold sub11; decide +kernel
private theorem t_41244 : sub11 41244 := by unfold sub11; decide +kernel
private theorem t_54366 : sub11 54366 := by unfold sub11; decide +kernel
private theorem t_93732 : sub11 93732 := by unfold sub11; decide +kernel
private theorem t_63114 : sub11 63114 := by unfold sub11; decide +kernel
private theorem t_102480 : sub11 102480 := by unfold sub11; decide +kernel
private theorem t_36870 : sub11 36870 := by unfold sub11; decide +kernel
private theorem t_115602 : sub11 115602 := by unfold sub11; decide +kernel
private theorem t_3336 : sub11 3336 := by unfold sub11; decide +kernel
private theorem t_82068 : sub11 82068 := by unfold sub11; decide +kernel
private theorem t_16458 : sub11 16458 := by unfold sub11; decide +kernel
private theorem t_55824 : sub11 55824 := by unfold sub11; decide +kernel
private theorem t_20832 : sub11 20832 := by unfold sub11; decide +kernel
private theorem t_60198 : sub11 60198 := by unfold sub11; decide +kernel
private theorem t_73320 : sub11 73320 := by unfold sub11; decide +kernel
private theorem t_112686 : sub11 112686 := by unfold sub11; decide +kernel
private theorem t_53880 : sub11 53880 := by unfold sub11; decide +kernel
private theorem t_93246 : sub11 93246 := by unfold sub11; decide +kernel
private theorem t_27636 : sub11 27636 := by unfold sub11; decide +kernel
private theorem t_106368 : sub11 106368 := by unfold sub11; decide +kernel
private theorem t_49506 : sub11 49506 := by unfold sub11; decide +kernel
private theorem t_88872 : sub11 88872 := by unfold sub11; decide +kernel
private theorem t_36384 : sub11 36384 := by unfold sub11; decide +kernel
private theorem t_115116 : sub11 115116 := by unfold sub11; decide +kernel
private theorem t_17430 : sub11 17430 := by unfold sub11; decide +kernel
private theorem t_96162 : sub11 96162 := by unfold sub11; decide +kernel
private theorem t_30552 : sub11 30552 := by unfold sub11; decide +kernel
private theorem t_69918 : sub11 69918 := by unfold sub11; decide +kernel
private theorem t_8682 : sub11 8682 := by unfold sub11; decide +kernel
private theorem t_87414 : sub11 87414 := by unfold sub11; decide +kernel
private theorem t_34926 : sub11 34926 := by unfold sub11; decide +kernel
private theorem t_74292 : sub11 74292 := by unfold sub11; decide +kernel
private def R_96 : List ℕ := [41568, 80934, 28446, 107178, 45942, 85308, 19698, 98430, 8034, 47400, 60522, 99888, 64896, 104262, 38652, 117384, 14352, 93084, 27474, 66840, 5604, 84336, 31848, 71214, 8520, 47886, 74130, 113496, 12894, 52260, 65382, 104748, 1878, 41244, 54366, 93732, 63114, 102480, 36870, 115602, 3336, 82068, 16458, 55824, 20832, 60198, 73320, 112686, 53880, 93246, 27636, 106368, 49506, 88872, 36384, 115116, 17430, 96162, 30552, 69918, 8682, 87414, 34926, 74292]
private theorem lift_96 : treeOk (fun r _ => decide (r ∈ R_96)) 6 243 162 s5 96 (powTwoMod M 8 96) = true := by unfold R_96; decide +kernel
private theorem all_96 : ∀ r ∈ R_96, sub11 r := mem_cons_ok t_41568 (mem_cons_ok t_80934 (mem_cons_ok t_28446 (mem_cons_ok t_107178 (mem_cons_ok t_45942 (mem_cons_ok t_85308 (mem_cons_ok t_19698 (mem_cons_ok t_98430 (mem_cons_ok t_8034 (mem_cons_ok t_47400 (mem_cons_ok t_60522 (mem_cons_ok t_99888 (mem_cons_ok t_64896 (mem_cons_ok t_104262 (mem_cons_ok t_38652 (mem_cons_ok t_117384 (mem_cons_ok t_14352 (mem_cons_ok t_93084 (mem_cons_ok t_27474 (mem_cons_ok t_66840 (mem_cons_ok t_5604 (mem_cons_ok t_84336 (mem_cons_ok t_31848 (mem_cons_ok t_71214 (mem_cons_ok t_8520 (mem_cons_ok t_47886 (mem_cons_ok t_74130 (mem_cons_ok t_113496 (mem_cons_ok t_12894 (mem_cons_ok t_52260 (mem_cons_ok t_65382 (mem_cons_ok t_104748 (mem_cons_ok t_1878 (mem_cons_ok t_41244 (mem_cons_ok t_54366 (mem_cons_ok t_93732 (mem_cons_ok t_63114 (mem_cons_ok t_102480 (mem_cons_ok t_36870 (mem_cons_ok t_115602 (mem_cons_ok t_3336 (mem_cons_ok t_82068 (mem_cons_ok t_16458 (mem_cons_ok t_55824 (mem_cons_ok t_20832 (mem_cons_ok t_60198 (mem_cons_ok t_73320 (mem_cons_ok t_112686 (mem_cons_ok t_53880 (mem_cons_ok t_93246 (mem_cons_ok t_27636 (mem_cons_ok t_106368 (mem_cons_ok t_49506 (mem_cons_ok t_88872 (mem_cons_ok t_36384 (mem_cons_ok t_115116 (mem_cons_ok t_17430 (mem_cons_ok t_96162 (mem_cons_ok t_30552 (mem_cons_ok t_69918 (mem_cons_ok t_8682 (mem_cons_ok t_87414 (mem_cons_ok t_34926 (mem_cons_ok t_74292 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_39492 : sub11 39492 := by unfold sub11; decide +kernel
private theorem t_78858 : sub11 78858 := by unfold sub11; decide +kernel
private theorem t_13248 : sub11 13248 := by unfold sub11; decide +kernel
private theorem t_91980 : sub11 91980 := by unfold sub11; decide +kernel
private theorem t_61362 : sub11 61362 := by unfold sub11; decide +kernel
private theorem t_100728 : sub11 100728 := by unfold sub11; decide +kernel
private theorem t_35118 : sub11 35118 := by unfold sub11; decide +kernel
private theorem t_113850 : sub11 113850 := by unfold sub11; decide +kernel
private theorem t_14706 : sub11 14706 := by unfold sub11; decide +kernel
private theorem t_54072 : sub11 54072 := by unfold sub11; decide +kernel
private theorem t_67194 : sub11 67194 := by unfold sub11; decide +kernel
private theorem t_106560 : sub11 106560 := by unfold sub11; decide +kernel
private theorem t_45324 : sub11 45324 := by unfold sub11; decide +kernel
private theorem t_84690 : sub11 84690 := by unfold sub11; decide +kernel
private theorem t_32202 : sub11 32202 := by unfold sub11; decide +kernel
private theorem t_110934 : sub11 110934 := by unfold sub11; decide +kernel
private theorem t_45810 : sub11 45810 := by unfold sub11; decide +kernel
private theorem t_85176 : sub11 85176 := by unfold sub11; decide +kernel
private theorem t_19566 : sub11 19566 := by unfold sub11; decide +kernel
private theorem t_98298 : sub11 98298 := by unfold sub11; decide +kernel
private theorem t_23940 : sub11 23940 := by unfold sub11; decide +kernel
private theorem t_63306 : sub11 63306 := by unfold sub11; decide +kernel
private theorem t_76428 : sub11 76428 := by unfold sub11; decide +kernel
private theorem t_115794 : sub11 115794 := by unfold sub11; decide +kernel
private theorem t_16650 : sub11 16650 := by unfold sub11; decide +kernel
private theorem t_95382 : sub11 95382 := by unfold sub11; decide +kernel
private theorem t_29772 : sub11 29772 := by unfold sub11; decide +kernel
private theorem t_69138 : sub11 69138 := by unfold sub11; decide +kernel
private theorem t_51642 : sub11 51642 := by unfold sub11; decide +kernel
private theorem t_91008 : sub11 91008 := by unfold sub11; decide +kernel
private theorem t_38520 : sub11 38520 := by unfold sub11; decide +kernel
private theorem t_117252 : sub11 117252 := by unfold sub11; decide +kernel
private theorem t_774 : sub11 774 := by unfold sub11; decide +kernel
private theorem t_79506 : sub11 79506 := by unfold sub11; decide +kernel
private theorem t_27018 : sub11 27018 := by unfold sub11; decide +kernel
private theorem t_66384 : sub11 66384 := by unfold sub11; decide +kernel
private theorem t_48888 : sub11 48888 := by unfold sub11; decide +kernel
private theorem t_88254 : sub11 88254 := by unfold sub11; decide +kernel
private theorem t_22644 : sub11 22644 := by unfold sub11; decide +kernel
private theorem t_101376 : sub11 101376 := by unfold sub11; decide +kernel
private theorem t_16812 : sub11 16812 := by unfold sub11; decide +kernel
private theorem t_95544 : sub11 95544 := by unfold sub11; decide +kernel
private theorem t_29934 : sub11 29934 := by unfold sub11; decide +kernel
private theorem t_69300 : sub11 69300 := by unfold sub11; decide +kernel
private theorem t_8064 : sub11 8064 := by unfold sub11; decide +kernel
private theorem t_47430 : sub11 47430 := by unfold sub11; decide +kernel
private theorem t_73674 : sub11 73674 := by unfold sub11; decide +kernel
private theorem t_113040 : sub11 113040 := by unfold sub11; decide +kernel
private theorem t_1260 : sub11 1260 := by unfold sub11; decide +kernel
private theorem t_79992 : sub11 79992 := by unfold sub11; decide +kernel
private theorem t_14382 : sub11 14382 := by unfold sub11; decide +kernel
private theorem t_53748 : sub11 53748 := by unfold sub11; decide +kernel
private theorem t_58122 : sub11 58122 := by unfold sub11; decide +kernel
private theorem t_97488 : sub11 97488 := by unfold sub11; decide +kernel
private theorem t_31878 : sub11 31878 := by unfold sub11; decide +kernel
private theorem t_110610 : sub11 110610 := by unfold sub11; decide +kernel
private theorem t_7092 : sub11 7092 := by unfold sub11; decide +kernel
private theorem t_85824 : sub11 85824 := by unfold sub11; decide +kernel
private theorem t_33336 : sub11 33336 := by unfold sub11; decide +kernel
private theorem t_72702 : sub11 72702 := by unfold sub11; decide +kernel
private theorem t_11466 : sub11 11466 := by unfold sub11; decide +kernel
private theorem t_50832 : sub11 50832 := by unfold sub11; decide +kernel
private theorem t_63954 : sub11 63954 := by unfold sub11; decide +kernel
private theorem t_103320 : sub11 103320 := by unfold sub11; decide +kernel
private def R_126 : List ℕ := [39492, 78858, 13248, 91980, 61362, 100728, 35118, 113850, 14706, 54072, 67194, 106560, 45324, 84690, 32202, 110934, 45810, 85176, 19566, 98298, 23940, 63306, 76428, 115794, 16650, 95382, 29772, 69138, 51642, 91008, 38520, 117252, 774, 79506, 27018, 66384, 48888, 88254, 22644, 101376, 16812, 95544, 29934, 69300, 8064, 47430, 73674, 113040, 1260, 79992, 14382, 53748, 58122, 97488, 31878, 110610, 7092, 85824, 33336, 72702, 11466, 50832, 63954, 103320]
private theorem lift_126 : treeOk (fun r _ => decide (r ∈ R_126)) 6 243 162 s5 126 (powTwoMod M 8 126) = true := by unfold R_126; decide +kernel
private theorem all_126 : ∀ r ∈ R_126, sub11 r := mem_cons_ok t_39492 (mem_cons_ok t_78858 (mem_cons_ok t_13248 (mem_cons_ok t_91980 (mem_cons_ok t_61362 (mem_cons_ok t_100728 (mem_cons_ok t_35118 (mem_cons_ok t_113850 (mem_cons_ok t_14706 (mem_cons_ok t_54072 (mem_cons_ok t_67194 (mem_cons_ok t_106560 (mem_cons_ok t_45324 (mem_cons_ok t_84690 (mem_cons_ok t_32202 (mem_cons_ok t_110934 (mem_cons_ok t_45810 (mem_cons_ok t_85176 (mem_cons_ok t_19566 (mem_cons_ok t_98298 (mem_cons_ok t_23940 (mem_cons_ok t_63306 (mem_cons_ok t_76428 (mem_cons_ok t_115794 (mem_cons_ok t_16650 (mem_cons_ok t_95382 (mem_cons_ok t_29772 (mem_cons_ok t_69138 (mem_cons_ok t_51642 (mem_cons_ok t_91008 (mem_cons_ok t_38520 (mem_cons_ok t_117252 (mem_cons_ok t_774 (mem_cons_ok t_79506 (mem_cons_ok t_27018 (mem_cons_ok t_66384 (mem_cons_ok t_48888 (mem_cons_ok t_88254 (mem_cons_ok t_22644 (mem_cons_ok t_101376 (mem_cons_ok t_16812 (mem_cons_ok t_95544 (mem_cons_ok t_29934 (mem_cons_ok t_69300 (mem_cons_ok t_8064 (mem_cons_ok t_47430 (mem_cons_ok t_73674 (mem_cons_ok t_113040 (mem_cons_ok t_1260 (mem_cons_ok t_79992 (mem_cons_ok t_14382 (mem_cons_ok t_53748 (mem_cons_ok t_58122 (mem_cons_ok t_97488 (mem_cons_ok t_31878 (mem_cons_ok t_110610 (mem_cons_ok t_7092 (mem_cons_ok t_85824 (mem_cons_ok t_33336 (mem_cons_ok t_72702 (mem_cons_ok t_11466 (mem_cons_ok t_50832 (mem_cons_ok t_63954 (mem_cons_ok t_103320 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_18132 : sub11 18132 := by unfold sub11; decide +kernel
private theorem t_96864 : sub11 96864 := by unfold sub11; decide +kernel
private theorem t_31254 : sub11 31254 := by unfold sub11; decide +kernel
private theorem t_70620 : sub11 70620 := by unfold sub11; decide +kernel
private theorem t_9384 : sub11 9384 := by unfold sub11; decide +kernel
private theorem t_88116 : sub11 88116 := by unfold sub11; decide +kernel
private theorem t_35628 : sub11 35628 := by unfold sub11; decide +kernel
private theorem t_74994 : sub11 74994 := by unfold sub11; decide +kernel
private theorem t_54582 : sub11 54582 := by unfold sub11; decide +kernel
private theorem t_93948 : sub11 93948 := by unfold sub11; decide +kernel
private theorem t_28338 : sub11 28338 := by unfold sub11; decide +kernel
private theorem t_107070 : sub11 107070 := by unfold sub11; decide +kernel
private theorem t_50208 : sub11 50208 := by unfold sub11; decide +kernel
private theorem t_89574 : sub11 89574 := by unfold sub11; decide +kernel
private theorem t_37086 : sub11 37086 := by unfold sub11; decide +kernel
private theorem t_115818 : sub11 115818 := by unfold sub11; decide +kernel
private theorem t_2580 : sub11 2580 := by unfold sub11; decide +kernel
private theorem t_81312 : sub11 81312 := by unfold sub11; decide +kernel
private theorem t_15702 : sub11 15702 := by unfold sub11; decide +kernel
private theorem t_55068 : sub11 55068 := by unfold sub11; decide +kernel
private theorem t_24450 : sub11 24450 := by unfold sub11; decide +kernel
private theorem t_63816 : sub11 63816 := by unfold sub11; decide +kernel
private theorem t_76938 : sub11 76938 := by unfold sub11; decide +kernel
private theorem t_116304 : sub11 116304 := by unfold sub11; decide +kernel
private theorem t_43404 : sub11 43404 := by unfold sub11; decide +kernel
private theorem t_82770 : sub11 82770 := by unfold sub11; decide +kernel
private theorem t_17160 : sub11 17160 := by unfold sub11; decide +kernel
private theorem t_95892 : sub11 95892 := by unfold sub11; decide +kernel
private theorem t_21534 : sub11 21534 := by unfold sub11; decide +kernel
private theorem t_100266 : sub11 100266 := by unfold sub11; decide +kernel
private theorem t_34656 : sub11 34656 := by unfold sub11; decide +kernel
private theorem t_74022 : sub11 74022 := by unfold sub11; decide +kernel
private theorem t_474 : sub11 474 := by unfold sub11; decide +kernel
private theorem t_79206 : sub11 79206 := by unfold sub11; decide +kernel
private theorem t_26718 : sub11 26718 := by unfold sub11; decide +kernel
private theorem t_66084 : sub11 66084 := by unfold sub11; decide +kernel
private theorem t_9222 : sub11 9222 := by unfold sub11; decide +kernel
private theorem t_87954 : sub11 87954 := by unfold sub11; decide +kernel
private theorem t_22344 : sub11 22344 := by unfold sub11; decide +kernel
private theorem t_61710 : sub11 61710 := by unfold sub11; decide +kernel
private theorem t_41298 : sub11 41298 := by unfold sub11; decide +kernel
private theorem t_80664 : sub11 80664 := by unfold sub11; decide +kernel
private theorem t_28176 : sub11 28176 := by unfold sub11; decide +kernel
private theorem t_106908 : sub11 106908 := by unfold sub11; decide +kernel
private theorem t_45672 : sub11 45672 := by unfold sub11; decide +kernel
private theorem t_85038 : sub11 85038 := by unfold sub11; decide +kernel
private theorem t_19428 : sub11 19428 := by unfold sub11; decide +kernel
private theorem t_98160 : sub11 98160 := by unfold sub11; decide +kernel
private theorem t_42270 : sub11 42270 := by unfold sub11; decide +kernel
private theorem t_81636 : sub11 81636 := by unfold sub11; decide +kernel
private theorem t_16026 : sub11 16026 := by unfold sub11; decide +kernel
private theorem t_94758 : sub11 94758 := by unfold sub11; decide +kernel
private theorem t_20400 : sub11 20400 := by unfold sub11; decide +kernel
private theorem t_99132 : sub11 99132 := by unfold sub11; decide +kernel
private theorem t_33522 : sub11 33522 := by unfold sub11; decide +kernel
private theorem t_72888 : sub11 72888 := by unfold sub11; decide +kernel
private theorem t_61224 : sub11 61224 := by unfold sub11; decide +kernel
private theorem t_100590 : sub11 100590 := by unfold sub11; decide +kernel
private theorem t_34980 : sub11 34980 := by unfold sub11; decide +kernel
private theorem t_113712 : sub11 113712 := by unfold sub11; decide +kernel
private theorem t_52476 : sub11 52476 := by unfold sub11; decide +kernel
private theorem t_91842 : sub11 91842 := by unfold sub11; decide +kernel
private theorem t_39354 : sub11 39354 := by unfold sub11; decide +kernel
private theorem t_118086 : sub11 118086 := by unfold sub11; decide +kernel
private def R_150 : List ℕ := [18132, 96864, 31254, 70620, 9384, 88116, 35628, 74994, 54582, 93948, 28338, 107070, 50208, 89574, 37086, 115818, 2580, 81312, 15702, 55068, 24450, 63816, 76938, 116304, 43404, 82770, 17160, 95892, 21534, 100266, 34656, 74022, 474, 79206, 26718, 66084, 9222, 87954, 22344, 61710, 41298, 80664, 28176, 106908, 45672, 85038, 19428, 98160, 42270, 81636, 16026, 94758, 20400, 99132, 33522, 72888, 61224, 100590, 34980, 113712, 52476, 91842, 39354, 118086]
private theorem lift_150 : treeOk (fun r _ => decide (r ∈ R_150)) 6 243 162 s5 150 (powTwoMod M 8 150) = true := by unfold R_150; decide +kernel
private theorem all_150 : ∀ r ∈ R_150, sub11 r := mem_cons_ok t_18132 (mem_cons_ok t_96864 (mem_cons_ok t_31254 (mem_cons_ok t_70620 (mem_cons_ok t_9384 (mem_cons_ok t_88116 (mem_cons_ok t_35628 (mem_cons_ok t_74994 (mem_cons_ok t_54582 (mem_cons_ok t_93948 (mem_cons_ok t_28338 (mem_cons_ok t_107070 (mem_cons_ok t_50208 (mem_cons_ok t_89574 (mem_cons_ok t_37086 (mem_cons_ok t_115818 (mem_cons_ok t_2580 (mem_cons_ok t_81312 (mem_cons_ok t_15702 (mem_cons_ok t_55068 (mem_cons_ok t_24450 (mem_cons_ok t_63816 (mem_cons_ok t_76938 (mem_cons_ok t_116304 (mem_cons_ok t_43404 (mem_cons_ok t_82770 (mem_cons_ok t_17160 (mem_cons_ok t_95892 (mem_cons_ok t_21534 (mem_cons_ok t_100266 (mem_cons_ok t_34656 (mem_cons_ok t_74022 (mem_cons_ok t_474 (mem_cons_ok t_79206 (mem_cons_ok t_26718 (mem_cons_ok t_66084 (mem_cons_ok t_9222 (mem_cons_ok t_87954 (mem_cons_ok t_22344 (mem_cons_ok t_61710 (mem_cons_ok t_41298 (mem_cons_ok t_80664 (mem_cons_ok t_28176 (mem_cons_ok t_106908 (mem_cons_ok t_45672 (mem_cons_ok t_85038 (mem_cons_ok t_19428 (mem_cons_ok t_98160 (mem_cons_ok t_42270 (mem_cons_ok t_81636 (mem_cons_ok t_16026 (mem_cons_ok t_94758 (mem_cons_ok t_20400 (mem_cons_ok t_99132 (mem_cons_ok t_33522 (mem_cons_ok t_72888 (mem_cons_ok t_61224 (mem_cons_ok t_100590 (mem_cons_ok t_34980 (mem_cons_ok t_113712 (mem_cons_ok t_52476 (mem_cons_ok t_91842 (mem_cons_ok t_39354 (mem_cons_ok t_118086 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H4 := by
  intro n hlo hhi hr
  by_cases heq : n = 86093442
  · exact heq ▸ endpoint_86093442
  have hlt : n < 86093442 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h80 | h96 | h126 | h150
  · exact row_sound 80 (by decide) R_80 lift_80 all_80 n h80 hlo hlt
  · exact row_sound 96 (by decide) R_96 lift_96 all_96 n h96 hlo hlt
  · exact row_sound 126 (by decide) R_126 lift_126 all_126 n h126 hlo hlt
  · exact row_sound 150 (by decide) R_150 lift_150 all_150 n h150 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H4.main
