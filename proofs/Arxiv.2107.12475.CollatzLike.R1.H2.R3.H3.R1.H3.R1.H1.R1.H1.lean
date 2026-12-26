import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H1.R1.H1.
Covers classes [0, 2, 8, 20] mod 162 in (9565938, 86093442] via 256 depth-6 subtrees.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H1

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

private theorem t_0 : sub11 0 := by unfold sub11; decide +kernel
private theorem t_39366 : sub11 39366 := by unfold sub11; decide +kernel
private theorem t_52488 : sub11 52488 := by unfold sub11; decide +kernel
private theorem t_91854 : sub11 91854 := by unfold sub11; decide +kernel
private theorem t_17496 : sub11 17496 := by unfold sub11; decide +kernel
private theorem t_96228 : sub11 96228 := by unfold sub11; decide +kernel
private theorem t_30618 : sub11 30618 := by unfold sub11; decide +kernel
private theorem t_69984 : sub11 69984 := by unfold sub11; decide +kernel
private theorem t_45198 : sub11 45198 := by unfold sub11; decide +kernel
private theorem t_84564 : sub11 84564 := by unfold sub11; decide +kernel
private theorem t_32076 : sub11 32076 := by unfold sub11; decide +kernel
private theorem t_110808 : sub11 110808 := by unfold sub11; decide +kernel
private theorem t_10206 : sub11 10206 := by unfold sub11; decide +kernel
private theorem t_88938 : sub11 88938 := by unfold sub11; decide +kernel
private theorem t_23328 : sub11 23328 := by unfold sub11; decide +kernel
private theorem t_62694 : sub11 62694 := by unfold sub11; decide +kernel
private theorem t_54432 : sub11 54432 := by unfold sub11; decide +kernel
private theorem t_93798 : sub11 93798 := by unfold sub11; decide +kernel
private theorem t_28188 : sub11 28188 := by unfold sub11; decide +kernel
private theorem t_106920 : sub11 106920 := by unfold sub11; decide +kernel
private theorem t_10692 : sub11 10692 := by unfold sub11; decide +kernel
private theorem t_50058 : sub11 50058 := by unfold sub11; decide +kernel
private theorem t_76302 : sub11 76302 := by unfold sub11; decide +kernel
private theorem t_115668 : sub11 115668 := by unfold sub11; decide +kernel
private theorem t_3402 : sub11 3402 := by unfold sub11; decide +kernel
private theorem t_42768 : sub11 42768 := by unfold sub11; decide +kernel
private theorem t_69012 : sub11 69012 := by unfold sub11; decide +kernel
private theorem t_108378 : sub11 108378 := by unfold sub11; decide +kernel
private theorem t_47142 : sub11 47142 := by unfold sub11; decide +kernel
private theorem t_86508 : sub11 86508 := by unfold sub11; decide +kernel
private theorem t_20898 : sub11 20898 := by unfold sub11; decide +kernel
private theorem t_99630 : sub11 99630 := by unfold sub11; decide +kernel
private theorem t_57510 : sub11 57510 := by unfold sub11; decide +kernel
private theorem t_96876 : sub11 96876 := by unfold sub11; decide +kernel
private theorem t_31266 : sub11 31266 := by unfold sub11; decide +kernel
private theorem t_109998 : sub11 109998 := by unfold sub11; decide +kernel
private theorem t_9396 : sub11 9396 := by unfold sub11; decide +kernel
private theorem t_88128 : sub11 88128 := by unfold sub11; decide +kernel
private theorem t_35640 : sub11 35640 := by unfold sub11; decide +kernel
private theorem t_75006 : sub11 75006 := by unfold sub11; decide +kernel
private theorem t_42930 : sub11 42930 := by unfold sub11; decide +kernel
private theorem t_82296 : sub11 82296 := by unfold sub11; decide +kernel
private theorem t_16686 : sub11 16686 := by unfold sub11; decide +kernel
private theorem t_95418 : sub11 95418 := by unfold sub11; decide +kernel
private theorem t_64800 : sub11 64800 := by unfold sub11; decide +kernel
private theorem t_104166 : sub11 104166 := by unfold sub11; decide +kernel
private theorem t_38556 : sub11 38556 := by unfold sub11; decide +kernel
private theorem t_117288 : sub11 117288 := by unfold sub11; decide +kernel
private theorem t_1134 : sub11 1134 := by unfold sub11; decide +kernel
private theorem t_40500 : sub11 40500 := by unfold sub11; decide +kernel
private theorem t_53622 : sub11 53622 := by unfold sub11; decide +kernel
private theorem t_92988 : sub11 92988 := by unfold sub11; decide +kernel
private theorem t_23004 : sub11 23004 := by unfold sub11; decide +kernel
private theorem t_62370 : sub11 62370 := by unfold sub11; decide +kernel
private theorem t_75492 : sub11 75492 := by unfold sub11; decide +kernel
private theorem t_114858 : sub11 114858 := by unfold sub11; decide +kernel
private theorem t_15714 : sub11 15714 := by unfold sub11; decide +kernel
private theorem t_55080 : sub11 55080 := by unfold sub11; decide +kernel
private theorem t_68202 : sub11 68202 := by unfold sub11; decide +kernel
private theorem t_107568 : sub11 107568 := by unfold sub11; decide +kernel
private theorem t_46332 : sub11 46332 := by unfold sub11; decide +kernel
private theorem t_85698 : sub11 85698 := by unfold sub11; decide +kernel
private theorem t_33210 : sub11 33210 := by unfold sub11; decide +kernel
private theorem t_111942 : sub11 111942 := by unfold sub11; decide +kernel
private def R_0 : List ℕ := [0, 39366, 52488, 91854, 17496, 96228, 30618, 69984, 45198, 84564, 32076, 110808, 10206, 88938, 23328, 62694, 54432, 93798, 28188, 106920, 10692, 50058, 76302, 115668, 3402, 42768, 69012, 108378, 47142, 86508, 20898, 99630, 57510, 96876, 31266, 109998, 9396, 88128, 35640, 75006, 42930, 82296, 16686, 95418, 64800, 104166, 38556, 117288, 1134, 40500, 53622, 92988, 23004, 62370, 75492, 114858, 15714, 55080, 68202, 107568, 46332, 85698, 33210, 111942]
private theorem lift_0 : treeOk (fun r _ => decide (r ∈ R_0)) 6 243 162 s5 0 (powTwoMod M 8 0) = true := by unfold R_0; decide +kernel
private theorem all_0 : ∀ r ∈ R_0, sub11 r := mem_cons_ok t_0 (mem_cons_ok t_39366 (mem_cons_ok t_52488 (mem_cons_ok t_91854 (mem_cons_ok t_17496 (mem_cons_ok t_96228 (mem_cons_ok t_30618 (mem_cons_ok t_69984 (mem_cons_ok t_45198 (mem_cons_ok t_84564 (mem_cons_ok t_32076 (mem_cons_ok t_110808 (mem_cons_ok t_10206 (mem_cons_ok t_88938 (mem_cons_ok t_23328 (mem_cons_ok t_62694 (mem_cons_ok t_54432 (mem_cons_ok t_93798 (mem_cons_ok t_28188 (mem_cons_ok t_106920 (mem_cons_ok t_10692 (mem_cons_ok t_50058 (mem_cons_ok t_76302 (mem_cons_ok t_115668 (mem_cons_ok t_3402 (mem_cons_ok t_42768 (mem_cons_ok t_69012 (mem_cons_ok t_108378 (mem_cons_ok t_47142 (mem_cons_ok t_86508 (mem_cons_ok t_20898 (mem_cons_ok t_99630 (mem_cons_ok t_57510 (mem_cons_ok t_96876 (mem_cons_ok t_31266 (mem_cons_ok t_109998 (mem_cons_ok t_9396 (mem_cons_ok t_88128 (mem_cons_ok t_35640 (mem_cons_ok t_75006 (mem_cons_ok t_42930 (mem_cons_ok t_82296 (mem_cons_ok t_16686 (mem_cons_ok t_95418 (mem_cons_ok t_64800 (mem_cons_ok t_104166 (mem_cons_ok t_38556 (mem_cons_ok t_117288 (mem_cons_ok t_1134 (mem_cons_ok t_40500 (mem_cons_ok t_53622 (mem_cons_ok t_92988 (mem_cons_ok t_23004 (mem_cons_ok t_62370 (mem_cons_ok t_75492 (mem_cons_ok t_114858 (mem_cons_ok t_15714 (mem_cons_ok t_55080 (mem_cons_ok t_68202 (mem_cons_ok t_107568 (mem_cons_ok t_46332 (mem_cons_ok t_85698 (mem_cons_ok t_33210 (mem_cons_ok t_111942 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_2 : sub11 2 := by unfold sub11; decide +kernel
private theorem t_39368 : sub11 39368 := by unfold sub11; decide +kernel
private theorem t_13124 : sub11 13124 := by unfold sub11; decide +kernel
private theorem t_52490 : sub11 52490 := by unfold sub11; decide +kernel
private theorem t_4376 : sub11 4376 := by unfold sub11; decide +kernel
private theorem t_83108 : sub11 83108 := by unfold sub11; decide +kernel
private theorem t_17498 : sub11 17498 := by unfold sub11; decide +kernel
private theorem t_96230 : sub11 96230 := by unfold sub11; decide +kernel
private theorem t_40826 : sub11 40826 := by unfold sub11; decide +kernel
private theorem t_80192 : sub11 80192 := by unfold sub11; decide +kernel
private theorem t_27704 : sub11 27704 := by unfold sub11; decide +kernel
private theorem t_67070 : sub11 67070 := by unfold sub11; decide +kernel
private theorem t_5834 : sub11 5834 := by unfold sub11; decide +kernel
private theorem t_45200 : sub11 45200 := by unfold sub11; decide +kernel
private theorem t_32078 : sub11 32078 := by unfold sub11; decide +kernel
private theorem t_110810 : sub11 110810 := by unfold sub11; decide +kernel
private theorem t_13610 : sub11 13610 := by unfold sub11; decide +kernel
private theorem t_52976 : sub11 52976 := by unfold sub11; decide +kernel
private theorem t_26732 : sub11 26732 := by unfold sub11; decide +kernel
private theorem t_66098 : sub11 66098 := by unfold sub11; decide +kernel
private theorem t_48602 : sub11 48602 := by unfold sub11; decide +kernel
private theorem t_87968 : sub11 87968 := by unfold sub11; decide +kernel
private theorem t_61724 : sub11 61724 := by unfold sub11; decide +kernel
private theorem t_101090 : sub11 101090 := by unfold sub11; decide +kernel
private theorem t_41312 : sub11 41312 := by unfold sub11; decide +kernel
private theorem t_80678 : sub11 80678 := by unfold sub11; decide +kernel
private theorem t_54434 : sub11 54434 := by unfold sub11; decide +kernel
private theorem t_93800 : sub11 93800 := by unfold sub11; decide +kernel
private theorem t_10694 : sub11 10694 := by unfold sub11; decide +kernel
private theorem t_89426 : sub11 89426 := by unfold sub11; decide +kernel
private theorem t_76304 : sub11 76304 := by unfold sub11; decide +kernel
private theorem t_115670 : sub11 115670 := by unfold sub11; decide +kernel
private theorem t_43904 : sub11 43904 := by unfold sub11; decide +kernel
private theorem t_83270 : sub11 83270 := by unfold sub11; decide +kernel
private theorem t_57026 : sub11 57026 := by unfold sub11; decide +kernel
private theorem t_96392 : sub11 96392 := by unfold sub11; decide +kernel
private theorem t_8912 : sub11 8912 := by unfold sub11; decide +kernel
private theorem t_48278 : sub11 48278 := by unfold sub11; decide +kernel
private theorem t_22034 : sub11 22034 := by unfold sub11; decide +kernel
private theorem t_61400 : sub11 61400 := by unfold sub11; decide +kernel
private theorem t_16202 : sub11 16202 := by unfold sub11; decide +kernel
private theorem t_55568 : sub11 55568 := by unfold sub11; decide +kernel
private theorem t_29324 : sub11 29324 := by unfold sub11; decide +kernel
private theorem t_68690 : sub11 68690 := by unfold sub11; decide +kernel
private theorem t_20576 : sub11 20576 := by unfold sub11; decide +kernel
private theorem t_99308 : sub11 99308 := by unfold sub11; decide +kernel
private theorem t_33698 : sub11 33698 := by unfold sub11; decide +kernel
private theorem t_112430 : sub11 112430 := by unfold sub11; decide +kernel
private theorem t_13772 : sub11 13772 := by unfold sub11; decide +kernel
private theorem t_92504 : sub11 92504 := by unfold sub11; decide +kernel
private theorem t_26894 : sub11 26894 := by unfold sub11; decide +kernel
private theorem t_105626 : sub11 105626 := by unfold sub11; decide +kernel
private theorem t_57512 : sub11 57512 := by unfold sub11; decide +kernel
private theorem t_96878 : sub11 96878 := by unfold sub11; decide +kernel
private theorem t_70634 : sub11 70634 := by unfold sub11; decide +kernel
private theorem t_110000 : sub11 110000 := by unfold sub11; decide +kernel
private theorem t_42932 : sub11 42932 := by unfold sub11; decide +kernel
private theorem t_82298 : sub11 82298 := by unfold sub11; decide +kernel
private theorem t_29810 : sub11 29810 := by unfold sub11; decide +kernel
private theorem t_69176 : sub11 69176 := by unfold sub11; decide +kernel
private theorem t_64802 : sub11 64802 := by unfold sub11; decide +kernel
private theorem t_104168 : sub11 104168 := by unfold sub11; decide +kernel
private theorem t_77924 : sub11 77924 := by unfold sub11; decide +kernel
private theorem t_117290 : sub11 117290 := by unfold sub11; decide +kernel
private def R_2 : List ℕ := [2, 39368, 13124, 52490, 4376, 83108, 17498, 96230, 40826, 80192, 27704, 67070, 5834, 45200, 32078, 110810, 13610, 52976, 26732, 66098, 48602, 87968, 61724, 101090, 41312, 80678, 54434, 93800, 10694, 89426, 76304, 115670, 43904, 83270, 57026, 96392, 8912, 48278, 22034, 61400, 16202, 55568, 29324, 68690, 20576, 99308, 33698, 112430, 13772, 92504, 26894, 105626, 57512, 96878, 70634, 110000, 42932, 82298, 29810, 69176, 64802, 104168, 77924, 117290]
private theorem lift_2 : treeOk (fun r _ => decide (r ∈ R_2)) 6 243 162 s5 2 (powTwoMod M 8 2) = true := by unfold R_2; decide +kernel
private theorem all_2 : ∀ r ∈ R_2, sub11 r := mem_cons_ok t_2 (mem_cons_ok t_39368 (mem_cons_ok t_13124 (mem_cons_ok t_52490 (mem_cons_ok t_4376 (mem_cons_ok t_83108 (mem_cons_ok t_17498 (mem_cons_ok t_96230 (mem_cons_ok t_40826 (mem_cons_ok t_80192 (mem_cons_ok t_27704 (mem_cons_ok t_67070 (mem_cons_ok t_5834 (mem_cons_ok t_45200 (mem_cons_ok t_32078 (mem_cons_ok t_110810 (mem_cons_ok t_13610 (mem_cons_ok t_52976 (mem_cons_ok t_26732 (mem_cons_ok t_66098 (mem_cons_ok t_48602 (mem_cons_ok t_87968 (mem_cons_ok t_61724 (mem_cons_ok t_101090 (mem_cons_ok t_41312 (mem_cons_ok t_80678 (mem_cons_ok t_54434 (mem_cons_ok t_93800 (mem_cons_ok t_10694 (mem_cons_ok t_89426 (mem_cons_ok t_76304 (mem_cons_ok t_115670 (mem_cons_ok t_43904 (mem_cons_ok t_83270 (mem_cons_ok t_57026 (mem_cons_ok t_96392 (mem_cons_ok t_8912 (mem_cons_ok t_48278 (mem_cons_ok t_22034 (mem_cons_ok t_61400 (mem_cons_ok t_16202 (mem_cons_ok t_55568 (mem_cons_ok t_29324 (mem_cons_ok t_68690 (mem_cons_ok t_20576 (mem_cons_ok t_99308 (mem_cons_ok t_33698 (mem_cons_ok t_112430 (mem_cons_ok t_13772 (mem_cons_ok t_92504 (mem_cons_ok t_26894 (mem_cons_ok t_105626 (mem_cons_ok t_57512 (mem_cons_ok t_96878 (mem_cons_ok t_70634 (mem_cons_ok t_110000 (mem_cons_ok t_42932 (mem_cons_ok t_82298 (mem_cons_ok t_29810 (mem_cons_ok t_69176 (mem_cons_ok t_64802 (mem_cons_ok t_104168 (mem_cons_ok t_77924 (mem_cons_ok t_117290 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_8 : sub11 8 := by unfold sub11; decide +kernel
private theorem t_39374 : sub11 39374 := by unfold sub11; decide +kernel
private theorem t_13130 : sub11 13130 := by unfold sub11; decide +kernel
private theorem t_52496 : sub11 52496 := by unfold sub11; decide +kernel
private theorem t_43748 : sub11 43748 := by unfold sub11; decide +kernel
private theorem t_83114 : sub11 83114 := by unfold sub11; decide +kernel
private theorem t_56870 : sub11 56870 := by unfold sub11; decide +kernel
private theorem t_96236 : sub11 96236 := by unfold sub11; decide +kernel
private theorem t_53954 : sub11 53954 := by unfold sub11; decide +kernel
private theorem t_93320 : sub11 93320 := by unfold sub11; decide +kernel
private theorem t_67076 : sub11 67076 := by unfold sub11; decide +kernel
private theorem t_106442 : sub11 106442 := by unfold sub11; decide +kernel
private theorem t_18962 : sub11 18962 := by unfold sub11; decide +kernel
private theorem t_97694 : sub11 97694 := by unfold sub11; decide +kernel
private theorem t_32084 : sub11 32084 := by unfold sub11; decide +kernel
private theorem t_110816 : sub11 110816 := by unfold sub11; decide +kernel
private theorem t_17990 : sub11 17990 := by unfold sub11; decide +kernel
private theorem t_96722 : sub11 96722 := by unfold sub11; decide +kernel
private theorem t_31112 : sub11 31112 := by unfold sub11; decide +kernel
private theorem t_109844 : sub11 109844 := by unfold sub11; decide +kernel
private theorem t_22364 : sub11 22364 := by unfold sub11; decide +kernel
private theorem t_61730 : sub11 61730 := by unfold sub11; decide +kernel
private theorem t_35486 : sub11 35486 := by unfold sub11; decide +kernel
private theorem t_74852 : sub11 74852 := by unfold sub11; decide +kernel
private theorem t_45692 : sub11 45692 := by unfold sub11; decide +kernel
private theorem t_85058 : sub11 85058 := by unfold sub11; decide +kernel
private theorem t_32570 : sub11 32570 := by unfold sub11; decide +kernel
private theorem t_71936 : sub11 71936 := by unfold sub11; decide +kernel
private theorem t_10700 : sub11 10700 := by unfold sub11; decide +kernel
private theorem t_89432 : sub11 89432 := by unfold sub11; decide +kernel
private theorem t_76310 : sub11 76310 := by unfold sub11; decide +kernel
private theorem t_115676 : sub11 115676 := by unfold sub11; decide +kernel
private theorem t_332 : sub11 332 := by unfold sub11; decide +kernel
private theorem t_39698 : sub11 39698 := by unfold sub11; decide +kernel
private theorem t_13454 : sub11 13454 := by unfold sub11; decide +kernel
private theorem t_52820 : sub11 52820 := by unfold sub11; decide +kernel
private theorem t_44072 : sub11 44072 := by unfold sub11; decide +kernel
private theorem t_83438 : sub11 83438 := by unfold sub11; decide +kernel
private theorem t_57194 : sub11 57194 := by unfold sub11; decide +kernel
private theorem t_96560 : sub11 96560 := by unfold sub11; decide +kernel
private theorem t_3248 : sub11 3248 := by unfold sub11; decide +kernel
private theorem t_42614 : sub11 42614 := by unfold sub11; decide +kernel
private theorem t_29492 : sub11 29492 := by unfold sub11; decide +kernel
private theorem t_108224 : sub11 108224 := by unfold sub11; decide +kernel
private theorem t_64484 : sub11 64484 := by unfold sub11; decide +kernel
private theorem t_103850 : sub11 103850 := by unfold sub11; decide +kernel
private theorem t_77606 : sub11 77606 := by unfold sub11; decide +kernel
private theorem t_116972 : sub11 116972 := by unfold sub11; decide +kernel
private theorem t_7136 : sub11 7136 := by unfold sub11; decide +kernel
private theorem t_85868 : sub11 85868 := by unfold sub11; decide +kernel
private theorem t_20258 : sub11 20258 := by unfold sub11; decide +kernel
private theorem t_98990 : sub11 98990 := by unfold sub11; decide +kernel
private theorem t_11510 : sub11 11510 := by unfold sub11; decide +kernel
private theorem t_50876 : sub11 50876 := by unfold sub11; decide +kernel
private theorem t_24632 : sub11 24632 := by unfold sub11; decide +kernel
private theorem t_63998 : sub11 63998 := by unfold sub11; decide +kernel
private theorem t_21716 : sub11 21716 := by unfold sub11; decide +kernel
private theorem t_61082 : sub11 61082 := by unfold sub11; decide +kernel
private theorem t_34838 : sub11 34838 := by unfold sub11; decide +kernel
private theorem t_74204 : sub11 74204 := by unfold sub11; decide +kernel
private theorem t_65456 : sub11 65456 := by unfold sub11; decide +kernel
private theorem t_104822 : sub11 104822 := by unfold sub11; decide +kernel
private theorem t_78578 : sub11 78578 := by unfold sub11; decide +kernel
private theorem t_117944 : sub11 117944 := by unfold sub11; decide +kernel
private def R_8 : List ℕ := [8, 39374, 13130, 52496, 43748, 83114, 56870, 96236, 53954, 93320, 67076, 106442, 18962, 97694, 32084, 110816, 17990, 96722, 31112, 109844, 22364, 61730, 35486, 74852, 45692, 85058, 32570, 71936, 10700, 89432, 76310, 115676, 332, 39698, 13454, 52820, 44072, 83438, 57194, 96560, 3248, 42614, 29492, 108224, 64484, 103850, 77606, 116972, 7136, 85868, 20258, 98990, 11510, 50876, 24632, 63998, 21716, 61082, 34838, 74204, 65456, 104822, 78578, 117944]
private theorem lift_8 : treeOk (fun r _ => decide (r ∈ R_8)) 6 243 162 s5 8 (powTwoMod M 8 8) = true := by unfold R_8; decide +kernel
private theorem all_8 : ∀ r ∈ R_8, sub11 r := mem_cons_ok t_8 (mem_cons_ok t_39374 (mem_cons_ok t_13130 (mem_cons_ok t_52496 (mem_cons_ok t_43748 (mem_cons_ok t_83114 (mem_cons_ok t_56870 (mem_cons_ok t_96236 (mem_cons_ok t_53954 (mem_cons_ok t_93320 (mem_cons_ok t_67076 (mem_cons_ok t_106442 (mem_cons_ok t_18962 (mem_cons_ok t_97694 (mem_cons_ok t_32084 (mem_cons_ok t_110816 (mem_cons_ok t_17990 (mem_cons_ok t_96722 (mem_cons_ok t_31112 (mem_cons_ok t_109844 (mem_cons_ok t_22364 (mem_cons_ok t_61730 (mem_cons_ok t_35486 (mem_cons_ok t_74852 (mem_cons_ok t_45692 (mem_cons_ok t_85058 (mem_cons_ok t_32570 (mem_cons_ok t_71936 (mem_cons_ok t_10700 (mem_cons_ok t_89432 (mem_cons_ok t_76310 (mem_cons_ok t_115676 (mem_cons_ok t_332 (mem_cons_ok t_39698 (mem_cons_ok t_13454 (mem_cons_ok t_52820 (mem_cons_ok t_44072 (mem_cons_ok t_83438 (mem_cons_ok t_57194 (mem_cons_ok t_96560 (mem_cons_ok t_3248 (mem_cons_ok t_42614 (mem_cons_ok t_29492 (mem_cons_ok t_108224 (mem_cons_ok t_64484 (mem_cons_ok t_103850 (mem_cons_ok t_77606 (mem_cons_ok t_116972 (mem_cons_ok t_7136 (mem_cons_ok t_85868 (mem_cons_ok t_20258 (mem_cons_ok t_98990 (mem_cons_ok t_11510 (mem_cons_ok t_50876 (mem_cons_ok t_24632 (mem_cons_ok t_63998 (mem_cons_ok t_21716 (mem_cons_ok t_61082 (mem_cons_ok t_34838 (mem_cons_ok t_74204 (mem_cons_ok t_65456 (mem_cons_ok t_104822 (mem_cons_ok t_78578 (mem_cons_ok t_117944 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_1478 : sub11 1478 := by unfold sub11; decide +kernel
private theorem t_40844 : sub11 40844 := by unfold sub11; decide +kernel
private theorem t_14600 : sub11 14600 := by unfold sub11; decide +kernel
private theorem t_53966 : sub11 53966 := by unfold sub11; decide +kernel
private theorem t_49592 : sub11 49592 := by unfold sub11; decide +kernel
private theorem t_88958 : sub11 88958 := by unfold sub11; decide +kernel
private theorem t_36470 : sub11 36470 := by unfold sub11; decide +kernel
private theorem t_75836 : sub11 75836 := by unfold sub11; decide +kernel
private theorem t_2936 : sub11 2936 := by unfold sub11; decide +kernel
private theorem t_42302 : sub11 42302 := by unfold sub11; decide +kernel
private theorem t_29180 : sub11 29180 := by unfold sub11; decide +kernel
private theorem t_107912 : sub11 107912 := by unfold sub11; decide +kernel
private theorem t_24806 : sub11 24806 := by unfold sub11; decide +kernel
private theorem t_64172 : sub11 64172 := by unfold sub11; decide +kernel
private theorem t_37928 : sub11 37928 := by unfold sub11; decide +kernel
private theorem t_77294 : sub11 77294 := by unfold sub11; decide +kernel
private theorem t_992 : sub11 992 := by unfold sub11; decide +kernel
private theorem t_79724 : sub11 79724 := by unfold sub11; decide +kernel
private theorem t_14114 : sub11 14114 := by unfold sub11; decide +kernel
private theorem t_92846 : sub11 92846 := by unfold sub11; decide +kernel
private theorem t_44732 : sub11 44732 := by unfold sub11; decide +kernel
private theorem t_84098 : sub11 84098 := by unfold sub11; decide +kernel
private theorem t_57854 : sub11 57854 := by unfold sub11; decide +kernel
private theorem t_97220 : sub11 97220 := by unfold sub11; decide +kernel
private theorem t_2450 : sub11 2450 := by unfold sub11; decide +kernel
private theorem t_81182 : sub11 81182 := by unfold sub11; decide +kernel
private theorem t_68060 : sub11 68060 := by unfold sub11; decide +kernel
private theorem t_107426 : sub11 107426 := by unfold sub11; decide +kernel
private theorem t_46190 : sub11 46190 := by unfold sub11; decide +kernel
private theorem t_85556 : sub11 85556 := by unfold sub11; decide +kernel
private theorem t_33068 : sub11 33068 := by unfold sub11; decide +kernel
private theorem t_72434 : sub11 72434 := by unfold sub11; decide +kernel
private theorem t_54776 : sub11 54776 := by unfold sub11; decide +kernel
private theorem t_94142 : sub11 94142 := by unfold sub11; decide +kernel
private theorem t_67898 : sub11 67898 := by unfold sub11; decide +kernel
private theorem t_107264 : sub11 107264 := by unfold sub11; decide +kernel
private theorem t_19784 : sub11 19784 := by unfold sub11; decide +kernel
private theorem t_59150 : sub11 59150 := by unfold sub11; decide +kernel
private theorem t_32906 : sub11 32906 := by unfold sub11; decide +kernel
private theorem t_72272 : sub11 72272 := by unfold sub11; decide +kernel
private theorem t_43112 : sub11 43112 := by unfold sub11; decide +kernel
private theorem t_82478 : sub11 82478 := by unfold sub11; decide +kernel
private theorem t_56234 : sub11 56234 := by unfold sub11; decide +kernel
private theorem t_95600 : sub11 95600 := by unfold sub11; decide +kernel
private theorem t_8120 : sub11 8120 := by unfold sub11; decide +kernel
private theorem t_47486 : sub11 47486 := by unfold sub11; decide +kernel
private theorem t_21242 : sub11 21242 := by unfold sub11; decide +kernel
private theorem t_60608 : sub11 60608 := by unfold sub11; decide +kernel
private theorem t_15896 : sub11 15896 := by unfold sub11; decide +kernel
private theorem t_94628 : sub11 94628 := by unfold sub11; decide +kernel
private theorem t_29018 : sub11 29018 := by unfold sub11; decide +kernel
private theorem t_107750 : sub11 107750 := by unfold sub11; decide +kernel
private theorem t_11522 : sub11 11522 := by unfold sub11; decide +kernel
private theorem t_50888 : sub11 50888 := by unfold sub11; decide +kernel
private theorem t_24644 : sub11 24644 := by unfold sub11; decide +kernel
private theorem t_64010 : sub11 64010 := by unfold sub11; decide +kernel
private theorem t_4232 : sub11 4232 := by unfold sub11; decide +kernel
private theorem t_82964 : sub11 82964 := by unfold sub11; decide +kernel
private theorem t_17354 : sub11 17354 := by unfold sub11; decide +kernel
private theorem t_96086 : sub11 96086 := by unfold sub11; decide +kernel
private theorem t_12980 : sub11 12980 := by unfold sub11; decide +kernel
private theorem t_52346 : sub11 52346 := by unfold sub11; decide +kernel
private theorem t_39224 : sub11 39224 := by unfold sub11; decide +kernel
private theorem t_117956 : sub11 117956 := by unfold sub11; decide +kernel
private def R_20 : List ℕ := [1478, 40844, 14600, 53966, 49592, 88958, 36470, 75836, 2936, 42302, 29180, 107912, 24806, 64172, 37928, 77294, 992, 79724, 14114, 92846, 44732, 84098, 57854, 97220, 2450, 81182, 68060, 107426, 46190, 85556, 33068, 72434, 54776, 94142, 67898, 107264, 19784, 59150, 32906, 72272, 43112, 82478, 56234, 95600, 8120, 47486, 21242, 60608, 15896, 94628, 29018, 107750, 11522, 50888, 24644, 64010, 4232, 82964, 17354, 96086, 12980, 52346, 39224, 117956]
private theorem lift_20 : treeOk (fun r _ => decide (r ∈ R_20)) 6 243 162 s5 20 (powTwoMod M 8 20) = true := by unfold R_20; decide +kernel
private theorem all_20 : ∀ r ∈ R_20, sub11 r := mem_cons_ok t_1478 (mem_cons_ok t_40844 (mem_cons_ok t_14600 (mem_cons_ok t_53966 (mem_cons_ok t_49592 (mem_cons_ok t_88958 (mem_cons_ok t_36470 (mem_cons_ok t_75836 (mem_cons_ok t_2936 (mem_cons_ok t_42302 (mem_cons_ok t_29180 (mem_cons_ok t_107912 (mem_cons_ok t_24806 (mem_cons_ok t_64172 (mem_cons_ok t_37928 (mem_cons_ok t_77294 (mem_cons_ok t_992 (mem_cons_ok t_79724 (mem_cons_ok t_14114 (mem_cons_ok t_92846 (mem_cons_ok t_44732 (mem_cons_ok t_84098 (mem_cons_ok t_57854 (mem_cons_ok t_97220 (mem_cons_ok t_2450 (mem_cons_ok t_81182 (mem_cons_ok t_68060 (mem_cons_ok t_107426 (mem_cons_ok t_46190 (mem_cons_ok t_85556 (mem_cons_ok t_33068 (mem_cons_ok t_72434 (mem_cons_ok t_54776 (mem_cons_ok t_94142 (mem_cons_ok t_67898 (mem_cons_ok t_107264 (mem_cons_ok t_19784 (mem_cons_ok t_59150 (mem_cons_ok t_32906 (mem_cons_ok t_72272 (mem_cons_ok t_43112 (mem_cons_ok t_82478 (mem_cons_ok t_56234 (mem_cons_ok t_95600 (mem_cons_ok t_8120 (mem_cons_ok t_47486 (mem_cons_ok t_21242 (mem_cons_ok t_60608 (mem_cons_ok t_15896 (mem_cons_ok t_94628 (mem_cons_ok t_29018 (mem_cons_ok t_107750 (mem_cons_ok t_11522 (mem_cons_ok t_50888 (mem_cons_ok t_24644 (mem_cons_ok t_64010 (mem_cons_ok t_4232 (mem_cons_ok t_82964 (mem_cons_ok t_17354 (mem_cons_ok t_96086 (mem_cons_ok t_12980 (mem_cons_ok t_52346 (mem_cons_ok t_39224 (mem_cons_ok t_117956 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H1 := by
  intro n hlo hhi hr
  by_cases heq : n = 86093442
  · exact heq ▸ endpoint_86093442
  have hlt : n < 86093442 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h0 | h2 | h8 | h20
  · exact row_sound 0 (by decide) R_0 lift_0 all_0 n h0 hlo hlt
  · exact row_sound 2 (by decide) R_2 lift_2 all_2 n h2 hlo hlt
  · exact row_sound 8 (by decide) R_8 lift_8 all_8 n h8 hlo hlt
  · exact row_sound 20 (by decide) R_20 lift_20 all_20 n h20 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H1.main
