import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H1.R1.H2.
Covers classes [24, 26, 54, 56] mod 162 in (9565938, 86093442] via 256 depth-6 subtrees.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H2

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

private theorem t_39390 : sub11 39390 := by unfold sub11; decide +kernel
private theorem t_78756 : sub11 78756 := by unfold sub11; decide +kernel
private theorem t_13146 : sub11 13146 := by unfold sub11; decide +kernel
private theorem t_91878 : sub11 91878 := by unfold sub11; decide +kernel
private theorem t_21894 : sub11 21894 := by unfold sub11; decide +kernel
private theorem t_100626 : sub11 100626 := by unfold sub11; decide +kernel
private theorem t_35016 : sub11 35016 := by unfold sub11; decide +kernel
private theorem t_74382 : sub11 74382 := by unfold sub11; decide +kernel
private theorem t_40848 : sub11 40848 := by unfold sub11; decide +kernel
private theorem t_80214 : sub11 80214 := by unfold sub11; decide +kernel
private theorem t_14604 : sub11 14604 := by unfold sub11; decide +kernel
private theorem t_93336 : sub11 93336 := by unfold sub11; decide +kernel
private theorem t_18978 : sub11 18978 := by unfold sub11; decide +kernel
private theorem t_97710 : sub11 97710 := by unfold sub11; decide +kernel
private theorem t_32100 : sub11 32100 := by unfold sub11; decide +kernel
private theorem t_71466 : sub11 71466 := by unfold sub11; decide +kernel
private theorem t_2454 : sub11 2454 := by unfold sub11; decide +kernel
private theorem t_81186 : sub11 81186 := by unfold sub11; decide +kernel
private theorem t_15576 : sub11 15576 := by unfold sub11; decide +kernel
private theorem t_54942 : sub11 54942 := by unfold sub11; decide +kernel
private theorem t_19950 : sub11 19950 := by unfold sub11; decide +kernel
private theorem t_59316 : sub11 59316 := by unfold sub11; decide +kernel
private theorem t_72438 : sub11 72438 := by unfold sub11; decide +kernel
private theorem t_111804 : sub11 111804 := by unfold sub11; decide +kernel
private theorem t_21408 : sub11 21408 := by unfold sub11; decide +kernel
private theorem t_60774 : sub11 60774 := by unfold sub11; decide +kernel
private theorem t_73896 : sub11 73896 := by unfold sub11; decide +kernel
private theorem t_113262 : sub11 113262 := by unfold sub11; decide +kernel
private theorem t_12660 : sub11 12660 := by unfold sub11; decide +kernel
private theorem t_52026 : sub11 52026 := by unfold sub11; decide +kernel
private theorem t_78270 : sub11 78270 := by unfold sub11; decide +kernel
private theorem t_117636 : sub11 117636 := by unfold sub11; decide +kernel
private theorem t_186 : sub11 186 := by unfold sub11; decide +kernel
private theorem t_78918 : sub11 78918 := by unfold sub11; decide +kernel
private theorem t_26430 : sub11 26430 := by unfold sub11; decide +kernel
private theorem t_65796 : sub11 65796 := by unfold sub11; decide +kernel
private theorem t_8934 : sub11 8934 := by unfold sub11; decide +kernel
private theorem t_87666 : sub11 87666 := by unfold sub11; decide +kernel
private theorem t_22056 : sub11 22056 := by unfold sub11; decide +kernel
private theorem t_61422 : sub11 61422 := by unfold sub11; decide +kernel
private theorem t_1644 : sub11 1644 := by unfold sub11; decide +kernel
private theorem t_80376 : sub11 80376 := by unfold sub11; decide +kernel
private theorem t_27888 : sub11 27888 := by unfold sub11; decide +kernel
private theorem t_67254 : sub11 67254 := by unfold sub11; decide +kernel
private theorem t_6018 : sub11 6018 := by unfold sub11; decide +kernel
private theorem t_84750 : sub11 84750 := by unfold sub11; decide +kernel
private theorem t_19140 : sub11 19140 := by unfold sub11; decide +kernel
private theorem t_58506 : sub11 58506 := by unfold sub11; decide +kernel
private theorem t_41496 : sub11 41496 := by unfold sub11; decide +kernel
private theorem t_80862 : sub11 80862 := by unfold sub11; decide +kernel
private theorem t_28374 : sub11 28374 := by unfold sub11; decide +kernel
private theorem t_107106 : sub11 107106 := by unfold sub11; decide +kernel
private theorem t_45870 : sub11 45870 := by unfold sub11; decide +kernel
private theorem t_85236 : sub11 85236 := by unfold sub11; decide +kernel
private theorem t_19626 : sub11 19626 := by unfold sub11; decide +kernel
private theorem t_98358 : sub11 98358 := by unfold sub11; decide +kernel
private theorem t_47328 : sub11 47328 := by unfold sub11; decide +kernel
private theorem t_86694 : sub11 86694 := by unfold sub11; decide +kernel
private theorem t_21084 : sub11 21084 := by unfold sub11; decide +kernel
private theorem t_99816 : sub11 99816 := by unfold sub11; decide +kernel
private theorem t_25458 : sub11 25458 := by unfold sub11; decide +kernel
private theorem t_104190 : sub11 104190 := by unfold sub11; decide +kernel
private theorem t_38580 : sub11 38580 := by unfold sub11; decide +kernel
private theorem t_77946 : sub11 77946 := by unfold sub11; decide +kernel
private def R_24 : List ℕ := [39390, 78756, 13146, 91878, 21894, 100626, 35016, 74382, 40848, 80214, 14604, 93336, 18978, 97710, 32100, 71466, 2454, 81186, 15576, 54942, 19950, 59316, 72438, 111804, 21408, 60774, 73896, 113262, 12660, 52026, 78270, 117636, 186, 78918, 26430, 65796, 8934, 87666, 22056, 61422, 1644, 80376, 27888, 67254, 6018, 84750, 19140, 58506, 41496, 80862, 28374, 107106, 45870, 85236, 19626, 98358, 47328, 86694, 21084, 99816, 25458, 104190, 38580, 77946]
private theorem lift_24 : treeOk (fun r _ => decide (r ∈ R_24)) 6 243 162 s5 24 (powTwoMod M 8 24) = true := by unfold R_24; decide +kernel
private theorem all_24 : ∀ r ∈ R_24, sub11 r := mem_cons_ok t_39390 (mem_cons_ok t_78756 (mem_cons_ok t_13146 (mem_cons_ok t_91878 (mem_cons_ok t_21894 (mem_cons_ok t_100626 (mem_cons_ok t_35016 (mem_cons_ok t_74382 (mem_cons_ok t_40848 (mem_cons_ok t_80214 (mem_cons_ok t_14604 (mem_cons_ok t_93336 (mem_cons_ok t_18978 (mem_cons_ok t_97710 (mem_cons_ok t_32100 (mem_cons_ok t_71466 (mem_cons_ok t_2454 (mem_cons_ok t_81186 (mem_cons_ok t_15576 (mem_cons_ok t_54942 (mem_cons_ok t_19950 (mem_cons_ok t_59316 (mem_cons_ok t_72438 (mem_cons_ok t_111804 (mem_cons_ok t_21408 (mem_cons_ok t_60774 (mem_cons_ok t_73896 (mem_cons_ok t_113262 (mem_cons_ok t_12660 (mem_cons_ok t_52026 (mem_cons_ok t_78270 (mem_cons_ok t_117636 (mem_cons_ok t_186 (mem_cons_ok t_78918 (mem_cons_ok t_26430 (mem_cons_ok t_65796 (mem_cons_ok t_8934 (mem_cons_ok t_87666 (mem_cons_ok t_22056 (mem_cons_ok t_61422 (mem_cons_ok t_1644 (mem_cons_ok t_80376 (mem_cons_ok t_27888 (mem_cons_ok t_67254 (mem_cons_ok t_6018 (mem_cons_ok t_84750 (mem_cons_ok t_19140 (mem_cons_ok t_58506 (mem_cons_ok t_41496 (mem_cons_ok t_80862 (mem_cons_ok t_28374 (mem_cons_ok t_107106 (mem_cons_ok t_45870 (mem_cons_ok t_85236 (mem_cons_ok t_19626 (mem_cons_ok t_98358 (mem_cons_ok t_47328 (mem_cons_ok t_86694 (mem_cons_ok t_21084 (mem_cons_ok t_99816 (mem_cons_ok t_25458 (mem_cons_ok t_104190 (mem_cons_ok t_38580 (mem_cons_ok t_77946 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_39392 : sub11 39392 := by unfold sub11; decide +kernel
private theorem t_78758 : sub11 78758 := by unfold sub11; decide +kernel
private theorem t_26270 : sub11 26270 := by unfold sub11; decide +kernel
private theorem t_65636 : sub11 65636 := by unfold sub11; decide +kernel
private theorem t_21896 : sub11 21896 := by unfold sub11; decide +kernel
private theorem t_100628 : sub11 100628 := by unfold sub11; decide +kernel
private theorem t_35018 : sub11 35018 := by unfold sub11; decide +kernel
private theorem t_113750 : sub11 113750 := by unfold sub11; decide +kernel
private theorem t_7316 : sub11 7316 := by unfold sub11; decide +kernel
private theorem t_86048 : sub11 86048 := by unfold sub11; decide +kernel
private theorem t_20438 : sub11 20438 := by unfold sub11; decide +kernel
private theorem t_99170 : sub11 99170 := by unfold sub11; decide +kernel
private theorem t_11690 : sub11 11690 := by unfold sub11; decide +kernel
private theorem t_51056 : sub11 51056 := by unfold sub11; decide +kernel
private theorem t_24812 : sub11 24812 := by unfold sub11; decide +kernel
private theorem t_64178 : sub11 64178 := by unfold sub11; decide +kernel
private theorem t_2456 : sub11 2456 := by unfold sub11; decide +kernel
private theorem t_81188 : sub11 81188 := by unfold sub11; decide +kernel
private theorem t_15578 : sub11 15578 := by unfold sub11; decide +kernel
private theorem t_94310 : sub11 94310 := by unfold sub11; decide +kernel
private theorem t_6830 : sub11 6830 := by unfold sub11; decide +kernel
private theorem t_46196 : sub11 46196 := by unfold sub11; decide +kernel
private theorem t_19952 : sub11 19952 := by unfold sub11; decide +kernel
private theorem t_59318 : sub11 59318 := by unfold sub11; decide +kernel
private theorem t_17036 : sub11 17036 := by unfold sub11; decide +kernel
private theorem t_95768 : sub11 95768 := by unfold sub11; decide +kernel
private theorem t_30158 : sub11 30158 := by unfold sub11; decide +kernel
private theorem t_108890 : sub11 108890 := by unfold sub11; decide +kernel
private theorem t_21410 : sub11 21410 := by unfold sub11; decide +kernel
private theorem t_60776 : sub11 60776 := by unfold sub11; decide +kernel
private theorem t_34532 : sub11 34532 := by unfold sub11; decide +kernel
private theorem t_73898 : sub11 73898 := by unfold sub11; decide +kernel
private theorem t_13310 : sub11 13310 := by unfold sub11; decide +kernel
private theorem t_52676 : sub11 52676 := by unfold sub11; decide +kernel
private theorem t_26432 : sub11 26432 := by unfold sub11; decide +kernel
private theorem t_65798 : sub11 65798 := by unfold sub11; decide +kernel
private theorem t_8936 : sub11 8936 := by unfold sub11; decide +kernel
private theorem t_87668 : sub11 87668 := by unfold sub11; decide +kernel
private theorem t_22058 : sub11 22058 := by unfold sub11; decide +kernel
private theorem t_100790 : sub11 100790 := by unfold sub11; decide +kernel
private theorem t_41012 : sub11 41012 := by unfold sub11; decide +kernel
private theorem t_80378 : sub11 80378 := by unfold sub11; decide +kernel
private theorem t_27890 : sub11 27890 := by unfold sub11; decide +kernel
private theorem t_67256 : sub11 67256 := by unfold sub11; decide +kernel
private theorem t_23516 : sub11 23516 := by unfold sub11; decide +kernel
private theorem t_102248 : sub11 102248 := by unfold sub11; decide +kernel
private theorem t_36638 : sub11 36638 := by unfold sub11; decide +kernel
private theorem t_115370 : sub11 115370 := by unfold sub11; decide +kernel
private theorem t_18656 : sub11 18656 := by unfold sub11; decide +kernel
private theorem t_97388 : sub11 97388 := by unfold sub11; decide +kernel
private theorem t_31778 : sub11 31778 := by unfold sub11; decide +kernel
private theorem t_110510 : sub11 110510 := by unfold sub11; decide +kernel
private theorem t_23030 : sub11 23030 := by unfold sub11; decide +kernel
private theorem t_62396 : sub11 62396 := by unfold sub11; decide +kernel
private theorem t_36152 : sub11 36152 := by unfold sub11; decide +kernel
private theorem t_75518 : sub11 75518 := by unfold sub11; decide +kernel
private theorem t_4076 : sub11 4076 := by unfold sub11; decide +kernel
private theorem t_82808 : sub11 82808 := by unfold sub11; decide +kernel
private theorem t_17198 : sub11 17198 := by unfold sub11; decide +kernel
private theorem t_95930 : sub11 95930 := by unfold sub11; decide +kernel
private theorem t_8450 : sub11 8450 := by unfold sub11; decide +kernel
private theorem t_47816 : sub11 47816 := by unfold sub11; decide +kernel
private theorem t_21572 : sub11 21572 := by unfold sub11; decide +kernel
private theorem t_60938 : sub11 60938 := by unfold sub11; decide +kernel
private def R_26 : List ℕ := [39392, 78758, 26270, 65636, 21896, 100628, 35018, 113750, 7316, 86048, 20438, 99170, 11690, 51056, 24812, 64178, 2456, 81188, 15578, 94310, 6830, 46196, 19952, 59318, 17036, 95768, 30158, 108890, 21410, 60776, 34532, 73898, 13310, 52676, 26432, 65798, 8936, 87668, 22058, 100790, 41012, 80378, 27890, 67256, 23516, 102248, 36638, 115370, 18656, 97388, 31778, 110510, 23030, 62396, 36152, 75518, 4076, 82808, 17198, 95930, 8450, 47816, 21572, 60938]
private theorem lift_26 : treeOk (fun r _ => decide (r ∈ R_26)) 6 243 162 s5 26 (powTwoMod M 8 26) = true := by unfold R_26; decide +kernel
private theorem all_26 : ∀ r ∈ R_26, sub11 r := mem_cons_ok t_39392 (mem_cons_ok t_78758 (mem_cons_ok t_26270 (mem_cons_ok t_65636 (mem_cons_ok t_21896 (mem_cons_ok t_100628 (mem_cons_ok t_35018 (mem_cons_ok t_113750 (mem_cons_ok t_7316 (mem_cons_ok t_86048 (mem_cons_ok t_20438 (mem_cons_ok t_99170 (mem_cons_ok t_11690 (mem_cons_ok t_51056 (mem_cons_ok t_24812 (mem_cons_ok t_64178 (mem_cons_ok t_2456 (mem_cons_ok t_81188 (mem_cons_ok t_15578 (mem_cons_ok t_94310 (mem_cons_ok t_6830 (mem_cons_ok t_46196 (mem_cons_ok t_19952 (mem_cons_ok t_59318 (mem_cons_ok t_17036 (mem_cons_ok t_95768 (mem_cons_ok t_30158 (mem_cons_ok t_108890 (mem_cons_ok t_21410 (mem_cons_ok t_60776 (mem_cons_ok t_34532 (mem_cons_ok t_73898 (mem_cons_ok t_13310 (mem_cons_ok t_52676 (mem_cons_ok t_26432 (mem_cons_ok t_65798 (mem_cons_ok t_8936 (mem_cons_ok t_87668 (mem_cons_ok t_22058 (mem_cons_ok t_100790 (mem_cons_ok t_41012 (mem_cons_ok t_80378 (mem_cons_ok t_27890 (mem_cons_ok t_67256 (mem_cons_ok t_23516 (mem_cons_ok t_102248 (mem_cons_ok t_36638 (mem_cons_ok t_115370 (mem_cons_ok t_18656 (mem_cons_ok t_97388 (mem_cons_ok t_31778 (mem_cons_ok t_110510 (mem_cons_ok t_23030 (mem_cons_ok t_62396 (mem_cons_ok t_36152 (mem_cons_ok t_75518 (mem_cons_ok t_4076 (mem_cons_ok t_82808 (mem_cons_ok t_17198 (mem_cons_ok t_95930 (mem_cons_ok t_8450 (mem_cons_ok t_47816 (mem_cons_ok t_21572 (mem_cons_ok t_60938 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_14796 : sub11 14796 := by unfold sub11; decide +kernel
private theorem t_54162 : sub11 54162 := by unfold sub11; decide +kernel
private theorem t_67284 : sub11 67284 := by unfold sub11; decide +kernel
private theorem t_106650 : sub11 106650 := by unfold sub11; decide +kernel
private theorem t_10422 : sub11 10422 := by unfold sub11; decide +kernel
private theorem t_89154 : sub11 89154 := by unfold sub11; decide +kernel
private theorem t_36666 : sub11 36666 := by unfold sub11; decide +kernel
private theorem t_76032 : sub11 76032 := by unfold sub11; decide +kernel
private theorem t_3132 : sub11 3132 := by unfold sub11; decide +kernel
private theorem t_81864 : sub11 81864 := by unfold sub11; decide +kernel
private theorem t_29376 : sub11 29376 := by unfold sub11; decide +kernel
private theorem t_68742 : sub11 68742 := by unfold sub11; decide +kernel
private theorem t_7506 : sub11 7506 := by unfold sub11; decide +kernel
private theorem t_46872 : sub11 46872 := by unfold sub11; decide +kernel
private theorem t_59994 : sub11 59994 := by unfold sub11; decide +kernel
private theorem t_99360 : sub11 99360 := by unfold sub11; decide +kernel
private theorem t_44928 : sub11 44928 := by unfold sub11; decide +kernel
private theorem t_84294 : sub11 84294 := by unfold sub11; decide +kernel
private theorem t_31806 : sub11 31806 := by unfold sub11; decide +kernel
private theorem t_110538 : sub11 110538 := by unfold sub11; decide +kernel
private theorem t_9936 : sub11 9936 := by unfold sub11; decide +kernel
private theorem t_88668 : sub11 88668 := by unfold sub11; decide +kernel
private theorem t_23058 : sub11 23058 := by unfold sub11; decide +kernel
private theorem t_62424 : sub11 62424 := by unfold sub11; decide +kernel
private theorem t_17226 : sub11 17226 := by unfold sub11; decide +kernel
private theorem t_95958 : sub11 95958 := by unfold sub11; decide +kernel
private theorem t_30348 : sub11 30348 := by unfold sub11; decide +kernel
private theorem t_69714 : sub11 69714 := by unfold sub11; decide +kernel
private theorem t_52218 : sub11 52218 := by unfold sub11; decide +kernel
private theorem t_91584 : sub11 91584 := by unfold sub11; decide +kernel
private theorem t_39096 : sub11 39096 := by unfold sub11; decide +kernel
private theorem t_117828 : sub11 117828 := by unfold sub11; decide +kernel
private theorem t_4752 : sub11 4752 := by unfold sub11; decide +kernel
private theorem t_44118 : sub11 44118 := by unfold sub11; decide +kernel
private theorem t_57240 : sub11 57240 := by unfold sub11; decide +kernel
private theorem t_96606 : sub11 96606 := by unfold sub11; decide +kernel
private theorem t_22248 : sub11 22248 := by unfold sub11; decide +kernel
private theorem t_100980 : sub11 100980 := by unfold sub11; decide +kernel
private theorem t_35370 : sub11 35370 := by unfold sub11; decide +kernel
private theorem t_74736 : sub11 74736 := by unfold sub11; decide +kernel
private theorem t_42660 : sub11 42660 := by unfold sub11; decide +kernel
private theorem t_82026 : sub11 82026 := by unfold sub11; decide +kernel
private theorem t_29538 : sub11 29538 := by unfold sub11; decide +kernel
private theorem t_108270 : sub11 108270 := by unfold sub11; decide +kernel
private theorem t_12042 : sub11 12042 := by unfold sub11; decide +kernel
private theorem t_51408 : sub11 51408 := by unfold sub11; decide +kernel
private theorem t_64530 : sub11 64530 := by unfold sub11; decide +kernel
private theorem t_103896 : sub11 103896 := by unfold sub11; decide +kernel
private theorem t_864 : sub11 864 := by unfold sub11; decide +kernel
private theorem t_79596 : sub11 79596 := by unfold sub11; decide +kernel
private theorem t_27108 : sub11 27108 := by unfold sub11; decide +kernel
private theorem t_66474 : sub11 66474 := by unfold sub11; decide +kernel
private theorem t_48978 : sub11 48978 := by unfold sub11; decide +kernel
private theorem t_88344 : sub11 88344 := by unfold sub11; decide +kernel
private theorem t_22734 : sub11 22734 := by unfold sub11; decide +kernel
private theorem t_101466 : sub11 101466 := by unfold sub11; decide +kernel
private theorem t_41688 : sub11 41688 := by unfold sub11; decide +kernel
private theorem t_81054 : sub11 81054 := by unfold sub11; decide +kernel
private theorem t_15444 : sub11 15444 := by unfold sub11; decide +kernel
private theorem t_94176 : sub11 94176 := by unfold sub11; decide +kernel
private theorem t_19818 : sub11 19818 := by unfold sub11; decide +kernel
private theorem t_59184 : sub11 59184 := by unfold sub11; decide +kernel
private theorem t_72306 : sub11 72306 := by unfold sub11; decide +kernel
private theorem t_111672 : sub11 111672 := by unfold sub11; decide +kernel
private def R_54 : List ℕ := [14796, 54162, 67284, 106650, 10422, 89154, 36666, 76032, 3132, 81864, 29376, 68742, 7506, 46872, 59994, 99360, 44928, 84294, 31806, 110538, 9936, 88668, 23058, 62424, 17226, 95958, 30348, 69714, 52218, 91584, 39096, 117828, 4752, 44118, 57240, 96606, 22248, 100980, 35370, 74736, 42660, 82026, 29538, 108270, 12042, 51408, 64530, 103896, 864, 79596, 27108, 66474, 48978, 88344, 22734, 101466, 41688, 81054, 15444, 94176, 19818, 59184, 72306, 111672]
private theorem lift_54 : treeOk (fun r _ => decide (r ∈ R_54)) 6 243 162 s5 54 (powTwoMod M 8 54) = true := by unfold R_54; decide +kernel
private theorem all_54 : ∀ r ∈ R_54, sub11 r := mem_cons_ok t_14796 (mem_cons_ok t_54162 (mem_cons_ok t_67284 (mem_cons_ok t_106650 (mem_cons_ok t_10422 (mem_cons_ok t_89154 (mem_cons_ok t_36666 (mem_cons_ok t_76032 (mem_cons_ok t_3132 (mem_cons_ok t_81864 (mem_cons_ok t_29376 (mem_cons_ok t_68742 (mem_cons_ok t_7506 (mem_cons_ok t_46872 (mem_cons_ok t_59994 (mem_cons_ok t_99360 (mem_cons_ok t_44928 (mem_cons_ok t_84294 (mem_cons_ok t_31806 (mem_cons_ok t_110538 (mem_cons_ok t_9936 (mem_cons_ok t_88668 (mem_cons_ok t_23058 (mem_cons_ok t_62424 (mem_cons_ok t_17226 (mem_cons_ok t_95958 (mem_cons_ok t_30348 (mem_cons_ok t_69714 (mem_cons_ok t_52218 (mem_cons_ok t_91584 (mem_cons_ok t_39096 (mem_cons_ok t_117828 (mem_cons_ok t_4752 (mem_cons_ok t_44118 (mem_cons_ok t_57240 (mem_cons_ok t_96606 (mem_cons_ok t_22248 (mem_cons_ok t_100980 (mem_cons_ok t_35370 (mem_cons_ok t_74736 (mem_cons_ok t_42660 (mem_cons_ok t_82026 (mem_cons_ok t_29538 (mem_cons_ok t_108270 (mem_cons_ok t_12042 (mem_cons_ok t_51408 (mem_cons_ok t_64530 (mem_cons_ok t_103896 (mem_cons_ok t_864 (mem_cons_ok t_79596 (mem_cons_ok t_27108 (mem_cons_ok t_66474 (mem_cons_ok t_48978 (mem_cons_ok t_88344 (mem_cons_ok t_22734 (mem_cons_ok t_101466 (mem_cons_ok t_41688 (mem_cons_ok t_81054 (mem_cons_ok t_15444 (mem_cons_ok t_94176 (mem_cons_ok t_19818 (mem_cons_ok t_59184 (mem_cons_ok t_72306 (mem_cons_ok t_111672 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem t_5888 : sub11 5888 := by unfold sub11; decide +kernel
private theorem t_84620 : sub11 84620 := by unfold sub11; decide +kernel
private theorem t_19010 : sub11 19010 := by unfold sub11; decide +kernel
private theorem t_97742 : sub11 97742 := by unfold sub11; decide +kernel
private theorem t_49628 : sub11 49628 := by unfold sub11; decide +kernel
private theorem t_88994 : sub11 88994 := by unfold sub11; decide +kernel
private theorem t_62750 : sub11 62750 := by unfold sub11; decide +kernel
private theorem t_102116 : sub11 102116 := by unfold sub11; decide +kernel
private theorem t_7346 : sub11 7346 := by unfold sub11; decide +kernel
private theorem t_46712 : sub11 46712 := by unfold sub11; decide +kernel
private theorem t_33590 : sub11 33590 := by unfold sub11; decide +kernel
private theorem t_112322 : sub11 112322 := by unfold sub11; decide +kernel
private theorem t_11720 : sub11 11720 := by unfold sub11; decide +kernel
private theorem t_90452 : sub11 90452 := by unfold sub11; decide +kernel
private theorem t_77330 : sub11 77330 := by unfold sub11; decide +kernel
private theorem t_116696 : sub11 116696 := by unfold sub11; decide +kernel
private theorem t_40394 : sub11 40394 := by unfold sub11; decide +kernel
private theorem t_79760 : sub11 79760 := by unfold sub11; decide +kernel
private theorem t_53516 : sub11 53516 := by unfold sub11; decide +kernel
private theorem t_92882 : sub11 92882 := by unfold sub11; decide +kernel
private theorem t_9776 : sub11 9776 := by unfold sub11; decide +kernel
private theorem t_88508 : sub11 88508 := by unfold sub11; decide +kernel
private theorem t_75386 : sub11 75386 := by unfold sub11; decide +kernel
private theorem t_114752 : sub11 114752 := by unfold sub11; decide +kernel
private theorem t_2486 : sub11 2486 := by unfold sub11; decide +kernel
private theorem t_81218 : sub11 81218 := by unfold sub11; decide +kernel
private theorem t_68096 : sub11 68096 := by unfold sub11; decide +kernel
private theorem t_107462 : sub11 107462 := by unfold sub11; decide +kernel
private theorem t_24356 : sub11 24356 := by unfold sub11; decide +kernel
private theorem t_103088 : sub11 103088 := by unfold sub11; decide +kernel
private theorem t_37478 : sub11 37478 := by unfold sub11; decide +kernel
private theorem t_116210 : sub11 116210 := by unfold sub11; decide +kernel
private theorem t_13340 : sub11 13340 := by unfold sub11; decide +kernel
private theorem t_92072 : sub11 92072 := by unfold sub11; decide +kernel
private theorem t_26462 : sub11 26462 := by unfold sub11; decide +kernel
private theorem t_105194 : sub11 105194 := by unfold sub11; decide +kernel
private theorem t_8966 : sub11 8966 := by unfold sub11; decide +kernel
private theorem t_48332 : sub11 48332 := by unfold sub11; decide +kernel
private theorem t_22088 : sub11 22088 := by unfold sub11; decide +kernel
private theorem t_61454 : sub11 61454 := by unfold sub11; decide +kernel
private theorem t_1676 : sub11 1676 := by unfold sub11; decide +kernel
private theorem t_41042 : sub11 41042 := by unfold sub11; decide +kernel
private theorem t_14798 : sub11 14798 := by unfold sub11; decide +kernel
private theorem t_54164 : sub11 54164 := by unfold sub11; decide +kernel
private theorem t_49790 : sub11 49790 := by unfold sub11; decide +kernel
private theorem t_89156 : sub11 89156 := by unfold sub11; decide +kernel
private theorem t_36668 : sub11 36668 := by unfold sub11; decide +kernel
private theorem t_76034 : sub11 76034 := by unfold sub11; decide +kernel
private theorem t_40556 : sub11 40556 := by unfold sub11; decide +kernel
private theorem t_79922 : sub11 79922 := by unfold sub11; decide +kernel
private theorem t_27434 : sub11 27434 := by unfold sub11; decide +kernel
private theorem t_66800 : sub11 66800 := by unfold sub11; decide +kernel
private theorem t_5564 : sub11 5564 := by unfold sub11; decide +kernel
private theorem t_44930 : sub11 44930 := by unfold sub11; decide +kernel
private theorem t_31808 : sub11 31808 := by unfold sub11; decide +kernel
private theorem t_110540 : sub11 110540 := by unfold sub11; decide +kernel
private theorem t_4106 : sub11 4106 := by unfold sub11; decide +kernel
private theorem t_82838 : sub11 82838 := by unfold sub11; decide +kernel
private theorem t_17228 : sub11 17228 := by unfold sub11; decide +kernel
private theorem t_95960 : sub11 95960 := by unfold sub11; decide +kernel
private theorem t_12854 : sub11 12854 := by unfold sub11; decide +kernel
private theorem t_52220 : sub11 52220 := by unfold sub11; decide +kernel
private theorem t_39098 : sub11 39098 := by unfold sub11; decide +kernel
private theorem t_117830 : sub11 117830 := by unfold sub11; decide +kernel
private def R_56 : List ℕ := [5888, 84620, 19010, 97742, 49628, 88994, 62750, 102116, 7346, 46712, 33590, 112322, 11720, 90452, 77330, 116696, 40394, 79760, 53516, 92882, 9776, 88508, 75386, 114752, 2486, 81218, 68096, 107462, 24356, 103088, 37478, 116210, 13340, 92072, 26462, 105194, 8966, 48332, 22088, 61454, 1676, 41042, 14798, 54164, 49790, 89156, 36668, 76034, 40556, 79922, 27434, 66800, 5564, 44930, 31808, 110540, 4106, 82838, 17228, 95960, 12854, 52220, 39098, 117830]
private theorem lift_56 : treeOk (fun r _ => decide (r ∈ R_56)) 6 243 162 s5 56 (powTwoMod M 8 56) = true := by unfold R_56; decide +kernel
private theorem all_56 : ∀ r ∈ R_56, sub11 r := mem_cons_ok t_5888 (mem_cons_ok t_84620 (mem_cons_ok t_19010 (mem_cons_ok t_97742 (mem_cons_ok t_49628 (mem_cons_ok t_88994 (mem_cons_ok t_62750 (mem_cons_ok t_102116 (mem_cons_ok t_7346 (mem_cons_ok t_46712 (mem_cons_ok t_33590 (mem_cons_ok t_112322 (mem_cons_ok t_11720 (mem_cons_ok t_90452 (mem_cons_ok t_77330 (mem_cons_ok t_116696 (mem_cons_ok t_40394 (mem_cons_ok t_79760 (mem_cons_ok t_53516 (mem_cons_ok t_92882 (mem_cons_ok t_9776 (mem_cons_ok t_88508 (mem_cons_ok t_75386 (mem_cons_ok t_114752 (mem_cons_ok t_2486 (mem_cons_ok t_81218 (mem_cons_ok t_68096 (mem_cons_ok t_107462 (mem_cons_ok t_24356 (mem_cons_ok t_103088 (mem_cons_ok t_37478 (mem_cons_ok t_116210 (mem_cons_ok t_13340 (mem_cons_ok t_92072 (mem_cons_ok t_26462 (mem_cons_ok t_105194 (mem_cons_ok t_8966 (mem_cons_ok t_48332 (mem_cons_ok t_22088 (mem_cons_ok t_61454 (mem_cons_ok t_1676 (mem_cons_ok t_41042 (mem_cons_ok t_14798 (mem_cons_ok t_54164 (mem_cons_ok t_49790 (mem_cons_ok t_89156 (mem_cons_ok t_36668 (mem_cons_ok t_76034 (mem_cons_ok t_40556 (mem_cons_ok t_79922 (mem_cons_ok t_27434 (mem_cons_ok t_66800 (mem_cons_ok t_5564 (mem_cons_ok t_44930 (mem_cons_ok t_31808 (mem_cons_ok t_110540 (mem_cons_ok t_4106 (mem_cons_ok t_82838 (mem_cons_ok t_17228 (mem_cons_ok t_95960 (mem_cons_ok t_12854 (mem_cons_ok t_52220 (mem_cons_ok t_39098 (mem_cons_ok t_117830 (mem_nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H2 := by
  intro n hlo hhi hr
  by_cases heq : n = 86093442
  · exact heq ▸ endpoint_86093442
  have hlt : n < 86093442 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h24 | h26 | h54 | h56
  · exact row_sound 24 (by decide) R_24 lift_24 all_24 n h24 hlo hlt
  · exact row_sound 26 (by decide) R_26 lift_26 all_26 n h26 hlo hlt
  · exact row_sound 54 (by decide) R_54 lift_54 all_54 n h54 hlo hlt
  · exact row_sound 56 (by decide) R_56 lift_56 all_56 n h56 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H1_R1_H2.main
