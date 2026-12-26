import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H1.

We verify all exponents n in (100000, 9565938] in the sixteen residue classes
modulo 162 using a Hensel lifting tree modulo powers of three. Lifting from the
16 classes mod 162 to 256 surviving classes mod 13122 and then descending six
further levels (each subtree having at most 64 leaves) covers every n < 9565938
modulo 3 ^ 43. The endpoint n = 9565938 = 2 * 3 ^ 14 is discharged directly by
valDigit0_15.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H1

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
  decide (r ≤ 100000) || hasTwo K x

private def s9 : ℕ := stepPow 8

private def sub9 (r9 : ℕ) : Prop :=
  treeOk leafSmall 6 (3 ^ 9) 13122 s9 r9 (powTwoMod M 14 r9) = true

private theorem sub9_sound (r9 n : ℕ) (hr9 : r9 < 13122) (hmod : n % 13122 = r9)
    (hlo : 100000 < n) (hhi : n < 9565938) (hok : sub9 r9) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 14 r9 = 2 ^ r9 % M := powTwoMod_eq M 14 r9 (by omega)
  have hs : s9 = 2 ^ (2 * 3 ^ (9 - 1)) % M := by
    rw [show 9 - 1 = 8 from rfl]; exact stepPow_eq 8
  have hres := treeOk_sound leafSmall (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    6 9 (3 ^ 9) 13122 s9 r9 (powTwoMod M 14 r9) n
    (by decide) (by decide) rfl (by norm_num) hs hx hmod hok (by
      intro r' x' hx' hm' hlf
      have heq : n = r' := by
        have hlt : n < 2 * 3 ^ (9 + 6 - 1) := by
          have : 2 * 3 ^ (9 + 6 - 1) = 9565938 := by norm_num
          omega
        rw [Nat.mod_eq_of_lt hlt] at hm'
        exact hm'
      rw [heq] at hlo ⊢
      simp only [leafSmall, Bool.or_eq_true, decide_eq_true_eq] at hlf
      have hht : hasTwo K x' = true := hlf.resolve_left (by omega)
      obtain ⟨i, hi, hdig⟩ := hasTwoSound K x' hht
      apply digitTwo (i := i)
      rw [digitModPow (2 ^ r') K i hi, show (3 : ℕ) ^ K = M from rfl, ← hx']
      exact hdig)
  rcases hres with h | h <;> exact h

private theorem sub9_0 : sub9 0 := by unfold sub9; decide +kernel
private theorem sub9_4374 : sub9 4374 := by unfold sub9; decide +kernel
private theorem sub9_5832 : sub9 5832 := by unfold sub9; decide +kernel
private theorem sub9_10206 : sub9 10206 := by unfold sub9; decide +kernel
private theorem sub9_1944 : sub9 1944 := by unfold sub9; decide +kernel
private theorem sub9_10692 : sub9 10692 := by unfold sub9; decide +kernel
private theorem sub9_3402 : sub9 3402 := by unfold sub9; decide +kernel
private theorem sub9_7776 : sub9 7776 := by unfold sub9; decide +kernel
private theorem sub9_5022 : sub9 5022 := by unfold sub9; decide +kernel
private theorem sub9_9396 : sub9 9396 := by unfold sub9; decide +kernel
private theorem sub9_3564 : sub9 3564 := by unfold sub9; decide +kernel
private theorem sub9_12312 : sub9 12312 := by unfold sub9; decide +kernel
private theorem sub9_1134 : sub9 1134 := by unfold sub9; decide +kernel
private theorem sub9_9882 : sub9 9882 := by unfold sub9; decide +kernel
private theorem sub9_2592 : sub9 2592 := by unfold sub9; decide +kernel
private theorem sub9_6966 : sub9 6966 := by unfold sub9; decide +kernel

private def liftLeaf_0 (r _ : ℕ) : Bool :=
  decide (r ∈ ([0, 4374, 5832, 10206, 1944, 10692, 3402, 7776, 5022, 9396, 3564, 12312, 1134, 9882, 2592, 6966] : List ℕ))

private theorem lift_0 :
    treeOk liftLeaf_0 4 (3 ^ 5) 162 (stepPow 4) 0 (powTwoMod M 8 0) = true := by
  decide +kernel

private theorem row_0 (n : ℕ) (hmod : n % 162 = 0) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 0 = 2 ^ 0 % M := powTwoMod_eq M 8 0 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_0 (fun m => m % 13122 ∈ ([0, 4374, 5832, 10206, 1944, 10692, 3402, 7776, 5022, 9396, 3564, 12312, 1134, 9882, 2592, 6966] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 0 (powTwoMod M 8 0) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_0 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_0, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 0 n (by norm_num) hm0 hlo hhi sub9_0
    · exact sub9_sound 4374 n (by norm_num) hm1 hlo hhi sub9_4374
    · exact sub9_sound 5832 n (by norm_num) hm2 hlo hhi sub9_5832
    · exact sub9_sound 10206 n (by norm_num) hm3 hlo hhi sub9_10206
    · exact sub9_sound 1944 n (by norm_num) hm4 hlo hhi sub9_1944
    · exact sub9_sound 10692 n (by norm_num) hm5 hlo hhi sub9_10692
    · exact sub9_sound 3402 n (by norm_num) hm6 hlo hhi sub9_3402
    · exact sub9_sound 7776 n (by norm_num) hm7 hlo hhi sub9_7776
    · exact sub9_sound 5022 n (by norm_num) hm8 hlo hhi sub9_5022
    · exact sub9_sound 9396 n (by norm_num) hm9 hlo hhi sub9_9396
    · exact sub9_sound 3564 n (by norm_num) hm10 hlo hhi sub9_3564
    · exact sub9_sound 12312 n (by norm_num) hm11 hlo hhi sub9_12312
    · exact sub9_sound 1134 n (by norm_num) hm12 hlo hhi sub9_1134
    · exact sub9_sound 9882 n (by norm_num) hm13 hlo hhi sub9_9882
    · exact sub9_sound 2592 n (by norm_num) hm14 hlo hhi sub9_2592
    · exact sub9_sound 6966 n (by norm_num) hm15 hlo hhi sub9_6966
private theorem sub9_2 : sub9 2 := by unfold sub9; decide +kernel
private theorem sub9_4376 : sub9 4376 := by unfold sub9; decide +kernel
private theorem sub9_1460 : sub9 1460 := by unfold sub9; decide +kernel
private theorem sub9_5834 : sub9 5834 := by unfold sub9; decide +kernel
private theorem sub9_488 : sub9 488 := by unfold sub9; decide +kernel
private theorem sub9_9236 : sub9 9236 := by unfold sub9; decide +kernel
private theorem sub9_1946 : sub9 1946 := by unfold sub9; decide +kernel
private theorem sub9_10694 : sub9 10694 := by unfold sub9; decide +kernel
private theorem sub9_4538 : sub9 4538 := by unfold sub9; decide +kernel
private theorem sub9_8912 : sub9 8912 := by unfold sub9; decide +kernel
private theorem sub9_3080 : sub9 3080 := by unfold sub9; decide +kernel
private theorem sub9_7454 : sub9 7454 := by unfold sub9; decide +kernel
private theorem sub9_650 : sub9 650 := by unfold sub9; decide +kernel
private theorem sub9_5024 : sub9 5024 := by unfold sub9; decide +kernel
private theorem sub9_3566 : sub9 3566 := by unfold sub9; decide +kernel
private theorem sub9_12314 : sub9 12314 := by unfold sub9; decide +kernel

private def liftLeaf_2 (r _ : ℕ) : Bool :=
  decide (r ∈ ([2, 4376, 1460, 5834, 488, 9236, 1946, 10694, 4538, 8912, 3080, 7454, 650, 5024, 3566, 12314] : List ℕ))

private theorem lift_2 :
    treeOk liftLeaf_2 4 (3 ^ 5) 162 (stepPow 4) 2 (powTwoMod M 8 2) = true := by
  decide +kernel

private theorem row_2 (n : ℕ) (hmod : n % 162 = 2) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 2 = 2 ^ 2 % M := powTwoMod_eq M 8 2 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_2 (fun m => m % 13122 ∈ ([2, 4376, 1460, 5834, 488, 9236, 1946, 10694, 4538, 8912, 3080, 7454, 650, 5024, 3566, 12314] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 2 (powTwoMod M 8 2) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_2 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_2, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 2 n (by norm_num) hm0 hlo hhi sub9_2
    · exact sub9_sound 4376 n (by norm_num) hm1 hlo hhi sub9_4376
    · exact sub9_sound 1460 n (by norm_num) hm2 hlo hhi sub9_1460
    · exact sub9_sound 5834 n (by norm_num) hm3 hlo hhi sub9_5834
    · exact sub9_sound 488 n (by norm_num) hm4 hlo hhi sub9_488
    · exact sub9_sound 9236 n (by norm_num) hm5 hlo hhi sub9_9236
    · exact sub9_sound 1946 n (by norm_num) hm6 hlo hhi sub9_1946
    · exact sub9_sound 10694 n (by norm_num) hm7 hlo hhi sub9_10694
    · exact sub9_sound 4538 n (by norm_num) hm8 hlo hhi sub9_4538
    · exact sub9_sound 8912 n (by norm_num) hm9 hlo hhi sub9_8912
    · exact sub9_sound 3080 n (by norm_num) hm10 hlo hhi sub9_3080
    · exact sub9_sound 7454 n (by norm_num) hm11 hlo hhi sub9_7454
    · exact sub9_sound 650 n (by norm_num) hm12 hlo hhi sub9_650
    · exact sub9_sound 5024 n (by norm_num) hm13 hlo hhi sub9_5024
    · exact sub9_sound 3566 n (by norm_num) hm14 hlo hhi sub9_3566
    · exact sub9_sound 12314 n (by norm_num) hm15 hlo hhi sub9_12314
private theorem sub9_8 : sub9 8 := by unfold sub9; decide +kernel
private theorem sub9_4382 : sub9 4382 := by unfold sub9; decide +kernel
private theorem sub9_1466 : sub9 1466 := by unfold sub9; decide +kernel
private theorem sub9_5840 : sub9 5840 := by unfold sub9; decide +kernel
private theorem sub9_4868 : sub9 4868 := by unfold sub9; decide +kernel
private theorem sub9_9242 : sub9 9242 := by unfold sub9; decide +kernel
private theorem sub9_6326 : sub9 6326 := by unfold sub9; decide +kernel
private theorem sub9_10700 : sub9 10700 := by unfold sub9; decide +kernel
private theorem sub9_332 : sub9 332 := by unfold sub9; decide +kernel
private theorem sub9_4706 : sub9 4706 := by unfold sub9; decide +kernel
private theorem sub9_3248 : sub9 3248 := by unfold sub9; decide +kernel
private theorem sub9_11996 : sub9 11996 := by unfold sub9; decide +kernel
private theorem sub9_7136 : sub9 7136 := by unfold sub9; decide +kernel
private theorem sub9_11510 : sub9 11510 := by unfold sub9; decide +kernel
private theorem sub9_8594 : sub9 8594 := by unfold sub9; decide +kernel
private theorem sub9_12968 : sub9 12968 := by unfold sub9; decide +kernel

private def liftLeaf_8 (r _ : ℕ) : Bool :=
  decide (r ∈ ([8, 4382, 1466, 5840, 4868, 9242, 6326, 10700, 332, 4706, 3248, 11996, 7136, 11510, 8594, 12968] : List ℕ))

private theorem lift_8 :
    treeOk liftLeaf_8 4 (3 ^ 5) 162 (stepPow 4) 8 (powTwoMod M 8 8) = true := by
  decide +kernel

private theorem row_8 (n : ℕ) (hmod : n % 162 = 8) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 8 = 2 ^ 8 % M := powTwoMod_eq M 8 8 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_8 (fun m => m % 13122 ∈ ([8, 4382, 1466, 5840, 4868, 9242, 6326, 10700, 332, 4706, 3248, 11996, 7136, 11510, 8594, 12968] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 8 (powTwoMod M 8 8) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_8 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_8, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 8 n (by norm_num) hm0 hlo hhi sub9_8
    · exact sub9_sound 4382 n (by norm_num) hm1 hlo hhi sub9_4382
    · exact sub9_sound 1466 n (by norm_num) hm2 hlo hhi sub9_1466
    · exact sub9_sound 5840 n (by norm_num) hm3 hlo hhi sub9_5840
    · exact sub9_sound 4868 n (by norm_num) hm4 hlo hhi sub9_4868
    · exact sub9_sound 9242 n (by norm_num) hm5 hlo hhi sub9_9242
    · exact sub9_sound 6326 n (by norm_num) hm6 hlo hhi sub9_6326
    · exact sub9_sound 10700 n (by norm_num) hm7 hlo hhi sub9_10700
    · exact sub9_sound 332 n (by norm_num) hm8 hlo hhi sub9_332
    · exact sub9_sound 4706 n (by norm_num) hm9 hlo hhi sub9_4706
    · exact sub9_sound 3248 n (by norm_num) hm10 hlo hhi sub9_3248
    · exact sub9_sound 11996 n (by norm_num) hm11 hlo hhi sub9_11996
    · exact sub9_sound 7136 n (by norm_num) hm12 hlo hhi sub9_7136
    · exact sub9_sound 11510 n (by norm_num) hm13 hlo hhi sub9_11510
    · exact sub9_sound 8594 n (by norm_num) hm14 hlo hhi sub9_8594
    · exact sub9_sound 12968 n (by norm_num) hm15 hlo hhi sub9_12968
private theorem sub9_1478 : sub9 1478 := by unfold sub9; decide +kernel
private theorem sub9_10226 : sub9 10226 := by unfold sub9; decide +kernel
private theorem sub9_2936 : sub9 2936 := by unfold sub9; decide +kernel
private theorem sub9_11684 : sub9 11684 := by unfold sub9; decide +kernel
private theorem sub9_992 : sub9 992 := by unfold sub9; decide +kernel
private theorem sub9_5366 : sub9 5366 := by unfold sub9; decide +kernel
private theorem sub9_2450 : sub9 2450 := by unfold sub9; decide +kernel
private theorem sub9_6824 : sub9 6824 := by unfold sub9; decide +kernel
private theorem sub9_2288 : sub9 2288 := by unfold sub9; decide +kernel
private theorem sub9_6662 : sub9 6662 := by unfold sub9; decide +kernel
private theorem sub9_3746 : sub9 3746 := by unfold sub9; decide +kernel
private theorem sub9_8120 : sub9 8120 := by unfold sub9; decide +kernel
private theorem sub9_2774 : sub9 2774 := by unfold sub9; decide +kernel
private theorem sub9_11522 : sub9 11522 := by unfold sub9; decide +kernel
private theorem sub9_4232 : sub9 4232 := by unfold sub9; decide +kernel
private theorem sub9_12980 : sub9 12980 := by unfold sub9; decide +kernel

private def liftLeaf_20 (r _ : ℕ) : Bool :=
  decide (r ∈ ([1478, 10226, 2936, 11684, 992, 5366, 2450, 6824, 2288, 6662, 3746, 8120, 2774, 11522, 4232, 12980] : List ℕ))

private theorem lift_20 :
    treeOk liftLeaf_20 4 (3 ^ 5) 162 (stepPow 4) 20 (powTwoMod M 8 20) = true := by
  decide +kernel

private theorem row_20 (n : ℕ) (hmod : n % 162 = 20) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 20 = 2 ^ 20 % M := powTwoMod_eq M 8 20 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_20 (fun m => m % 13122 ∈ ([1478, 10226, 2936, 11684, 992, 5366, 2450, 6824, 2288, 6662, 3746, 8120, 2774, 11522, 4232, 12980] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 20 (powTwoMod M 8 20) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_20 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_20, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 1478 n (by norm_num) hm0 hlo hhi sub9_1478
    · exact sub9_sound 10226 n (by norm_num) hm1 hlo hhi sub9_10226
    · exact sub9_sound 2936 n (by norm_num) hm2 hlo hhi sub9_2936
    · exact sub9_sound 11684 n (by norm_num) hm3 hlo hhi sub9_11684
    · exact sub9_sound 992 n (by norm_num) hm4 hlo hhi sub9_992
    · exact sub9_sound 5366 n (by norm_num) hm5 hlo hhi sub9_5366
    · exact sub9_sound 2450 n (by norm_num) hm6 hlo hhi sub9_2450
    · exact sub9_sound 6824 n (by norm_num) hm7 hlo hhi sub9_6824
    · exact sub9_sound 2288 n (by norm_num) hm8 hlo hhi sub9_2288
    · exact sub9_sound 6662 n (by norm_num) hm9 hlo hhi sub9_6662
    · exact sub9_sound 3746 n (by norm_num) hm10 hlo hhi sub9_3746
    · exact sub9_sound 8120 n (by norm_num) hm11 hlo hhi sub9_8120
    · exact sub9_sound 2774 n (by norm_num) hm12 hlo hhi sub9_2774
    · exact sub9_sound 11522 n (by norm_num) hm13 hlo hhi sub9_11522
    · exact sub9_sound 4232 n (by norm_num) hm14 hlo hhi sub9_4232
    · exact sub9_sound 12980 n (by norm_num) hm15 hlo hhi sub9_12980
private theorem sub9_24 : sub9 24 := by unfold sub9; decide +kernel
private theorem sub9_8772 : sub9 8772 := by unfold sub9; decide +kernel
private theorem sub9_1482 : sub9 1482 := by unfold sub9; decide +kernel
private theorem sub9_5856 : sub9 5856 := by unfold sub9; decide +kernel
private theorem sub9_2454 : sub9 2454 := by unfold sub9; decide +kernel
private theorem sub9_6828 : sub9 6828 := by unfold sub9; decide +kernel
private theorem sub9_8286 : sub9 8286 := by unfold sub9; decide +kernel
private theorem sub9_12660 : sub9 12660 := by unfold sub9; decide +kernel
private theorem sub9_186 : sub9 186 := by unfold sub9; decide +kernel
private theorem sub9_8934 : sub9 8934 := by unfold sub9; decide +kernel
private theorem sub9_1644 : sub9 1644 := by unfold sub9; decide +kernel
private theorem sub9_6018 : sub9 6018 := by unfold sub9; decide +kernel
private theorem sub9_2130 : sub9 2130 := by unfold sub9; decide +kernel
private theorem sub9_6504 : sub9 6504 := by unfold sub9; decide +kernel
private theorem sub9_7962 : sub9 7962 := by unfold sub9; decide +kernel
private theorem sub9_12336 : sub9 12336 := by unfold sub9; decide +kernel

private def liftLeaf_24 (r _ : ℕ) : Bool :=
  decide (r ∈ ([24, 8772, 1482, 5856, 2454, 6828, 8286, 12660, 186, 8934, 1644, 6018, 2130, 6504, 7962, 12336] : List ℕ))

private theorem lift_24 :
    treeOk liftLeaf_24 4 (3 ^ 5) 162 (stepPow 4) 24 (powTwoMod M 8 24) = true := by
  decide +kernel

private theorem row_24 (n : ℕ) (hmod : n % 162 = 24) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 24 = 2 ^ 24 % M := powTwoMod_eq M 8 24 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_24 (fun m => m % 13122 ∈ ([24, 8772, 1482, 5856, 2454, 6828, 8286, 12660, 186, 8934, 1644, 6018, 2130, 6504, 7962, 12336] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 24 (powTwoMod M 8 24) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_24 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_24, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 24 n (by norm_num) hm0 hlo hhi sub9_24
    · exact sub9_sound 8772 n (by norm_num) hm1 hlo hhi sub9_8772
    · exact sub9_sound 1482 n (by norm_num) hm2 hlo hhi sub9_1482
    · exact sub9_sound 5856 n (by norm_num) hm3 hlo hhi sub9_5856
    · exact sub9_sound 2454 n (by norm_num) hm4 hlo hhi sub9_2454
    · exact sub9_sound 6828 n (by norm_num) hm5 hlo hhi sub9_6828
    · exact sub9_sound 8286 n (by norm_num) hm6 hlo hhi sub9_8286
    · exact sub9_sound 12660 n (by norm_num) hm7 hlo hhi sub9_12660
    · exact sub9_sound 186 n (by norm_num) hm8 hlo hhi sub9_186
    · exact sub9_sound 8934 n (by norm_num) hm9 hlo hhi sub9_8934
    · exact sub9_sound 1644 n (by norm_num) hm10 hlo hhi sub9_1644
    · exact sub9_sound 6018 n (by norm_num) hm11 hlo hhi sub9_6018
    · exact sub9_sound 2130 n (by norm_num) hm12 hlo hhi sub9_2130
    · exact sub9_sound 6504 n (by norm_num) hm13 hlo hhi sub9_6504
    · exact sub9_sound 7962 n (by norm_num) hm14 hlo hhi sub9_7962
    · exact sub9_sound 12336 n (by norm_num) hm15 hlo hhi sub9_12336
private theorem sub9_26 : sub9 26 := by unfold sub9; decide +kernel
private theorem sub9_8774 : sub9 8774 := by unfold sub9; decide +kernel
private theorem sub9_7316 : sub9 7316 := by unfold sub9; decide +kernel
private theorem sub9_11690 : sub9 11690 := by unfold sub9; decide +kernel
private theorem sub9_2456 : sub9 2456 := by unfold sub9; decide +kernel
private theorem sub9_6830 : sub9 6830 := by unfold sub9; decide +kernel
private theorem sub9_3914 : sub9 3914 := by unfold sub9; decide +kernel
private theorem sub9_8288 : sub9 8288 := by unfold sub9; decide +kernel
private theorem sub9_188 : sub9 188 := by unfold sub9; decide +kernel
private theorem sub9_8936 : sub9 8936 := by unfold sub9; decide +kernel
private theorem sub9_1646 : sub9 1646 := by unfold sub9; decide +kernel
private theorem sub9_10394 : sub9 10394 := by unfold sub9; decide +kernel
private theorem sub9_5534 : sub9 5534 := by unfold sub9; decide +kernel
private theorem sub9_9908 : sub9 9908 := by unfold sub9; decide +kernel
private theorem sub9_4076 : sub9 4076 := by unfold sub9; decide +kernel
private theorem sub9_8450 : sub9 8450 := by unfold sub9; decide +kernel

private def liftLeaf_26 (r _ : ℕ) : Bool :=
  decide (r ∈ ([26, 8774, 7316, 11690, 2456, 6830, 3914, 8288, 188, 8936, 1646, 10394, 5534, 9908, 4076, 8450] : List ℕ))

private theorem lift_26 :
    treeOk liftLeaf_26 4 (3 ^ 5) 162 (stepPow 4) 26 (powTwoMod M 8 26) = true := by
  decide +kernel

private theorem row_26 (n : ℕ) (hmod : n % 162 = 26) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 26 = 2 ^ 26 % M := powTwoMod_eq M 8 26 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_26 (fun m => m % 13122 ∈ ([26, 8774, 7316, 11690, 2456, 6830, 3914, 8288, 188, 8936, 1646, 10394, 5534, 9908, 4076, 8450] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 26 (powTwoMod M 8 26) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_26 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_26, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 26 n (by norm_num) hm0 hlo hhi sub9_26
    · exact sub9_sound 8774 n (by norm_num) hm1 hlo hhi sub9_8774
    · exact sub9_sound 7316 n (by norm_num) hm2 hlo hhi sub9_7316
    · exact sub9_sound 11690 n (by norm_num) hm3 hlo hhi sub9_11690
    · exact sub9_sound 2456 n (by norm_num) hm4 hlo hhi sub9_2456
    · exact sub9_sound 6830 n (by norm_num) hm5 hlo hhi sub9_6830
    · exact sub9_sound 3914 n (by norm_num) hm6 hlo hhi sub9_3914
    · exact sub9_sound 8288 n (by norm_num) hm7 hlo hhi sub9_8288
    · exact sub9_sound 188 n (by norm_num) hm8 hlo hhi sub9_188
    · exact sub9_sound 8936 n (by norm_num) hm9 hlo hhi sub9_8936
    · exact sub9_sound 1646 n (by norm_num) hm10 hlo hhi sub9_1646
    · exact sub9_sound 10394 n (by norm_num) hm11 hlo hhi sub9_10394
    · exact sub9_sound 5534 n (by norm_num) hm12 hlo hhi sub9_5534
    · exact sub9_sound 9908 n (by norm_num) hm13 hlo hhi sub9_9908
    · exact sub9_sound 4076 n (by norm_num) hm14 hlo hhi sub9_4076
    · exact sub9_sound 8450 n (by norm_num) hm15 hlo hhi sub9_8450
private theorem sub9_1674 : sub9 1674 := by unfold sub9; decide +kernel
private theorem sub9_10422 : sub9 10422 := by unfold sub9; decide +kernel
private theorem sub9_3132 : sub9 3132 := by unfold sub9; decide +kernel
private theorem sub9_7506 : sub9 7506 := by unfold sub9; decide +kernel
private theorem sub9_5562 : sub9 5562 := by unfold sub9; decide +kernel
private theorem sub9_9936 : sub9 9936 := by unfold sub9; decide +kernel
private theorem sub9_4104 : sub9 4104 := by unfold sub9; decide +kernel
private theorem sub9_12852 : sub9 12852 := by unfold sub9; decide +kernel
private theorem sub9_4752 : sub9 4752 := by unfold sub9; decide +kernel
private theorem sub9_9126 : sub9 9126 := by unfold sub9; decide +kernel
private theorem sub9_3294 : sub9 3294 := by unfold sub9; decide +kernel
private theorem sub9_12042 : sub9 12042 := by unfold sub9; decide +kernel
private theorem sub9_864 : sub9 864 := by unfold sub9; decide +kernel
private theorem sub9_9612 : sub9 9612 := by unfold sub9; decide +kernel
private theorem sub9_2322 : sub9 2322 := by unfold sub9; decide +kernel
private theorem sub9_6696 : sub9 6696 := by unfold sub9; decide +kernel

private def liftLeaf_54 (r _ : ℕ) : Bool :=
  decide (r ∈ ([1674, 10422, 3132, 7506, 5562, 9936, 4104, 12852, 4752, 9126, 3294, 12042, 864, 9612, 2322, 6696] : List ℕ))

private theorem lift_54 :
    treeOk liftLeaf_54 4 (3 ^ 5) 162 (stepPow 4) 54 (powTwoMod M 8 54) = true := by
  decide +kernel

private theorem row_54 (n : ℕ) (hmod : n % 162 = 54) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 54 = 2 ^ 54 % M := powTwoMod_eq M 8 54 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_54 (fun m => m % 13122 ∈ ([1674, 10422, 3132, 7506, 5562, 9936, 4104, 12852, 4752, 9126, 3294, 12042, 864, 9612, 2322, 6696] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 54 (powTwoMod M 8 54) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_54 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_54, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 1674 n (by norm_num) hm0 hlo hhi sub9_1674
    · exact sub9_sound 10422 n (by norm_num) hm1 hlo hhi sub9_10422
    · exact sub9_sound 3132 n (by norm_num) hm2 hlo hhi sub9_3132
    · exact sub9_sound 7506 n (by norm_num) hm3 hlo hhi sub9_7506
    · exact sub9_sound 5562 n (by norm_num) hm4 hlo hhi sub9_5562
    · exact sub9_sound 9936 n (by norm_num) hm5 hlo hhi sub9_9936
    · exact sub9_sound 4104 n (by norm_num) hm6 hlo hhi sub9_4104
    · exact sub9_sound 12852 n (by norm_num) hm7 hlo hhi sub9_12852
    · exact sub9_sound 4752 n (by norm_num) hm8 hlo hhi sub9_4752
    · exact sub9_sound 9126 n (by norm_num) hm9 hlo hhi sub9_9126
    · exact sub9_sound 3294 n (by norm_num) hm10 hlo hhi sub9_3294
    · exact sub9_sound 12042 n (by norm_num) hm11 hlo hhi sub9_12042
    · exact sub9_sound 864 n (by norm_num) hm12 hlo hhi sub9_864
    · exact sub9_sound 9612 n (by norm_num) hm13 hlo hhi sub9_9612
    · exact sub9_sound 2322 n (by norm_num) hm14 hlo hhi sub9_2322
    · exact sub9_sound 6696 n (by norm_num) hm15 hlo hhi sub9_6696
private theorem sub9_5888 : sub9 5888 := by unfold sub9; decide +kernel
private theorem sub9_10262 : sub9 10262 := by unfold sub9; decide +kernel
private theorem sub9_7346 : sub9 7346 := by unfold sub9; decide +kernel
private theorem sub9_11720 : sub9 11720 := by unfold sub9; decide +kernel
private theorem sub9_1028 : sub9 1028 := by unfold sub9; decide +kernel
private theorem sub9_9776 : sub9 9776 := by unfold sub9; decide +kernel
private theorem sub9_2486 : sub9 2486 := by unfold sub9; decide +kernel
private theorem sub9_11234 : sub9 11234 := by unfold sub9; decide +kernel
private theorem sub9_218 : sub9 218 := by unfold sub9; decide +kernel
private theorem sub9_8966 : sub9 8966 := by unfold sub9; decide +kernel
private theorem sub9_1676 : sub9 1676 := by unfold sub9; decide +kernel
private theorem sub9_10424 : sub9 10424 := by unfold sub9; decide +kernel
private theorem sub9_1190 : sub9 1190 := by unfold sub9; decide +kernel
private theorem sub9_5564 : sub9 5564 := by unfold sub9; decide +kernel
private theorem sub9_4106 : sub9 4106 := by unfold sub9; decide +kernel
private theorem sub9_12854 : sub9 12854 := by unfold sub9; decide +kernel

private def liftLeaf_56 (r _ : ℕ) : Bool :=
  decide (r ∈ ([5888, 10262, 7346, 11720, 1028, 9776, 2486, 11234, 218, 8966, 1676, 10424, 1190, 5564, 4106, 12854] : List ℕ))

private theorem lift_56 :
    treeOk liftLeaf_56 4 (3 ^ 5) 162 (stepPow 4) 56 (powTwoMod M 8 56) = true := by
  decide +kernel

private theorem row_56 (n : ℕ) (hmod : n % 162 = 56) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 56 = 2 ^ 56 % M := powTwoMod_eq M 8 56 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_56 (fun m => m % 13122 ∈ ([5888, 10262, 7346, 11720, 1028, 9776, 2486, 11234, 218, 8966, 1676, 10424, 1190, 5564, 4106, 12854] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 56 (powTwoMod M 8 56) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_56 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_56, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 5888 n (by norm_num) hm0 hlo hhi sub9_5888
    · exact sub9_sound 10262 n (by norm_num) hm1 hlo hhi sub9_10262
    · exact sub9_sound 7346 n (by norm_num) hm2 hlo hhi sub9_7346
    · exact sub9_sound 11720 n (by norm_num) hm3 hlo hhi sub9_11720
    · exact sub9_sound 1028 n (by norm_num) hm4 hlo hhi sub9_1028
    · exact sub9_sound 9776 n (by norm_num) hm5 hlo hhi sub9_9776
    · exact sub9_sound 2486 n (by norm_num) hm6 hlo hhi sub9_2486
    · exact sub9_sound 11234 n (by norm_num) hm7 hlo hhi sub9_11234
    · exact sub9_sound 218 n (by norm_num) hm8 hlo hhi sub9_218
    · exact sub9_sound 8966 n (by norm_num) hm9 hlo hhi sub9_8966
    · exact sub9_sound 1676 n (by norm_num) hm10 hlo hhi sub9_1676
    · exact sub9_sound 10424 n (by norm_num) hm11 hlo hhi sub9_10424
    · exact sub9_sound 1190 n (by norm_num) hm12 hlo hhi sub9_1190
    · exact sub9_sound 5564 n (by norm_num) hm13 hlo hhi sub9_5564
    · exact sub9_sound 4106 n (by norm_num) hm14 hlo hhi sub9_4106
    · exact sub9_sound 12854 n (by norm_num) hm15 hlo hhi sub9_12854
private theorem sub9_2006 : sub9 2006 := by unfold sub9; decide +kernel
private theorem sub9_6380 : sub9 6380 := by unfold sub9; decide +kernel
private theorem sub9_3464 : sub9 3464 := by unfold sub9; decide +kernel
private theorem sub9_7838 : sub9 7838 := by unfold sub9; decide +kernel
private theorem sub9_6866 : sub9 6866 := by unfold sub9; decide +kernel
private theorem sub9_11240 : sub9 11240 := by unfold sub9; decide +kernel
private theorem sub9_8324 : sub9 8324 := by unfold sub9; decide +kernel
private theorem sub9_12698 : sub9 12698 := by unfold sub9; decide +kernel
private theorem sub9_386 : sub9 386 := by unfold sub9; decide +kernel
private theorem sub9_9134 : sub9 9134 := by unfold sub9; decide +kernel
private theorem sub9_1844 : sub9 1844 := by unfold sub9; decide +kernel
private theorem sub9_10592 : sub9 10592 := by unfold sub9; decide +kernel
private theorem sub9_872 : sub9 872 := by unfold sub9; decide +kernel
private theorem sub9_5246 : sub9 5246 := by unfold sub9; decide +kernel
private theorem sub9_2330 : sub9 2330 := by unfold sub9; decide +kernel
private theorem sub9_6704 : sub9 6704 := by unfold sub9; decide +kernel

private def liftLeaf_62 (r _ : ℕ) : Bool :=
  decide (r ∈ ([2006, 6380, 3464, 7838, 6866, 11240, 8324, 12698, 386, 9134, 1844, 10592, 872, 5246, 2330, 6704] : List ℕ))

private theorem lift_62 :
    treeOk liftLeaf_62 4 (3 ^ 5) 162 (stepPow 4) 62 (powTwoMod M 8 62) = true := by
  decide +kernel

private theorem row_62 (n : ℕ) (hmod : n % 162 = 62) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 62 = 2 ^ 62 % M := powTwoMod_eq M 8 62 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_62 (fun m => m % 13122 ∈ ([2006, 6380, 3464, 7838, 6866, 11240, 8324, 12698, 386, 9134, 1844, 10592, 872, 5246, 2330, 6704] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 62 (powTwoMod M 8 62) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_62 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_62, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 2006 n (by norm_num) hm0 hlo hhi sub9_2006
    · exact sub9_sound 6380 n (by norm_num) hm1 hlo hhi sub9_6380
    · exact sub9_sound 3464 n (by norm_num) hm2 hlo hhi sub9_3464
    · exact sub9_sound 7838 n (by norm_num) hm3 hlo hhi sub9_7838
    · exact sub9_sound 6866 n (by norm_num) hm4 hlo hhi sub9_6866
    · exact sub9_sound 11240 n (by norm_num) hm5 hlo hhi sub9_11240
    · exact sub9_sound 8324 n (by norm_num) hm6 hlo hhi sub9_8324
    · exact sub9_sound 12698 n (by norm_num) hm7 hlo hhi sub9_12698
    · exact sub9_sound 386 n (by norm_num) hm8 hlo hhi sub9_386
    · exact sub9_sound 9134 n (by norm_num) hm9 hlo hhi sub9_9134
    · exact sub9_sound 1844 n (by norm_num) hm10 hlo hhi sub9_1844
    · exact sub9_sound 10592 n (by norm_num) hm11 hlo hhi sub9_10592
    · exact sub9_sound 872 n (by norm_num) hm12 hlo hhi sub9_872
    · exact sub9_sound 5246 n (by norm_num) hm13 hlo hhi sub9_5246
    · exact sub9_sound 2330 n (by norm_num) hm14 hlo hhi sub9_2330
    · exact sub9_sound 6704 n (by norm_num) hm15 hlo hhi sub9_6704
private theorem sub9_72 : sub9 72 := by unfold sub9; decide +kernel
private theorem sub9_4446 : sub9 4446 := by unfold sub9; decide +kernel
private theorem sub9_7362 : sub9 7362 := by unfold sub9; decide +kernel
private theorem sub9_11736 : sub9 11736 := by unfold sub9; decide +kernel
private theorem sub9_1044 : sub9 1044 := by unfold sub9; decide +kernel
private theorem sub9_9792 : sub9 9792 := by unfold sub9; decide +kernel
private theorem sub9_2502 : sub9 2502 := by unfold sub9; decide +kernel
private theorem sub9_6876 : sub9 6876 := by unfold sub9; decide +kernel
private theorem sub9_1854 : sub9 1854 := by unfold sub9; decide +kernel
private theorem sub9_6228 : sub9 6228 := by unfold sub9; decide +kernel
private theorem sub9_7686 : sub9 7686 := by unfold sub9; decide +kernel
private theorem sub9_12060 : sub9 12060 := by unfold sub9; decide +kernel
private theorem sub9_5256 : sub9 5256 := by unfold sub9; decide +kernel
private theorem sub9_9630 : sub9 9630 := by unfold sub9; decide +kernel
private theorem sub9_3798 : sub9 3798 := by unfold sub9; decide +kernel
private theorem sub9_12546 : sub9 12546 := by unfold sub9; decide +kernel

private def liftLeaf_72 (r _ : ℕ) : Bool :=
  decide (r ∈ ([72, 4446, 7362, 11736, 1044, 9792, 2502, 6876, 1854, 6228, 7686, 12060, 5256, 9630, 3798, 12546] : List ℕ))

private theorem lift_72 :
    treeOk liftLeaf_72 4 (3 ^ 5) 162 (stepPow 4) 72 (powTwoMod M 8 72) = true := by
  decide +kernel

private theorem row_72 (n : ℕ) (hmod : n % 162 = 72) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 72 = 2 ^ 72 % M := powTwoMod_eq M 8 72 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_72 (fun m => m % 13122 ∈ ([72, 4446, 7362, 11736, 1044, 9792, 2502, 6876, 1854, 6228, 7686, 12060, 5256, 9630, 3798, 12546] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 72 (powTwoMod M 8 72) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_72 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_72, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 72 n (by norm_num) hm0 hlo hhi sub9_72
    · exact sub9_sound 4446 n (by norm_num) hm1 hlo hhi sub9_4446
    · exact sub9_sound 7362 n (by norm_num) hm2 hlo hhi sub9_7362
    · exact sub9_sound 11736 n (by norm_num) hm3 hlo hhi sub9_11736
    · exact sub9_sound 1044 n (by norm_num) hm4 hlo hhi sub9_1044
    · exact sub9_sound 9792 n (by norm_num) hm5 hlo hhi sub9_9792
    · exact sub9_sound 2502 n (by norm_num) hm6 hlo hhi sub9_2502
    · exact sub9_sound 6876 n (by norm_num) hm7 hlo hhi sub9_6876
    · exact sub9_sound 1854 n (by norm_num) hm8 hlo hhi sub9_1854
    · exact sub9_sound 6228 n (by norm_num) hm9 hlo hhi sub9_6228
    · exact sub9_sound 7686 n (by norm_num) hm10 hlo hhi sub9_7686
    · exact sub9_sound 12060 n (by norm_num) hm11 hlo hhi sub9_12060
    · exact sub9_sound 5256 n (by norm_num) hm12 hlo hhi sub9_5256
    · exact sub9_sound 9630 n (by norm_num) hm13 hlo hhi sub9_9630
    · exact sub9_sound 3798 n (by norm_num) hm14 hlo hhi sub9_3798
    · exact sub9_sound 12546 n (by norm_num) hm15 hlo hhi sub9_12546
private theorem sub9_560 : sub9 560 := by unfold sub9; decide +kernel
private theorem sub9_4934 : sub9 4934 := by unfold sub9; decide +kernel
private theorem sub9_2018 : sub9 2018 := by unfold sub9; decide +kernel
private theorem sub9_6392 : sub9 6392 := by unfold sub9; decide +kernel
private theorem sub9_1046 : sub9 1046 := by unfold sub9; decide +kernel
private theorem sub9_9794 : sub9 9794 := by unfold sub9; decide +kernel
private theorem sub9_2504 : sub9 2504 := by unfold sub9; decide +kernel
private theorem sub9_11252 : sub9 11252 := by unfold sub9; decide +kernel
private theorem sub9_1856 : sub9 1856 := by unfold sub9; decide +kernel
private theorem sub9_6230 : sub9 6230 := by unfold sub9; decide +kernel
private theorem sub9_3314 : sub9 3314 := by unfold sub9; decide +kernel
private theorem sub9_7688 : sub9 7688 := by unfold sub9; decide +kernel
private theorem sub9_2342 : sub9 2342 := by unfold sub9; decide +kernel
private theorem sub9_11090 : sub9 11090 := by unfold sub9; decide +kernel
private theorem sub9_3800 : sub9 3800 := by unfold sub9; decide +kernel
private theorem sub9_12548 : sub9 12548 := by unfold sub9; decide +kernel

private def liftLeaf_74 (r _ : ℕ) : Bool :=
  decide (r ∈ ([560, 4934, 2018, 6392, 1046, 9794, 2504, 11252, 1856, 6230, 3314, 7688, 2342, 11090, 3800, 12548] : List ℕ))

private theorem lift_74 :
    treeOk liftLeaf_74 4 (3 ^ 5) 162 (stepPow 4) 74 (powTwoMod M 8 74) = true := by
  decide +kernel

private theorem row_74 (n : ℕ) (hmod : n % 162 = 74) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 74 = 2 ^ 74 % M := powTwoMod_eq M 8 74 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_74 (fun m => m % 13122 ∈ ([560, 4934, 2018, 6392, 1046, 9794, 2504, 11252, 1856, 6230, 3314, 7688, 2342, 11090, 3800, 12548] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 74 (powTwoMod M 8 74) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_74 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_74, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 560 n (by norm_num) hm0 hlo hhi sub9_560
    · exact sub9_sound 4934 n (by norm_num) hm1 hlo hhi sub9_4934
    · exact sub9_sound 2018 n (by norm_num) hm2 hlo hhi sub9_2018
    · exact sub9_sound 6392 n (by norm_num) hm3 hlo hhi sub9_6392
    · exact sub9_sound 1046 n (by norm_num) hm4 hlo hhi sub9_1046
    · exact sub9_sound 9794 n (by norm_num) hm5 hlo hhi sub9_9794
    · exact sub9_sound 2504 n (by norm_num) hm6 hlo hhi sub9_2504
    · exact sub9_sound 11252 n (by norm_num) hm7 hlo hhi sub9_11252
    · exact sub9_sound 1856 n (by norm_num) hm8 hlo hhi sub9_1856
    · exact sub9_sound 6230 n (by norm_num) hm9 hlo hhi sub9_6230
    · exact sub9_sound 3314 n (by norm_num) hm10 hlo hhi sub9_3314
    · exact sub9_sound 7688 n (by norm_num) hm11 hlo hhi sub9_7688
    · exact sub9_sound 2342 n (by norm_num) hm12 hlo hhi sub9_2342
    · exact sub9_sound 11090 n (by norm_num) hm13 hlo hhi sub9_11090
    · exact sub9_sound 3800 n (by norm_num) hm14 hlo hhi sub9_3800
    · exact sub9_sound 12548 n (by norm_num) hm15 hlo hhi sub9_12548
private theorem sub9_240 : sub9 240 := by unfold sub9; decide +kernel
private theorem sub9_8988 : sub9 8988 := by unfold sub9; decide +kernel
private theorem sub9_1698 : sub9 1698 := by unfold sub9; decide +kernel
private theorem sub9_6072 : sub9 6072 := by unfold sub9; decide +kernel
private theorem sub9_2184 : sub9 2184 := by unfold sub9; decide +kernel
private theorem sub9_6558 : sub9 6558 := by unfold sub9; decide +kernel
private theorem sub9_8016 : sub9 8016 := by unfold sub9; decide +kernel
private theorem sub9_12390 : sub9 12390 := by unfold sub9; decide +kernel
private theorem sub9_2346 : sub9 2346 := by unfold sub9; decide +kernel
private theorem sub9_6720 : sub9 6720 := by unfold sub9; decide +kernel
private theorem sub9_8178 : sub9 8178 := by unfold sub9; decide +kernel
private theorem sub9_12552 : sub9 12552 := by unfold sub9; decide +kernel
private theorem sub9_1374 : sub9 1374 := by unfold sub9; decide +kernel
private theorem sub9_5748 : sub9 5748 := by unfold sub9; decide +kernel
private theorem sub9_8664 : sub9 8664 := by unfold sub9; decide +kernel
private theorem sub9_13038 : sub9 13038 := by unfold sub9; decide +kernel

private def liftLeaf_78 (r _ : ℕ) : Bool :=
  decide (r ∈ ([240, 8988, 1698, 6072, 2184, 6558, 8016, 12390, 2346, 6720, 8178, 12552, 1374, 5748, 8664, 13038] : List ℕ))

private theorem lift_78 :
    treeOk liftLeaf_78 4 (3 ^ 5) 162 (stepPow 4) 78 (powTwoMod M 8 78) = true := by
  decide +kernel

private theorem row_78 (n : ℕ) (hmod : n % 162 = 78) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 78 = 2 ^ 78 % M := powTwoMod_eq M 8 78 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_78 (fun m => m % 13122 ∈ ([240, 8988, 1698, 6072, 2184, 6558, 8016, 12390, 2346, 6720, 8178, 12552, 1374, 5748, 8664, 13038] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 78 (powTwoMod M 8 78) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_78 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_78, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 240 n (by norm_num) hm0 hlo hhi sub9_240
    · exact sub9_sound 8988 n (by norm_num) hm1 hlo hhi sub9_8988
    · exact sub9_sound 1698 n (by norm_num) hm2 hlo hhi sub9_1698
    · exact sub9_sound 6072 n (by norm_num) hm3 hlo hhi sub9_6072
    · exact sub9_sound 2184 n (by norm_num) hm4 hlo hhi sub9_2184
    · exact sub9_sound 6558 n (by norm_num) hm5 hlo hhi sub9_6558
    · exact sub9_sound 8016 n (by norm_num) hm6 hlo hhi sub9_8016
    · exact sub9_sound 12390 n (by norm_num) hm7 hlo hhi sub9_12390
    · exact sub9_sound 2346 n (by norm_num) hm8 hlo hhi sub9_2346
    · exact sub9_sound 6720 n (by norm_num) hm9 hlo hhi sub9_6720
    · exact sub9_sound 8178 n (by norm_num) hm10 hlo hhi sub9_8178
    · exact sub9_sound 12552 n (by norm_num) hm11 hlo hhi sub9_12552
    · exact sub9_sound 1374 n (by norm_num) hm12 hlo hhi sub9_1374
    · exact sub9_sound 5748 n (by norm_num) hm13 hlo hhi sub9_5748
    · exact sub9_sound 8664 n (by norm_num) hm14 hlo hhi sub9_8664
    · exact sub9_sound 13038 n (by norm_num) hm15 hlo hhi sub9_13038
private theorem sub9_80 : sub9 80 := by unfold sub9; decide +kernel
private theorem sub9_8828 : sub9 8828 := by unfold sub9; decide +kernel
private theorem sub9_7370 : sub9 7370 := by unfold sub9; decide +kernel
private theorem sub9_11744 : sub9 11744 := by unfold sub9; decide +kernel
private theorem sub9_566 : sub9 566 := by unfold sub9; decide +kernel
private theorem sub9_4940 : sub9 4940 := by unfold sub9; decide +kernel
private theorem sub9_3482 : sub9 3482 := by unfold sub9; decide +kernel
private theorem sub9_12230 : sub9 12230 := by unfold sub9; decide +kernel
private theorem sub9_242 : sub9 242 := by unfold sub9; decide +kernel
private theorem sub9_8990 : sub9 8990 := by unfold sub9; decide +kernel
private theorem sub9_1700 : sub9 1700 := by unfold sub9; decide +kernel
private theorem sub9_10448 : sub9 10448 := by unfold sub9; decide +kernel
private theorem sub9_728 : sub9 728 := by unfold sub9; decide +kernel
private theorem sub9_5102 : sub9 5102 := by unfold sub9; decide +kernel
private theorem sub9_2186 : sub9 2186 := by unfold sub9; decide +kernel
private theorem sub9_6560 : sub9 6560 := by unfold sub9; decide +kernel

private def liftLeaf_80 (r _ : ℕ) : Bool :=
  decide (r ∈ ([80, 8828, 7370, 11744, 566, 4940, 3482, 12230, 242, 8990, 1700, 10448, 728, 5102, 2186, 6560] : List ℕ))

private theorem lift_80 :
    treeOk liftLeaf_80 4 (3 ^ 5) 162 (stepPow 4) 80 (powTwoMod M 8 80) = true := by
  decide +kernel

private theorem row_80 (n : ℕ) (hmod : n % 162 = 80) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 80 = 2 ^ 80 % M := powTwoMod_eq M 8 80 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_80 (fun m => m % 13122 ∈ ([80, 8828, 7370, 11744, 566, 4940, 3482, 12230, 242, 8990, 1700, 10448, 728, 5102, 2186, 6560] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 80 (powTwoMod M 8 80) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_80 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_80, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 80 n (by norm_num) hm0 hlo hhi sub9_80
    · exact sub9_sound 8828 n (by norm_num) hm1 hlo hhi sub9_8828
    · exact sub9_sound 7370 n (by norm_num) hm2 hlo hhi sub9_7370
    · exact sub9_sound 11744 n (by norm_num) hm3 hlo hhi sub9_11744
    · exact sub9_sound 566 n (by norm_num) hm4 hlo hhi sub9_566
    · exact sub9_sound 4940 n (by norm_num) hm5 hlo hhi sub9_4940
    · exact sub9_sound 3482 n (by norm_num) hm6 hlo hhi sub9_3482
    · exact sub9_sound 12230 n (by norm_num) hm7 hlo hhi sub9_12230
    · exact sub9_sound 242 n (by norm_num) hm8 hlo hhi sub9_242
    · exact sub9_sound 8990 n (by norm_num) hm9 hlo hhi sub9_8990
    · exact sub9_sound 1700 n (by norm_num) hm10 hlo hhi sub9_1700
    · exact sub9_sound 10448 n (by norm_num) hm11 hlo hhi sub9_10448
    · exact sub9_sound 728 n (by norm_num) hm12 hlo hhi sub9_728
    · exact sub9_sound 5102 n (by norm_num) hm13 hlo hhi sub9_5102
    · exact sub9_sound 2186 n (by norm_num) hm14 hlo hhi sub9_2186
    · exact sub9_sound 6560 n (by norm_num) hm15 hlo hhi sub9_6560
private theorem sub9_2202 : sub9 2202 := by unfold sub9; decide +kernel
private theorem sub9_6576 : sub9 6576 := by unfold sub9; decide +kernel
private theorem sub9_8034 : sub9 8034 := by unfold sub9; decide +kernel
private theorem sub9_12408 : sub9 12408 := by unfold sub9; decide +kernel
private theorem sub9_1230 : sub9 1230 := by unfold sub9; decide +kernel
private theorem sub9_5604 : sub9 5604 := by unfold sub9; decide +kernel
private theorem sub9_8520 : sub9 8520 := by unfold sub9; decide +kernel
private theorem sub9_12894 : sub9 12894 := by unfold sub9; decide +kernel
private theorem sub9_1878 : sub9 1878 := by unfold sub9; decide +kernel
private theorem sub9_10626 : sub9 10626 := by unfold sub9; decide +kernel
private theorem sub9_3336 : sub9 3336 := by unfold sub9; decide +kernel
private theorem sub9_7710 : sub9 7710 := by unfold sub9; decide +kernel
private theorem sub9_1392 : sub9 1392 := by unfold sub9; decide +kernel
private theorem sub9_10140 : sub9 10140 := by unfold sub9; decide +kernel
private theorem sub9_4308 : sub9 4308 := by unfold sub9; decide +kernel
private theorem sub9_8682 : sub9 8682 := by unfold sub9; decide +kernel

private def liftLeaf_96 (r _ : ℕ) : Bool :=
  decide (r ∈ ([2202, 6576, 8034, 12408, 1230, 5604, 8520, 12894, 1878, 10626, 3336, 7710, 1392, 10140, 4308, 8682] : List ℕ))

private theorem lift_96 :
    treeOk liftLeaf_96 4 (3 ^ 5) 162 (stepPow 4) 96 (powTwoMod M 8 96) = true := by
  decide +kernel

private theorem row_96 (n : ℕ) (hmod : n % 162 = 96) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 96 = 2 ^ 96 % M := powTwoMod_eq M 8 96 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_96 (fun m => m % 13122 ∈ ([2202, 6576, 8034, 12408, 1230, 5604, 8520, 12894, 1878, 10626, 3336, 7710, 1392, 10140, 4308, 8682] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 96 (powTwoMod M 8 96) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_96 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_96, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 2202 n (by norm_num) hm0 hlo hhi sub9_2202
    · exact sub9_sound 6576 n (by norm_num) hm1 hlo hhi sub9_6576
    · exact sub9_sound 8034 n (by norm_num) hm2 hlo hhi sub9_8034
    · exact sub9_sound 12408 n (by norm_num) hm3 hlo hhi sub9_12408
    · exact sub9_sound 1230 n (by norm_num) hm4 hlo hhi sub9_1230
    · exact sub9_sound 5604 n (by norm_num) hm5 hlo hhi sub9_5604
    · exact sub9_sound 8520 n (by norm_num) hm6 hlo hhi sub9_8520
    · exact sub9_sound 12894 n (by norm_num) hm7 hlo hhi sub9_12894
    · exact sub9_sound 1878 n (by norm_num) hm8 hlo hhi sub9_1878
    · exact sub9_sound 10626 n (by norm_num) hm9 hlo hhi sub9_10626
    · exact sub9_sound 3336 n (by norm_num) hm10 hlo hhi sub9_3336
    · exact sub9_sound 7710 n (by norm_num) hm11 hlo hhi sub9_7710
    · exact sub9_sound 1392 n (by norm_num) hm12 hlo hhi sub9_1392
    · exact sub9_sound 10140 n (by norm_num) hm13 hlo hhi sub9_10140
    · exact sub9_sound 4308 n (by norm_num) hm14 hlo hhi sub9_4308
    · exact sub9_sound 8682 n (by norm_num) hm15 hlo hhi sub9_8682
private theorem sub9_126 : sub9 126 := by unfold sub9; decide +kernel
private theorem sub9_8874 : sub9 8874 := by unfold sub9; decide +kernel
private theorem sub9_1584 : sub9 1584 := by unfold sub9; decide +kernel
private theorem sub9_5958 : sub9 5958 := by unfold sub9; decide +kernel
private theorem sub9_6444 : sub9 6444 := by unfold sub9; decide +kernel
private theorem sub9_10818 : sub9 10818 := by unfold sub9; decide +kernel
private theorem sub9_3528 : sub9 3528 := by unfold sub9; decide +kernel
private theorem sub9_12276 : sub9 12276 := by unfold sub9; decide +kernel
private theorem sub9_774 : sub9 774 := by unfold sub9; decide +kernel
private theorem sub9_9522 : sub9 9522 := by unfold sub9; decide +kernel
private theorem sub9_3690 : sub9 3690 := by unfold sub9; decide +kernel
private theorem sub9_8064 : sub9 8064 := by unfold sub9; decide +kernel
private theorem sub9_1260 : sub9 1260 := by unfold sub9; decide +kernel
private theorem sub9_5634 : sub9 5634 := by unfold sub9; decide +kernel
private theorem sub9_7092 : sub9 7092 := by unfold sub9; decide +kernel
private theorem sub9_11466 : sub9 11466 := by unfold sub9; decide +kernel

private def liftLeaf_126 (r _ : ℕ) : Bool :=
  decide (r ∈ ([126, 8874, 1584, 5958, 6444, 10818, 3528, 12276, 774, 9522, 3690, 8064, 1260, 5634, 7092, 11466] : List ℕ))

private theorem lift_126 :
    treeOk liftLeaf_126 4 (3 ^ 5) 162 (stepPow 4) 126 (powTwoMod M 8 126) = true := by
  decide +kernel

private theorem row_126 (n : ℕ) (hmod : n % 162 = 126) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 126 = 2 ^ 126 % M := powTwoMod_eq M 8 126 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_126 (fun m => m % 13122 ∈ ([126, 8874, 1584, 5958, 6444, 10818, 3528, 12276, 774, 9522, 3690, 8064, 1260, 5634, 7092, 11466] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 126 (powTwoMod M 8 126) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_126 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_126, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 126 n (by norm_num) hm0 hlo hhi sub9_126
    · exact sub9_sound 8874 n (by norm_num) hm1 hlo hhi sub9_8874
    · exact sub9_sound 1584 n (by norm_num) hm2 hlo hhi sub9_1584
    · exact sub9_sound 5958 n (by norm_num) hm3 hlo hhi sub9_5958
    · exact sub9_sound 6444 n (by norm_num) hm4 hlo hhi sub9_6444
    · exact sub9_sound 10818 n (by norm_num) hm5 hlo hhi sub9_10818
    · exact sub9_sound 3528 n (by norm_num) hm6 hlo hhi sub9_3528
    · exact sub9_sound 12276 n (by norm_num) hm7 hlo hhi sub9_12276
    · exact sub9_sound 774 n (by norm_num) hm8 hlo hhi sub9_774
    · exact sub9_sound 9522 n (by norm_num) hm9 hlo hhi sub9_9522
    · exact sub9_sound 3690 n (by norm_num) hm10 hlo hhi sub9_3690
    · exact sub9_sound 8064 n (by norm_num) hm11 hlo hhi sub9_8064
    · exact sub9_sound 1260 n (by norm_num) hm12 hlo hhi sub9_1260
    · exact sub9_sound 5634 n (by norm_num) hm13 hlo hhi sub9_5634
    · exact sub9_sound 7092 n (by norm_num) hm14 hlo hhi sub9_7092
    · exact sub9_sound 11466 n (by norm_num) hm15 hlo hhi sub9_11466
private theorem sub9_5010 : sub9 5010 := by unfold sub9; decide +kernel
private theorem sub9_9384 : sub9 9384 := by unfold sub9; decide +kernel
private theorem sub9_2094 : sub9 2094 := by unfold sub9; decide +kernel
private theorem sub9_10842 : sub9 10842 := by unfold sub9; decide +kernel
private theorem sub9_2580 : sub9 2580 := by unfold sub9; decide +kernel
private theorem sub9_11328 : sub9 11328 := by unfold sub9; decide +kernel
private theorem sub9_4038 : sub9 4038 := by unfold sub9; decide +kernel
private theorem sub9_8412 : sub9 8412 := by unfold sub9; decide +kernel
private theorem sub9_474 : sub9 474 := by unfold sub9; decide +kernel
private theorem sub9_9222 : sub9 9222 := by unfold sub9; decide +kernel
private theorem sub9_1932 : sub9 1932 := by unfold sub9; decide +kernel
private theorem sub9_6306 : sub9 6306 := by unfold sub9; decide +kernel
private theorem sub9_2904 : sub9 2904 := by unfold sub9; decide +kernel
private theorem sub9_7278 : sub9 7278 := by unfold sub9; decide +kernel
private theorem sub9_8736 : sub9 8736 := by unfold sub9; decide +kernel
private theorem sub9_13110 : sub9 13110 := by unfold sub9; decide +kernel

private def liftLeaf_150 (r _ : ℕ) : Bool :=
  decide (r ∈ ([5010, 9384, 2094, 10842, 2580, 11328, 4038, 8412, 474, 9222, 1932, 6306, 2904, 7278, 8736, 13110] : List ℕ))

private theorem lift_150 :
    treeOk liftLeaf_150 4 (3 ^ 5) 162 (stepPow 4) 150 (powTwoMod M 8 150) = true := by
  decide +kernel

private theorem row_150 (n : ℕ) (hmod : n % 162 = 150) (hlo : 100000 < n) (hhi : n < 9565938) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 150 = 2 ^ 150 % M := powTwoMod_eq M 8 150 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_150 (fun m => m % 13122 ∈ ([5010, 9384, 2094, 10842, 2580, 11328, 4038, 8412, 474, 9222, 1932, 6306, 2904, 7278, 8736, 13110] : List ℕ))
    4 5 (3 ^ 5) 162 (stepPow 4) 150 (powTwoMod M 8 150) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_150 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_150, decide_eq_true_eq] at hlf
      have h13 : 2 * 3 ^ (5 + 4 - 1) = 13122 := by norm_num
      rw [h13] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15
    · exact sub9_sound 5010 n (by norm_num) hm0 hlo hhi sub9_5010
    · exact sub9_sound 9384 n (by norm_num) hm1 hlo hhi sub9_9384
    · exact sub9_sound 2094 n (by norm_num) hm2 hlo hhi sub9_2094
    · exact sub9_sound 10842 n (by norm_num) hm3 hlo hhi sub9_10842
    · exact sub9_sound 2580 n (by norm_num) hm4 hlo hhi sub9_2580
    · exact sub9_sound 11328 n (by norm_num) hm5 hlo hhi sub9_11328
    · exact sub9_sound 4038 n (by norm_num) hm6 hlo hhi sub9_4038
    · exact sub9_sound 8412 n (by norm_num) hm7 hlo hhi sub9_8412
    · exact sub9_sound 474 n (by norm_num) hm8 hlo hhi sub9_474
    · exact sub9_sound 9222 n (by norm_num) hm9 hlo hhi sub9_9222
    · exact sub9_sound 1932 n (by norm_num) hm10 hlo hhi sub9_1932
    · exact sub9_sound 6306 n (by norm_num) hm11 hlo hhi sub9_6306
    · exact sub9_sound 2904 n (by norm_num) hm12 hlo hhi sub9_2904
    · exact sub9_sound 7278 n (by norm_num) hm13 hlo hhi sub9_7278
    · exact sub9_sound 8736 n (by norm_num) hm14 hlo hhi sub9_8736
    · exact sub9_sound 13110 n (by norm_num) hm15 hlo hhi sub9_13110

private theorem endpoint_9565938 : 2 ∈ Nat.digits 3 (2 ^ 9565938) := by
  have hpow : 9565938 = 2 * (3 ^ 14 * 1) := by norm_num
  rw [hpow]
  exact valDigit0_15 14 1 1 (by decide) (by decide) (by decide +kernel)

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1.H1 := by
  intro n hlo hhi hr
  by_cases heq : n = 9565938
  · exact heq ▸ endpoint_9565938
  have hlt : n < 9565938 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h0 | h2 | h8 | h20 | h24 | h26 | h54 | h56 | h62 | h72 | h74 | h78 | h80 | h96 | h126 | h150
  · exact row_0 n h0 hlo hlt
  · exact row_2 n h2 hlo hlt
  · exact row_8 n h8 hlo hlt
  · exact row_20 n h20 hlo hlt
  · exact row_24 n h24 hlo hlt
  · exact row_26 n h26 hlo hlt
  · exact row_54 n h54 hlo hlt
  · exact row_56 n h56 hlo hlt
  · exact row_62 n h62 hlo hlt
  · exact row_72 n h72 hlo hlt
  · exact row_74 n h74 hlo hlt
  · exact row_78 n h78 hlo hlt
  · exact row_80 n h80 hlo hlt
  · exact row_96 n h96 hlo hlt
  · exact row_126 n h126 hlo hlt
  · exact row_150 n h150 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H1.main
