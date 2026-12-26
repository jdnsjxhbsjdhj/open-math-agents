import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H1.

We verify all exponents n in (200000, 28697814] in the fourteen residue classes
modulo 162 using a Hensel lifting tree modulo powers of three. Lifting from the
14 classes mod 162 five levels to 448 surviving classes mod 39366 (2 * 3 ^ 9) and
then descending six further levels (each subtree having at most 64 leaves) covers
every n < 28697814 (2 * 3 ^ 15) modulo 3 ^ 43. Since 28697814 % 162 = 0 is outside
the fourteen classes, no endpoint case is needed.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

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
  decide (r ≤ 200000) || hasTwo K x

private def s10 : ℕ := stepPow 9

private def sub10 (r10 : ℕ) : Prop :=
  treeOk leafSmall 6 (3 ^ 10) 39366 s10 r10 (powTwoMod M 16 r10) = true

private theorem sub10_sound (r10 n : ℕ) (hr10 : r10 < 2 ^ 16)
    (hmod : n % 39366 = r10) (hlo : 200000 < n) (hhi : n < 28697814)
    (hok : sub10 r10) : 2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 16 r10 = 2 ^ r10 % M := powTwoMod_eq M 16 r10 hr10
  have hs : s10 = 2 ^ (2 * 3 ^ (10 - 1)) % M := by
    dsimp only [s10]
    rw [show 10 - 1 = 9 from rfl]
    exact stepPow_eq 9
  have hres := treeOk_sound leafSmall (fun m => 2 ∈ Nat.digits 3 (2 ^ m))
    6 10 (3 ^ 10) 39366 s10 r10 (powTwoMod M 16 r10) n
    (by decide) (by decide) rfl (by decide) hs hx hmod hok (by
      intro r' x' hx' hm' hlf
      have hper : 2 * 3 ^ (10 + 6 - 1) = 28697814 := by norm_num
      rw [hper, Nat.mod_eq_of_lt hhi] at hm'
      subst hm'
      simp only [leafSmall, Bool.or_eq_true, decide_eq_true_eq] at hlf
      rcases hlf with hle | h2
      · omega
      · obtain ⟨i, hi, hdig⟩ := hasTwoSound K x' h2
        apply digitTwo (i := i)
        rw [digitModPow (2 ^ n) K i hi, show (3 : ℕ) ^ K = M from rfl, ← hx']
        exact hdig)
  rcases hres with h | h <;> exact h

private theorem sub10_2 : sub10 2 := by unfold sub10; decide +kernel
private theorem sub10_13124 : sub10 13124 := by unfold sub10; decide +kernel
private theorem sub10_4376 : sub10 4376 := by unfold sub10; decide +kernel
private theorem sub10_17498 : sub10 17498 := by unfold sub10; decide +kernel
private theorem sub10_1460 : sub10 1460 := by unfold sub10; decide +kernel
private theorem sub10_27704 : sub10 27704 := by unfold sub10; decide +kernel
private theorem sub10_5834 : sub10 5834 := by unfold sub10; decide +kernel
private theorem sub10_32078 : sub10 32078 := by unfold sub10; decide +kernel
private theorem sub10_13610 : sub10 13610 := by unfold sub10; decide +kernel
private theorem sub10_26732 : sub10 26732 := by unfold sub10; decide +kernel
private theorem sub10_9236 : sub10 9236 := by unfold sub10; decide +kernel
private theorem sub10_22358 : sub10 22358 := by unfold sub10; decide +kernel
private theorem sub10_1946 : sub10 1946 := by unfold sub10; decide +kernel
private theorem sub10_15068 : sub10 15068 := by unfold sub10; decide +kernel
private theorem sub10_10694 : sub10 10694 := by unfold sub10; decide +kernel
private theorem sub10_36938 : sub10 36938 := by unfold sub10; decide +kernel
private theorem sub10_4538 : sub10 4538 := by unfold sub10; decide +kernel
private theorem sub10_17660 : sub10 17660 := by unfold sub10; decide +kernel
private theorem sub10_8912 : sub10 8912 := by unfold sub10; decide +kernel
private theorem sub10_22034 : sub10 22034 := by unfold sub10; decide +kernel
private theorem sub10_16202 : sub10 16202 := by unfold sub10; decide +kernel
private theorem sub10_29324 : sub10 29324 := by unfold sub10; decide +kernel
private theorem sub10_20576 : sub10 20576 := by unfold sub10; decide +kernel
private theorem sub10_33698 : sub10 33698 := by unfold sub10; decide +kernel
private theorem sub10_13772 : sub10 13772 := by unfold sub10; decide +kernel
private theorem sub10_26894 : sub10 26894 := by unfold sub10; decide +kernel
private theorem sub10_18146 : sub10 18146 := by unfold sub10; decide +kernel
private theorem sub10_31268 : sub10 31268 := by unfold sub10; decide +kernel
private theorem sub10_3566 : sub10 3566 := by unfold sub10; decide +kernel
private theorem sub10_29810 : sub10 29810 := by unfold sub10; decide +kernel
private theorem sub10_25436 : sub10 25436 := by unfold sub10; decide +kernel
private theorem sub10_38558 : sub10 38558 := by unfold sub10; decide +kernel
private def liftLeaf_2 (r _ : ℕ) : Bool :=
  decide (r ∈ ([2, 13124, 4376, 17498, 1460, 27704, 5834, 32078, 13610, 26732, 9236, 22358, 1946, 15068, 10694, 36938, 4538, 17660, 8912, 22034, 16202, 29324, 20576, 33698, 13772, 26894, 18146, 31268, 3566, 29810, 25436, 38558] : List ℕ))
private theorem lift_2 :
    treeOk liftLeaf_2 5 (3 ^ 5) 162 (stepPow 4) 2 (powTwoMod M 8 2) = true := by
  decide +kernel
private theorem row_2 (n : ℕ) (hmod : n % 162 = 2) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 2 = 2 ^ 2 % M := powTwoMod_eq M 8 2 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_2 (fun m => m % 39366 ∈ ([2, 13124, 4376, 17498, 1460, 27704, 5834, 32078, 13610, 26732, 9236, 22358, 1946, 15068, 10694, 36938, 4538, 17660, 8912, 22034, 16202, 29324, 20576, 33698, 13772, 26894, 18146, 31268, 3566, 29810, 25436, 38558] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 2 (powTwoMod M 8 2) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_2 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_2, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 2 n (by norm_num) hm0 hlo hhi sub10_2
    · exact sub10_sound 13124 n (by norm_num) hm1 hlo hhi sub10_13124
    · exact sub10_sound 4376 n (by norm_num) hm2 hlo hhi sub10_4376
    · exact sub10_sound 17498 n (by norm_num) hm3 hlo hhi sub10_17498
    · exact sub10_sound 1460 n (by norm_num) hm4 hlo hhi sub10_1460
    · exact sub10_sound 27704 n (by norm_num) hm5 hlo hhi sub10_27704
    · exact sub10_sound 5834 n (by norm_num) hm6 hlo hhi sub10_5834
    · exact sub10_sound 32078 n (by norm_num) hm7 hlo hhi sub10_32078
    · exact sub10_sound 13610 n (by norm_num) hm8 hlo hhi sub10_13610
    · exact sub10_sound 26732 n (by norm_num) hm9 hlo hhi sub10_26732
    · exact sub10_sound 9236 n (by norm_num) hm10 hlo hhi sub10_9236
    · exact sub10_sound 22358 n (by norm_num) hm11 hlo hhi sub10_22358
    · exact sub10_sound 1946 n (by norm_num) hm12 hlo hhi sub10_1946
    · exact sub10_sound 15068 n (by norm_num) hm13 hlo hhi sub10_15068
    · exact sub10_sound 10694 n (by norm_num) hm14 hlo hhi sub10_10694
    · exact sub10_sound 36938 n (by norm_num) hm15 hlo hhi sub10_36938
    · exact sub10_sound 4538 n (by norm_num) hm16 hlo hhi sub10_4538
    · exact sub10_sound 17660 n (by norm_num) hm17 hlo hhi sub10_17660
    · exact sub10_sound 8912 n (by norm_num) hm18 hlo hhi sub10_8912
    · exact sub10_sound 22034 n (by norm_num) hm19 hlo hhi sub10_22034
    · exact sub10_sound 16202 n (by norm_num) hm20 hlo hhi sub10_16202
    · exact sub10_sound 29324 n (by norm_num) hm21 hlo hhi sub10_29324
    · exact sub10_sound 20576 n (by norm_num) hm22 hlo hhi sub10_20576
    · exact sub10_sound 33698 n (by norm_num) hm23 hlo hhi sub10_33698
    · exact sub10_sound 13772 n (by norm_num) hm24 hlo hhi sub10_13772
    · exact sub10_sound 26894 n (by norm_num) hm25 hlo hhi sub10_26894
    · exact sub10_sound 18146 n (by norm_num) hm26 hlo hhi sub10_18146
    · exact sub10_sound 31268 n (by norm_num) hm27 hlo hhi sub10_31268
    · exact sub10_sound 3566 n (by norm_num) hm28 hlo hhi sub10_3566
    · exact sub10_sound 29810 n (by norm_num) hm29 hlo hhi sub10_29810
    · exact sub10_sound 25436 n (by norm_num) hm30 hlo hhi sub10_25436
    · exact sub10_sound 38558 n (by norm_num) hm31 hlo hhi sub10_38558

private theorem sub10_8 : sub10 8 := by unfold sub10; decide +kernel
private theorem sub10_13130 : sub10 13130 := by unfold sub10; decide +kernel
private theorem sub10_4382 : sub10 4382 := by unfold sub10; decide +kernel
private theorem sub10_17504 : sub10 17504 := by unfold sub10; decide +kernel
private theorem sub10_14588 : sub10 14588 := by unfold sub10; decide +kernel
private theorem sub10_27710 : sub10 27710 := by unfold sub10; decide +kernel
private theorem sub10_18962 : sub10 18962 := by unfold sub10; decide +kernel
private theorem sub10_32084 : sub10 32084 := by unfold sub10; decide +kernel
private theorem sub10_17990 : sub10 17990 := by unfold sub10; decide +kernel
private theorem sub10_31112 : sub10 31112 := by unfold sub10; decide +kernel
private theorem sub10_22364 : sub10 22364 := by unfold sub10; decide +kernel
private theorem sub10_35486 : sub10 35486 := by unfold sub10; decide +kernel
private theorem sub10_6326 : sub10 6326 := by unfold sub10; decide +kernel
private theorem sub10_32570 : sub10 32570 := by unfold sub10; decide +kernel
private theorem sub10_10700 : sub10 10700 := by unfold sub10; decide +kernel
private theorem sub10_36944 : sub10 36944 := by unfold sub10; decide +kernel
private theorem sub10_332 : sub10 332 := by unfold sub10; decide +kernel
private theorem sub10_13454 : sub10 13454 := by unfold sub10; decide +kernel
private theorem sub10_4706 : sub10 4706 := by unfold sub10; decide +kernel
private theorem sub10_17828 : sub10 17828 := by unfold sub10; decide +kernel
private theorem sub10_3248 : sub10 3248 := by unfold sub10; decide +kernel
private theorem sub10_29492 : sub10 29492 := by unfold sub10; decide +kernel
private theorem sub10_25118 : sub10 25118 := by unfold sub10; decide +kernel
private theorem sub10_38240 : sub10 38240 := by unfold sub10; decide +kernel
private theorem sub10_7136 : sub10 7136 := by unfold sub10; decide +kernel
private theorem sub10_20258 : sub10 20258 := by unfold sub10; decide +kernel
private theorem sub10_11510 : sub10 11510 := by unfold sub10; decide +kernel
private theorem sub10_24632 : sub10 24632 := by unfold sub10; decide +kernel
private theorem sub10_21716 : sub10 21716 := by unfold sub10; decide +kernel
private theorem sub10_34838 : sub10 34838 := by unfold sub10; decide +kernel
private theorem sub10_26090 : sub10 26090 := by unfold sub10; decide +kernel
private theorem sub10_39212 : sub10 39212 := by unfold sub10; decide +kernel
private def liftLeaf_8 (r _ : ℕ) : Bool :=
  decide (r ∈ ([8, 13130, 4382, 17504, 14588, 27710, 18962, 32084, 17990, 31112, 22364, 35486, 6326, 32570, 10700, 36944, 332, 13454, 4706, 17828, 3248, 29492, 25118, 38240, 7136, 20258, 11510, 24632, 21716, 34838, 26090, 39212] : List ℕ))
private theorem lift_8 :
    treeOk liftLeaf_8 5 (3 ^ 5) 162 (stepPow 4) 8 (powTwoMod M 8 8) = true := by
  decide +kernel
private theorem row_8 (n : ℕ) (hmod : n % 162 = 8) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 8 = 2 ^ 8 % M := powTwoMod_eq M 8 8 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_8 (fun m => m % 39366 ∈ ([8, 13130, 4382, 17504, 14588, 27710, 18962, 32084, 17990, 31112, 22364, 35486, 6326, 32570, 10700, 36944, 332, 13454, 4706, 17828, 3248, 29492, 25118, 38240, 7136, 20258, 11510, 24632, 21716, 34838, 26090, 39212] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 8 (powTwoMod M 8 8) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_8 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_8, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 8 n (by norm_num) hm0 hlo hhi sub10_8
    · exact sub10_sound 13130 n (by norm_num) hm1 hlo hhi sub10_13130
    · exact sub10_sound 4382 n (by norm_num) hm2 hlo hhi sub10_4382
    · exact sub10_sound 17504 n (by norm_num) hm3 hlo hhi sub10_17504
    · exact sub10_sound 14588 n (by norm_num) hm4 hlo hhi sub10_14588
    · exact sub10_sound 27710 n (by norm_num) hm5 hlo hhi sub10_27710
    · exact sub10_sound 18962 n (by norm_num) hm6 hlo hhi sub10_18962
    · exact sub10_sound 32084 n (by norm_num) hm7 hlo hhi sub10_32084
    · exact sub10_sound 17990 n (by norm_num) hm8 hlo hhi sub10_17990
    · exact sub10_sound 31112 n (by norm_num) hm9 hlo hhi sub10_31112
    · exact sub10_sound 22364 n (by norm_num) hm10 hlo hhi sub10_22364
    · exact sub10_sound 35486 n (by norm_num) hm11 hlo hhi sub10_35486
    · exact sub10_sound 6326 n (by norm_num) hm12 hlo hhi sub10_6326
    · exact sub10_sound 32570 n (by norm_num) hm13 hlo hhi sub10_32570
    · exact sub10_sound 10700 n (by norm_num) hm14 hlo hhi sub10_10700
    · exact sub10_sound 36944 n (by norm_num) hm15 hlo hhi sub10_36944
    · exact sub10_sound 332 n (by norm_num) hm16 hlo hhi sub10_332
    · exact sub10_sound 13454 n (by norm_num) hm17 hlo hhi sub10_13454
    · exact sub10_sound 4706 n (by norm_num) hm18 hlo hhi sub10_4706
    · exact sub10_sound 17828 n (by norm_num) hm19 hlo hhi sub10_17828
    · exact sub10_sound 3248 n (by norm_num) hm20 hlo hhi sub10_3248
    · exact sub10_sound 29492 n (by norm_num) hm21 hlo hhi sub10_29492
    · exact sub10_sound 25118 n (by norm_num) hm22 hlo hhi sub10_25118
    · exact sub10_sound 38240 n (by norm_num) hm23 hlo hhi sub10_38240
    · exact sub10_sound 7136 n (by norm_num) hm24 hlo hhi sub10_7136
    · exact sub10_sound 20258 n (by norm_num) hm25 hlo hhi sub10_20258
    · exact sub10_sound 11510 n (by norm_num) hm26 hlo hhi sub10_11510
    · exact sub10_sound 24632 n (by norm_num) hm27 hlo hhi sub10_24632
    · exact sub10_sound 21716 n (by norm_num) hm28 hlo hhi sub10_21716
    · exact sub10_sound 34838 n (by norm_num) hm29 hlo hhi sub10_34838
    · exact sub10_sound 26090 n (by norm_num) hm30 hlo hhi sub10_26090
    · exact sub10_sound 39212 n (by norm_num) hm31 hlo hhi sub10_39212

private theorem sub10_1478 : sub10 1478 := by unfold sub10; decide +kernel
private theorem sub10_14600 : sub10 14600 := by unfold sub10; decide +kernel
private theorem sub10_10226 : sub10 10226 := by unfold sub10; decide +kernel
private theorem sub10_36470 : sub10 36470 := by unfold sub10; decide +kernel
private theorem sub10_2936 : sub10 2936 := by unfold sub10; decide +kernel
private theorem sub10_29180 : sub10 29180 := by unfold sub10; decide +kernel
private theorem sub10_24806 : sub10 24806 := by unfold sub10; decide +kernel
private theorem sub10_37928 : sub10 37928 := by unfold sub10; decide +kernel
private theorem sub10_992 : sub10 992 := by unfold sub10; decide +kernel
private theorem sub10_14114 : sub10 14114 := by unfold sub10; decide +kernel
private theorem sub10_5366 : sub10 5366 := by unfold sub10; decide +kernel
private theorem sub10_18488 : sub10 18488 := by unfold sub10; decide +kernel
private theorem sub10_2450 : sub10 2450 := by unfold sub10; decide +kernel
private theorem sub10_28694 : sub10 28694 := by unfold sub10; decide +kernel
private theorem sub10_6824 : sub10 6824 := by unfold sub10; decide +kernel
private theorem sub10_33068 : sub10 33068 := by unfold sub10; decide +kernel
private theorem sub10_15410 : sub10 15410 := by unfold sub10; decide +kernel
private theorem sub10_28532 : sub10 28532 := by unfold sub10; decide +kernel
private theorem sub10_19784 : sub10 19784 := by unfold sub10; decide +kernel
private theorem sub10_32906 : sub10 32906 := by unfold sub10; decide +kernel
private theorem sub10_3746 : sub10 3746 := by unfold sub10; decide +kernel
private theorem sub10_16868 : sub10 16868 := by unfold sub10; decide +kernel
private theorem sub10_8120 : sub10 8120 := by unfold sub10; decide +kernel
private theorem sub10_21242 : sub10 21242 := by unfold sub10; decide +kernel
private theorem sub10_15896 : sub10 15896 := by unfold sub10; decide +kernel
private theorem sub10_29018 : sub10 29018 := by unfold sub10; decide +kernel
private theorem sub10_11522 : sub10 11522 := by unfold sub10; decide +kernel
private theorem sub10_24644 : sub10 24644 := by unfold sub10; decide +kernel
private theorem sub10_4232 : sub10 4232 := by unfold sub10; decide +kernel
private theorem sub10_17354 : sub10 17354 := by unfold sub10; decide +kernel
private theorem sub10_12980 : sub10 12980 := by unfold sub10; decide +kernel
private theorem sub10_39224 : sub10 39224 := by unfold sub10; decide +kernel
private def liftLeaf_20 (r _ : ℕ) : Bool :=
  decide (r ∈ ([1478, 14600, 10226, 36470, 2936, 29180, 24806, 37928, 992, 14114, 5366, 18488, 2450, 28694, 6824, 33068, 15410, 28532, 19784, 32906, 3746, 16868, 8120, 21242, 15896, 29018, 11522, 24644, 4232, 17354, 12980, 39224] : List ℕ))
private theorem lift_20 :
    treeOk liftLeaf_20 5 (3 ^ 5) 162 (stepPow 4) 20 (powTwoMod M 8 20) = true := by
  decide +kernel
private theorem row_20 (n : ℕ) (hmod : n % 162 = 20) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 20 = 2 ^ 20 % M := powTwoMod_eq M 8 20 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_20 (fun m => m % 39366 ∈ ([1478, 14600, 10226, 36470, 2936, 29180, 24806, 37928, 992, 14114, 5366, 18488, 2450, 28694, 6824, 33068, 15410, 28532, 19784, 32906, 3746, 16868, 8120, 21242, 15896, 29018, 11522, 24644, 4232, 17354, 12980, 39224] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 20 (powTwoMod M 8 20) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_20 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_20, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 1478 n (by norm_num) hm0 hlo hhi sub10_1478
    · exact sub10_sound 14600 n (by norm_num) hm1 hlo hhi sub10_14600
    · exact sub10_sound 10226 n (by norm_num) hm2 hlo hhi sub10_10226
    · exact sub10_sound 36470 n (by norm_num) hm3 hlo hhi sub10_36470
    · exact sub10_sound 2936 n (by norm_num) hm4 hlo hhi sub10_2936
    · exact sub10_sound 29180 n (by norm_num) hm5 hlo hhi sub10_29180
    · exact sub10_sound 24806 n (by norm_num) hm6 hlo hhi sub10_24806
    · exact sub10_sound 37928 n (by norm_num) hm7 hlo hhi sub10_37928
    · exact sub10_sound 992 n (by norm_num) hm8 hlo hhi sub10_992
    · exact sub10_sound 14114 n (by norm_num) hm9 hlo hhi sub10_14114
    · exact sub10_sound 5366 n (by norm_num) hm10 hlo hhi sub10_5366
    · exact sub10_sound 18488 n (by norm_num) hm11 hlo hhi sub10_18488
    · exact sub10_sound 2450 n (by norm_num) hm12 hlo hhi sub10_2450
    · exact sub10_sound 28694 n (by norm_num) hm13 hlo hhi sub10_28694
    · exact sub10_sound 6824 n (by norm_num) hm14 hlo hhi sub10_6824
    · exact sub10_sound 33068 n (by norm_num) hm15 hlo hhi sub10_33068
    · exact sub10_sound 15410 n (by norm_num) hm16 hlo hhi sub10_15410
    · exact sub10_sound 28532 n (by norm_num) hm17 hlo hhi sub10_28532
    · exact sub10_sound 19784 n (by norm_num) hm18 hlo hhi sub10_19784
    · exact sub10_sound 32906 n (by norm_num) hm19 hlo hhi sub10_32906
    · exact sub10_sound 3746 n (by norm_num) hm20 hlo hhi sub10_3746
    · exact sub10_sound 16868 n (by norm_num) hm21 hlo hhi sub10_16868
    · exact sub10_sound 8120 n (by norm_num) hm22 hlo hhi sub10_8120
    · exact sub10_sound 21242 n (by norm_num) hm23 hlo hhi sub10_21242
    · exact sub10_sound 15896 n (by norm_num) hm24 hlo hhi sub10_15896
    · exact sub10_sound 29018 n (by norm_num) hm25 hlo hhi sub10_29018
    · exact sub10_sound 11522 n (by norm_num) hm26 hlo hhi sub10_11522
    · exact sub10_sound 24644 n (by norm_num) hm27 hlo hhi sub10_24644
    · exact sub10_sound 4232 n (by norm_num) hm28 hlo hhi sub10_4232
    · exact sub10_sound 17354 n (by norm_num) hm29 hlo hhi sub10_17354
    · exact sub10_sound 12980 n (by norm_num) hm30 hlo hhi sub10_12980
    · exact sub10_sound 39224 n (by norm_num) hm31 hlo hhi sub10_39224

private theorem sub10_24 : sub10 24 := by unfold sub10; decide +kernel
private theorem sub10_13146 : sub10 13146 := by unfold sub10; decide +kernel
private theorem sub10_21894 : sub10 21894 := by unfold sub10; decide +kernel
private theorem sub10_35016 : sub10 35016 := by unfold sub10; decide +kernel
private theorem sub10_1482 : sub10 1482 := by unfold sub10; decide +kernel
private theorem sub10_14604 : sub10 14604 := by unfold sub10; decide +kernel
private theorem sub10_18978 : sub10 18978 := by unfold sub10; decide +kernel
private theorem sub10_32100 : sub10 32100 := by unfold sub10; decide +kernel
private theorem sub10_2454 : sub10 2454 := by unfold sub10; decide +kernel
private theorem sub10_15576 : sub10 15576 := by unfold sub10; decide +kernel
private theorem sub10_19950 : sub10 19950 := by unfold sub10; decide +kernel
private theorem sub10_33072 : sub10 33072 := by unfold sub10; decide +kernel
private theorem sub10_21408 : sub10 21408 := by unfold sub10; decide +kernel
private theorem sub10_34530 : sub10 34530 := by unfold sub10; decide +kernel
private theorem sub10_12660 : sub10 12660 := by unfold sub10; decide +kernel
private theorem sub10_38904 : sub10 38904 := by unfold sub10; decide +kernel
private theorem sub10_186 : sub10 186 := by unfold sub10; decide +kernel
private theorem sub10_26430 : sub10 26430 := by unfold sub10; decide +kernel
private theorem sub10_8934 : sub10 8934 := by unfold sub10; decide +kernel
private theorem sub10_22056 : sub10 22056 := by unfold sub10; decide +kernel
private theorem sub10_1644 : sub10 1644 := by unfold sub10; decide +kernel
private theorem sub10_27888 : sub10 27888 := by unfold sub10; decide +kernel
private theorem sub10_6018 : sub10 6018 := by unfold sub10; decide +kernel
private theorem sub10_19140 : sub10 19140 := by unfold sub10; decide +kernel
private theorem sub10_2130 : sub10 2130 := by unfold sub10; decide +kernel
private theorem sub10_28374 : sub10 28374 := by unfold sub10; decide +kernel
private theorem sub10_6504 : sub10 6504 := by unfold sub10; decide +kernel
private theorem sub10_19626 : sub10 19626 := by unfold sub10; decide +kernel
private theorem sub10_7962 : sub10 7962 := by unfold sub10; decide +kernel
private theorem sub10_21084 : sub10 21084 := by unfold sub10; decide +kernel
private theorem sub10_25458 : sub10 25458 := by unfold sub10; decide +kernel
private theorem sub10_38580 : sub10 38580 := by unfold sub10; decide +kernel
private def liftLeaf_24 (r _ : ℕ) : Bool :=
  decide (r ∈ ([24, 13146, 21894, 35016, 1482, 14604, 18978, 32100, 2454, 15576, 19950, 33072, 21408, 34530, 12660, 38904, 186, 26430, 8934, 22056, 1644, 27888, 6018, 19140, 2130, 28374, 6504, 19626, 7962, 21084, 25458, 38580] : List ℕ))
private theorem lift_24 :
    treeOk liftLeaf_24 5 (3 ^ 5) 162 (stepPow 4) 24 (powTwoMod M 8 24) = true := by
  decide +kernel
private theorem row_24 (n : ℕ) (hmod : n % 162 = 24) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 24 = 2 ^ 24 % M := powTwoMod_eq M 8 24 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_24 (fun m => m % 39366 ∈ ([24, 13146, 21894, 35016, 1482, 14604, 18978, 32100, 2454, 15576, 19950, 33072, 21408, 34530, 12660, 38904, 186, 26430, 8934, 22056, 1644, 27888, 6018, 19140, 2130, 28374, 6504, 19626, 7962, 21084, 25458, 38580] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 24 (powTwoMod M 8 24) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_24 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_24, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 24 n (by norm_num) hm0 hlo hhi sub10_24
    · exact sub10_sound 13146 n (by norm_num) hm1 hlo hhi sub10_13146
    · exact sub10_sound 21894 n (by norm_num) hm2 hlo hhi sub10_21894
    · exact sub10_sound 35016 n (by norm_num) hm3 hlo hhi sub10_35016
    · exact sub10_sound 1482 n (by norm_num) hm4 hlo hhi sub10_1482
    · exact sub10_sound 14604 n (by norm_num) hm5 hlo hhi sub10_14604
    · exact sub10_sound 18978 n (by norm_num) hm6 hlo hhi sub10_18978
    · exact sub10_sound 32100 n (by norm_num) hm7 hlo hhi sub10_32100
    · exact sub10_sound 2454 n (by norm_num) hm8 hlo hhi sub10_2454
    · exact sub10_sound 15576 n (by norm_num) hm9 hlo hhi sub10_15576
    · exact sub10_sound 19950 n (by norm_num) hm10 hlo hhi sub10_19950
    · exact sub10_sound 33072 n (by norm_num) hm11 hlo hhi sub10_33072
    · exact sub10_sound 21408 n (by norm_num) hm12 hlo hhi sub10_21408
    · exact sub10_sound 34530 n (by norm_num) hm13 hlo hhi sub10_34530
    · exact sub10_sound 12660 n (by norm_num) hm14 hlo hhi sub10_12660
    · exact sub10_sound 38904 n (by norm_num) hm15 hlo hhi sub10_38904
    · exact sub10_sound 186 n (by norm_num) hm16 hlo hhi sub10_186
    · exact sub10_sound 26430 n (by norm_num) hm17 hlo hhi sub10_26430
    · exact sub10_sound 8934 n (by norm_num) hm18 hlo hhi sub10_8934
    · exact sub10_sound 22056 n (by norm_num) hm19 hlo hhi sub10_22056
    · exact sub10_sound 1644 n (by norm_num) hm20 hlo hhi sub10_1644
    · exact sub10_sound 27888 n (by norm_num) hm21 hlo hhi sub10_27888
    · exact sub10_sound 6018 n (by norm_num) hm22 hlo hhi sub10_6018
    · exact sub10_sound 19140 n (by norm_num) hm23 hlo hhi sub10_19140
    · exact sub10_sound 2130 n (by norm_num) hm24 hlo hhi sub10_2130
    · exact sub10_sound 28374 n (by norm_num) hm25 hlo hhi sub10_28374
    · exact sub10_sound 6504 n (by norm_num) hm26 hlo hhi sub10_6504
    · exact sub10_sound 19626 n (by norm_num) hm27 hlo hhi sub10_19626
    · exact sub10_sound 7962 n (by norm_num) hm28 hlo hhi sub10_7962
    · exact sub10_sound 21084 n (by norm_num) hm29 hlo hhi sub10_21084
    · exact sub10_sound 25458 n (by norm_num) hm30 hlo hhi sub10_25458
    · exact sub10_sound 38580 n (by norm_num) hm31 hlo hhi sub10_38580

private theorem sub10_26 : sub10 26 := by unfold sub10; decide +kernel
private theorem sub10_26270 : sub10 26270 := by unfold sub10; decide +kernel
private theorem sub10_21896 : sub10 21896 := by unfold sub10; decide +kernel
private theorem sub10_35018 : sub10 35018 := by unfold sub10; decide +kernel
private theorem sub10_7316 : sub10 7316 := by unfold sub10; decide +kernel
private theorem sub10_20438 : sub10 20438 := by unfold sub10; decide +kernel
private theorem sub10_11690 : sub10 11690 := by unfold sub10; decide +kernel
private theorem sub10_24812 : sub10 24812 := by unfold sub10; decide +kernel
private theorem sub10_2456 : sub10 2456 := by unfold sub10; decide +kernel
private theorem sub10_15578 : sub10 15578 := by unfold sub10; decide +kernel
private theorem sub10_6830 : sub10 6830 := by unfold sub10; decide +kernel
private theorem sub10_19952 : sub10 19952 := by unfold sub10; decide +kernel
private theorem sub10_17036 : sub10 17036 := by unfold sub10; decide +kernel
private theorem sub10_30158 : sub10 30158 := by unfold sub10; decide +kernel
private theorem sub10_21410 : sub10 21410 := by unfold sub10; decide +kernel
private theorem sub10_34532 : sub10 34532 := by unfold sub10; decide +kernel
private theorem sub10_13310 : sub10 13310 := by unfold sub10; decide +kernel
private theorem sub10_26432 : sub10 26432 := by unfold sub10; decide +kernel
private theorem sub10_8936 : sub10 8936 := by unfold sub10; decide +kernel
private theorem sub10_22058 : sub10 22058 := by unfold sub10; decide +kernel
private theorem sub10_1646 : sub10 1646 := by unfold sub10; decide +kernel
private theorem sub10_27890 : sub10 27890 := by unfold sub10; decide +kernel
private theorem sub10_23516 : sub10 23516 := by unfold sub10; decide +kernel
private theorem sub10_36638 : sub10 36638 := by unfold sub10; decide +kernel
private theorem sub10_18656 : sub10 18656 := by unfold sub10; decide +kernel
private theorem sub10_31778 : sub10 31778 := by unfold sub10; decide +kernel
private theorem sub10_23030 : sub10 23030 := by unfold sub10; decide +kernel
private theorem sub10_36152 : sub10 36152 := by unfold sub10; decide +kernel
private theorem sub10_4076 : sub10 4076 := by unfold sub10; decide +kernel
private theorem sub10_17198 : sub10 17198 := by unfold sub10; decide +kernel
private theorem sub10_8450 : sub10 8450 := by unfold sub10; decide +kernel
private theorem sub10_21572 : sub10 21572 := by unfold sub10; decide +kernel
private def liftLeaf_26 (r _ : ℕ) : Bool :=
  decide (r ∈ ([26, 26270, 21896, 35018, 7316, 20438, 11690, 24812, 2456, 15578, 6830, 19952, 17036, 30158, 21410, 34532, 13310, 26432, 8936, 22058, 1646, 27890, 23516, 36638, 18656, 31778, 23030, 36152, 4076, 17198, 8450, 21572] : List ℕ))
private theorem lift_26 :
    treeOk liftLeaf_26 5 (3 ^ 5) 162 (stepPow 4) 26 (powTwoMod M 8 26) = true := by
  decide +kernel
private theorem row_26 (n : ℕ) (hmod : n % 162 = 26) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 26 = 2 ^ 26 % M := powTwoMod_eq M 8 26 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_26 (fun m => m % 39366 ∈ ([26, 26270, 21896, 35018, 7316, 20438, 11690, 24812, 2456, 15578, 6830, 19952, 17036, 30158, 21410, 34532, 13310, 26432, 8936, 22058, 1646, 27890, 23516, 36638, 18656, 31778, 23030, 36152, 4076, 17198, 8450, 21572] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 26 (powTwoMod M 8 26) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_26 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_26, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 26 n (by norm_num) hm0 hlo hhi sub10_26
    · exact sub10_sound 26270 n (by norm_num) hm1 hlo hhi sub10_26270
    · exact sub10_sound 21896 n (by norm_num) hm2 hlo hhi sub10_21896
    · exact sub10_sound 35018 n (by norm_num) hm3 hlo hhi sub10_35018
    · exact sub10_sound 7316 n (by norm_num) hm4 hlo hhi sub10_7316
    · exact sub10_sound 20438 n (by norm_num) hm5 hlo hhi sub10_20438
    · exact sub10_sound 11690 n (by norm_num) hm6 hlo hhi sub10_11690
    · exact sub10_sound 24812 n (by norm_num) hm7 hlo hhi sub10_24812
    · exact sub10_sound 2456 n (by norm_num) hm8 hlo hhi sub10_2456
    · exact sub10_sound 15578 n (by norm_num) hm9 hlo hhi sub10_15578
    · exact sub10_sound 6830 n (by norm_num) hm10 hlo hhi sub10_6830
    · exact sub10_sound 19952 n (by norm_num) hm11 hlo hhi sub10_19952
    · exact sub10_sound 17036 n (by norm_num) hm12 hlo hhi sub10_17036
    · exact sub10_sound 30158 n (by norm_num) hm13 hlo hhi sub10_30158
    · exact sub10_sound 21410 n (by norm_num) hm14 hlo hhi sub10_21410
    · exact sub10_sound 34532 n (by norm_num) hm15 hlo hhi sub10_34532
    · exact sub10_sound 13310 n (by norm_num) hm16 hlo hhi sub10_13310
    · exact sub10_sound 26432 n (by norm_num) hm17 hlo hhi sub10_26432
    · exact sub10_sound 8936 n (by norm_num) hm18 hlo hhi sub10_8936
    · exact sub10_sound 22058 n (by norm_num) hm19 hlo hhi sub10_22058
    · exact sub10_sound 1646 n (by norm_num) hm20 hlo hhi sub10_1646
    · exact sub10_sound 27890 n (by norm_num) hm21 hlo hhi sub10_27890
    · exact sub10_sound 23516 n (by norm_num) hm22 hlo hhi sub10_23516
    · exact sub10_sound 36638 n (by norm_num) hm23 hlo hhi sub10_36638
    · exact sub10_sound 18656 n (by norm_num) hm24 hlo hhi sub10_18656
    · exact sub10_sound 31778 n (by norm_num) hm25 hlo hhi sub10_31778
    · exact sub10_sound 23030 n (by norm_num) hm26 hlo hhi sub10_23030
    · exact sub10_sound 36152 n (by norm_num) hm27 hlo hhi sub10_36152
    · exact sub10_sound 4076 n (by norm_num) hm28 hlo hhi sub10_4076
    · exact sub10_sound 17198 n (by norm_num) hm29 hlo hhi sub10_17198
    · exact sub10_sound 8450 n (by norm_num) hm30 hlo hhi sub10_8450
    · exact sub10_sound 21572 n (by norm_num) hm31 hlo hhi sub10_21572

private theorem sub10_5888 : sub10 5888 := by unfold sub10; decide +kernel
private theorem sub10_19010 : sub10 19010 := by unfold sub10; decide +kernel
private theorem sub10_10262 : sub10 10262 := by unfold sub10; decide +kernel
private theorem sub10_23384 : sub10 23384 := by unfold sub10; decide +kernel
private theorem sub10_7346 : sub10 7346 := by unfold sub10; decide +kernel
private theorem sub10_33590 : sub10 33590 := by unfold sub10; decide +kernel
private theorem sub10_11720 : sub10 11720 := by unfold sub10; decide +kernel
private theorem sub10_37964 : sub10 37964 := by unfold sub10; decide +kernel
private theorem sub10_1028 : sub10 1028 := by unfold sub10; decide +kernel
private theorem sub10_14150 : sub10 14150 := by unfold sub10; decide +kernel
private theorem sub10_9776 : sub10 9776 := by unfold sub10; decide +kernel
private theorem sub10_36020 : sub10 36020 := by unfold sub10; decide +kernel
private theorem sub10_2486 : sub10 2486 := by unfold sub10; decide +kernel
private theorem sub10_28730 : sub10 28730 := by unfold sub10; decide +kernel
private theorem sub10_24356 : sub10 24356 := by unfold sub10; decide +kernel
private theorem sub10_37478 : sub10 37478 := by unfold sub10; decide +kernel
private theorem sub10_13340 : sub10 13340 := by unfold sub10; decide +kernel
private theorem sub10_26462 : sub10 26462 := by unfold sub10; decide +kernel
private theorem sub10_8966 : sub10 8966 := by unfold sub10; decide +kernel
private theorem sub10_22088 : sub10 22088 := by unfold sub10; decide +kernel
private theorem sub10_1676 : sub10 1676 := by unfold sub10; decide +kernel
private theorem sub10_14798 : sub10 14798 := by unfold sub10; decide +kernel
private theorem sub10_10424 : sub10 10424 := by unfold sub10; decide +kernel
private theorem sub10_36668 : sub10 36668 := by unfold sub10; decide +kernel
private theorem sub10_1190 : sub10 1190 := by unfold sub10; decide +kernel
private theorem sub10_27434 : sub10 27434 := by unfold sub10; decide +kernel
private theorem sub10_5564 : sub10 5564 := by unfold sub10; decide +kernel
private theorem sub10_31808 : sub10 31808 := by unfold sub10; decide +kernel
private theorem sub10_4106 : sub10 4106 := by unfold sub10; decide +kernel
private theorem sub10_17228 : sub10 17228 := by unfold sub10; decide +kernel
private theorem sub10_12854 : sub10 12854 := by unfold sub10; decide +kernel
private theorem sub10_39098 : sub10 39098 := by unfold sub10; decide +kernel
private def liftLeaf_56 (r _ : ℕ) : Bool :=
  decide (r ∈ ([5888, 19010, 10262, 23384, 7346, 33590, 11720, 37964, 1028, 14150, 9776, 36020, 2486, 28730, 24356, 37478, 13340, 26462, 8966, 22088, 1676, 14798, 10424, 36668, 1190, 27434, 5564, 31808, 4106, 17228, 12854, 39098] : List ℕ))
private theorem lift_56 :
    treeOk liftLeaf_56 5 (3 ^ 5) 162 (stepPow 4) 56 (powTwoMod M 8 56) = true := by
  decide +kernel
private theorem row_56 (n : ℕ) (hmod : n % 162 = 56) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 56 = 2 ^ 56 % M := powTwoMod_eq M 8 56 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_56 (fun m => m % 39366 ∈ ([5888, 19010, 10262, 23384, 7346, 33590, 11720, 37964, 1028, 14150, 9776, 36020, 2486, 28730, 24356, 37478, 13340, 26462, 8966, 22088, 1676, 14798, 10424, 36668, 1190, 27434, 5564, 31808, 4106, 17228, 12854, 39098] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 56 (powTwoMod M 8 56) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_56 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_56, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 5888 n (by norm_num) hm0 hlo hhi sub10_5888
    · exact sub10_sound 19010 n (by norm_num) hm1 hlo hhi sub10_19010
    · exact sub10_sound 10262 n (by norm_num) hm2 hlo hhi sub10_10262
    · exact sub10_sound 23384 n (by norm_num) hm3 hlo hhi sub10_23384
    · exact sub10_sound 7346 n (by norm_num) hm4 hlo hhi sub10_7346
    · exact sub10_sound 33590 n (by norm_num) hm5 hlo hhi sub10_33590
    · exact sub10_sound 11720 n (by norm_num) hm6 hlo hhi sub10_11720
    · exact sub10_sound 37964 n (by norm_num) hm7 hlo hhi sub10_37964
    · exact sub10_sound 1028 n (by norm_num) hm8 hlo hhi sub10_1028
    · exact sub10_sound 14150 n (by norm_num) hm9 hlo hhi sub10_14150
    · exact sub10_sound 9776 n (by norm_num) hm10 hlo hhi sub10_9776
    · exact sub10_sound 36020 n (by norm_num) hm11 hlo hhi sub10_36020
    · exact sub10_sound 2486 n (by norm_num) hm12 hlo hhi sub10_2486
    · exact sub10_sound 28730 n (by norm_num) hm13 hlo hhi sub10_28730
    · exact sub10_sound 24356 n (by norm_num) hm14 hlo hhi sub10_24356
    · exact sub10_sound 37478 n (by norm_num) hm15 hlo hhi sub10_37478
    · exact sub10_sound 13340 n (by norm_num) hm16 hlo hhi sub10_13340
    · exact sub10_sound 26462 n (by norm_num) hm17 hlo hhi sub10_26462
    · exact sub10_sound 8966 n (by norm_num) hm18 hlo hhi sub10_8966
    · exact sub10_sound 22088 n (by norm_num) hm19 hlo hhi sub10_22088
    · exact sub10_sound 1676 n (by norm_num) hm20 hlo hhi sub10_1676
    · exact sub10_sound 14798 n (by norm_num) hm21 hlo hhi sub10_14798
    · exact sub10_sound 10424 n (by norm_num) hm22 hlo hhi sub10_10424
    · exact sub10_sound 36668 n (by norm_num) hm23 hlo hhi sub10_36668
    · exact sub10_sound 1190 n (by norm_num) hm24 hlo hhi sub10_1190
    · exact sub10_sound 27434 n (by norm_num) hm25 hlo hhi sub10_27434
    · exact sub10_sound 5564 n (by norm_num) hm26 hlo hhi sub10_5564
    · exact sub10_sound 31808 n (by norm_num) hm27 hlo hhi sub10_31808
    · exact sub10_sound 4106 n (by norm_num) hm28 hlo hhi sub10_4106
    · exact sub10_sound 17228 n (by norm_num) hm29 hlo hhi sub10_17228
    · exact sub10_sound 12854 n (by norm_num) hm30 hlo hhi sub10_12854
    · exact sub10_sound 39098 n (by norm_num) hm31 hlo hhi sub10_39098

private theorem sub10_2006 : sub10 2006 := by unfold sub10; decide +kernel
private theorem sub10_28250 : sub10 28250 := by unfold sub10; decide +kernel
private theorem sub10_6380 : sub10 6380 := by unfold sub10; decide +kernel
private theorem sub10_32624 : sub10 32624 := by unfold sub10; decide +kernel
private theorem sub10_3464 : sub10 3464 := by unfold sub10; decide +kernel
private theorem sub10_16586 : sub10 16586 := by unfold sub10; decide +kernel
private theorem sub10_7838 : sub10 7838 := by unfold sub10; decide +kernel
private theorem sub10_20960 : sub10 20960 := by unfold sub10; decide +kernel
private theorem sub10_6866 : sub10 6866 := by unfold sub10; decide +kernel
private theorem sub10_19988 : sub10 19988 := by unfold sub10; decide +kernel
private theorem sub10_11240 : sub10 11240 := by unfold sub10; decide +kernel
private theorem sub10_24362 : sub10 24362 := by unfold sub10; decide +kernel
private theorem sub10_21446 : sub10 21446 := by unfold sub10; decide +kernel
private theorem sub10_34568 : sub10 34568 := by unfold sub10; decide +kernel
private theorem sub10_25820 : sub10 25820 := by unfold sub10; decide +kernel
private theorem sub10_38942 : sub10 38942 := by unfold sub10; decide +kernel
private theorem sub10_13508 : sub10 13508 := by unfold sub10; decide +kernel
private theorem sub10_26630 : sub10 26630 := by unfold sub10; decide +kernel
private theorem sub10_9134 : sub10 9134 := by unfold sub10; decide +kernel
private theorem sub10_22256 : sub10 22256 := by unfold sub10; decide +kernel
private theorem sub10_1844 : sub10 1844 := by unfold sub10; decide +kernel
private theorem sub10_28088 : sub10 28088 := by unfold sub10; decide +kernel
private theorem sub10_23714 : sub10 23714 := by unfold sub10; decide +kernel
private theorem sub10_36836 : sub10 36836 := by unfold sub10; decide +kernel
private theorem sub10_872 : sub10 872 := by unfold sub10; decide +kernel
private theorem sub10_27116 : sub10 27116 := by unfold sub10; decide +kernel
private theorem sub10_5246 : sub10 5246 := by unfold sub10; decide +kernel
private theorem sub10_31490 : sub10 31490 := by unfold sub10; decide +kernel
private theorem sub10_2330 : sub10 2330 := by unfold sub10; decide +kernel
private theorem sub10_15452 : sub10 15452 := by unfold sub10; decide +kernel
private theorem sub10_6704 : sub10 6704 := by unfold sub10; decide +kernel
private theorem sub10_19826 : sub10 19826 := by unfold sub10; decide +kernel
private def liftLeaf_62 (r _ : ℕ) : Bool :=
  decide (r ∈ ([2006, 28250, 6380, 32624, 3464, 16586, 7838, 20960, 6866, 19988, 11240, 24362, 21446, 34568, 25820, 38942, 13508, 26630, 9134, 22256, 1844, 28088, 23714, 36836, 872, 27116, 5246, 31490, 2330, 15452, 6704, 19826] : List ℕ))
private theorem lift_62 :
    treeOk liftLeaf_62 5 (3 ^ 5) 162 (stepPow 4) 62 (powTwoMod M 8 62) = true := by
  decide +kernel
private theorem row_62 (n : ℕ) (hmod : n % 162 = 62) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 62 = 2 ^ 62 % M := powTwoMod_eq M 8 62 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_62 (fun m => m % 39366 ∈ ([2006, 28250, 6380, 32624, 3464, 16586, 7838, 20960, 6866, 19988, 11240, 24362, 21446, 34568, 25820, 38942, 13508, 26630, 9134, 22256, 1844, 28088, 23714, 36836, 872, 27116, 5246, 31490, 2330, 15452, 6704, 19826] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 62 (powTwoMod M 8 62) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_62 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_62, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 2006 n (by norm_num) hm0 hlo hhi sub10_2006
    · exact sub10_sound 28250 n (by norm_num) hm1 hlo hhi sub10_28250
    · exact sub10_sound 6380 n (by norm_num) hm2 hlo hhi sub10_6380
    · exact sub10_sound 32624 n (by norm_num) hm3 hlo hhi sub10_32624
    · exact sub10_sound 3464 n (by norm_num) hm4 hlo hhi sub10_3464
    · exact sub10_sound 16586 n (by norm_num) hm5 hlo hhi sub10_16586
    · exact sub10_sound 7838 n (by norm_num) hm6 hlo hhi sub10_7838
    · exact sub10_sound 20960 n (by norm_num) hm7 hlo hhi sub10_20960
    · exact sub10_sound 6866 n (by norm_num) hm8 hlo hhi sub10_6866
    · exact sub10_sound 19988 n (by norm_num) hm9 hlo hhi sub10_19988
    · exact sub10_sound 11240 n (by norm_num) hm10 hlo hhi sub10_11240
    · exact sub10_sound 24362 n (by norm_num) hm11 hlo hhi sub10_24362
    · exact sub10_sound 21446 n (by norm_num) hm12 hlo hhi sub10_21446
    · exact sub10_sound 34568 n (by norm_num) hm13 hlo hhi sub10_34568
    · exact sub10_sound 25820 n (by norm_num) hm14 hlo hhi sub10_25820
    · exact sub10_sound 38942 n (by norm_num) hm15 hlo hhi sub10_38942
    · exact sub10_sound 13508 n (by norm_num) hm16 hlo hhi sub10_13508
    · exact sub10_sound 26630 n (by norm_num) hm17 hlo hhi sub10_26630
    · exact sub10_sound 9134 n (by norm_num) hm18 hlo hhi sub10_9134
    · exact sub10_sound 22256 n (by norm_num) hm19 hlo hhi sub10_22256
    · exact sub10_sound 1844 n (by norm_num) hm20 hlo hhi sub10_1844
    · exact sub10_sound 28088 n (by norm_num) hm21 hlo hhi sub10_28088
    · exact sub10_sound 23714 n (by norm_num) hm22 hlo hhi sub10_23714
    · exact sub10_sound 36836 n (by norm_num) hm23 hlo hhi sub10_36836
    · exact sub10_sound 872 n (by norm_num) hm24 hlo hhi sub10_872
    · exact sub10_sound 27116 n (by norm_num) hm25 hlo hhi sub10_27116
    · exact sub10_sound 5246 n (by norm_num) hm26 hlo hhi sub10_5246
    · exact sub10_sound 31490 n (by norm_num) hm27 hlo hhi sub10_31490
    · exact sub10_sound 2330 n (by norm_num) hm28 hlo hhi sub10_2330
    · exact sub10_sound 15452 n (by norm_num) hm29 hlo hhi sub10_15452
    · exact sub10_sound 6704 n (by norm_num) hm30 hlo hhi sub10_6704
    · exact sub10_sound 19826 n (by norm_num) hm31 hlo hhi sub10_19826

private theorem sub10_72 : sub10 72 := by unfold sub10; decide +kernel
private theorem sub10_13194 : sub10 13194 := by unfold sub10; decide +kernel
private theorem sub10_17568 : sub10 17568 := by unfold sub10; decide +kernel
private theorem sub10_30690 : sub10 30690 := by unfold sub10; decide +kernel
private theorem sub10_7362 : sub10 7362 := by unfold sub10; decide +kernel
private theorem sub10_20484 : sub10 20484 := by unfold sub10; decide +kernel
private theorem sub10_24858 : sub10 24858 := by unfold sub10; decide +kernel
private theorem sub10_37980 : sub10 37980 := by unfold sub10; decide +kernel
private theorem sub10_1044 : sub10 1044 := by unfold sub10; decide +kernel
private theorem sub10_14166 : sub10 14166 := by unfold sub10; decide +kernel
private theorem sub10_22914 : sub10 22914 := by unfold sub10; decide +kernel
private theorem sub10_36036 : sub10 36036 := by unfold sub10; decide +kernel
private theorem sub10_15624 : sub10 15624 := by unfold sub10; decide +kernel
private theorem sub10_28746 : sub10 28746 := by unfold sub10; decide +kernel
private theorem sub10_6876 : sub10 6876 := by unfold sub10; decide +kernel
private theorem sub10_33120 : sub10 33120 := by unfold sub10; decide +kernel
private theorem sub10_14976 : sub10 14976 := by unfold sub10; decide +kernel
private theorem sub10_28098 : sub10 28098 := by unfold sub10; decide +kernel
private theorem sub10_6228 : sub10 6228 := by unfold sub10; decide +kernel
private theorem sub10_32472 : sub10 32472 := by unfold sub10; decide +kernel
private theorem sub10_7686 : sub10 7686 := by unfold sub10; decide +kernel
private theorem sub10_20808 : sub10 20808 := by unfold sub10; decide +kernel
private theorem sub10_25182 : sub10 25182 := by unfold sub10; decide +kernel
private theorem sub10_38304 : sub10 38304 := by unfold sub10; decide +kernel
private theorem sub10_5256 : sub10 5256 := by unfold sub10; decide +kernel
private theorem sub10_31500 : sub10 31500 := by unfold sub10; decide +kernel
private theorem sub10_9630 : sub10 9630 := by unfold sub10; decide +kernel
private theorem sub10_22752 : sub10 22752 := by unfold sub10; decide +kernel
private theorem sub10_16920 : sub10 16920 := by unfold sub10; decide +kernel
private theorem sub10_30042 : sub10 30042 := by unfold sub10; decide +kernel
private theorem sub10_12546 : sub10 12546 := by unfold sub10; decide +kernel
private theorem sub10_38790 : sub10 38790 := by unfold sub10; decide +kernel
private def liftLeaf_72 (r _ : ℕ) : Bool :=
  decide (r ∈ ([72, 13194, 17568, 30690, 7362, 20484, 24858, 37980, 1044, 14166, 22914, 36036, 15624, 28746, 6876, 33120, 14976, 28098, 6228, 32472, 7686, 20808, 25182, 38304, 5256, 31500, 9630, 22752, 16920, 30042, 12546, 38790] : List ℕ))
private theorem lift_72 :
    treeOk liftLeaf_72 5 (3 ^ 5) 162 (stepPow 4) 72 (powTwoMod M 8 72) = true := by
  decide +kernel
private theorem row_72 (n : ℕ) (hmod : n % 162 = 72) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 72 = 2 ^ 72 % M := powTwoMod_eq M 8 72 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_72 (fun m => m % 39366 ∈ ([72, 13194, 17568, 30690, 7362, 20484, 24858, 37980, 1044, 14166, 22914, 36036, 15624, 28746, 6876, 33120, 14976, 28098, 6228, 32472, 7686, 20808, 25182, 38304, 5256, 31500, 9630, 22752, 16920, 30042, 12546, 38790] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 72 (powTwoMod M 8 72) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_72 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_72, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 72 n (by norm_num) hm0 hlo hhi sub10_72
    · exact sub10_sound 13194 n (by norm_num) hm1 hlo hhi sub10_13194
    · exact sub10_sound 17568 n (by norm_num) hm2 hlo hhi sub10_17568
    · exact sub10_sound 30690 n (by norm_num) hm3 hlo hhi sub10_30690
    · exact sub10_sound 7362 n (by norm_num) hm4 hlo hhi sub10_7362
    · exact sub10_sound 20484 n (by norm_num) hm5 hlo hhi sub10_20484
    · exact sub10_sound 24858 n (by norm_num) hm6 hlo hhi sub10_24858
    · exact sub10_sound 37980 n (by norm_num) hm7 hlo hhi sub10_37980
    · exact sub10_sound 1044 n (by norm_num) hm8 hlo hhi sub10_1044
    · exact sub10_sound 14166 n (by norm_num) hm9 hlo hhi sub10_14166
    · exact sub10_sound 22914 n (by norm_num) hm10 hlo hhi sub10_22914
    · exact sub10_sound 36036 n (by norm_num) hm11 hlo hhi sub10_36036
    · exact sub10_sound 15624 n (by norm_num) hm12 hlo hhi sub10_15624
    · exact sub10_sound 28746 n (by norm_num) hm13 hlo hhi sub10_28746
    · exact sub10_sound 6876 n (by norm_num) hm14 hlo hhi sub10_6876
    · exact sub10_sound 33120 n (by norm_num) hm15 hlo hhi sub10_33120
    · exact sub10_sound 14976 n (by norm_num) hm16 hlo hhi sub10_14976
    · exact sub10_sound 28098 n (by norm_num) hm17 hlo hhi sub10_28098
    · exact sub10_sound 6228 n (by norm_num) hm18 hlo hhi sub10_6228
    · exact sub10_sound 32472 n (by norm_num) hm19 hlo hhi sub10_32472
    · exact sub10_sound 7686 n (by norm_num) hm20 hlo hhi sub10_7686
    · exact sub10_sound 20808 n (by norm_num) hm21 hlo hhi sub10_20808
    · exact sub10_sound 25182 n (by norm_num) hm22 hlo hhi sub10_25182
    · exact sub10_sound 38304 n (by norm_num) hm23 hlo hhi sub10_38304
    · exact sub10_sound 5256 n (by norm_num) hm24 hlo hhi sub10_5256
    · exact sub10_sound 31500 n (by norm_num) hm25 hlo hhi sub10_31500
    · exact sub10_sound 9630 n (by norm_num) hm26 hlo hhi sub10_9630
    · exact sub10_sound 22752 n (by norm_num) hm27 hlo hhi sub10_22752
    · exact sub10_sound 16920 n (by norm_num) hm28 hlo hhi sub10_16920
    · exact sub10_sound 30042 n (by norm_num) hm29 hlo hhi sub10_30042
    · exact sub10_sound 12546 n (by norm_num) hm30 hlo hhi sub10_12546
    · exact sub10_sound 38790 n (by norm_num) hm31 hlo hhi sub10_38790

private theorem sub10_560 : sub10 560 := by unfold sub10; decide +kernel
private theorem sub10_26804 : sub10 26804 := by unfold sub10; decide +kernel
private theorem sub10_4934 : sub10 4934 := by unfold sub10; decide +kernel
private theorem sub10_31178 : sub10 31178 := by unfold sub10; decide +kernel
private theorem sub10_15140 : sub10 15140 := by unfold sub10; decide +kernel
private theorem sub10_28262 : sub10 28262 := by unfold sub10; decide +kernel
private theorem sub10_19514 : sub10 19514 := by unfold sub10; decide +kernel
private theorem sub10_32636 : sub10 32636 := by unfold sub10; decide +kernel
private theorem sub10_1046 : sub10 1046 := by unfold sub10; decide +kernel
private theorem sub10_27290 : sub10 27290 := by unfold sub10; decide +kernel
private theorem sub10_22916 : sub10 22916 := by unfold sub10; decide +kernel
private theorem sub10_36038 : sub10 36038 := by unfold sub10; decide +kernel
private theorem sub10_15626 : sub10 15626 := by unfold sub10; decide +kernel
private theorem sub10_28748 : sub10 28748 := by unfold sub10; decide +kernel
private theorem sub10_11252 : sub10 11252 := by unfold sub10; decide +kernel
private theorem sub10_24374 : sub10 24374 := by unfold sub10; decide +kernel
private theorem sub10_14978 : sub10 14978 := by unfold sub10; decide +kernel
private theorem sub10_28100 : sub10 28100 := by unfold sub10; decide +kernel
private theorem sub10_19352 : sub10 19352 := by unfold sub10; decide +kernel
private theorem sub10_32474 : sub10 32474 := by unfold sub10; decide +kernel
private theorem sub10_3314 : sub10 3314 := by unfold sub10; decide +kernel
private theorem sub10_16436 : sub10 16436 := by unfold sub10; decide +kernel
private theorem sub10_7688 : sub10 7688 := by unfold sub10; decide +kernel
private theorem sub10_20810 : sub10 20810 := by unfold sub10; decide +kernel
private theorem sub10_15464 : sub10 15464 := by unfold sub10; decide +kernel
private theorem sub10_28586 : sub10 28586 := by unfold sub10; decide +kernel
private theorem sub10_11090 : sub10 11090 := by unfold sub10; decide +kernel
private theorem sub10_24212 : sub10 24212 := by unfold sub10; decide +kernel
private theorem sub10_3800 : sub10 3800 := by unfold sub10; decide +kernel
private theorem sub10_16922 : sub10 16922 := by unfold sub10; decide +kernel
private theorem sub10_12548 : sub10 12548 := by unfold sub10; decide +kernel
private theorem sub10_38792 : sub10 38792 := by unfold sub10; decide +kernel
private def liftLeaf_74 (r _ : ℕ) : Bool :=
  decide (r ∈ ([560, 26804, 4934, 31178, 15140, 28262, 19514, 32636, 1046, 27290, 22916, 36038, 15626, 28748, 11252, 24374, 14978, 28100, 19352, 32474, 3314, 16436, 7688, 20810, 15464, 28586, 11090, 24212, 3800, 16922, 12548, 38792] : List ℕ))
private theorem lift_74 :
    treeOk liftLeaf_74 5 (3 ^ 5) 162 (stepPow 4) 74 (powTwoMod M 8 74) = true := by
  decide +kernel
private theorem row_74 (n : ℕ) (hmod : n % 162 = 74) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 74 = 2 ^ 74 % M := powTwoMod_eq M 8 74 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_74 (fun m => m % 39366 ∈ ([560, 26804, 4934, 31178, 15140, 28262, 19514, 32636, 1046, 27290, 22916, 36038, 15626, 28748, 11252, 24374, 14978, 28100, 19352, 32474, 3314, 16436, 7688, 20810, 15464, 28586, 11090, 24212, 3800, 16922, 12548, 38792] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 74 (powTwoMod M 8 74) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_74 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_74, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 560 n (by norm_num) hm0 hlo hhi sub10_560
    · exact sub10_sound 26804 n (by norm_num) hm1 hlo hhi sub10_26804
    · exact sub10_sound 4934 n (by norm_num) hm2 hlo hhi sub10_4934
    · exact sub10_sound 31178 n (by norm_num) hm3 hlo hhi sub10_31178
    · exact sub10_sound 15140 n (by norm_num) hm4 hlo hhi sub10_15140
    · exact sub10_sound 28262 n (by norm_num) hm5 hlo hhi sub10_28262
    · exact sub10_sound 19514 n (by norm_num) hm6 hlo hhi sub10_19514
    · exact sub10_sound 32636 n (by norm_num) hm7 hlo hhi sub10_32636
    · exact sub10_sound 1046 n (by norm_num) hm8 hlo hhi sub10_1046
    · exact sub10_sound 27290 n (by norm_num) hm9 hlo hhi sub10_27290
    · exact sub10_sound 22916 n (by norm_num) hm10 hlo hhi sub10_22916
    · exact sub10_sound 36038 n (by norm_num) hm11 hlo hhi sub10_36038
    · exact sub10_sound 15626 n (by norm_num) hm12 hlo hhi sub10_15626
    · exact sub10_sound 28748 n (by norm_num) hm13 hlo hhi sub10_28748
    · exact sub10_sound 11252 n (by norm_num) hm14 hlo hhi sub10_11252
    · exact sub10_sound 24374 n (by norm_num) hm15 hlo hhi sub10_24374
    · exact sub10_sound 14978 n (by norm_num) hm16 hlo hhi sub10_14978
    · exact sub10_sound 28100 n (by norm_num) hm17 hlo hhi sub10_28100
    · exact sub10_sound 19352 n (by norm_num) hm18 hlo hhi sub10_19352
    · exact sub10_sound 32474 n (by norm_num) hm19 hlo hhi sub10_32474
    · exact sub10_sound 3314 n (by norm_num) hm20 hlo hhi sub10_3314
    · exact sub10_sound 16436 n (by norm_num) hm21 hlo hhi sub10_16436
    · exact sub10_sound 7688 n (by norm_num) hm22 hlo hhi sub10_7688
    · exact sub10_sound 20810 n (by norm_num) hm23 hlo hhi sub10_20810
    · exact sub10_sound 15464 n (by norm_num) hm24 hlo hhi sub10_15464
    · exact sub10_sound 28586 n (by norm_num) hm25 hlo hhi sub10_28586
    · exact sub10_sound 11090 n (by norm_num) hm26 hlo hhi sub10_11090
    · exact sub10_sound 24212 n (by norm_num) hm27 hlo hhi sub10_24212
    · exact sub10_sound 3800 n (by norm_num) hm28 hlo hhi sub10_3800
    · exact sub10_sound 16922 n (by norm_num) hm29 hlo hhi sub10_16922
    · exact sub10_sound 12548 n (by norm_num) hm30 hlo hhi sub10_12548
    · exact sub10_sound 38792 n (by norm_num) hm31 hlo hhi sub10_38792

private theorem sub10_240 : sub10 240 := by unfold sub10; decide +kernel
private theorem sub10_13362 : sub10 13362 := by unfold sub10; decide +kernel
private theorem sub10_22110 : sub10 22110 := by unfold sub10; decide +kernel
private theorem sub10_35232 : sub10 35232 := by unfold sub10; decide +kernel
private theorem sub10_1698 : sub10 1698 := by unfold sub10; decide +kernel
private theorem sub10_14820 : sub10 14820 := by unfold sub10; decide +kernel
private theorem sub10_19194 : sub10 19194 := by unfold sub10; decide +kernel
private theorem sub10_32316 : sub10 32316 := by unfold sub10; decide +kernel
private theorem sub10_2184 : sub10 2184 := by unfold sub10; decide +kernel
private theorem sub10_15306 : sub10 15306 := by unfold sub10; decide +kernel
private theorem sub10_19680 : sub10 19680 := by unfold sub10; decide +kernel
private theorem sub10_32802 : sub10 32802 := by unfold sub10; decide +kernel
private theorem sub10_21138 : sub10 21138 := by unfold sub10; decide +kernel
private theorem sub10_34260 : sub10 34260 := by unfold sub10; decide +kernel
private theorem sub10_12390 : sub10 12390 := by unfold sub10; decide +kernel
private theorem sub10_38634 : sub10 38634 := by unfold sub10; decide +kernel
private theorem sub10_15468 : sub10 15468 := by unfold sub10; decide +kernel
private theorem sub10_28590 : sub10 28590 := by unfold sub10; decide +kernel
private theorem sub10_6720 : sub10 6720 := by unfold sub10; decide +kernel
private theorem sub10_32964 : sub10 32964 := by unfold sub10; decide +kernel
private theorem sub10_8178 : sub10 8178 := by unfold sub10; decide +kernel
private theorem sub10_34422 : sub10 34422 := by unfold sub10; decide +kernel
private theorem sub10_12552 : sub10 12552 := by unfold sub10; decide +kernel
private theorem sub10_25674 : sub10 25674 := by unfold sub10; decide +kernel
private theorem sub10_14496 : sub10 14496 := by unfold sub10; decide +kernel
private theorem sub10_27618 : sub10 27618 := by unfold sub10; decide +kernel
private theorem sub10_5748 : sub10 5748 := by unfold sub10; decide +kernel
private theorem sub10_31992 : sub10 31992 := by unfold sub10; decide +kernel
private theorem sub10_8664 : sub10 8664 := by unfold sub10; decide +kernel
private theorem sub10_34908 : sub10 34908 := by unfold sub10; decide +kernel
private theorem sub10_13038 : sub10 13038 := by unfold sub10; decide +kernel
private theorem sub10_26160 : sub10 26160 := by unfold sub10; decide +kernel
private def liftLeaf_78 (r _ : ℕ) : Bool :=
  decide (r ∈ ([240, 13362, 22110, 35232, 1698, 14820, 19194, 32316, 2184, 15306, 19680, 32802, 21138, 34260, 12390, 38634, 15468, 28590, 6720, 32964, 8178, 34422, 12552, 25674, 14496, 27618, 5748, 31992, 8664, 34908, 13038, 26160] : List ℕ))
private theorem lift_78 :
    treeOk liftLeaf_78 5 (3 ^ 5) 162 (stepPow 4) 78 (powTwoMod M 8 78) = true := by
  decide +kernel
private theorem row_78 (n : ℕ) (hmod : n % 162 = 78) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 78 = 2 ^ 78 % M := powTwoMod_eq M 8 78 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_78 (fun m => m % 39366 ∈ ([240, 13362, 22110, 35232, 1698, 14820, 19194, 32316, 2184, 15306, 19680, 32802, 21138, 34260, 12390, 38634, 15468, 28590, 6720, 32964, 8178, 34422, 12552, 25674, 14496, 27618, 5748, 31992, 8664, 34908, 13038, 26160] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 78 (powTwoMod M 8 78) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_78 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_78, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 240 n (by norm_num) hm0 hlo hhi sub10_240
    · exact sub10_sound 13362 n (by norm_num) hm1 hlo hhi sub10_13362
    · exact sub10_sound 22110 n (by norm_num) hm2 hlo hhi sub10_22110
    · exact sub10_sound 35232 n (by norm_num) hm3 hlo hhi sub10_35232
    · exact sub10_sound 1698 n (by norm_num) hm4 hlo hhi sub10_1698
    · exact sub10_sound 14820 n (by norm_num) hm5 hlo hhi sub10_14820
    · exact sub10_sound 19194 n (by norm_num) hm6 hlo hhi sub10_19194
    · exact sub10_sound 32316 n (by norm_num) hm7 hlo hhi sub10_32316
    · exact sub10_sound 2184 n (by norm_num) hm8 hlo hhi sub10_2184
    · exact sub10_sound 15306 n (by norm_num) hm9 hlo hhi sub10_15306
    · exact sub10_sound 19680 n (by norm_num) hm10 hlo hhi sub10_19680
    · exact sub10_sound 32802 n (by norm_num) hm11 hlo hhi sub10_32802
    · exact sub10_sound 21138 n (by norm_num) hm12 hlo hhi sub10_21138
    · exact sub10_sound 34260 n (by norm_num) hm13 hlo hhi sub10_34260
    · exact sub10_sound 12390 n (by norm_num) hm14 hlo hhi sub10_12390
    · exact sub10_sound 38634 n (by norm_num) hm15 hlo hhi sub10_38634
    · exact sub10_sound 15468 n (by norm_num) hm16 hlo hhi sub10_15468
    · exact sub10_sound 28590 n (by norm_num) hm17 hlo hhi sub10_28590
    · exact sub10_sound 6720 n (by norm_num) hm18 hlo hhi sub10_6720
    · exact sub10_sound 32964 n (by norm_num) hm19 hlo hhi sub10_32964
    · exact sub10_sound 8178 n (by norm_num) hm20 hlo hhi sub10_8178
    · exact sub10_sound 34422 n (by norm_num) hm21 hlo hhi sub10_34422
    · exact sub10_sound 12552 n (by norm_num) hm22 hlo hhi sub10_12552
    · exact sub10_sound 25674 n (by norm_num) hm23 hlo hhi sub10_25674
    · exact sub10_sound 14496 n (by norm_num) hm24 hlo hhi sub10_14496
    · exact sub10_sound 27618 n (by norm_num) hm25 hlo hhi sub10_27618
    · exact sub10_sound 5748 n (by norm_num) hm26 hlo hhi sub10_5748
    · exact sub10_sound 31992 n (by norm_num) hm27 hlo hhi sub10_31992
    · exact sub10_sound 8664 n (by norm_num) hm28 hlo hhi sub10_8664
    · exact sub10_sound 34908 n (by norm_num) hm29 hlo hhi sub10_34908
    · exact sub10_sound 13038 n (by norm_num) hm30 hlo hhi sub10_13038
    · exact sub10_sound 26160 n (by norm_num) hm31 hlo hhi sub10_26160

private theorem sub10_13202 : sub10 13202 := by unfold sub10; decide +kernel
private theorem sub10_26324 : sub10 26324 := by unfold sub10; decide +kernel
private theorem sub10_8828 : sub10 8828 := by unfold sub10; decide +kernel
private theorem sub10_21950 : sub10 21950 := by unfold sub10; decide +kernel
private theorem sub10_7370 : sub10 7370 := by unfold sub10; decide +kernel
private theorem sub10_33614 : sub10 33614 := by unfold sub10; decide +kernel
private theorem sub10_11744 : sub10 11744 := by unfold sub10; decide +kernel
private theorem sub10_37988 : sub10 37988 := by unfold sub10; decide +kernel
private theorem sub10_13688 : sub10 13688 := by unfold sub10; decide +kernel
private theorem sub10_26810 : sub10 26810 := by unfold sub10; decide +kernel
private theorem sub10_18062 : sub10 18062 := by unfold sub10; decide +kernel
private theorem sub10_31184 : sub10 31184 := by unfold sub10; decide +kernel
private theorem sub10_3482 : sub10 3482 := by unfold sub10; decide +kernel
private theorem sub10_16604 : sub10 16604 := by unfold sub10; decide +kernel
private theorem sub10_12230 : sub10 12230 := by unfold sub10; decide +kernel
private theorem sub10_38474 : sub10 38474 := by unfold sub10; decide +kernel
private theorem sub10_242 : sub10 242 := by unfold sub10; decide +kernel
private theorem sub10_26486 : sub10 26486 := by unfold sub10; decide +kernel
private theorem sub10_22112 : sub10 22112 := by unfold sub10; decide +kernel
private theorem sub10_35234 : sub10 35234 := by unfold sub10; decide +kernel
private theorem sub10_1700 : sub10 1700 := by unfold sub10; decide +kernel
private theorem sub10_14822 : sub10 14822 := by unfold sub10; decide +kernel
private theorem sub10_10448 : sub10 10448 := by unfold sub10; decide +kernel
private theorem sub10_36692 : sub10 36692 := by unfold sub10; decide +kernel
private theorem sub10_728 : sub10 728 := by unfold sub10; decide +kernel
private theorem sub10_26972 : sub10 26972 := by unfold sub10; decide +kernel
private theorem sub10_5102 : sub10 5102 := by unfold sub10; decide +kernel
private theorem sub10_31346 : sub10 31346 := by unfold sub10; decide +kernel
private theorem sub10_2186 : sub10 2186 := by unfold sub10; decide +kernel
private theorem sub10_15308 : sub10 15308 := by unfold sub10; decide +kernel
private theorem sub10_6560 : sub10 6560 := by unfold sub10; decide +kernel
private theorem sub10_19682 : sub10 19682 := by unfold sub10; decide +kernel
private def liftLeaf_80 (r _ : ℕ) : Bool :=
  decide (r ∈ ([13202, 26324, 8828, 21950, 7370, 33614, 11744, 37988, 13688, 26810, 18062, 31184, 3482, 16604, 12230, 38474, 242, 26486, 22112, 35234, 1700, 14822, 10448, 36692, 728, 26972, 5102, 31346, 2186, 15308, 6560, 19682] : List ℕ))
private theorem lift_80 :
    treeOk liftLeaf_80 5 (3 ^ 5) 162 (stepPow 4) 80 (powTwoMod M 8 80) = true := by
  decide +kernel
private theorem row_80 (n : ℕ) (hmod : n % 162 = 80) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 80 = 2 ^ 80 % M := powTwoMod_eq M 8 80 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_80 (fun m => m % 39366 ∈ ([13202, 26324, 8828, 21950, 7370, 33614, 11744, 37988, 13688, 26810, 18062, 31184, 3482, 16604, 12230, 38474, 242, 26486, 22112, 35234, 1700, 14822, 10448, 36692, 728, 26972, 5102, 31346, 2186, 15308, 6560, 19682] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 80 (powTwoMod M 8 80) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_80 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_80, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 13202 n (by norm_num) hm0 hlo hhi sub10_13202
    · exact sub10_sound 26324 n (by norm_num) hm1 hlo hhi sub10_26324
    · exact sub10_sound 8828 n (by norm_num) hm2 hlo hhi sub10_8828
    · exact sub10_sound 21950 n (by norm_num) hm3 hlo hhi sub10_21950
    · exact sub10_sound 7370 n (by norm_num) hm4 hlo hhi sub10_7370
    · exact sub10_sound 33614 n (by norm_num) hm5 hlo hhi sub10_33614
    · exact sub10_sound 11744 n (by norm_num) hm6 hlo hhi sub10_11744
    · exact sub10_sound 37988 n (by norm_num) hm7 hlo hhi sub10_37988
    · exact sub10_sound 13688 n (by norm_num) hm8 hlo hhi sub10_13688
    · exact sub10_sound 26810 n (by norm_num) hm9 hlo hhi sub10_26810
    · exact sub10_sound 18062 n (by norm_num) hm10 hlo hhi sub10_18062
    · exact sub10_sound 31184 n (by norm_num) hm11 hlo hhi sub10_31184
    · exact sub10_sound 3482 n (by norm_num) hm12 hlo hhi sub10_3482
    · exact sub10_sound 16604 n (by norm_num) hm13 hlo hhi sub10_16604
    · exact sub10_sound 12230 n (by norm_num) hm14 hlo hhi sub10_12230
    · exact sub10_sound 38474 n (by norm_num) hm15 hlo hhi sub10_38474
    · exact sub10_sound 242 n (by norm_num) hm16 hlo hhi sub10_242
    · exact sub10_sound 26486 n (by norm_num) hm17 hlo hhi sub10_26486
    · exact sub10_sound 22112 n (by norm_num) hm18 hlo hhi sub10_22112
    · exact sub10_sound 35234 n (by norm_num) hm19 hlo hhi sub10_35234
    · exact sub10_sound 1700 n (by norm_num) hm20 hlo hhi sub10_1700
    · exact sub10_sound 14822 n (by norm_num) hm21 hlo hhi sub10_14822
    · exact sub10_sound 10448 n (by norm_num) hm22 hlo hhi sub10_10448
    · exact sub10_sound 36692 n (by norm_num) hm23 hlo hhi sub10_36692
    · exact sub10_sound 728 n (by norm_num) hm24 hlo hhi sub10_728
    · exact sub10_sound 26972 n (by norm_num) hm25 hlo hhi sub10_26972
    · exact sub10_sound 5102 n (by norm_num) hm26 hlo hhi sub10_5102
    · exact sub10_sound 31346 n (by norm_num) hm27 hlo hhi sub10_31346
    · exact sub10_sound 2186 n (by norm_num) hm28 hlo hhi sub10_2186
    · exact sub10_sound 15308 n (by norm_num) hm29 hlo hhi sub10_15308
    · exact sub10_sound 6560 n (by norm_num) hm30 hlo hhi sub10_6560
    · exact sub10_sound 19682 n (by norm_num) hm31 hlo hhi sub10_19682

private theorem sub10_2202 : sub10 2202 := by unfold sub10; decide +kernel
private theorem sub10_28446 : sub10 28446 := by unfold sub10; decide +kernel
private theorem sub10_6576 : sub10 6576 := by unfold sub10; decide +kernel
private theorem sub10_19698 : sub10 19698 := by unfold sub10; decide +kernel
private theorem sub10_8034 : sub10 8034 := by unfold sub10; decide +kernel
private theorem sub10_21156 : sub10 21156 := by unfold sub10; decide +kernel
private theorem sub10_25530 : sub10 25530 := by unfold sub10; decide +kernel
private theorem sub10_38652 : sub10 38652 := by unfold sub10; decide +kernel
private theorem sub10_14352 : sub10 14352 := by unfold sub10; decide +kernel
private theorem sub10_27474 : sub10 27474 := by unfold sub10; decide +kernel
private theorem sub10_5604 : sub10 5604 := by unfold sub10; decide +kernel
private theorem sub10_31848 : sub10 31848 := by unfold sub10; decide +kernel
private theorem sub10_8520 : sub10 8520 := by unfold sub10; decide +kernel
private theorem sub10_34764 : sub10 34764 := by unfold sub10; decide +kernel
private theorem sub10_12894 : sub10 12894 := by unfold sub10; decide +kernel
private theorem sub10_26016 : sub10 26016 := by unfold sub10; decide +kernel
private theorem sub10_1878 : sub10 1878 := by unfold sub10; decide +kernel
private theorem sub10_15000 : sub10 15000 := by unfold sub10; decide +kernel
private theorem sub10_23748 : sub10 23748 := by unfold sub10; decide +kernel
private theorem sub10_36870 : sub10 36870 := by unfold sub10; decide +kernel
private theorem sub10_3336 : sub10 3336 := by unfold sub10; decide +kernel
private theorem sub10_16458 : sub10 16458 := by unfold sub10; decide +kernel
private theorem sub10_20832 : sub10 20832 := by unfold sub10; decide +kernel
private theorem sub10_33954 : sub10 33954 := by unfold sub10; decide +kernel
private theorem sub10_14514 : sub10 14514 := by unfold sub10; decide +kernel
private theorem sub10_27636 : sub10 27636 := by unfold sub10; decide +kernel
private theorem sub10_10140 : sub10 10140 := by unfold sub10; decide +kernel
private theorem sub10_36384 : sub10 36384 := by unfold sub10; decide +kernel
private theorem sub10_17430 : sub10 17430 := by unfold sub10; decide +kernel
private theorem sub10_30552 : sub10 30552 := by unfold sub10; decide +kernel
private theorem sub10_8682 : sub10 8682 := by unfold sub10; decide +kernel
private theorem sub10_34926 : sub10 34926 := by unfold sub10; decide +kernel
private def liftLeaf_96 (r _ : ℕ) : Bool :=
  decide (r ∈ ([2202, 28446, 6576, 19698, 8034, 21156, 25530, 38652, 14352, 27474, 5604, 31848, 8520, 34764, 12894, 26016, 1878, 15000, 23748, 36870, 3336, 16458, 20832, 33954, 14514, 27636, 10140, 36384, 17430, 30552, 8682, 34926] : List ℕ))
private theorem lift_96 :
    treeOk liftLeaf_96 5 (3 ^ 5) 162 (stepPow 4) 96 (powTwoMod M 8 96) = true := by
  decide +kernel
private theorem row_96 (n : ℕ) (hmod : n % 162 = 96) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 96 = 2 ^ 96 % M := powTwoMod_eq M 8 96 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_96 (fun m => m % 39366 ∈ ([2202, 28446, 6576, 19698, 8034, 21156, 25530, 38652, 14352, 27474, 5604, 31848, 8520, 34764, 12894, 26016, 1878, 15000, 23748, 36870, 3336, 16458, 20832, 33954, 14514, 27636, 10140, 36384, 17430, 30552, 8682, 34926] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 96 (powTwoMod M 8 96) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_96 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_96, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 2202 n (by norm_num) hm0 hlo hhi sub10_2202
    · exact sub10_sound 28446 n (by norm_num) hm1 hlo hhi sub10_28446
    · exact sub10_sound 6576 n (by norm_num) hm2 hlo hhi sub10_6576
    · exact sub10_sound 19698 n (by norm_num) hm3 hlo hhi sub10_19698
    · exact sub10_sound 8034 n (by norm_num) hm4 hlo hhi sub10_8034
    · exact sub10_sound 21156 n (by norm_num) hm5 hlo hhi sub10_21156
    · exact sub10_sound 25530 n (by norm_num) hm6 hlo hhi sub10_25530
    · exact sub10_sound 38652 n (by norm_num) hm7 hlo hhi sub10_38652
    · exact sub10_sound 14352 n (by norm_num) hm8 hlo hhi sub10_14352
    · exact sub10_sound 27474 n (by norm_num) hm9 hlo hhi sub10_27474
    · exact sub10_sound 5604 n (by norm_num) hm10 hlo hhi sub10_5604
    · exact sub10_sound 31848 n (by norm_num) hm11 hlo hhi sub10_31848
    · exact sub10_sound 8520 n (by norm_num) hm12 hlo hhi sub10_8520
    · exact sub10_sound 34764 n (by norm_num) hm13 hlo hhi sub10_34764
    · exact sub10_sound 12894 n (by norm_num) hm14 hlo hhi sub10_12894
    · exact sub10_sound 26016 n (by norm_num) hm15 hlo hhi sub10_26016
    · exact sub10_sound 1878 n (by norm_num) hm16 hlo hhi sub10_1878
    · exact sub10_sound 15000 n (by norm_num) hm17 hlo hhi sub10_15000
    · exact sub10_sound 23748 n (by norm_num) hm18 hlo hhi sub10_23748
    · exact sub10_sound 36870 n (by norm_num) hm19 hlo hhi sub10_36870
    · exact sub10_sound 3336 n (by norm_num) hm20 hlo hhi sub10_3336
    · exact sub10_sound 16458 n (by norm_num) hm21 hlo hhi sub10_16458
    · exact sub10_sound 20832 n (by norm_num) hm22 hlo hhi sub10_20832
    · exact sub10_sound 33954 n (by norm_num) hm23 hlo hhi sub10_33954
    · exact sub10_sound 14514 n (by norm_num) hm24 hlo hhi sub10_14514
    · exact sub10_sound 27636 n (by norm_num) hm25 hlo hhi sub10_27636
    · exact sub10_sound 10140 n (by norm_num) hm26 hlo hhi sub10_10140
    · exact sub10_sound 36384 n (by norm_num) hm27 hlo hhi sub10_36384
    · exact sub10_sound 17430 n (by norm_num) hm28 hlo hhi sub10_17430
    · exact sub10_sound 30552 n (by norm_num) hm29 hlo hhi sub10_30552
    · exact sub10_sound 8682 n (by norm_num) hm30 hlo hhi sub10_8682
    · exact sub10_sound 34926 n (by norm_num) hm31 hlo hhi sub10_34926

private theorem sub10_126 : sub10 126 := by unfold sub10; decide +kernel
private theorem sub10_13248 : sub10 13248 := by unfold sub10; decide +kernel
private theorem sub10_21996 : sub10 21996 := by unfold sub10; decide +kernel
private theorem sub10_35118 : sub10 35118 := by unfold sub10; decide +kernel
private theorem sub10_14706 : sub10 14706 := by unfold sub10; decide +kernel
private theorem sub10_27828 : sub10 27828 := by unfold sub10; decide +kernel
private theorem sub10_5958 : sub10 5958 := by unfold sub10; decide +kernel
private theorem sub10_32202 : sub10 32202 := by unfold sub10; decide +kernel
private theorem sub10_6444 : sub10 6444 := by unfold sub10; decide +kernel
private theorem sub10_19566 : sub10 19566 := by unfold sub10; decide +kernel
private theorem sub10_23940 : sub10 23940 := by unfold sub10; decide +kernel
private theorem sub10_37062 : sub10 37062 := by unfold sub10; decide +kernel
private theorem sub10_16650 : sub10 16650 := by unfold sub10; decide +kernel
private theorem sub10_29772 : sub10 29772 := by unfold sub10; decide +kernel
private theorem sub10_12276 : sub10 12276 := by unfold sub10; decide +kernel
private theorem sub10_38520 : sub10 38520 := by unfold sub10; decide +kernel
private theorem sub10_774 : sub10 774 := by unfold sub10; decide +kernel
private theorem sub10_27018 : sub10 27018 := by unfold sub10; decide +kernel
private theorem sub10_9522 : sub10 9522 := by unfold sub10; decide +kernel
private theorem sub10_22644 : sub10 22644 := by unfold sub10; decide +kernel
private theorem sub10_16812 : sub10 16812 := by unfold sub10; decide +kernel
private theorem sub10_29934 : sub10 29934 := by unfold sub10; decide +kernel
private theorem sub10_8064 : sub10 8064 := by unfold sub10; decide +kernel
private theorem sub10_34308 : sub10 34308 := by unfold sub10; decide +kernel
private theorem sub10_1260 : sub10 1260 := by unfold sub10; decide +kernel
private theorem sub10_14382 : sub10 14382 := by unfold sub10; decide +kernel
private theorem sub10_18756 : sub10 18756 := by unfold sub10; decide +kernel
private theorem sub10_31878 : sub10 31878 := by unfold sub10; decide +kernel
private theorem sub10_7092 : sub10 7092 := by unfold sub10; decide +kernel
private theorem sub10_33336 : sub10 33336 := by unfold sub10; decide +kernel
private theorem sub10_11466 : sub10 11466 := by unfold sub10; decide +kernel
private theorem sub10_24588 : sub10 24588 := by unfold sub10; decide +kernel
private def liftLeaf_126 (r _ : ℕ) : Bool :=
  decide (r ∈ ([126, 13248, 21996, 35118, 14706, 27828, 5958, 32202, 6444, 19566, 23940, 37062, 16650, 29772, 12276, 38520, 774, 27018, 9522, 22644, 16812, 29934, 8064, 34308, 1260, 14382, 18756, 31878, 7092, 33336, 11466, 24588] : List ℕ))
private theorem lift_126 :
    treeOk liftLeaf_126 5 (3 ^ 5) 162 (stepPow 4) 126 (powTwoMod M 8 126) = true := by
  decide +kernel
private theorem row_126 (n : ℕ) (hmod : n % 162 = 126) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 126 = 2 ^ 126 % M := powTwoMod_eq M 8 126 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_126 (fun m => m % 39366 ∈ ([126, 13248, 21996, 35118, 14706, 27828, 5958, 32202, 6444, 19566, 23940, 37062, 16650, 29772, 12276, 38520, 774, 27018, 9522, 22644, 16812, 29934, 8064, 34308, 1260, 14382, 18756, 31878, 7092, 33336, 11466, 24588] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 126 (powTwoMod M 8 126) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_126 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_126, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 126 n (by norm_num) hm0 hlo hhi sub10_126
    · exact sub10_sound 13248 n (by norm_num) hm1 hlo hhi sub10_13248
    · exact sub10_sound 21996 n (by norm_num) hm2 hlo hhi sub10_21996
    · exact sub10_sound 35118 n (by norm_num) hm3 hlo hhi sub10_35118
    · exact sub10_sound 14706 n (by norm_num) hm4 hlo hhi sub10_14706
    · exact sub10_sound 27828 n (by norm_num) hm5 hlo hhi sub10_27828
    · exact sub10_sound 5958 n (by norm_num) hm6 hlo hhi sub10_5958
    · exact sub10_sound 32202 n (by norm_num) hm7 hlo hhi sub10_32202
    · exact sub10_sound 6444 n (by norm_num) hm8 hlo hhi sub10_6444
    · exact sub10_sound 19566 n (by norm_num) hm9 hlo hhi sub10_19566
    · exact sub10_sound 23940 n (by norm_num) hm10 hlo hhi sub10_23940
    · exact sub10_sound 37062 n (by norm_num) hm11 hlo hhi sub10_37062
    · exact sub10_sound 16650 n (by norm_num) hm12 hlo hhi sub10_16650
    · exact sub10_sound 29772 n (by norm_num) hm13 hlo hhi sub10_29772
    · exact sub10_sound 12276 n (by norm_num) hm14 hlo hhi sub10_12276
    · exact sub10_sound 38520 n (by norm_num) hm15 hlo hhi sub10_38520
    · exact sub10_sound 774 n (by norm_num) hm16 hlo hhi sub10_774
    · exact sub10_sound 27018 n (by norm_num) hm17 hlo hhi sub10_27018
    · exact sub10_sound 9522 n (by norm_num) hm18 hlo hhi sub10_9522
    · exact sub10_sound 22644 n (by norm_num) hm19 hlo hhi sub10_22644
    · exact sub10_sound 16812 n (by norm_num) hm20 hlo hhi sub10_16812
    · exact sub10_sound 29934 n (by norm_num) hm21 hlo hhi sub10_29934
    · exact sub10_sound 8064 n (by norm_num) hm22 hlo hhi sub10_8064
    · exact sub10_sound 34308 n (by norm_num) hm23 hlo hhi sub10_34308
    · exact sub10_sound 1260 n (by norm_num) hm24 hlo hhi sub10_1260
    · exact sub10_sound 14382 n (by norm_num) hm25 hlo hhi sub10_14382
    · exact sub10_sound 18756 n (by norm_num) hm26 hlo hhi sub10_18756
    · exact sub10_sound 31878 n (by norm_num) hm27 hlo hhi sub10_31878
    · exact sub10_sound 7092 n (by norm_num) hm28 hlo hhi sub10_7092
    · exact sub10_sound 33336 n (by norm_num) hm29 hlo hhi sub10_33336
    · exact sub10_sound 11466 n (by norm_num) hm30 hlo hhi sub10_11466
    · exact sub10_sound 24588 n (by norm_num) hm31 hlo hhi sub10_24588

private theorem sub10_18132 : sub10 18132 := by unfold sub10; decide +kernel
private theorem sub10_31254 : sub10 31254 := by unfold sub10; decide +kernel
private theorem sub10_9384 : sub10 9384 := by unfold sub10; decide +kernel
private theorem sub10_35628 : sub10 35628 := by unfold sub10; decide +kernel
private theorem sub10_15216 : sub10 15216 := by unfold sub10; decide +kernel
private theorem sub10_28338 : sub10 28338 := by unfold sub10; decide +kernel
private theorem sub10_10842 : sub10 10842 := by unfold sub10; decide +kernel
private theorem sub10_37086 : sub10 37086 := by unfold sub10; decide +kernel
private theorem sub10_2580 : sub10 2580 := by unfold sub10; decide +kernel
private theorem sub10_15702 : sub10 15702 := by unfold sub10; decide +kernel
private theorem sub10_24450 : sub10 24450 := by unfold sub10; decide +kernel
private theorem sub10_37572 : sub10 37572 := by unfold sub10; decide +kernel
private theorem sub10_4038 : sub10 4038 := by unfold sub10; decide +kernel
private theorem sub10_17160 : sub10 17160 := by unfold sub10; decide +kernel
private theorem sub10_21534 : sub10 21534 := by unfold sub10; decide +kernel
private theorem sub10_34656 : sub10 34656 := by unfold sub10; decide +kernel
private theorem sub10_474 : sub10 474 := by unfold sub10; decide +kernel
private theorem sub10_26718 : sub10 26718 := by unfold sub10; decide +kernel
private theorem sub10_9222 : sub10 9222 := by unfold sub10; decide +kernel
private theorem sub10_22344 : sub10 22344 := by unfold sub10; decide +kernel
private theorem sub10_1932 : sub10 1932 := by unfold sub10; decide +kernel
private theorem sub10_28176 : sub10 28176 := by unfold sub10; decide +kernel
private theorem sub10_6306 : sub10 6306 := by unfold sub10; decide +kernel
private theorem sub10_19428 : sub10 19428 := by unfold sub10; decide +kernel
private theorem sub10_2904 : sub10 2904 := by unfold sub10; decide +kernel
private theorem sub10_16026 : sub10 16026 := by unfold sub10; decide +kernel
private theorem sub10_20400 : sub10 20400 := by unfold sub10; decide +kernel
private theorem sub10_33522 : sub10 33522 := by unfold sub10; decide +kernel
private theorem sub10_21858 : sub10 21858 := by unfold sub10; decide +kernel
private theorem sub10_34980 : sub10 34980 := by unfold sub10; decide +kernel
private theorem sub10_13110 : sub10 13110 := by unfold sub10; decide +kernel
private theorem sub10_39354 : sub10 39354 := by unfold sub10; decide +kernel
private def liftLeaf_150 (r _ : ℕ) : Bool :=
  decide (r ∈ ([18132, 31254, 9384, 35628, 15216, 28338, 10842, 37086, 2580, 15702, 24450, 37572, 4038, 17160, 21534, 34656, 474, 26718, 9222, 22344, 1932, 28176, 6306, 19428, 2904, 16026, 20400, 33522, 21858, 34980, 13110, 39354] : List ℕ))
private theorem lift_150 :
    treeOk liftLeaf_150 5 (3 ^ 5) 162 (stepPow 4) 150 (powTwoMod M 8 150) = true := by
  decide +kernel
private theorem row_150 (n : ℕ) (hmod : n % 162 = 150) (hlo : 200000 < n) (hhi : n < 28697814) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hx : powTwoMod M 8 150 = 2 ^ 150 % M := powTwoMod_eq M 8 150 (by decide)
  have hs : stepPow 4 = 2 ^ (2 * 3 ^ (5 - 1)) % M := by
    rw [show 5 - 1 = 4 from rfl]; exact stepPow_eq 4
  have hres := treeOk_sound liftLeaf_150 (fun m => m % 39366 ∈ ([18132, 31254, 9384, 35628, 15216, 28338, 10842, 37086, 2580, 15702, 24450, 37572, 4038, 17160, 21534, 34656, 474, 26718, 9222, 22344, 1932, 28176, 6306, 19428, 2904, 16026, 20400, 33522, 21858, 34980, 13110, 39354] : List ℕ))
    5 5 (3 ^ 5) 162 (stepPow 4) 150 (powTwoMod M 8 150) n
    (by decide) (by decide) rfl (by decide) hs hx hmod lift_150 (by
      intro r' x' _ hm' hlf
      simp only [liftLeaf_150, decide_eq_true_eq] at hlf
      have h39 : 2 * 3 ^ (5 + 5 - 1) = 39366 := by norm_num
      rw [h39] at hm'
      exact hm'.symm ▸ hlf)
  rcases hres with h | hmem
  · exact h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm0 | hm1 | hm2 | hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10 | hm11 | hm12 | hm13 | hm14 | hm15 | hm16 | hm17 | hm18 | hm19 | hm20 | hm21 | hm22 | hm23 | hm24 | hm25 | hm26 | hm27 | hm28 | hm29 | hm30 | hm31
    · exact sub10_sound 18132 n (by norm_num) hm0 hlo hhi sub10_18132
    · exact sub10_sound 31254 n (by norm_num) hm1 hlo hhi sub10_31254
    · exact sub10_sound 9384 n (by norm_num) hm2 hlo hhi sub10_9384
    · exact sub10_sound 35628 n (by norm_num) hm3 hlo hhi sub10_35628
    · exact sub10_sound 15216 n (by norm_num) hm4 hlo hhi sub10_15216
    · exact sub10_sound 28338 n (by norm_num) hm5 hlo hhi sub10_28338
    · exact sub10_sound 10842 n (by norm_num) hm6 hlo hhi sub10_10842
    · exact sub10_sound 37086 n (by norm_num) hm7 hlo hhi sub10_37086
    · exact sub10_sound 2580 n (by norm_num) hm8 hlo hhi sub10_2580
    · exact sub10_sound 15702 n (by norm_num) hm9 hlo hhi sub10_15702
    · exact sub10_sound 24450 n (by norm_num) hm10 hlo hhi sub10_24450
    · exact sub10_sound 37572 n (by norm_num) hm11 hlo hhi sub10_37572
    · exact sub10_sound 4038 n (by norm_num) hm12 hlo hhi sub10_4038
    · exact sub10_sound 17160 n (by norm_num) hm13 hlo hhi sub10_17160
    · exact sub10_sound 21534 n (by norm_num) hm14 hlo hhi sub10_21534
    · exact sub10_sound 34656 n (by norm_num) hm15 hlo hhi sub10_34656
    · exact sub10_sound 474 n (by norm_num) hm16 hlo hhi sub10_474
    · exact sub10_sound 26718 n (by norm_num) hm17 hlo hhi sub10_26718
    · exact sub10_sound 9222 n (by norm_num) hm18 hlo hhi sub10_9222
    · exact sub10_sound 22344 n (by norm_num) hm19 hlo hhi sub10_22344
    · exact sub10_sound 1932 n (by norm_num) hm20 hlo hhi sub10_1932
    · exact sub10_sound 28176 n (by norm_num) hm21 hlo hhi sub10_28176
    · exact sub10_sound 6306 n (by norm_num) hm22 hlo hhi sub10_6306
    · exact sub10_sound 19428 n (by norm_num) hm23 hlo hhi sub10_19428
    · exact sub10_sound 2904 n (by norm_num) hm24 hlo hhi sub10_2904
    · exact sub10_sound 16026 n (by norm_num) hm25 hlo hhi sub10_16026
    · exact sub10_sound 20400 n (by norm_num) hm26 hlo hhi sub10_20400
    · exact sub10_sound 33522 n (by norm_num) hm27 hlo hhi sub10_33522
    · exact sub10_sound 21858 n (by norm_num) hm28 hlo hhi sub10_21858
    · exact sub10_sound 34980 n (by norm_num) hm29 hlo hhi sub10_34980
    · exact sub10_sound 13110 n (by norm_num) hm30 hlo hhi sub10_13110
    · exact sub10_sound 39354 n (by norm_num) hm31 hlo hhi sub10_39354

theorem main : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1.H1 := by
  intro n hlo hhi hr
  have hlt : n < 28697814 := by
    by_contra hge
    have heq : n = 28697814 := by omega
    subst heq
    revert hr; decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h2 | h8 | h20 | h24 | h26 | h56 | h62 | h72 | h74 | h78 | h80 | h96 | h126 | h150
  · exact row_2 n h2 hlo hlt
  · exact row_8 n h8 hlo hlt
  · exact row_20 n h20 hlo hlt
  · exact row_24 n h24 hlo hlt
  · exact row_26 n h26 hlo hlt
  · exact row_56 n h56 hlo hlt
  · exact row_62 n h62 hlo hlt
  · exact row_72 n h72 hlo hlt
  · exact row_74 n h74 hlo hlt
  · exact row_78 n h78 hlo hlt
  · exact row_80 n h80 hlo hlt
  · exact row_96 n h96 hlo hlt
  · exact row_126 n h126 hlo hlt
  · exact row_150 n h150 hlo hlt

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H1.main